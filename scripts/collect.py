#!/usr/bin/env python3
"""나라장터 연구용역 모니터링 - 공고 수집기 (파이썬 표준 라이브러리만 사용)

공공데이터포털의 '조달청_나라장터 입찰공고정보서비스'(용역)와
'조달청_나라장터 사전규격정보서비스'(용역)를 불러와,
config.json 의 기관·키워드에 맞는 공고만 docs/data/notices.json 에 모읍니다.

  python3 scripts/collect.py              평소 수집 (지난번 이후 새로 올라온 공고)
  python3 scripts/collect.py --rescan     최근 lookback_days 일을 처음부터 다시 훑기
  python3 scripts/collect.py --diagnose   연결 점검 (데이터는 바꾸지 않음)

인증키는 환경변수 G2B_API_KEY 에서만 읽고, 화면·로그에는 절대 출력하지 않습니다.
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import socket
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from pathlib import Path

KST = timezone(timedelta(hours=9))
ROOT = Path(__file__).resolve().parent.parent
CONFIG_PATH = ROOT / "config.json"
DATA_DIR = ROOT / "docs" / "data"
NOTICES_PATH = DATA_DIR / "notices.json"
STATUS_PATH = DATA_DIR / "status.json"
ARCHIVE_DIR = DATA_DIR / "archive"

API_BASE = os.environ.get("G2B_API_BASE", "https://apis.data.go.kr").rstrip("/")
KEY_ENV_NAMES = ("G2B_API_KEY", "NARA_API_KEY", "DATA_GO_KR_KEY")
ROWS = int(os.environ.get("G2B_ROWS", "999"))           # 나라장터 API 한 쪽 최대 999건
WINDOW = timedelta(days=5)                               # 조회기간 7일 제한(2026.11.10~) 안쪽으로 나눠 부름
MIN_WINDOW = timedelta(hours=3)
OVERLAP = timedelta(hours=6)                             # 늦게 반영되는 공고를 놓치지 않도록 겹쳐 부름
TIMEOUT = float(os.environ.get("G2B_TIMEOUT", "60"))
SLEEP = float(os.environ.get("G2B_SLEEP", "0.25"))
RETRY_WAITS = [float(x) for x in os.environ.get("G2B_RETRY_WAITS", "3,8,20").split(",")]
MAX_PAGES = 60

# GitHub 이 배정하는 서버 가운데 일부(아마존 AWS 쪽)에서는 공공데이터포털에 아예 접속이 안 될 때가 있다.
# 그런 서버에서는 몇 분을 다시 시도해도 소용없으므로, 먼저 접속만 짧게 확인하고 안 되면 바로 멈춘다.
# 그러면 워크플로가 새 서버에서 다시 받아 온다(정기 실행 1번당 MAX_RETRY_RUNS 번까지).
PROBE_TIMEOUT = float(os.environ.get("G2B_PROBE_TIMEOUT", "10"))
PROBE_TRIES = int(os.environ.get("G2B_PROBE_TRIES", "3"))
PROBE_GAP = float(os.environ.get("G2B_PROBE_GAP", "5"))
MAX_RETRY_RUNS = 2
ESCALATE_HOURS = 6  # 이만큼 넘게 계속 못 받아 오면 빨간 안내로 올린다

G2B_BID_LINK = "https://www.g2b.go.kr/link/PNPE027_01/single/?bidPbancNo={no}&bidPbancOrd={ord}"
G2B_PRE_LINK = "https://www.g2b.go.kr/link/PRVA004_02/single/?bfSpecRegNo={no}"

SOURCES = {
    "bid": {
        "label": "입찰공고",
        "api_name": "조달청_나라장터 입찰공고정보서비스",
        # 2026년 현재 버전(02)을 먼저, 예전 주소를 다음에 시도한다. 키 이름 대소문자도 둘 다 시도.
        "variants": [
            ("/1230000/ad/BidPublicInfoService02/getBidPblancListInfoServc02", "ServiceKey"),
            ("/1230000/ad/BidPublicInfoService02/getBidPblancListInfoServc02", "serviceKey"),
            ("/1230000/ad/BidPublicInfoService/getBidPblancListInfoServc", "ServiceKey"),
            ("/1230000/ad/BidPublicInfoService/getBidPblancListInfoServc", "serviceKey"),
        ],
    },
    "pre": {
        "label": "사전규격",
        "api_name": "조달청_나라장터 사전규격정보서비스",
        "variants": [
            ("/1230000/ao/HrcspSsstndrdInfoService/getPublicPrcureThngInfoServc", "ServiceKey"),
            ("/1230000/ao/HrcspSsstndrdInfoService/getPublicPrcureThngInfoServc", "serviceKey"),
            ("/1230000/ao/HrcspSsstndrdInfoService02/getPublicPrcureThngInfoServc02", "ServiceKey"),
        ],
    },
}

DEFAULT_CONFIG = {
    "site_title": "나라장터 연구용역 모니터링",
    "agencies": [],
    "keywords": [],
    "must_keywords": [],
    "research_words": ["연구", "조사", "학술", "분석", "평가", "실태", "방안", "개발"],
    "exclude_words": [],
    "collect_prespec": True,
    "lookback_days": 30,
    "keep_days": 90,
}


# ---------------------------------------------------------------------------
# 작은 도구들
# ---------------------------------------------------------------------------
def now_kst() -> datetime:
    fake = os.environ.get("G2B_NOW", "").strip()  # 시험용
    if fake:
        return datetime.fromisoformat(fake).astimezone(KST).replace(second=0, microsecond=0)
    return datetime.now(KST).replace(second=0, microsecond=0)


def iso(dt: datetime | None) -> str:
    return dt.astimezone(KST).isoformat(timespec="minutes") if dt else ""


def from_iso(v: str) -> datetime | None:
    if not v:
        return None
    try:
        dt = datetime.fromisoformat(v)
    except ValueError:
        return None
    return dt if dt.tzinfo else dt.replace(tzinfo=KST)


def s(v) -> str:
    if v is None:
        return ""
    return re.sub(r"\s+", " ", str(v)).strip()


_DATE_FORMATS = (
    "%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y/%m/%d %H:%M:%S", "%Y/%m/%d %H:%M",
    "%Y.%m.%d %H:%M:%S", "%Y.%m.%d %H:%M", "%Y%m%d%H%M%S", "%Y%m%d%H%M",
    "%Y-%m-%d", "%Y/%m/%d", "%Y.%m.%d", "%Y%m%d",
)


def parse_dt(v) -> str:
    """API 날짜 문자열(여러 형식)을 '2026-12-03T09:00+09:00' 으로."""
    t = s(v).replace("T", " ")
    if not t:
        return ""
    t = re.sub(r"\.\d+$", "", t)  # 2026-12-03 09:00:00.0
    for fmt in _DATE_FORMATS:
        try:
            return iso(datetime.strptime(t, fmt).replace(tzinfo=KST))
        except ValueError:
            continue
    return ""


def amount(v) -> int | None:
    t = s(v).replace(",", "")
    if not t:
        return None
    try:
        n = int(float(t))
    except ValueError:
        return None
    return n if n > 0 else None


_NORM_RE = re.compile(r"[\s·ㆍ•‧∙・.,\-_/\\()\[\]{}<>「」『』〈〉《》'\"“”‘’:;!?~]+")


def norm(t: str) -> str:
    """비교용: 소문자, 띄어쓰기·문장부호 제거 ('교제 폭력' = '교제폭력')."""
    return _NORM_RE.sub("", (t or "").lower())


def safe_url(u: str) -> str:
    u = html.unescape(s(u))
    return u if u.startswith(("https://", "http://")) else ""


def log(msg: str = "") -> None:
    print(msg, flush=True)


# ---------------------------------------------------------------------------
# 설정
# ---------------------------------------------------------------------------
class ConfigError(Exception):
    pass


def load_config() -> tuple[dict, list[str]]:
    notes: list[str] = []
    try:
        text = CONFIG_PATH.read_text(encoding="utf-8-sig")
    except FileNotFoundError:
        raise ConfigError("config.json 파일이 없습니다. 저장소 맨 위에 config.json 이 있는지 확인하세요.")
    try:
        raw = json.loads(text)
    except json.JSONDecodeError as e:
        # 흔한 실수: 목록 마지막 항목 뒤의 쉼표
        fixed = re.sub(r",(\s*[\]}])", r"\1", text)
        try:
            raw = json.loads(fixed)
            notes.append("config.json 에 목록 끝의 불필요한 쉼표가 있어 무시하고 읽었습니다.")
        except json.JSONDecodeError:
            line = text.splitlines()[e.lineno - 1].strip() if 0 < e.lineno <= len(text.splitlines()) else ""
            raise ConfigError(
                f"config.json 형식 오류: {e.lineno}번째 줄 근처 ({line[:60]}). "
                "따옴표(\")·쉼표(,)·대괄호([ ])가 빠지거나 남지 않았는지 확인하세요."
            )
    if not isinstance(raw, dict):
        raise ConfigError("config.json 은 { 로 시작해 } 로 끝나야 합니다.")

    cfg = dict(DEFAULT_CONFIG)
    for k, v in raw.items():
        if k in DEFAULT_CONFIG:
            cfg[k] = v
    for k in ("agencies", "keywords", "must_keywords", "research_words", "exclude_words"):
        v = cfg.get(k)
        if isinstance(v, str):
            v = [x for x in re.split(r"[,\n]", v)]
        if not isinstance(v, list):
            raise ConfigError(f"config.json 의 {k} 는 [\"단어\", \"단어\"] 처럼 대괄호 목록이어야 합니다.")
        seen, out = set(), []
        for x in v:
            x = s(x)
            if x and norm(x.lstrip("=")) and x not in seen:
                seen.add(x)
                out.append(x)
        cfg[k] = out
    cfg["collect_prespec"] = bool(cfg.get("collect_prespec", True))
    for k, lo, hi in (("lookback_days", 1, 90), ("keep_days", 14, 730)):
        try:
            cfg[k] = max(lo, min(int(cfg[k]), hi))
        except (TypeError, ValueError):
            cfg[k] = DEFAULT_CONFIG[k]
    cfg["site_title"] = s(cfg.get("site_title")) or DEFAULT_CONFIG["site_title"]
    if not (cfg["agencies"] or cfg["keywords"] or cfg["must_keywords"]):
        raise ConfigError("config.json 에 agencies·keywords·must_keywords 가 모두 비어 있습니다. 하나 이상 적어 주세요.")
    return cfg, notes


def config_hash(cfg: dict) -> str:
    keys = ("agencies", "keywords", "must_keywords", "research_words", "exclude_words", "collect_prespec")
    blob = json.dumps({k: cfg[k] for k in keys}, ensure_ascii=False, sort_keys=True)
    return hashlib.sha1(blob.encode("utf-8")).hexdigest()[:12]


class Watch:
    """config 의 단어 목록을 비교용으로 미리 다듬어 둔 것."""

    def __init__(self, cfg: dict):
        self.agencies = []
        for a in cfg["agencies"]:
            exact = a.startswith("=")
            name = a[1:].strip() if exact else a
            self.agencies.append((name, norm(name), exact))
        self.keywords = [(k, norm(k)) for k in cfg["keywords"]]
        self.must = [(k, norm(k)) for k in cfg["must_keywords"]]
        self.research = [norm(w) for w in cfg["research_words"]]
        self.exclude = [norm(w) for w in cfg["exclude_words"]]

    def match(self, it: dict) -> dict | None:
        t = norm(it.get("title", ""))
        if not t:
            return None
        if self.exclude:
            # 제외어가 주제어 안에 들어 있는 경우('청소' ⊂ '청소년')는 빼지 않도록, 주제어 자리를 지우고 검사.
            # 거꾸로 제외어가 주제어를 품고 있으면('청소년수련관' ⊃ '청소년') 원래 제목에서 검사.
            words = [x for _o, x in self.keywords + self.must if x]
            masked = t
            for x in sorted(words, key=len, reverse=True):
                masked = masked.replace(x, "\0")
            for ex in self.exclude:
                if ex in (t if any(w in ex for w in words) else masked):
                    return None
        must = [orig for orig, x in self.must if x in t]
        kws = [orig for orig, x in self.keywords if x in t]
        orgs = [o for o in (norm(it.get("org", "")), norm(it.get("dem", ""))) if o]
        ags = [name for name, x, exact in self.agencies
               if any((o == x) if exact else (x in o) for o in orgs)]
        research = (not self.research) or any(x in t for x in self.research) \
            or any(("연구" in c or "학술" in c) for c in it.get("cls", []))
        if must or (research and (ags or kws)):
            return {"a": ags, "k": kws, "mk": must}
        return None


# ---------------------------------------------------------------------------
# 데이터 파일
# ---------------------------------------------------------------------------
def item_key(it: dict) -> tuple[str, str]:
    return it.get("k", ""), it.get("id", "")


def load_store() -> dict:
    if not NOTICES_PATH.exists():
        return {"meta": {}, "items": []}
    try:
        data = json.loads(NOTICES_PATH.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError) as e:
        raise SystemExit(f"docs/data/notices.json 을 읽지 못했습니다: {e}")
    data.setdefault("meta", {})
    data.setdefault("items", [])
    return data


def dumps_items_file(meta: dict | None, items: list[dict]) -> str:
    """한 줄에 공고 하나씩: 사람이 읽기 쉽고 GitHub 변경 기록도 깔끔하다."""
    rows = [json.dumps(it, ensure_ascii=False, separators=(",", ":"), sort_keys=True) for it in items]
    head = "{\n"
    if meta is not None:
        head += '"meta": ' + json.dumps(meta, ensure_ascii=False, indent=1, sort_keys=True) + ",\n"
    return head + '"items": [\n' + ",\n".join(rows) + ("\n" if rows else "") + "]\n}\n"


def write_atomic(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    tmp.replace(path)


def sort_items(items: list[dict]) -> list[dict]:
    return sorted(items, key=lambda it: (it.get("posted") or "", it.get("k", ""), it.get("id", "")), reverse=True)


def archive_items(old: list[dict]) -> list[str]:
    """보관 기간이 지난 공고를 docs/data/archive/연도.json 으로 옮긴다."""
    by_year: dict[str, list[dict]] = {}
    for it in old:
        year = (it.get("posted") or it.get("close") or "0000")[:4]
        by_year.setdefault(year, []).append(it)
    for year, its in by_year.items():
        path = ARCHIVE_DIR / f"{year}.json"
        existing = []
        if path.exists():
            try:
                existing = json.loads(path.read_text(encoding="utf-8")).get("items", [])
            except (json.JSONDecodeError, OSError):
                existing = []
        merged = {item_key(x): x for x in existing}
        for it in its:
            merged[item_key(it)] = it
        write_atomic(path, dumps_items_file(None, sort_items(list(merged.values()))))
    return sorted(by_year)


def archive_years() -> list[str]:
    if not ARCHIVE_DIR.exists():
        return []
    return sorted((p.stem for p in ARCHIVE_DIR.glob("*.json") if p.stem.isdigit()), reverse=True)


# ---------------------------------------------------------------------------
# API 호출
# ---------------------------------------------------------------------------
class ApiError(Exception):
    def __init__(self, category: str, code: str = "", msg: str = "", http: int | None = None):
        super().__init__(f"{category} {code} {msg}")
        self.category, self.code, self.msg, self.http = category, code, msg, http


CODE_CATEGORY = {
    "03": "nodata",
    "07": "range",
    "12": "notfound",
    "20": "auth", "30": "auth", "31": "auth", "32": "auth",
    "22": "quota",
    "01": "temporary", "02": "temporary", "04": "temporary", "05": "temporary", "99": "temporary",
    "06": "param", "08": "param", "10": "param", "11": "param",
}
TEXT_CATEGORY = (
    ("API token quota exceeded", "quota", "22"),
    ("LIMITED_NUMBER_OF_SERVICE_REQUESTS", "quota", "22"),
    ("SERVICE_KEY_IS_NOT_REGISTERED", "auth", "30"),
    ("DEADLINE_HAS_EXPIRED", "auth", "31"),
    ("UNREGISTERED_IP", "auth", "32"),
    ("SERVICE_ACCESS_DENIED", "auth", "20"),
    ("SERVICE_KEY_IS_NULL", "auth", "20"),
    ("Unauthorized", "auth", "30"),
    ("Forbidden", "auth", "20"),
    ("NO_OPENAPI_SERVICE", "notfound", "12"),
    ("API not found", "notfound", "12"),
    ("API rate limit exceeded", "temporary", "rate"),
    ("Error forwarding request", "temporary", "gw"),
    ("Error receiving response", "temporary", "gw"),
)


def normalize_key(key: str) -> str:
    """Encoding 키(%2B…)를 넣어도 Decoding 키와 같게 만든다(이중 인코딩 방지)."""
    key = key.strip().strip('"').strip("'").strip()
    return urllib.parse.unquote(key) if "%" in key else key


def _items_list(items) -> list[dict]:
    if isinstance(items, dict):
        items = items.get("item", [])
    if isinstance(items, dict):
        items = [items]
    if not isinstance(items, list):
        return []
    return [i for i in items if isinstance(i, dict)]


def parse_body(http_status: int, text: str) -> tuple[list[dict], int]:
    """응답을 해석해 (공고 목록, 전체 건수)를 돌려준다. 문제가 있으면 ApiError."""
    body = text.strip()
    # 1) 게이트웨이 오류 (type=json 이어도 XML 로 올 때가 있음)
    if "OpenAPI_ServiceResponse" in body or "cmmMsgHeader" in body:
        code, msg = "", ""
        try:
            hdr = json.loads(body)["OpenAPI_ServiceResponse"]["cmmMsgHeader"]
            code, msg = s(hdr.get("returnReasonCode")), s(hdr.get("returnAuthMsg") or hdr.get("errMsg"))
        except (ValueError, KeyError, TypeError):
            try:
                root = ET.fromstring(body)
                code = s(root.findtext(".//returnReasonCode"))
                msg = s(root.findtext(".//returnAuthMsg") or root.findtext(".//errMsg"))
            except ET.ParseError:
                pass
        code = code.zfill(2) if code.isdigit() else code
        raise ApiError(CODE_CATEGORY.get(code, "temporary"), code, msg, http_status)

    # 2) 정상/서비스 오류 JSON
    data = None
    if body[:1] in "{[":
        try:
            data = json.loads(body)
        except ValueError:
            data = None
    if isinstance(data, dict):
        resp = data.get("response")
        if not isinstance(resp, dict):
            resp = next((v for v in data.values() if isinstance(v, dict) and "header" in v), None)
        if isinstance(resp, dict):
            header = resp.get("header") if isinstance(resp.get("header"), dict) else {}
            b = resp.get("body") if isinstance(resp.get("body"), dict) else {}
            code = s(header.get("resultCode"))
            code = code.zfill(2) if code.isdigit() else code
            if code not in ("00", "0", ""):
                cat = CODE_CATEGORY.get(code, "temporary")
                if cat == "nodata":
                    return [], 0
                raise ApiError(cat, code, s(header.get("resultMsg")), http_status)
            items = _items_list(b.get("items"))
            try:
                total = int(b.get("totalCount") or 0)
            except (TypeError, ValueError):
                total = len(items)
            return [{k: (v if isinstance(v, (str, int, float)) or v is None else s(v)) for k, v in it.items()}
                    for it in items], total

    # 3) XML 응답
    if body.startswith("<"):
        try:
            root = ET.fromstring(body)
        except ET.ParseError:
            root = None
        if root is not None and root.find(".//header") is not None:
            code = s(root.findtext(".//header/resultCode"))
            code = code.zfill(2) if code.isdigit() else code
            if code not in ("00", "0", ""):
                cat = CODE_CATEGORY.get(code, "temporary")
                if cat == "nodata":
                    return [], 0
                raise ApiError(cat, code, s(root.findtext(".//header/resultMsg")), http_status)
            items = [{c.tag: (c.text or "").strip() for c in el} for el in root.iter("item")]
            try:
                total = int(root.findtext(".//body/totalCount") or 0)
            except ValueError:
                total = len(items)
            return items, total

    # 4) 글자로 된 게이트웨이 안내
    for needle, cat, code in TEXT_CATEGORY:
        if needle.lower() in body.lower():
            raise ApiError(cat, code, needle, http_status)
    if http_status == 404:
        raise ApiError("notfound", "404", "주소 없음", http_status)
    if http_status in (401, 403):
        raise ApiError("auth", str(http_status), "인증 거부", http_status)
    if http_status >= 500 or http_status == 429:
        raise ApiError("temporary", str(http_status), "서버 오류", http_status)
    raise ApiError("temporary", "", "응답을 해석할 수 없음: " + " ".join(body.split())[:120], http_status)


class Api:
    def __init__(self, key: str):
        self.key = normalize_key(key)
        self.calls = 0

    def scrub(self, text: str) -> str:
        if not self.key:
            return text
        for v in {self.key, urllib.parse.quote(self.key, safe=""), urllib.parse.quote_plus(self.key)}:
            if v:
                text = text.replace(v, "[인증키]")
        return re.sub(r"([Ss]erviceKey=)[^&\s\"'<>]+", r"\1[인증키]", text)

    def get_once(self, path: str, key_param: str, params: dict) -> tuple[list[dict], int]:
        query = {key_param: self.key, **params}
        url = API_BASE + path + "?" + urllib.parse.urlencode(query, quote_via=urllib.parse.quote, safe="")
        req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "g2b-monitor/1.0"})
        self.calls += 1
        try:
            with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
                status, raw = r.status, r.read()
        except urllib.error.HTTPError as e:
            status = e.code
            try:
                raw = e.read()
            except Exception:
                raw = b""
        except (urllib.error.URLError, TimeoutError, ConnectionError, OSError) as e:
            reason = getattr(e, "reason", e)
            raise ApiError("temporary", "net", self.scrub(f"연결 실패({type(e).__name__}: {reason})"))
        finally:
            if SLEEP:
                time.sleep(SLEEP)
        return parse_body(status, raw.decode("utf-8", errors="replace"))

    def get(self, path: str, key_param: str, params: dict) -> tuple[list[dict], int]:
        """일시 오류는 몇 번 다시 시도한다."""
        last: ApiError | None = None
        for wait in [0.0] + RETRY_WAITS:
            if wait:
                time.sleep(wait)
            try:
                return self.get_once(path, key_param, params)
            except ApiError as e:
                if e.category != "temporary":
                    raise
                last = e
        assert last is not None
        raise last


def fmt_q(dt: datetime) -> str:
    return dt.astimezone(KST).strftime("%Y%m%d%H%M")


def probe_connection() -> str:
    """공공데이터포털에 접속(연결·보안 연결)만 되는지 짧게 확인한다. 되면 '', 안 되면 까닭.

    막힌 서버에서는 연결 단계에서 시간 초과가 나므로, 여기서 걸리면 API 를 부르지 않고 바로 멈춘다.
    """
    u = urllib.parse.urlsplit(API_BASE)
    host = u.hostname or ""
    if not host:
        return ""
    https = u.scheme == "https"
    try:
        port = u.port or (443 if https else 80)
    except ValueError:
        return ""
    # 프록시를 거쳐 나가는 곳(회사망 등)에서는 직접 접속 확인이 맞지 않으니 건너뛴다(GitHub 서버는 해당 없음)
    if urllib.request.getproxies().get(u.scheme) and not urllib.request.proxy_bypass(host):
        return ""
    last = ""
    for i in range(max(1, PROBE_TRIES)):
        if i and PROBE_GAP:
            time.sleep(PROBE_GAP)
        try:
            with socket.create_connection((host, port), timeout=PROBE_TIMEOUT) as sock:
                if https:
                    with ssl.create_default_context().wrap_socket(sock, server_hostname=host):
                        pass
            return ""
        except ssl.SSLCertVerificationError:
            return ""  # 접속은 됐다. 인증서 문제는 실제 호출에서 따로 드러난다.
        except OSError as e:  # 시간 초과·연결 거부·보안 연결 실패 모두 여기로
            last = f"{type(e).__name__}: {e}"
    return last


def retry_attempt() -> int:
    """다른 서버에서 다시 받는 실행이면 1, 2 … (정기 실행은 0). 워크플로가 G2B_RETRY_ATTEMPT 로 알려 준다."""
    try:
        n = int(float(os.environ.get("G2B_RETRY_ATTEMPT", "0") or 0))
    except ValueError:
        n = 0
    return min(max(n, 0), MAX_RETRY_RUNS)


def is_net(e: ApiError) -> bool:
    return e.category == "temporary" and e.code == "net"


def load_prev_status() -> dict:
    try:
        d = json.loads(STATUS_PATH.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return d if isinstance(d, dict) else {}


class SourceFetcher:
    """한 종류(입찰공고/사전규격)를 기간별로 빠짐없이 받아 온다."""

    def __init__(self, api: Api, source: str, preferred: str = ""):
        self.api, self.source = api, source
        self.variants = list(SOURCES[source]["variants"])
        if preferred:
            pref = tuple(preferred.split("|", 1)) if "|" in preferred else None
            if pref in self.variants:
                self.variants.remove(pref)
                self.variants.insert(0, pref)
        self.working: tuple[str, str] | None = None
        self.tried: list[tuple[str, str, ApiError]] = []

    def _call(self, params: dict) -> tuple[list[dict], int]:
        if self.working:
            return self.api.get(*self.working, params)
        errs: list[ApiError] = []
        for v in self.variants:
            try:
                res = self.api.get(*v, params)
                self.working = v
                return res
            except ApiError as e:
                self.tried.append((v[0], v[1], e))
                errs.append(e)
                if e.category in ("auth", "notfound"):
                    continue  # 다른 주소·키 이름으로 다시
                raise
        # 모두 실패: '주소 없음'보다 '인증 거부'가 더 쓸모 있는 안내라서 먼저 알린다
        raise next((e for e in errs if e.category == "auth"), errs[-1])

    max_span: timedelta | None = None  # 07(기간 초과)을 한 번 받으면 그보다 짧게 나눠 부른다

    def _split(self, begin: datetime, end: datetime) -> list[dict]:
        mid = (begin + (end - begin) / 2).replace(second=0, microsecond=0)
        return self.fetch_window(begin, mid) + self.fetch_window(mid, end)

    def fetch_window(self, begin: datetime, end: datetime) -> list[dict]:
        if self.max_span is not None and end - begin > self.max_span and end - begin > MIN_WINDOW:
            return self._split(begin, end)
        try:
            return self._fetch_pages(begin, end)
        except ApiError as e:
            if e.category == "range" and end - begin > MIN_WINDOW:
                self.max_span = (end - begin) / 2
                log(f"    조회 기간이 길다는 응답(07) → 나눠서 다시 부릅니다 ({fmt_q(begin)}~{fmt_q(end)})")
                return self._split(begin, end)
            raise

    def _fetch_pages(self, begin: datetime, end: datetime) -> list[dict]:
        out: list[dict] = []
        rows, page, total = ROWS, 1, None
        while page <= MAX_PAGES:
            params = {"pageNo": str(page), "numOfRows": str(rows), "type": "json", "inqryDiv": "1",
                      "inqryBgnDt": fmt_q(begin), "inqryEndDt": fmt_q(end)}
            items, tot = self._call(params)
            if total is None:
                total = tot
            out.extend(items)
            if not items:
                break
            if page == 1 and len(items) < rows and total > len(items):
                rows = len(items)  # 서버가 한 쪽 크기를 줄여서 줄 때: 같은 크기로 이어 받기
            if total > 0 and len(out) >= total:
                break
            if total <= 0 and len(items) < rows:
                break  # 전체 건수를 안 알려 줄 때는 덜 찬 쪽이 마지막
            page += 1
        return out


def split_windows(begin: datetime, end: datetime) -> list[tuple[datetime, datetime]]:
    out, cur = [], begin
    while cur < end:
        nxt = min(cur + WINDOW, end)
        out.append((cur, nxt))
        cur = nxt
    return out


# ---------------------------------------------------------------------------
# 공고 다듬기
# ---------------------------------------------------------------------------
def _first(r: dict, *names: str) -> str:
    for n in names:
        v = s(r.get(n))
        if v:
            return v
    return ""


def norm_bid(r: dict) -> dict | None:
    no = s(r.get("bidNtceNo"))
    title = s(r.get("bidNtceNm"))
    if not no or not title:
        return None
    ord_ = s(r.get("bidNtceOrd")) or "000"
    if ord_.isdigit():
        ord_ = ord_.zfill(3)
    files, seen_urls = [], set()
    std = safe_url(r.get("stdNtceDocUrl"))
    if std:
        files.append({"n": "공고서", "u": std})
        seen_urls.add(std)
    for i in range(1, 11):
        u = safe_url(r.get(f"ntceSpecDocUrl{i}"))
        if u and u not in seen_urls:
            files.append({"n": s(r.get(f"ntceSpecFileNm{i}")) or f"첨부 {i}", "u": u})
            seen_urls.add(u)
    url = safe_url(_first(r, "bidNtceDtlUrl", "bidNtceUrl"))
    if "g2b.go.kr" not in url:
        url = G2B_BID_LINK.format(no=urllib.parse.quote(no), ord=urllib.parse.quote(ord_))
    cls = [c for c in (
        _first(r, "pubPrcrmntLrgClsfcNm", "pubPrcrmntLrgclsfcNm"),
        _first(r, "pubPrcrmntMidClsfcNm", "pubPrcrmntMidclsfcNm"),
        _first(r, "pubPrcrmntClsfcNm"),
        _first(r, "srvceDivNm"),
    ) if c]
    return {
        "k": "bid", "id": no, "ord": ord_, "title": title,
        "org": _first(r, "ntceInsttNm"), "dem": _first(r, "dminsttNm"),
        "posted": parse_dt(r.get("bidNtceDt")) or parse_dt(r.get("rgstDt")),
        "close": parse_dt(r.get("bidClseDt")), "open": parse_dt(r.get("opengDt")),
        "budget": amount(r.get("asignBdgtAmt")) or amount(r.get("bdgtAmt")),
        "price": amount(r.get("presmptPrce")),
        "method": _first(r, "cntrctCnclsMthdNm"), "award": _first(r, "sucsfbidMthdNm"),
        "kindnm": _first(r, "ntceKindNm"), "re": s(r.get("reNtceYn")).upper() == "Y",
        "url": url, "pre": _first(r, "bfSpecRgstNo"), "files": files[:10], "cls": cls,
        "why": _first(r, "chgNtceRsn")[:200],
    }


def norm_pre(r: dict) -> dict | None:
    no = s(r.get("bfSpecRgstNo"))
    title = _first(r, "prdctClsfcNoNm", "bsnsNm", "prdctClsfcNm", "dtilPrdctClsfcNoNm")
    if not no or not title:
        return None
    files = []
    for i in range(1, 6):
        u = safe_url(r.get(f"specDocFileUrl{i}"))
        if u:
            files.append({"n": f"규격서 {i}", "u": u})
    bids = []
    for b in re.split(r"[\s,;/]+", s(r.get("bidNtceNoList"))):
        b = b.split("-")[0].strip()
        if b and b not in bids:
            bids.append(b)
    return {
        "k": "pre", "id": no, "title": title,
        "org": _first(r, "orderInsttNm", "ntceInsttNm"), "dem": _first(r, "rlDminsttNm", "dminsttNm"),
        "posted": parse_dt(r.get("rcptDt")) or parse_dt(r.get("rgstDt")),
        "close": parse_dt(r.get("opninRgstClseDt")),
        "budget": amount(r.get("asignBdgtAmt")),
        "bids": bids, "url": G2B_PRE_LINK.format(no=urllib.parse.quote(no)),
        "files": files, "sw": s(r.get("swBizObjYn")).upper() == "Y",
        "chg": parse_dt(r.get("chgDt")), "cls": [],
    }


def ord_num(o: str) -> int:
    return int(o) if o and o.isdigit() else -1


def latest_versions(raw: list[dict], source: str) -> list[dict]:
    """같은 공고의 여러 차수 중 가장 최근 것만 남긴다."""
    best: dict[str, dict] = {}
    first: dict[str, str] = {}
    for r in raw:
        it = norm_bid(r) if source == "bid" else norm_pre(r)
        if not it:
            continue
        p = it.get("posted") or ""
        if p and (it["id"] not in first or p < first[it["id"]]):
            first[it["id"]] = p
        old = best.get(it["id"])
        if old is None:
            best[it["id"]] = it
        elif source == "bid" and ord_num(it["ord"]) >= ord_num(old["ord"]):
            best[it["id"]] = it
        elif source == "pre" and (it.get("chg") or "") >= (old.get("chg") or ""):
            best[it["id"]] = it
    if source == "bid":
        for i, it in best.items():
            it["posted0"] = first.get(i, it.get("posted", ""))  # 처음(000차) 공고 시각
    return list(best.values())


# ---------------------------------------------------------------------------
# 합치기
# ---------------------------------------------------------------------------
def merge(store: dict[tuple[str, str], dict], fresh: list[dict], watch: Watch,
          now: datetime, backfill: bool) -> dict[str, int]:
    """새로 받은 공고를 저장된 목록에 합친다. backfill(처음·다시훑기)이면 발견 시각을 게시 시각으로 둔다."""
    cnt = {"new": 0, "updated": 0, "dropped": 0}
    now_s = iso(now)
    for it in fresh:
        key = item_key(it)
        old = store.get(key)
        m = watch.match(it)
        if m is None:
            if old is not None and old.get("title") != it.get("title"):
                store.pop(key, None)  # 정정으로 제목이 바뀌어 조건에서 빠진 경우
                cnt["dropped"] += 1
            continue
        it["m"] = m
        if old is None:
            it["seen"] = (it.get("posted") or now_s) if backfill else now_s
            if it["seen"] > now_s:
                it["seen"] = now_s
            it["upd"] = ""
            it["pc"] = ""
            store[key] = it
            cnt["new"] += 1
            continue
        if it["k"] == "bid" and ord_num(it["ord"]) < ord_num(old.get("ord", "")):
            continue  # 이미 더 최신 차수를 갖고 있음
        changed = (it.get("ord") != old.get("ord")) or (it.get("close") != old.get("close")) \
            or (it.get("kindnm") != old.get("kindnm")) or (it.get("title") != old.get("title")) \
            or (it["k"] == "pre" and it.get("chg") != old.get("chg"))
        it["seen"] = old.get("seen") or now_s
        it["upd"] = now_s if changed else old.get("upd", "")
        if it["k"] == "bid":
            firsts = [v for v in (old.get("posted0") or old.get("posted"), it.get("posted0")) if v]
            it["posted0"] = min(firsts) if firsts else ""
        it["pc"] = old.get("pc", "")
        if it.get("close") and old.get("close") and it["close"] != old["close"]:
            it["pc"] = old["close"]
        if it["k"] == "pre":
            it["bids"] = sorted(set(old.get("bids", [])) | set(it.get("bids", [])))
        if changed:
            cnt["updated"] += 1
        store[key] = it
    return cnt


def link_prespecs(store: dict[tuple[str, str], dict]) -> None:
    for it in store.values():
        if it.get("k") == "bid" and it.get("pre"):
            p = store.get(("pre", it["pre"]))
            if p is not None and it["id"] not in p.get("bids", []):
                p["bids"] = sorted(set(p.get("bids", [])) | {it["id"]})


def rematch_all(store: dict[tuple[str, str], dict], watch: Watch) -> int:
    dropped = 0
    for key in list(store):
        m = watch.match(store[key])
        if m is None:
            store.pop(key)
            dropped += 1
        else:
            store[key]["m"] = m
    return dropped


# ---------------------------------------------------------------------------
# 안내 문구
# ---------------------------------------------------------------------------
def explain(e: ApiError, source: str, other_ok: bool) -> tuple[str, str]:
    """(수준, 사람이 읽을 안내)"""
    api_name = SOURCES[source]["api_name"]
    label = SOURCES[source]["label"]
    code = f"(코드 {e.code})" if e.code else ""
    if e.category == "auth":
        if other_ok:
            return ("warn" if source == "pre" else "error",
                    f"{label}: 인증키는 정상인데 '{api_name}' 이용 권한이 없습니다{code}. "
                    f"공공데이터포털에서 이 API도 활용신청하세요. 신청 직후라면 1~2시간 뒤 자동으로 반영됩니다."
                    + (" 사전규격이 필요 없으면 config.json 의 collect_prespec 을 false 로 바꾸세요." if source == "pre" else ""))
        if e.code == "31":
            return "error", f"{label}: 인증키 사용 기간이 끝났습니다{code}. 공공데이터포털 마이페이지에서 활용 기간을 연장하세요."
        return "error", (f"{label}: 공공데이터포털이 인증키를 받아 주지 않습니다{code}. "
                         f"① GitHub Secrets 의 G2B_API_KEY 에 마이페이지의 '일반 인증키'를 앞뒤 빈칸 없이 넣었는지, "
                         f"② '{api_name}' 활용신청이 승인 상태인지 확인하세요. 신청·발급 직후라면 1~2시간 뒤 다시 실행하세요.")
    if e.category == "notfound":
        return "error", (f"{label}: API 주소를 찾지 못했습니다{code}. 조달청이 주소(버전)를 바꿨을 수 있습니다. "
                         "Actions 에서 '연결점검'을 실행해 로그를 Claude 에게 보여 주세요.")
    if e.category == "quota":
        return "error", f"{label}: 오늘 호출 한도를 넘었습니다{code}. 자정이 지나면 다음 실행 때 빠진 구간부터 이어서 모읍니다."
    if e.category == "param":
        return "error", f"{label}: 요청 형식 오류입니다{code} {e.msg}. 조달청 명세가 바뀌었을 수 있으니 '연결점검' 로그를 Claude 에게 보여 주세요."
    if e.category == "range":
        return "error", f"{label}: 조회 기간 제한에 걸렸습니다{code}. '연결점검' 로그를 Claude 에게 보여 주세요."
    return "warn", f"{label}: 공공데이터포털 서버가 잠시 응답하지 않았습니다{code} {e.msg}. 다음 실행 때 빠진 구간부터 이어서 모읍니다."


def when(dt: datetime, now: datetime) -> str:
    return f"{dt:%H:%M}" if dt.date() == now.date() else f"{dt.month}월 {dt.day}일 {dt:%H:%M}"


def trouble_notes(temp: list[str], errors: dict[str, ApiError], trouble: dict, now: datetime,
                  attempt: int, retry_needed: bool, sources: list[str]) -> list[tuple[str, str]]:
    """공고를 받아 오지 못한 일을 (수준, 안내)로. 짧으면 노란 안내, ESCALATE_HOURS 넘게 이어지면 빨간 안내."""
    since = from_iso(trouble.get("since", "")) or now
    n = int(trouble.get("n") or 1)
    hours = (now - since).total_seconds() / 3600
    names = lambda xs: "·".join(SOURCES[x]["label"] for x in xs)  # noqa: E731

    if n >= 2 and hours >= ESCALATE_HOURS:
        why = []
        for x in temp:
            e = errors[x]
            r = ((f"코드 {e.code} " if e.code and e.code != "net" else "") + (e.msg or "")).strip()
            if r and r not in why:
                why.append(r)
        return [("error",
                 f"{names(temp)}: {when(since, now)}부터 {int(hours)}시간 넘게(연달아 {n}번) 공공데이터포털에서 공고를 "
                 "받아 오지 못하고 있습니다. 그동안 새로 올라온 공고는 아직 이 사이트에 없으니, 마감이 급한 공고는 "
                 "나라장터에서 직접 확인해 주세요. 하루 넘게 이어지면 Actions 탭에서 '연결점검'을 실행해 로그를 "
                 "Claude 에게 보여 주세요." + (f" ({' / '.join(why)})" if why else ""))]

    out: list[tuple[str, str]] = []
    net = [x for x in temp if is_net(errors[x])]
    if net:
        if retry_needed and attempt == 0:
            t = (f"이번 확인({now:%H:%M}) 때 GitHub 서버에서 공공데이터포털에 접속하지 못했습니다. GitHub 이 배정하는 "
                 "해외 서버 가운데 일부에서 생기는 일이라, 곧 다른 서버에서 다시 받아 옵니다.")
        elif retry_needed:
            t = (f"{now:%H:%M}에 다른 서버에서 다시 받으려 했지만 이 서버도 공공데이터포털에 접속되지 않아, "
                 "곧 또 다른 서버에서 받아 옵니다.")
        else:
            t = (f"{now:%H:%M}까지 서버를 바꿔 가며 {attempt + 1}번 시도했지만 공공데이터포털에 접속되지 않았습니다. "
                 "다음 정기 확인 때 다시 받아 옵니다.")
        if hours >= 1:
            t += f" {when(since, now)}부터 {int(hours)}시간째 이어지고 있습니다."
        t += " 이미 모아 둔 공고는 그대로 보이고, 빠진 시간대는 다시 받아 올 때 채워집니다."
        out.append(("warn", f"{names(net)}: {t} ({errors[net[0]].msg})"))
    for x in temp:
        if x not in net:
            other_ok = any(o != x and o not in errors for o in sources)
            out.append(explain(errors[x], x, other_ok))
    return out


# ---------------------------------------------------------------------------
# 실행: 수집
# ---------------------------------------------------------------------------
def write_status(status: dict) -> None:
    write_atomic(STATUS_PATH, json.dumps(status, ensure_ascii=False, indent=1) + "\n")


def step_summary(lines: list[str]) -> None:
    p = os.environ.get("GITHUB_STEP_SUMMARY")
    if p:
        with open(p, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")


def fmt_short(v: str) -> str:
    dt = from_iso(v)
    return dt.strftime("%m.%d %H:%M") if dt else "-"


def run_collect(rescan: bool) -> int:
    now = now_kst()
    status = {"checked_at": iso(now), "level": "ok", "messages": [], "counts": {}, "sources": {}, "mode": "rescan" if rescan else "collect"}
    attempt = retry_attempt()
    if attempt:
        status["attempt"] = attempt
    # 지난 실행부터 이어지는 '공고를 못 받아 온' 기록(언제부터·몇 번째)
    prev_trouble = load_prev_status().get("trouble")
    if not (isinstance(prev_trouble, dict) and from_iso(str(prev_trouble.get("since", "")))):
        prev_trouble = None

    def note(level: str, text: str) -> None:
        status["messages"].append({"level": level, "text": text})
        order = {"ok": 0, "warn": 1, "error": 2}
        if order[level] > order[status["level"]]:
            status["level"] = level
        log(("[주의] " if level == "warn" else "[오류] " if level == "error" else "") + text)

    try:
        cfg, cfg_notes = load_config()
    except ConfigError as e:
        note("error", str(e))
        prev = load_store().get("meta", {})
        status["sources"] = {k: {"until": v.get("until", "")} for k, v in prev.get("sources", {}).items()}
        if prev_trouble:
            status["trouble"] = prev_trouble
        write_status(status)
        step_summary(["## 나라장터 수집 결과", "", f"❌ {e}"])
        return 1
    for n in cfg_notes:
        note("warn", n)

    data = load_store()
    meta = data["meta"]
    store = {item_key(it): it for it in data["items"] if it.get("k") and it.get("id")}
    before = json.dumps(sort_items(list(store.values())), ensure_ascii=False, sort_keys=True)
    watch = Watch(cfg)
    h = config_hash(cfg)
    first_time = not meta.get("sources")
    cfg_changed = bool(meta.get("config_hash")) and meta.get("config_hash") != h
    if cfg_changed:
        dropped = rematch_all(store, watch)
        note("ok", f"config.json 이 바뀌어 최근 {cfg['lookback_days']}일 공고를 새 기준으로 다시 훑었습니다"
                   + (f" (조건에서 빠진 {dropped}건 정리)." if dropped else "."))
        rescan = True
    elif rescan:
        rematch_all(store, watch)

    key = ""
    for name in KEY_ENV_NAMES:
        key = os.environ.get(name, "").strip()
        if key:
            break
    if not key:
        note("error", "인증키가 없습니다. 저장소 Settings → Secrets and variables → Actions 에 "
                      "이름 G2B_API_KEY 로 공공데이터포털 '일반 인증키'를 등록하세요.")
        status["sources"] = {k: {"until": v.get("until", "")} for k, v in meta.get("sources", {}).items()}
        if prev_trouble:
            status["trouble"] = prev_trouble
        write_status(status)
        step_summary(["## 나라장터 수집 결과", "", "❌ 인증키(G2B_API_KEY)가 등록되지 않았습니다."])
        return 1

    api = Api(key)
    sources = ["bid"] + (["pre"] if cfg["collect_prespec"] else [])
    meta_sources = dict(meta.get("sources", {}))
    results: dict[str, dict] = {}
    errors: dict[str, ApiError] = {}
    new_items: list[dict] = []
    lookback = timedelta(days=cfg["lookback_days"])

    # 이 서버에서 공공데이터포털에 접속이 되는지 먼저 짧게 확인한다(막힌 서버면 1분 안에 멈춤).
    blocked: ApiError | None = None
    t_probe = time.time()
    probe_err = probe_connection()
    if probe_err:
        blocked = ApiError("temporary", "net", api.scrub(f"연결 실패({probe_err})"))
        log(f"공공데이터포털 접속 확인: 실패 ({round(time.time() - t_probe)}초) — {api.scrub(probe_err)}")
        log("  이 GitHub 서버에서는 접속이 되지 않아 이번에는 API 를 부르지 않습니다.")
    else:
        log(f"공공데이터포털 접속 확인: 정상 ({round(time.time() - t_probe, 1)}초)")

    for src in sources:
        label = SOURCES[src]["label"]
        prev = meta_sources.get(src, {})
        until = from_iso(prev.get("until", ""))
        backfill = rescan or first_time or until is None
        if backfill:
            begin = now - lookback
        else:
            begin = max(until - OVERLAP, now - lookback)
        windows = split_windows(begin, now)
        if blocked is not None:
            # 접속이 안 되는 서버: 이 구간은 '어디까지 모았는지' 표시를 그대로 두어 다음 실행이 다시 받는다
            errors[src] = blocked
            results[src] = {"fetched": 0, "unique": 0, "new": 0, "updated": 0, "dropped": 0}
            log(f"■ {label}: 접속이 안 돼 건너뜁니다 ({fmt_q(begin)} ~ {fmt_q(now)} 은 다음 실행에서 받습니다)")
            continue
        fetcher = SourceFetcher(api, src, prev.get("api", ""))
        log(f"■ {label}: {fmt_q(begin)} ~ {fmt_q(now)} ({len(windows)}구간{' · 처음부터 훑기' if backfill else ''})")
        raw_all: list[dict] = []
        reached: datetime | None = None
        for wb, we in windows:
            try:
                got = fetcher.fetch_window(wb, we)
            except ApiError as e:
                errors[src] = e
                log(f"  {fmt_q(wb)}~{fmt_q(we)} 실패: {e.category} {e.code} {api.scrub(e.msg)}")
                if is_net(e):
                    blocked = e  # 같은 서버에서는 다른 쪽도 접속이 안 되므로 기다리지 않고 건너뛴다
                break
            raw_all.extend(got)
            reached = we
            log(f"  {fmt_q(wb)}~{fmt_q(we)}: {len(got)}건")
        fresh = latest_versions(raw_all, src)
        cnt = merge(store, fresh, watch, now, backfill)
        results[src] = {"fetched": len(raw_all), "unique": len(fresh), **cnt}
        if cnt["new"]:
            new_items.extend(it for it in store.values() if it["k"] == src and it.get("seen") == iso(now))
        if fetcher.working:
            prev = {**prev, "api": "|".join(fetcher.working)}
        if reached is not None and (src not in errors or not backfill):
            prev = {**prev, "until": iso(reached)}  # 실패가 있으면 성공한 구간까지만 앞으로
        meta_sources[src] = prev
        matched_now = sum(1 for k in store if k[0] == src)
        log(f"  → 받은 공고 {len(raw_all)}건(같은 공고 정리 후 {len(fresh)}건) · 조건에 맞아 보관 중 {matched_now}건"
            f" · 새로 {cnt['new']}건 · 바뀜 {cnt['updated']}건")

    # 오류 안내 (다른 쪽이 성공했는지에 따라 안내가 다르다)
    if errors and len(errors) == len(sources) and all(e.category == "auth" for e in errors.values()):
        e0 = next(iter(errors.values()))
        names = " · ".join(f"'{SOURCES[x]['api_name']}'" for x in sources)
        note("error", f"공공데이터포털이 인증키를 받아 주지 않습니다(코드 {e0.code or '-'}). "
                      f"① GitHub Secrets 의 G2B_API_KEY 에 마이페이지의 '일반 인증키'를 앞뒤 빈칸 없이 넣었는지, "
                      f"② {names} 활용신청이 승인 상태인지 확인하세요. 신청·발급 직후라면 1~2시간 뒤 다시 실행하세요.")
    else:
        for src, e in errors.items():
            if e.category == "temporary":
                continue  # 접속 안 됨·서버 일시 오류는 아래에서 한꺼번에 안내
            other_ok = any(o != src and o not in errors for o in sources)
            level, text = explain(e, src, other_ok)
            note(level, text)

    # 공고를 받아 오지 못한 일(접속 안 됨·서버 일시 오류): 언제부터 이어지는지 남기고, 오래가면 빨간 안내로
    temp = [x for x in sources if x in errors and errors[x].category == "temporary"]
    retry_needed = any(is_net(errors[x]) for x in temp) and attempt < MAX_RETRY_RUNS
    trouble = None
    if temp:
        trouble = {"since": prev_trouble["since"] if prev_trouble else iso(now),
                   "n": (int(prev_trouble.get("n") or 0) if prev_trouble else 0) + 1}
        for level, text in trouble_notes(temp, errors, trouble, now, attempt, retry_needed, sources):
            note(level, text)

    # 사전규격 수집을 껐으면 저장된 사전규격은 정리
    if not cfg["collect_prespec"]:
        for k in [k for k in store if k[0] == "pre"]:
            store.pop(k)

    link_prespecs(store)

    # 보관 기간이 지난 공고는 보관함으로
    cutoff = now - timedelta(days=cfg["keep_days"])
    old = []
    for k, it in list(store.items()):
        ref = max(it.get("close") or "", it.get("posted") or "")
        ref_dt = from_iso(ref)
        if ref_dt is not None and ref_dt < cutoff:
            old.append(store.pop(k))
    if old:
        years = archive_items(old)
        log(f"보관 기간({cfg['keep_days']}일)이 지난 {len(old)}건을 보관함({', '.join(years)})으로 옮겼습니다.")

    items = sort_items(list(store.values()))
    after = json.dumps(items, ensure_ascii=False, sort_keys=True)
    new_meta = {
        "version": 1,
        "site_title": cfg["site_title"],
        # 설정이 바뀐 뒤 다시 훑기가 중간에 실패했으면 예전 표시를 남겨 다음 실행 때 다시 훑게 한다
        "config_hash": meta.get("config_hash", h) if (cfg_changed and errors) else h,
        "watch": {k: cfg[k] for k in ("agencies", "keywords", "must_keywords", "research_words", "exclude_words")},
        "collect_prespec": cfg["collect_prespec"],
        "lookback_days": cfg["lookback_days"],
        "keep_days": cfg["keep_days"],
        "sources": meta_sources,
        "archives": archive_years(),
        "saved_at": meta.get("saved_at", ""),
    }
    # 공고가 바뀌었거나, 설정이 바뀌었거나, 수집 위치가 6시간 이상 앞으로 갔을 때만 파일을 새로 쓴다(불필요한 기록 줄이기)
    def until_of(m: dict, src: str) -> datetime | None:
        return from_iso(m.get("sources", {}).get(src, {}).get("until", ""))
    moved = False
    for src in sources:
        a, b = until_of(meta, src), until_of(new_meta, src)
        if b and (a is None or b - a >= timedelta(hours=6)):
            moved = True
    meta_changed = {k: v for k, v in new_meta.items() if k not in ("sources", "saved_at")} != \
                   {k: v for k, v in meta.items() if k not in ("sources", "saved_at")}
    api_changed = any(meta.get("sources", {}).get(s_, {}).get("api") != new_meta["sources"].get(s_, {}).get("api")
                      for s_ in sources)
    if after != before or moved or meta_changed or api_changed or not NOTICES_PATH.exists():
        new_meta["saved_at"] = iso(now)
        write_atomic(NOTICES_PATH, dumps_items_file(new_meta, items))
        log("docs/data/notices.json 저장")
    else:
        log("바뀐 공고 없음 (notices.json 그대로)")

    status["counts"] = {src: {**results.get(src, {}), "kept": sum(1 for it in items if it["k"] == src)} for src in sources}
    status["sources"] = {src: {"until": new_meta["sources"].get(src, {}).get("until", "")} for src in sources}
    status["api_calls"] = api.calls
    status["new_ids"] = [f"{it['k']}:{it['id']}" for it in new_items][:200]
    if trouble:
        status["trouble"] = trouble
    if retry_needed:
        status["retry_next"] = attempt + 1
    if not status["messages"]:
        status["messages"].append({"level": "ok", "text": "정상 수집"})
    write_status(status)

    # 워크플로에 알리기: 접속이 안 됐으면 새 서버에서 다시 받도록
    gh_out = os.environ.get("GITHUB_OUTPUT")
    if gh_out:
        with open(gh_out, "a", encoding="utf-8") as fp:
            fp.write(f"retry_needed={'true' if retry_needed else 'false'}\n")
            fp.write(f"next_attempt={attempt + 1}\n")

    # GitHub 실행 화면 요약
    lines = ["## 나라장터 수집 결과", "",
             f"- 실행 시각: {now.strftime('%Y-%m-%d %H:%M')} (한국시간) · API 호출 {api.calls}회"
             + (f" · 다른 서버에서 다시 받기 {attempt}/{MAX_RETRY_RUNS}번째" if attempt else "")]
    if retry_needed:
        lines.append(f"- 🔁 이 서버에서 공공데이터포털에 접속되지 않아, 새 GitHub 서버에서 다시 받도록 예약합니다"
                     f" ({attempt + 1}/{MAX_RETRY_RUNS}번째).")
    for src in sources:
        c = status["counts"][src]
        lines.append(f"- {SOURCES[src]['label']}: 받은 공고 {c.get('fetched', 0)}건 → 조건에 맞아 보관 중 {c['kept']}건"
                     f" (새로 {c.get('new', 0)}건, 바뀜 {c.get('updated', 0)}건)")
    for m in status["messages"]:
        mark = {"ok": "✅", "warn": "⚠️", "error": "❌"}[m["level"]]
        lines.append(f"- {mark} {m['text']}")
    fresh_new = [it for it in new_items][:30]
    if fresh_new:
        lines += ["", "### 새로 잡힌 공고", "", "| 구분 | 공고명 | 기관 | 마감 |", "|---|---|---|---|"]
        for it in fresh_new:
            org = it.get("dem") or it.get("org") or ""
            lines.append(f"| {SOURCES[it['k']]['label']} | {it['title'].replace('|', '/')} | {org} | {fmt_short(it.get('close', ''))} |")
    step_summary(lines)
    log(f"끝: API 호출 {api.calls}회, 보관 중 {len(items)}건")
    if retry_needed:
        log(f"접속이 안 돼, 새 GitHub 서버에서 다시 받도록 워크플로에 알립니다 ({attempt + 1}/{MAX_RETRY_RUNS}번째).")
    return 1 if status["level"] == "error" else 0


# ---------------------------------------------------------------------------
# 실행: 연결 점검
# ---------------------------------------------------------------------------
def run_diagnose() -> int:
    now = now_kst()
    log("=" * 64)
    log("나라장터 연결 점검 (데이터는 바꾸지 않습니다)")
    log(f"지금: {now.strftime('%Y-%m-%d %H:%M')} 한국시간 · API 주소: {API_BASE}")
    log("=" * 64)
    try:
        cfg, notes = load_config()
        for n in notes:
            log("[주의] " + n)
        log(f"설정: 기관 {len(cfg['agencies'])}곳 · 주제어 {len(cfg['keywords'])}개 · 핵심어 {len(cfg['must_keywords'])}개"
            f" · 연구 관련 말 {len(cfg['research_words'])}개 · 제외어 {len(cfg['exclude_words'])}개"
            f" · 사전규격 {'포함' if cfg['collect_prespec'] else '제외'}")
    except ConfigError as e:
        log("[오류] " + str(e))
        cfg = None
    key = next((os.environ.get(n, "").strip() for n in KEY_ENV_NAMES if os.environ.get(n, "").strip()), "")
    if not key:
        log("[오류] 인증키(G2B_API_KEY)가 없습니다. Settings → Secrets and variables → Actions 에 등록하세요.")
        return 1
    log(f"인증키: 등록됨 (길이 {len(normalize_key(key))}자, {'Encoding 형태 → 자동 변환' if '%' in key else 'Decoding 형태'})")
    api = Api(key)
    host = urllib.parse.urlsplit(API_BASE).hostname or API_BASE
    t0 = time.time()
    perr = probe_connection()
    if perr:
        log(f"접속 확인: {host} 에 접속되지 않습니다 ({round(time.time() - t0)}초) — {api.scrub(perr)}")
        log("  GitHub 이 배정한 이 서버에서만 막혔을 수 있습니다(해외 서버 가운데 일부에서 생기는 일).")
        log("  몇 분 뒤 '연결점검'을 한 번 더 실행해 보세요. 여러 번 해도 같으면 이 로그를 Claude 에게 보여 주세요.")
        log("=" * 64)
        return 1
    log(f"접속 확인: {host} 정상 ({round(time.time() - t0, 1)}초)")
    ok_all = True
    begin = now - timedelta(days=1)
    for src in ("bid", "pre"):
        info = SOURCES[src]
        log("")
        log(f"■ {info['label']} — {info['api_name']}")
        working = None
        for path, kp in info["variants"]:
            params = {"pageNo": "1", "numOfRows": "3", "type": "json", "inqryDiv": "1",
                      "inqryBgnDt": fmt_q(begin), "inqryEndDt": fmt_q(now)}
            try:
                items, total = api.get_once(path, kp, params)
                log(f"  {path} (키 이름 {kp}) → 정상 · 최근 1일 {total}건")
                for it in items[:3]:
                    n = norm_bid(it) if src == "bid" else norm_pre(it)
                    if n:
                        log(f"    예: [{n['id']}] {n['title'][:60]} / {n.get('dem') or n.get('org')} / 마감 {fmt_short(n.get('close', ''))}")
                if items:
                    log("    응답 항목: " + ", ".join(sorted(items[0].keys()))[:1500])
                working = (path, kp)
                break
            except ApiError as e:
                log(f"  {path} (키 이름 {kp}) → 실패: {e.category} {e.code} {api.scrub(e.msg)} (HTTP {e.http or '-'})")
        if not working:
            ok_all = False
            continue
        if cfg:
            try:
                fetcher = SourceFetcher(api, src)
                fetcher.working = working
                raw = fetcher.fetch_window(begin, now)
                fresh = latest_versions(raw, src)
                watch = Watch(cfg)
                hits = [(it, watch.match(it)) for it in fresh]
                hits = [(it, m) for it, m in hits if m]
                log(f"  최근 1일 {len(fresh)}건 중 지금 설정에 맞는 공고 {len(hits)}건")
                for it, m in hits[:15]:
                    why = ", ".join(m["a"] + m["k"] + m["mk"])
                    log(f"    - {it['title'][:70]} / {it.get('dem') or it.get('org')} ← {why}")
            except ApiError as e:
                log(f"  전체 받아 오기 실패: {e.category} {e.code} {api.scrub(e.msg)}")
                ok_all = False
    log("")
    log("=" * 64)
    log("결과: " + ("두 API 모두 연결 정상" if ok_all else "연결에 문제가 있습니다. 위 '실패' 줄을 확인하거나 이 로그를 Claude 에게 보여 주세요."))
    log("=" * 64)
    return 0 if ok_all else 1


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="나라장터 연구용역 공고 수집")
    p.add_argument("--rescan", action="store_true", help="최근 lookback_days 일을 처음부터 다시 훑기")
    p.add_argument("--diagnose", action="store_true", help="연결 점검만 하기")
    a = p.parse_args(argv)
    if a.diagnose:
        return run_diagnose()
    return run_collect(a.rescan)


if __name__ == "__main__":
    sys.exit(main())
