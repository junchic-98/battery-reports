"""
run_daily.py — Daily Battery Paper Report Agent
Fetch RSS feeds → deduplicate → score → generate HTML report → open in browser.

Usage:
    python run_daily.py

Edit config/journals.yaml, config/filters.yaml, data/keywords.json to customise.
"""

import sys, io
if sys.stdout.encoding and sys.stdout.encoding.lower() not in ("utf-8", "utf8"):
    sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="replace")
    sys.stderr = io.TextIOWrapper(sys.stderr.buffer, encoding="utf-8", errors="replace")

import html, json, logging, math, os, re, threading, time, webbrowser
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field, asdict
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Optional

import feedparser, requests, yaml
from jinja2 import Environment, FileSystemLoader, select_autoescape
from Levenshtein import ratio as lev_ratio


# ── Logging ──────────────────────────────────────────────────────────────────
logging.basicConfig(level=logging.INFO,
                    format="%(asctime)s [%(levelname)s] %(message)s",
                    datefmt="%H:%M:%S")
log = logging.getLogger("agent")

# ── Paths ─────────────────────────────────────────────────────────────────────
try:
    _file_path = __file__
except NameError:
    _file_path = 'fakepyfile'

if 'fakepyfile' in _file_path or _file_path == '<string>':
    ROOT = Path.cwd()
else:
    ROOT = Path(_file_path).parent
OUT_DIR     = ROOT / "out"
TEMPLATE    = ROOT / "template.html"
JOURNALS    = ROOT / "config" / "journals.yaml"
FILTERS     = ROOT / "config" / "filters.yaml"
KEYWORDS    = ROOT / "data" / "keywords.json"

# ── Reusable HTTP Session ─────────────────────────────────────────────────────
SESSION = requests.Session()
SESSION.headers.update({
    "User-Agent": "BatteryPaperAgent/1.0 (Mozilla/5.0; Windows NT 10.0; Win64; x64)",
    "Accept": "application/rss+xml,application/xml,text/xml,*/*",
})

# ── Data model ────────────────────────────────────────────────────────────────
@dataclass
class Paper:
    title:     str
    journal:   str
    url:       str
    doi:       Optional[str]          = None
    authors:   list[str]              = field(default_factory=list)
    abstract:  Optional[str]          = None
    published: Optional[datetime]     = None
    score:     float                  = 0.0
    target_affiliation: bool          = False

# ═══════════════════════════════════════════════════════════════════════════════
# FETCH
# ═══════════════════════════════════════════════════════════════════════════════
def _parse_date(entry) -> Optional[datetime]:
    for attr in ("published_parsed", "updated_parsed"):
        t = getattr(entry, attr, None)
        if t:
            try: return datetime(*t[:6], tzinfo=timezone.utc)
            except: pass
    return None

def _extract_doi(entry) -> Optional[str]:
    for attr in ("prism_doi", "dc_identifier"):
        v = getattr(entry, attr, None)
        if v and str(v).startswith("10."): return str(v).strip()
    for link in getattr(entry, "links", []):
        if "doi.org/10." in link.get("href", ""):
            return link["href"].split("doi.org/")[-1].strip()
    eid = getattr(entry, "id", "") or ""
    if "doi.org/10." in eid: return eid.split("doi.org/")[-1].strip()
    return None

def _extract_authors(entry) -> list[str]:
    names = [a.get("name","").strip() for a in getattr(entry,"authors",[])]
    names = [n for n in names if n]
    if not names:
        single = getattr(entry, "author", "").strip()
        if single: names = [single]
    return names

def _join_formulas(s: str) -> str:
    """Crossref puts spaces inside formulas: "Li <sub>6</sub> PS <sub>5</sub> Cl" -> "Li<sub>6</sub>PS<sub>5</sub>Cl"."""
    s = re.sub(r"\s+(<su[bp]>)\s*|\s*(</su[bp]>)", r"\1\2", s or "")
    return re.sub(r"(</su[bp]>)\s+(?=[A-Z][A-Za-z]{0,3}<su[bp]>|(?:Cl|Br|I|O|S|F)\b)", r"\1", s)

def _strip_tags(s: str) -> str:
    s = re.sub(r"</?(?:\w+:)?(?:sub|sup|i|em|b|italic|bold)\b[^>]*>", "", s or "")   # inside a word: CO<sub>2</sub>
    return " ".join(re.sub(r"<[^>]+>", " ", s).split())

def _safe_text(s: str) -> str:
    """Plain text that is safe to print with `| safe` (entities are normalised, not doubled)."""
    return html.escape(html.unescape(s), quote=False)

def _clean_title(s: str) -> str:
    """Keep only formatting tags (Li<sub>2</sub>S); drop every other tag, attribute and line break."""
    parts = re.split(r"(</?(?:sub|sup|i|em|b)\s*>)", re.sub(r"<(/?)(sub|sup|i|em|b)\b[^>]*>", r"<\1\2>", s or ""))
    text = "".join(p if i % 2 else _safe_text(re.sub(r"</?[a-zA-Z][^>]*>", "", p)) for i, p in enumerate(parts))
    return " ".join(text.split())

# Text that publishers put in the summary field although it is not an abstract
_NOT_ABSTRACT = re.compile(
    r"^(?:Volume \S+, (?:Issue|Page)\b.*|(?:Early ?View|Ahead of Print|Accepted Article|Just Accepted)\.?|Publication date:.*)$",
    re.IGNORECASE | re.DOTALL)

def _extract_abstract(entry, journal: str = "") -> Optional[str]:
    """Longest real abstract in the entry. Wiley puts only 'EarlyView.' in summary and the abstract in content."""
    best = ""
    for attr in ("summary", "content"):
        val = getattr(entry, attr, None)
        if val is None: continue
        if isinstance(val, list): val = " ".join(v.get("value","") for v in val)
        text = _strip_tags(str(val))
        if journal:
            text = re.sub(rf"(?i)^{re.escape(journal)}\b[,\-\.\s]*", "", text)
        # Wiley: "<graphical abstract text> ABSTRACT <abstract>"
        head, marker, tail = text.partition("ABSTRACT ")
        if marker and len(tail) > 100: text = tail
        text = re.sub(r"^Published online: .*?; ?doi:\S+\s*", "", text)   # Nature
        if _NOT_ABSTRACT.match(text) or text == _strip_tags(getattr(entry, "title", "")): continue
        if len(text) > len(best): best = text
    return _safe_text(best) if best else None

def _elsevier_meta(entry) -> tuple[list[str], Optional[datetime]]:
    """ScienceDirect feeds have no author or date fields; both are inside the summary text."""
    text = _strip_tags(getattr(entry, "summary", "") or "")
    m = re.search(r"Author\(s\):\s*(.+)$", text)
    authors = [html.unescape(a).strip() for a in m.group(1).split(",") if a.strip()] if m else []
    d = re.search(r"Available online (\d{1,2} [A-Z][a-z]+ \d{4})", text)
    try: online = datetime.strptime(d.group(1), "%d %B %Y").replace(tzinfo=timezone.utc) if d else None
    except ValueError: online = None
    return authors, online

def _sanitize_xml(raw: bytes) -> str:
    """Remove illegal XML characters that cause 'not well-formed' errors."""
    text = raw.decode("utf-8", errors="replace")
    # XML 1.0 legal chars: #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD]
    return re.sub(r'[^\x09\x0A\x0D\x20-\uD7FF\uE000-\uFFFD]', '', text)

def _get(url: str, params: Optional[dict] = None, timeout: int = 25, max_retries: int = 3, backoff: float = 2.0):
    """GET with a timeout. Retries network errors, 429 and 5xx; other errors (e.g. 403) fail at once."""
    for attempt in range(1, max_retries + 1):
        try:
            resp = SESSION.get(url, params=params, timeout=timeout)
            if resp.status_code != 429 and resp.status_code < 500:
                resp.raise_for_status()
                return resp
            err = f"HTTP {resp.status_code}"
        except (requests.ConnectionError, requests.Timeout) as e:
            err = type(e).__name__
        if attempt < max_retries:
            time.sleep(backoff * attempt)
    raise RuntimeError(err)

def _fetch_feed(url: str):
    """Fetch and parse an RSS feed. Raises if the server blocks us or sends something that is not a feed."""
    raw = _get(url).content
    feed = feedparser.parse(raw)
    if not feed.entries:
        feed = feedparser.parse(_sanitize_xml(raw))
    if not feed.entries and (feed.get("bozo") or not feed.get("version")):
        raise RuntimeError("response is not a readable feed")
    return feed

# Crossref answers anonymous clients with HTTP 429 when several requests run at once
_CROSSREF_SLOTS = threading.Semaphore(1)

def _crossref(path: str, params: dict) -> list[dict]:
    with _CROSSREF_SLOTS:
        return _get(f"https://api.crossref.org/{path}", params=params, timeout=45, max_retries=4, backoff=5.0).json()["message"]["items"]

def _fetch_crossref(name: str, issn: str, days: int) -> list[Paper]:
    """All articles of a journal registered in the last `days` days, from the public Crossref API."""
    since = (datetime.now(timezone.utc) - timedelta(days=days)).strftime("%Y-%m-%d")
    items = _crossref(f"journals/{issn}/works", {
        "filter": f"from-created-date:{since},type:journal-article", "rows": 1000,
        "select": "DOI,title,abstract,author,created"})
    papers = []
    for it in items:
        title = _clean_title(_join_formulas(" ".join(it.get("title") or [])))
        if not title or not it.get("DOI"): continue
        abstract = re.sub(r"^(?:Abstract|ABSTRACT)[\s:.]*", "", _strip_tags(it.get("abstract", "")))
        authors = [" ".join(x for x in (a.get("given"), a.get("family")) if x) or a.get("name", "")
                   for a in it.get("author", [])]
        papers.append(Paper(title=title, journal=name, url=f"https://doi.org/{it['DOI']}", doi=it["DOI"],
                            authors=[a for a in authors if a],
                            abstract=_safe_text(abstract) if abstract else None,
                            published=datetime.fromisoformat(it["created"]["date-time"].replace("Z", "+00:00"))))
    return papers

def _fetch_rss(name: str, url: str) -> list[Paper]:
    papers = []
    for e in _fetch_feed(url).entries:
        title = _clean_title(getattr(e, "title", "") or "")
        link  = (getattr(e, "link", "")  or "").strip()
        if not title or not link.startswith(("http://", "https://")): continue
        authors, published = _extract_authors(e), _parse_date(e)
        if "sciencedirect.com" in link:
            els_authors, online = _elsevier_meta(e)
            authors, published = authors or els_authors, published or online
        papers.append(Paper(title=title, journal=name, url=link,
                            doi=_extract_doi(e), authors=authors,
                            abstract=_extract_abstract(e, name), published=published))
    return papers

def _fetch_single_journal(j: dict, days: int = 14) -> tuple[dict, list[Paper], Optional[str]]:
    """Fetch one journal: from RSS, or from Crossref if `source: crossref` is set or the RSS feed fails."""
    name, url, issn = j.get("name", "?"), j.get("url", ""), j.get("issn")
    errors = []
    if j.get("source", "rss") != "crossref":
        try: return (j, _fetch_rss(name, url), None)
        except Exception as e:
            errors.append(f"RSS: {e}")
            if issn: log.warning("  [%s] RSS failed (%s), using Crossref instead", name, e)
    if issn:
        try: return (j, _fetch_crossref(name, issn, days), None)
        except Exception as e: errors.append(f"Crossref: {e}")
    return (j, [], "; ".join(errors))

def fetch_all(journals: list[dict], max_workers: int = 8, days: int = 14) -> tuple[list[Paper], list[str]]:
    """Returns the papers and the names of the journals that could not be fetched."""
    # RSS first, so that slow Crossref queries do not hold up the workers
    enabled = sorted((j for j in journals if j.get("enabled", True)), key=lambda j: j.get("source") == "crossref")
    log.info("Fetching from %d journals in parallel (max_workers=%d)...", len(enabled), max_workers)
    papers, failed = [], []
    
    with ThreadPoolExecutor(max_workers=max_workers) as executor:
        future_to_journal = {executor.submit(_fetch_single_journal, j, days): j for j in enabled}
        for future in as_completed(future_to_journal):
            j, j_papers, err = future.result()
            name = j.get("name", "?")
            if err:
                log.warning("  [%s] Feed failed: %s", name, err)
                failed.append(name)
            else:
                log.info("  [%s] -> %d papers", name, len(j_papers))
                papers.extend(j_papers)
                
    log.info("Total fetched: %d (%d journals failed)", len(papers), len(failed))
    return papers, sorted(failed)

# ═══════════════════════════════════════════════════════════════════════════════
# DEDUPLICATE
# ═══════════════════════════════════════════════════════════════════════════════
def _norm_title(t: str) -> str:
    # Drop tags without leaving a space, so "Li<sub>2</sub>S" and "Li2S" give the same key
    t = html.unescape(re.sub(r"</?[a-zA-Z][^>]*>", "", t))
    return " ".join(re.sub(r"[^\w\s]"," ", t.lower()).split())

def _norm_url(u: str) -> str:
    return re.sub(r"^https?://", "", (u or "").split("?")[0].split("#")[0]).rstrip("/").lower()

def deduplicate(papers: list[Paper], max_age_days: int = 30,
                sim_threshold: float = 0.85) -> list[Paper]:
    """Drop papers that are too old or were already in a past report (out/*.json).

    A DOI, link or identical title is checked against every past report. ScienceDirect items have no
    date and Wiley changes the date when a paper gets its issue, so a paper can stay in a feed for
    months. Similar titles are only compared within the last `max_age_days` days.
    """
    now = datetime.now(timezone.utc)
    cutoff_date = (now - timedelta(days=max_age_days)).date()

    existing_titles = set()   # recent titles, for the similarity check
    known_titles, existing_dois, existing_urls = set(), set(), set()

    if OUT_DIR.exists():
        for p in OUT_DIR.glob("*.json"):
            match = re.match(r"^(\d{4}-\d{2}-\d{2})\.json$", p.name)
            if not match:
                continue
            try:
                file_date = datetime.strptime(match.group(1), "%Y-%m-%d").date()
                items = json.loads(p.read_text(encoding="utf-8"))
                for item in items:
                    norm = _norm_title(item.get("title", ""))
                    if norm:
                        known_titles.add(norm)
                        if file_date >= cutoff_date:
                            existing_titles.add(norm)
                    if item.get("doi"):
                        existing_dois.add(_normalize_doi(item["doi"]))
                    if item.get("url"):
                        existing_urls.add(_norm_url(item["url"]))
            except Exception as e:
                log.warning("Could not parse %s for deduplication: %s", p, e)

    # Pre-cache title lengths for ultra-fast candidate filtering
    existing_titles_cached = [(ex, len(ex)) for ex in existing_titles]
    max_len_diff = 1.0 - sim_threshold  # 0.15 for threshold 0.85

    unique, stats = [], {"old":0, "doi":0, "sim":0, "ok":0}
    for p in papers:
        # Check publish date age (the ScienceDirect date is informative only)
        if p.published and "sciencedirect.com" not in p.url and p.published < now - timedelta(days=max_age_days):
            stats["old"] += 1; continue
            
        n = _norm_title(p.title)
        if not n:
            continue
        
        # Check DOI dup
        if p.doi:
            if _normalize_doi(p.doi) in existing_dois:
                stats["doi"] += 1; continue

        # Same link or identical title in any past report
        url_key = _norm_url(p.url)
        if url_key in existing_urls or n in known_titles:
            stats["sim"] += 1; continue
                
        # Check title similarity using pre-cached lengths
        n_len = len(n)
        is_dup = False
        for ex, ex_len in existing_titles_cached:
            if abs(n_len - ex_len) / max(n_len, ex_len, 1) <= max_len_diff:
                if lev_ratio(n, ex) >= sim_threshold:
                    is_dup = True
                    break
        if is_dup:
            stats["sim"] += 1
            continue
            
        # If unique, add to lists
        known_titles.add(n)
        existing_urls.add(url_key)
        existing_titles_cached.append((n, n_len))
        if p.doi:
            existing_dois.add(_normalize_doi(p.doi))
            
        unique.append(p); stats["ok"] += 1

    log.info("Dedup: %d kept | %d too old | %d DOI dups | %d title dups",
             stats["ok"], stats["old"], stats["doi"], stats["sim"])
    return unique

# ═══════════════════════════════════════════════════════════════════════════════
# SCORE
# ═══════════════════════════════════════════════════════════════════════════════
_DASH = str.maketrans({"\u2013":"-","\u2014":"-","\u2012":"-",
                        "\u2212":"-","\u2010":"-","\u2011":"-"})

def _norm(s: str) -> str:
    """Lower-case plain text: tags dropped (Li<sub>6</sub>PS<sub>5</sub>Cl -> li6ps5cl), dashes unified."""
    s = html.unescape(re.sub(r"</?[a-zA-Z][^>]*>", "", s)).lower()
    s = re.sub(r" ?\u2010 ?", "-", s)   # Wiley sometimes writes "Lithium \u2010 Ion"
    return s.translate(_DASH)

def _kw_regex(kw: str) -> str:
    """Whole-word pattern that also accepts the plural and '-based' / '-type' forms."""
    body = re.escape(kw)
    if kw.endswith("batter"): body += "(?:y|ies)"
    return rf"(?<![\w-])({body}s?(?:-(?:based|type))?)(?![\w-])"


def score_all(papers: list[Paper]) -> list[Paper]:
    """Score papers based on keyword occurrences.

    Each keyword hit adds points based on its configured weight.
    An optional impact‑factor boost (log10 of the journal impact factor) is added.
    The final score is capped at 10.0.
    """
    if not KEYWORDS.exists():
        log.warning("keywords.json not found — scoring disabled.")
        return papers
    data = json.loads(KEYWORDS.read_text(encoding="utf-8"))

    if_path = ROOT / "data" / "impact_factors.json"
    ifs = json.loads(if_path.read_text(encoding="utf-8")) if if_path.exists() else {}

    def _highlight(text: str, kws: set, kw_patterns: dict) -> str:
        """Wrap keyword occurrences in <mark> tags for visual highlighting using pre-compiled regex."""
        if not text or not kws:
            return text
        for kw in sorted(kws, key=len, reverse=True):
            pat = kw_patterns.get(kw)
            if pat:
                text = pat.sub(r"<mark>\1</mark>", text)
        return text

    # Support both new 'concepts' format and old 'keywords' format
    if "concepts" in data:
        concepts = data["concepts"]
        max_possible = sum(c.get("weight", 0) * 2 for c in concepts.values())

        # Pre-compile regex patterns for each keyword in each concept and highlight patterns
        compiled_concepts = []
        kw_patterns = {}
        for c_name, c_data in concepts.items():
            w = c_data.get("weight", 0)
            compiled_kws = []
            for k in sorted(c_data.get("keywords", []), key=lambda x: len(_norm(x)), reverse=True):
                nk = _norm(k)
                pat = re.compile(_kw_regex(nk))
                compiled_kws.append((k, pat))
                if k not in kw_patterns:
                    kw_patterns[k] = re.compile("(?i)" + _kw_regex(k).replace(r"\-", "[-\u2010\u2011\u2012\u2013\u2212]"))
            compiled_concepts.append((c_name, w, compiled_kws))

        for p in papers:
            tt, ta = _norm(p.title or ""), _norm(p.abstract or "")
            raw = 0
            hits = set()
            for c_name, w, compiled_kws in compiled_concepts:
                hit_title = False
                for k, pat in compiled_kws:
                    if pat.search(tt):
                        raw += w * 2
                        tt = pat.sub(" ", tt)
                        hits.add(k)
                        hit_title = True
                        break  # Only count concept once

                if hit_title:
                    continue

                for k, pat in compiled_kws:
                    if pat.search(ta):
                        raw += w
                        ta = pat.sub(" ", ta)
                        hits.add(k)
                        break  # Only count concept once

            p.score = round(min(10.0, (raw / max_possible) * 30), 1) if max_possible else 0.0
            if p.score > 0.0:
                jname = (p.journal or "").lower().strip()
                j_score = ifs.get(jname, 0.0)
                if j_score > 1.0:
                    p.score = round(min(10.0, p.score + math.log10(j_score)), 1)

            if p.abstract and len(p.abstract) > 600:
                p.abstract = p.abstract[:600] + "…"
            p.title = _highlight(p.title, hits, kw_patterns)
            p.abstract = _highlight(p.abstract, hits, kw_patterns)

    else:
        # Fallback to old format
        kws = data.get("keywords", data) if isinstance(data, dict) else {}
        if not kws: return papers
        max_possible = sum(w * 2 for w in kws.values())
        compiled_kws = []
        kw_patterns = {}
        for k, w in sorted(kws.items(), key=lambda x: len(_norm(x[0])), reverse=True):
            nk = _norm(k)
            pat = re.compile(_kw_regex(nk))
            compiled_kws.append((k, w, pat))
            if k not in kw_patterns:
                kw_patterns[k] = re.compile("(?i)" + _kw_regex(k).replace(r"\-", "[-\u2010\u2011\u2012\u2013\u2212]"))
        for p in papers:
            tt, ta = _norm(p.title or ""), _norm(p.abstract or "")
            raw = 0
            hits = set()
            for k, w, pat in compiled_kws:
                if pat.search(tt):
                    raw += w * 2
                    tt = pat.sub(" ", tt)
                    hits.add(k)
                elif pat.search(ta):
                    raw += w
                    ta = pat.sub(" ", ta)
                    hits.add(k)
            p.score = round(min(10.0, (raw / max_possible) * 30), 1) if max_possible else 0.0
            if p.score > 0.0:
                jname = (p.journal or "").lower().strip()
                j_score = ifs.get(jname, 0.0)
                if j_score > 1.0:
                    p.score = round(min(10.0, p.score + math.log10(j_score)), 1)

            if p.abstract and len(p.abstract) > 600:
                p.abstract = p.abstract[:600] + "…"
            p.title = _highlight(p.title, hits, kw_patterns)
            p.abstract = _highlight(p.abstract, hits, kw_patterns)

    high = sum(1 for p in papers if p.score >= 5.0)
    log.info("Scored %d papers (%d with score >= 5.0)", len(papers), high)
    return papers

# ═══════════════════════════════════════════════════════════════════════════════
# REPORT
# ═══════════════════════════════════════════════════════════════════════════════

def _fmt_date(dt) -> str:
    if isinstance(dt, str):
        try: dt = datetime.fromisoformat(dt.replace("Z", "+00:00"))
        except: return dt
    return dt.strftime("%b %d, %Y") if dt else "Unknown date"

def generate_report(papers: list[Paper], failed: Optional[list[str]] = None) -> Path:
    date    = datetime.now(timezone.utc)
    date_str = date.strftime("%Y-%m-%d")
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    html_path = OUT_DIR / f"{date_str}.html"
    json_path = OUT_DIR / f"{date_str}.json"

    # --- Load & Merge with Daily Cache ---
    existing = {}
    if json_path.exists():
        try:
            for item in json.loads(json_path.read_text(encoding="utf-8")):
                p = Paper(**item)
                if isinstance(p.published, str):
                    try: p.published = datetime.fromisoformat(p.published)
                    except: p.published = None
                existing[p.url] = p
        except Exception as e:
            log.warning("Could not load daily json cache: %s", e)

    for p in papers:
        existing[p.url] = p

    papers = list(existing.values())
    
    def json_default(obj):
        if isinstance(obj, datetime): return obj.isoformat()
        raise TypeError(f"Not serializable: {type(obj)}")

    try:
        json_path.write_text(json.dumps([asdict(p) for p in papers], default=json_default, separators=(',', ':')), encoding="utf-8")
    except Exception as e:
        log.warning("Could not save daily json cache: %s", e)
    # ---------------------------------------
    past_reports = sorted([f.stem for f in OUT_DIR.glob("*.html") if "index" not in f.name and re.match(r"\d{4}-\d{2}-\d{2}", f.stem)], reverse=True)
    all_reports = sorted(list(set(past_reports + [date_str])), reverse=True)
    
    # Write a dynamic JS file so old static reports can dynamically fetch the latest sidebar
    (OUT_DIR / "sidebar.js").write_text(f"const ALL_REPORTS = {json.dumps(all_reports)};", encoding="utf-8")

    # 1) Generate search_index.json (slim: no full abstract)
    search_index = []
    for report_date in all_reports:
        fpath = OUT_DIR / f"{report_date}.json"
        if fpath.exists():
            try:
                data = json.loads(fpath.read_text(encoding="utf-8"))
                for item in data:
                    search_index.append({
                        'title': item.get('title', ''),
                        'journal': item.get('journal', ''),
                        'authors': item.get('authors', []),
                        'score': item.get('score', 0),
                        'url': item.get('url', ''),
                        'doi': item.get('doi'),
                        'published': item.get('published'),
                        'report_date': report_date,
                        'abstract_snippet': (item.get('abstract') or '')[:200],
                    })
            except Exception as e:
                log.warning("Could not load %s for search index: %s", fpath, e)
    try:
        si_json = json.dumps(search_index, default=json_default, separators=(',', ':'))
        (OUT_DIR / "search_index.json").write_text(si_json, encoding="utf-8")
        log.info("Search index: %d entries, %.1f KB", len(search_index), len(si_json) / 1024)
    except Exception as e:
        log.warning("Could not save search_index.json: %s", e)

    # Collect weekly reports for sidebar
    weekly_reports = sorted([f.stem for f in OUT_DIR.glob("weekly-*.html")], reverse=True)

    # 2) Generate Weekly Report (if today is Sunday)
    if date.weekday() == 6:
        weekly_papers = []
        for i in range(7):
            d_str = (date - timedelta(days=i)).strftime("%Y-%m-%d")
            fpath = OUT_DIR / f"{d_str}.json"
            if fpath.exists():
                try:
                    data = json.loads(fpath.read_text(encoding="utf-8"))
                    for item in data:
                        p = Paper(**item)
                        if p.score >= 7.0:
                            weekly_papers.append(p)
                except Exception as e:
                    log.warning("Could not load %s for the weekly report: %s", fpath, e)
                
        seen_doi, seen_title = set(), set()
        unique_weekly = []
        for p in weekly_papers:
            if p.doi and p.doi in seen_doi: continue
            if p.title and p.title.lower() in seen_title: continue
            if p.doi: seen_doi.add(p.doi)
            if p.title: seen_title.add(p.title.lower())
            unique_weekly.append(p)
            
        unique_weekly.sort(key=lambda x: x.score, reverse=True)
        
        env_wk = Environment(loader=FileSystemLoader(str(ROOT)), autoescape=select_autoescape(["html"]))
        env_wk.filters["fmt_date"] = _fmt_date
        tmpl_wk = env_wk.get_template("template.html")
        
        wk_out = tmpl_wk.render(date=date, date_str=f"Weekly Top Papers ({date_str})",
                           papers=unique_weekly,
                           journal_counts={}, 
                           total=len(unique_weekly),
                           past_reports=past_reports, 
                           weekly_reports=weekly_reports, 
                           is_index=False)
        wk_path = OUT_DIR / f"weekly-{date_str}.html"
        wk_path.write_text(wk_out, encoding="utf-8")
        log.info("Weekly report generated: %s", wk_path)
        if f"weekly-{date_str}" not in weekly_reports:
            weekly_reports.insert(0, f"weekly-{date_str}")

    sorted_papers = sorted(papers, key=lambda p: p.score, reverse=True)
    journal_counts = {}
    for p in papers:
        journal_counts[p.journal] = journal_counts.get(p.journal, 0) + 1

    env = Environment(loader=FileSystemLoader(str(ROOT)),
                      autoescape=select_autoescape(["html"]))
    env.filters["fmt_date"] = _fmt_date

    tmpl = env.get_template("template.html")
    html_out = tmpl.render(date=date, date_str=date_str,
                       papers=sorted_papers,
                       journal_counts=dict(sorted(journal_counts.items())),
                       total=len(papers),
                       past_reports=past_reports, weekly_reports=weekly_reports, failed=failed or [], is_index=False)
                       
    html_index = tmpl.render(date=date, date_str=date_str,
                       papers=sorted_papers,
                       journal_counts=dict(sorted(journal_counts.items())),
                       total=len(papers),
                       past_reports=past_reports, weekly_reports=weekly_reports, failed=failed or [], is_index=True)

    html_path.write_text(html_out, encoding="utf-8")
    
    # Also save as index.html for web hosting (e.g., GitHub Pages)
    index_path = ROOT / "index.html"
    index_path.write_text(html_index, encoding="utf-8")
    
    log.info("Report: %s (and index.html)", html_path)
    return html_path

# ═══════════════════════════════════════════════════════════════════════════════
# OPENALEX / INDUSTRY BOOST
# ═══════════════════════════════════════════════════════════════════════════════
def _normalize_doi(doi: Optional[str]) -> str:
    if not doi:
        return ""
    doi = doi.strip().lower()
    if doi.startswith("https://doi.org/"):
        doi = doi[len("https://doi.org/"):]
    elif doi.startswith("http://doi.org/"):
        doi = doi[len("http://doi.org/"):]
    elif doi.startswith("doi.org/"):
        doi = doi[len("doi.org/"):]
    return doi

def resolve_missing_dois(papers: list[Paper]):
    """ScienceDirect feeds carry no DOI. Look it up in Crossref by the article number (PII) in the link."""
    by_pii = {}
    for p in papers:
        m = re.search(r"/pii/(\w+)", p.url)
        if m and not p.doi: by_pii[m.group(1).upper()] = p
    piis = list(by_pii)
    for i in range(0, len(piis), 40):
        try:
            items = _crossref("works", {"filter": ",".join(f"alternative-id:{x}" for x in piis[i:i + 40]),
                                        "rows": 100, "select": "DOI,alternative-id"})
            for it in items:
                for alt in it.get("alternative-id", []):
                    if alt.upper() in by_pii: by_pii[alt.upper()].doi = it["DOI"]
        except Exception as e:
            log.warning("DOI lookup failed for batch %d: %s", i // 40 + 1, e)
    if piis:
        log.info("DOI lookup: found %d of %d", sum(bool(p.doi) for p in by_pii.values()), len(piis))

def check_industry_affiliations(papers: list[Paper], api_key: Optional[str] = None):
    """Check OpenAlex for author affiliations with target companies (Samsung, LG, SK).
    If a match is found, boost the score to 10.0 and mark the paper as boosted.
    """
    doi_to_paper = {}
    for p in papers:
        if p.doi:
            norm_doi = _normalize_doi(p.doi)
            if norm_doi:
                doi_to_paper[norm_doi] = p

    if not doi_to_paper:
        log.info("No papers with DOIs to check for affiliations.")
        return

    dois = list(doi_to_paper.keys())
    log.info("Checking OpenAlex affiliations for %d papers...", len(dois))

    chunk_size = 50
    target_re = re.compile(r'\b(samsung|lg|sk|sait)\b', re.IGNORECASE)

    for i in range(0, len(dois), chunk_size):
        chunk = dois[i:i + chunk_size]
        filter_val = "doi:" + "|".join(chunk)
        url = "https://api.openalex.org/works"
        params = {
            "filter": filter_val,
            "per_page": 100
        }
        if api_key:
            params["api_key"] = api_key

        try:
            r = SESSION.get(url, params=params, timeout=15)
            if r.status_code in (401, 403):
                log.warning("OpenAlex API authentication error: %s", r.text[:200])
                break
            elif r.status_code == 409:
                log.warning("OpenAlex API limit reached (409). Consider adding an api_key in filters.yaml.")
                break
            elif r.status_code != 200:
                log.warning("OpenAlex API returned status code %d: %s", r.status_code, r.text[:200])
                continue

            data = r.json()
            results = data.get("results", []) or []
            for work in results:
                work_doi_raw = work.get("doi")
                if not work_doi_raw:
                    continue
                work_doi = _normalize_doi(work_doi_raw)
                p = doi_to_paper.get(work_doi)
                if not p:
                    continue

                matched_company = None
                authorships = work.get("authorships", []) or []
                for auth in authorships:
                    institutions = auth.get("institutions", []) or []
                    for inst in institutions:
                        display_name = inst.get("display_name")
                        if display_name:
                            match = target_re.search(display_name)
                            if match:
                                company_lower = match.group(1).lower()
                                if company_lower == "samsung":
                                    matched_company = "Samsung"
                                elif company_lower == "lg":
                                    matched_company = "LG"
                                elif company_lower == "sk":
                                    matched_company = "SK"
                                elif company_lower == "sait":
                                    matched_company = "Samsung (SAIT)"
                                else:
                                    matched_company = company_lower.capitalize()
                                break
                    if matched_company:
                        break

                if matched_company:
                    log.info("  [BOOST] Paper '%s' has author from %s (DOI: %s)", p.title, matched_company, p.doi)
                    p.score = 10.0
                    p.target_affiliation = True
                    # Prepend a beautiful badge to the abstract
                    badge = f'<span style="background-color: #dbeafe; color: #1e40af; padding: 2px 6px; border-radius: 4px; font-weight: bold; font-size: 0.8rem; margin-right: 8px;">★ {matched_company} Affiliation</span>'
                    p.abstract = badge + (p.abstract or "")

        except Exception as e:
            log.warning("Failed to query OpenAlex for batch %d: %s", i // chunk_size + 1, e)

        if i + chunk_size < len(dois):
            time.sleep(0.5)

# ═══════════════════════════════════════════════════════════════════════════════
# MAIN
# ═══════════════════════════════════════════════════════════════════════════════
_UNWANTED_RE = re.compile(
    r'\b(lithium[- ]ion|li[- ]ion|sodium[- ]ion|na[- ]ion|potassium[- ]ion|k[- ]ion'
    r'|zinc[- ]ion|zn[- ]ion|aluminum[- ]ion|al[- ]ion|magnesium[- ]ion|mg[- ]ion'
    r'|lib|libs|sib|sibs|pib|pibs|kib|kibs|zib|zibs)\b'
)
_RELEVANT_RE = re.compile(
    r'\b(batteries|battery|anode|cathode|electrolyte|electrolytes|energy storage'
    r'|li[- ]s|lithium[- ]sulfur|argyrodite|llzo|lpscl|ionic conductivit(?:y|ies))\b'
)

# Stricter test for the top journals, whose papers always get 10 points. "energy storage", "anode",
# "cathode" or "electrolyte" alone also match capacitor, electrolysis and transistor papers.
_BATTERY_RE = re.compile(
    r'\b(batteries|battery|li[- ]s|lithium[- ]sulfur|(?:lithium|li|sodium|na)[- ]metal|argyrodite|llzo|lpscl'
    r'|solid(?:-state)? electrolytes?(?! interphase)|ionic conductivit(?:y|ies)'
    r'|solid-state (?:cathode|anode)s?|layered(?: oxide)? cathodes?|catholytes?|rechargeable)\b'
)

def apply_custom_rules(papers: list[Paper]) -> list[Paper]:
    """Filter papers by custom rules:
    - Top journals (Nature, Science, etc.): keep only battery-related papers and boost score to 10.
    - Other journals: exclude Li-ion/Na-ion/K-ion papers (user's focus is ASSB/Li-S, not intercalation).
    """
    top_journals = {
        "nature", "nature energy", "nature chemistry", "nature materials",
        "nature communications", "nature nanotechnology", "communications materials",
        "science",
    }

    filtered = []
    dropped = 0
    for p in papers:
        text = _norm((p.title or "") + " " + (p.abstract or ""))

        # If paper is from target industry affiliations (Samsung/LG/SK), keep only if relevant to battery research
        if getattr(p, "target_affiliation", False):
            if _RELEVANT_RE.search(text):
                filtered.append(p)
            else:
                dropped += 1
            continue

        j = (p.journal or "").lower().strip()

        if j in top_journals:
            # Top journals: keep only battery/ASSB/Li-S papers
            if _BATTERY_RE.search(text):
                p.score = max(p.score, 10.0)
                filtered.append(p)
            else:
                dropped += 1
        elif _UNWANTED_RE.search(_norm(p.title or "")):  # title only: many ASSB abstracts mention Li-ion in passing
            # Other journals: exclude intercalation-type papers
            dropped += 1
        else:
            filtered.append(p)

    if dropped > 0:
        log.info("Custom rule: excluded %d unwanted ion or off-topic top-journal papers.", dropped)
    return filtered

def main():
    """Main entry point for the daily report.
    Loads configuration, fetches papers, applies filtering, scoring, and generates the HTML report.
    """
    # Load journal config
    if not JOURNALS.exists():
        print("[ERROR] config/journals.yaml not found."); sys.exit(1)
    journals = yaml.safe_load(JOURNALS.read_text(encoding="utf-8")).get("journals", [])

    # Load all settings from filters.yaml (single source of truth)
    exclude = []
    if FILTERS.exists():
        filters_yaml = yaml.safe_load(FILTERS.read_text(encoding="utf-8"))
        excl_cfg = filters_yaml.get("exclusion", {})
        exclude = [t.lower() for t in excl_cfg.get("exclude_if_title_contains", [])]
        max_age   = excl_cfg.get("max_age_days", 30)
        min_score = excl_cfg.get("minimum_score", 1.0)
        top_n     = excl_cfg.get("top_n", 20)
    else:
        max_age, min_score, top_n = 30, 1.0, 20

    # Fetch papers
    n_enabled = sum(1 for j in journals if j.get("enabled", True))
    papers, failed = fetch_all(journals, days=max_age)
    if not papers:
        print("[ERROR] No papers fetched from any journal."); sys.exit(1)

    # Title exclusion filter
    if exclude:
        before = len(papers)
        papers = [p for p in papers if not any(e in p.title.lower() for e in exclude)]
        log.info("Title filter: removed %d papers.", before - len(papers))

    papers = deduplicate(papers, max_age_days=max_age)
    if not papers:
        print("[WARN] No new papers after dedup. Proceeding to regenerate report anyway.")

    # Score papers
    papers = score_all(papers)

    # Check affiliations via OpenAlex and boost target industry papers
    api_key = None
    if FILTERS.exists():
        try:
            filters_yaml = yaml.safe_load(FILTERS.read_text(encoding="utf-8"))
            if filters_yaml:
                api_keys_section = filters_yaml.get("api_keys") or {}
                if isinstance(api_keys_section, dict):
                    api_key = api_keys_section.get("openalex")
                if not api_key:
                    api_key = filters_yaml.get("openalex_api_key")
        except Exception as e:
            log.warning("Could not read API key from filters.yaml: %s", e)
    
    api_key = os.environ.get("OPENALEX_API_KEY") or api_key

    # Only papers that can still reach the report need a lookup
    candidates = [p for p in papers
                  if p.score > 0 or _RELEVANT_RE.search(_norm(f"{p.title} {p.abstract or ''}"))]
    resolve_missing_dois(candidates)
    check_industry_affiliations(candidates, api_key=api_key)

    papers = apply_custom_rules(papers)

    # Apply minimum score filter
    if min_score > 0:
        before = len(papers)
        papers = [p for p in papers if p.score >= min_score]
        log.info("Score filter: dropped %d off‑topic papers. %d remain.", before - len(papers), len(papers))
    if not papers:
        print("[WARN] No papers above minimum_score threshold. Writing the report anyway.")

    # Keep only top N papers (default 20)
    if top_n > 0 and len(papers) > top_n:
        papers = sorted(papers, key=lambda p: p.score, reverse=True)[:top_n]
        log.info("Kept top %d papers.", top_n)

    # Generate the HTML report
    html_path = generate_report(papers, failed)

    print(f"\n[OK] {len(papers)} papers | Report: {html_path}\n")

    # Open in default browser (skip in CI environments like GitHub Actions)
    if not os.environ.get("CI"):
        try:
            webbrowser.open(html_path.as_uri())
        except Exception as e:
            log.warning("Could not open browser: %s", e)

    # The report is written either way; a failed run makes GitHub send an e-mail
    if len(failed) > n_enabled / 2:
        print(f"[ERROR] {len(failed)} of {n_enabled} journals could not be fetched."); sys.exit(1)

    print("Done!")

if __name__ == "__main__":
    main()
