#!/usr/bin/env python3
"""
Xumo Play (US) playlist + guide, with a rolling merge.

Built on the endpoints BuddyChewChew's xumo-playlist-generator uses, with these fixes:
  - the guide reads every page of every hour (his stops at 400 channels) and up to 3 days ahead,
  - rolling merge with the previous guide (past programmes kept KEEP_PAST_H hours),
  - a broken run never publishes: no data, or far fewer channels than last time, keeps the old files,
  - DRM channels are kept, with " (DRM)" added to their name,
  - house text rules: "S01 E02", films "Title (Year)" with one year only, "--" -> " - " in titles
    and sub-titles and " — " in descriptions,
    descriptions end with punctuation.

Run:  python xumo_epg.py            -> playlist + guide
      python xumo_epg.py --no-epg   -> playlist only (fresh stream links, quick)
Outputs (repo root): xumo_us.m3u, xumo_us.xml.gz (flat XMLTV), xumo_fields.json,
                     xumo_years.json (movie-year cache - keep it committed, it saves lookups).

Movie years: Xumo sends no year, so films (Gracenote asset ids starting "MV") get one from
Rockyou's year list first (free), then TMDB (secret TMDB_API_KEY) - only when TMDB has exactly
ONE film with that exact title. When several share it: the one whose TMDB cast includes an actor
Xumo's description names in brackets; if it names nobody, the one whose TMDB summary clearly
matches the description. Otherwise no year rather than a guess.
"""
import gzip
import html
import unicodedata
import json
import os
import re
import sys
import time
import uuid
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone

import requests

LIST_URL = "https://valencia-app-mds.xumo.com/v2/proxy/channels/list/10006.json?geoId=us"
BROADCAST_URL = "https://android-tv-mds.xumo.com/v2/channels/channel/{cid}/broadcast.json?hour={hour}"
ASSET_URL = "https://android-tv-mds.xumo.com/v2/assets/asset/{aid}.json?f=providers"
EPG_URL_T = "https://valencia-app-mds.xumo.com/v2/epg/10006/{day}/{hour}.json?limit=50&offset={offset}"
LOGO_T = "https://image.xumo.com/v1/channels/channel/{cid}/168x168.png?type=color_onBlack"

FIELDS_ASKED = ["asset.title", "asset.episodeTitle", "asset.descriptions"]   # all Xumo sends

OUT_M3U = "xumo_us.m3u"
OUT_XML_GZ = "xumo_us.xml.gz"
OUT_FIELDS = "xumo_fields.json"     # every asset field Xumo sends, with an example
DAYS = 3                            # today + 2; stops early when Xumo has nothing further
PAGE = 50
KEEP_PAST_H = 6
MIN_RATIO = 0.5                     # fewer than 50% of last run's channels = failed run

WEB_HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Origin": "https://play.xumo.com",
    "Referer": "https://play.xumo.com/",
}
APP_HEADERS = {"User-Agent": "okhttp/4.9.3"}

REPO = os.environ.get("GITHUB_REPOSITORY", "s-digweed/Xumo")
BRANCH = os.environ.get("GITHUB_REF_NAME", "main")
EPG_PUBLIC = f"https://raw.githubusercontent.com/{REPO}/{BRANCH}/{OUT_XML_GZ}"

YEARS_FILE = "xumo_years.json"
ROCKYOU_YEARS = "https://raw.githubusercontent.com/s-digweed/Rockyou/main/roku_meta.json.gz"
TMDB_KEY = os.environ.get("TMDB_API_KEY", "").strip()
TMDB_PAUSE = 0.12           # seconds between TMDB calls (it refuses bursts)
TMDB_NEW_PER_RUN = 800      # most new titles looked up in one run
MISS_RECHECK_DAYS = 30      # a title TMDB couldn't date is asked again after this

NOW = datetime.now(timezone.utc)
FIELDS = {"channel": {}, "asset": {}, "schedule": {}}
S = requests.Session()


# ── text clean-up ──
_BAD = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\ufffd\u200b-\u200d\u2060\ufeff\u00ad]")
_YEAR_IN_TITLE = re.compile(r"\(\s*(?:19|20)\d\d\s*\)|\[\s*(?:19|20)\d\d\s*\]")
_ANY_YEAR = re.compile(r"[\(\[]\s*(?:19|20)\d\d\s*[\)\]]")

def tidy(t, dash=" \u2014 "):
    """dash: what "--" becomes - " — " in descriptions, " - " in titles and sub-titles
    (where an em dash Xumo sends itself also becomes " - ")."""
    if not t:
        return ""
    t = str(t)
    if "&" in t:
        t = html.unescape(t)
    t = _BAD.sub("", t)
    t = re.sub(r'"{2,}', '"', t)
    t = re.sub(r"\s*-{2,3}\s*", dash, t)
    if dash == " - ":                                   # titles: Xumo's own em dashes too
        t = re.sub(r"\s*\u2014\s*", " - ", t)
        t = re.sub(r"\s+:(?=\s)", ":", t)              # "Bad Ass 2 : Bad Asses" -> "Bad Ass 2: Bad Asses"
    t = re.sub(r"[ \t\r\n]+", " ", t)
    return t.strip()

def end_punct(t):
    t = t.rstrip()
    if t and t[-1].isalnum():
        t += "."
    return t

def one_year(title):
    """Never two years in a title: keep the first. Also 'Film 1997 (1997)' -> 'Film (1997)'."""
    yrs = _ANY_YEAR.findall(title)
    if len(yrs) > 1:
        first = yrs[0]
        head, _, tail = title.partition(first)
        tail = _ANY_YEAR.sub("", tail)
        title = re.sub(r"\s{2,}", " ", f"{head}{first}{tail}").strip()
    m = re.match(r"^(.*?)\s+((?:19|20)\d\d)\s*\(\2\)\s*$", title)
    if m:
        title = f"{m.group(1)} ({m.group(2)})"
    return title


def get_json(url, headers, tries=3):
    for attempt in range(1, tries + 1):
        try:
            r = S.get(url, headers=headers, timeout=30)
            if r.status_code == 200:
                return r.json()
            if r.status_code in (400, 404):
                return None
            print(f"  HTTP {r.status_code}: {url.split('?')[0]}")
        except (requests.RequestException, ValueError) as e:
            print(f"  {type(e).__name__}: {url.split('?')[0]}")
        time.sleep(2 * attempt)
    return None


def note(store, obj):
    if not isinstance(obj, dict):
        return
    for k, v in obj.items():
        if k not in store or store[k] in (None, "", [], {}):
            store[k] = v[:200] if isinstance(v, str) else v


# ── channels ──
def channel_list():
    data = get_json(LIST_URL, WEB_HEADERS) or {}
    items = ((data.get("channel") or {}).get("item")) or data.get("items") or []
    chans = {}
    for it in items:
        note(FIELDS["channel"], it)
        if str(it.get("properties", {}).get("is_live", it.get("is_live", "true"))).lower() != "true":
            continue
        guid = it.get("guid")
        cid = str(guid.get("value") if isinstance(guid, dict) else guid or it.get("id") or "").strip()
        if not cid or cid in chans:
            continue
        callsign = str(it.get("callsign") or "")
        drm = callsign.endswith("-DRM") or callsign.endswith("DRM-CMS")
        name = tidy(it.get("title") or it.get("name")) or cid
        if drm and "(DRM)" not in name:
            name += " (DRM)"
        logo = str(it.get("images", {}).get("logo") if isinstance(it.get("images"), dict) else "") \
            or str(it.get("logo") or "")
        if logo.startswith("//"):
            logo = "https:" + logo
        elif logo.startswith("/"):
            logo = "https://image.xumo.com" + logo
        genre = it.get("genre")
        if isinstance(genre, list):
            genre = (genre[0].get("value") if genre and isinstance(genre[0], dict) else (genre or [""])[0])
        chans[cid] = {"name": name, "logo": logo or LOGO_T.format(cid=cid),
                      "group": tidy(genre) or "General", "chno": str(it.get("number") or "").strip(),
                      "drm": drm, "url": ""}
    return chans


def fill_placeholders(uri):
    rep = {"[PLATFORM]": "web", "[APP_VERSION]": "1.0.0", "[device_make]": "GitHubAction",
           "[device_model]": "PythonScript", "[timestamp]": str(int(time.time() * 1000)),
           "[app_bundle]": "web.xumo.com", "[content_language]": "en", "[ads.xumo.com]": "xumo"}
    for k, v in rep.items():
        uri = uri.replace(k, v)
    for k in ("[IFA]", "[SESSION_ID]", "[DEVICE_ID]", "[ifa]", "[session_id]", "[device_id]"):
        uri = uri.replace(k, str(uuid.uuid4()))
    return re.sub(r"\[[^\]]*\]", "", uri)


def stream_for(cid):
    b = get_json(BROADCAST_URL.format(cid=cid, hour=NOW.hour), APP_HEADERS) or {}
    assets = b.get("assets") or []
    if not assets:
        return ""
    pick_a = assets[0]
    for a in assets:
        ts = a.get("timestamps") or {}
        st = parse_time(ts.get("start") or a.get("start"))
        en = parse_time(ts.get("end") or a.get("end"))
        if st and en and st <= NOW < en:
            pick_a = a
            break
    aid = pick_a.get("id") or pick_a.get("assetId")
    if not aid:
        return ""
    info = get_json(ASSET_URL.format(aid=aid), APP_HEADERS) or {}
    fallback = ""
    for prov in info.get("providers") or []:
        for src in prov.get("sources") or []:
            uri = src.get("uri") or ""
            if not uri:
                continue
            if src.get("type") == "application/x-mpegURL" or ".m3u8" in uri:
                return fill_placeholders(uri)
            fallback = fallback or uri
    return fill_placeholders(fallback) if fallback else ""


# ── guide ──
def parse_time(v):
    if v in (None, ""):
        return None
    if isinstance(v, (int, float)):
        return datetime.fromtimestamp(v / 1000 if v > 1e11 else v, timezone.utc)
    s = str(v).strip().replace("Z", "+00:00")
    s = re.sub(r"([+-]\d\d)(\d\d)$", r"\1:\2", s)
    try:
        dt = datetime.fromisoformat(s)
    except ValueError:
        return None
    return (dt if dt.tzinfo else dt.replace(tzinfo=timezone.utc)).astimezone(timezone.utc)


def first(d, keys):
    for k in keys:
        v = d.get(k)
        if isinstance(v, list):
            v = ", ".join(str(x.get("value") or x.get("name") or x.get("code") or "")
                          if isinstance(x, dict) else str(x) for x in v if x)
        elif isinstance(v, dict):
            v = v.get("value") or v.get("name") or v.get("code") or ""
        if v not in (None, "", 0, "0"):
            return str(v).strip()
    return ""

def num(v):
    m = re.search(r"\d+", v or "")
    return int(m.group(0)) if m else None

_SE = re.compile(r"\bS(?:eason)?\s*(\d{1,2})\s*[:,.\-]?\s*E(?:p(?:isode)?)?\s*(\d{1,3})\b[\s:\-\u2014]*", re.I)

def build_prog(a, b, asset):
    title = tidy(asset.get("title"), " - ") or "No Title"
    sub = tidy(first(asset, ("episodeTitle", "subTitle", "subtitle")), " - ")
    d = asset.get("descriptions") or {}
    desc = tidy((d.get("large") or d.get("medium") or d.get("small") or d.get("tiny") or "")
                if isinstance(d, dict) else d)
    season = num(first(asset, ("season", "seasonNumber")))
    ep = num(first(asset, ("episode", "episodeNumber")))
    for src in (sub, title):                                  # S/E packed into a text field
        m = _SE.search(src or "")
        if m and not ep:
            season, ep = int(m.group(1)), int(m.group(2))
            if src is sub:
                sub = tidy(_SE.sub("", sub), " - ")
            else:
                title = tidy(_SE.sub(" ", title), " - ").strip(" -:\u2014")
    if sub and sub.lower() == title.lower():
        sub = ""
    genre = tidy(first(asset, ("genres", "genre")))
    ctype = first(asset, ("contentType", "type")).lower()
    year = (re.search(r"(?:19|20)\d\d", first(asset, ("originalReleaseYear", "releaseYear", "year"))) or [None])[0]
    is_movie = ("movie" in ctype or "film" in ctype or re.search(r"\b(movie|film)s?\b", genre, re.I)) and not ep
    if is_movie:
        sub, season, ep = "", None, None
        if year and not _YEAR_IN_TITLE.search(title) and not re.search(r"\b(?:19|20)\d\d\s*$", title):
            title = f"{title} ({year})"
    icon = ""
    imgs = asset.get("images")
    if isinstance(imgs, dict):
        icon = next((v for v in imgs.values() if isinstance(v, str) and v), "")
    elif isinstance(imgs, list) and imgs:
        icon = imgs[0].get("url", "") if isinstance(imgs[0], dict) else str(imgs[0])
    if icon.startswith("//"):
        icon = "https:" + icon
    return {"start": a, "stop": b, "title": one_year(title), "sub": sub, "season": season, "ep": ep,
            "desc": end_punct(desc), "category": genre.replace(", ", "|"),
            "rating": tidy(first(asset, ("ratings", "rating", "contentRating"))), "icon": icon}


def epg_page(day, hour, offset, fields):
    url = EPG_URL_T.format(day=day, hour=hour, offset=offset) + "".join(f"&f={f}" for f in fields)
    return get_json(url, WEB_HEADERS, tries=2)


def fetch_guide(chan_ids):
    fields = FIELDS_ASKED
    slots = []
    for d in range(DAYS):
        day = (NOW + timedelta(days=d)).strftime("%Y%m%d")
        for h in range(24):
            if d == 0 and h < max(0, NOW.hour - 1):
                continue
            slots.append((day, h))

    def hour_job(slot):
        day, h = slot
        out, offset = [], 0
        while offset < 2000:
            data = epg_page(day, h, offset, fields)
            chans = (data or {}).get("channels") or []
            if not chans:
                break
            out.append(data)
            if len(chans) < PAGE:
                break
            offset += PAGE
        return out

    progs, empty_hours = {}, 0
    with ThreadPoolExecutor(8) as pool:
        for pages in pool.map(hour_job, slots):
            if not pages:
                empty_hours += 1
            for data in pages:
                assets = data.get("assets") or {}
                if isinstance(assets, list):
                    assets = {str(x.get("id") or x.get("assetId")): x for x in assets if isinstance(x, dict)}
                for ch in data.get("channels") or []:
                    cid = str(ch.get("channelId") or ch.get("id") or "")
                    if cid not in chan_ids:
                        continue
                    for s in ch.get("schedule") or []:
                        note(FIELDS["schedule"], s)
                        a, b = parse_time(s.get("start")), parse_time(s.get("end"))
                        aid = str(s.get("assetId") or "")
                        asset = assets.get(aid) or {}
                        note(FIELDS["asset"], asset)
                        if not a or not b or b <= a or not asset:
                            continue
                        prog = build_prog(a, b, asset)
                        prog["movie"] = aid.startswith("MV")     # Gracenote id: MV = film
                        progs.setdefault(cid, {})[a] = prog
    print(f"  guide: {len(slots)} hours read, {empty_hours} empty")
    return {cid: sorted(v.values(), key=lambda p: p["start"]) for cid, v in progs.items()}


# ── movie years ──
def _norm(t):
    t = unicodedata.normalize("NFKD", t or "")
    t = "".join(c for c in t if not unicodedata.combining(c)).lower().replace("&", "and")
    return re.sub(r"[^a-z0-9]", "", t)

def _has_year(title):
    return bool(_YEAR_IN_TITLE.search(title) or re.search(r"\b(?:19|20)\d\d\s*$", title))

def _load_years():
    try:
        with open(YEARS_FILE, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}

def _rockyou_years():
    """Years Rockyou already found for films ({normalized title: year}), free to reuse."""
    try:
        r = S.get(ROCKYOU_YEARS, timeout=30)
        if r.status_code != 200:
            return {}
        data = json.loads(gzip.decompress(r.content))
        return {k: int(v[0]) for k, v in (data.get("movie_year") or {}).items()
                if isinstance(v, list) and v and str(v[0]).isdigit() and int(v[0]) > 0}
    except Exception as e:
        print(f"  Rockyou year list unavailable ({type(e).__name__}); TMDB only")
        return {}

_STOP = set("that this with from they their them have into after when while about been were what will "
            "your than then only also over more most must just some such each other which where these "
            "those there here being does very much like story film movie life young".split())

def _words(t):
    return {w for w in re.findall(r"[a-z]{4,}", (t or "").lower()) if w not in _STOP}

def _pick_by_desc(cands, desc):
    """Several films share the exact title: take the one whose TMDB summary clearly matches
    Xumo's description (4+ shared words and 3+ more than the runner-up); else no year."""
    mine = _words(desc)
    if len(mine) < 4:
        return 0
    scored = sorted(((len(mine & _words(ov)), y) for y, ov in cands), reverse=True)
    best = scored[0][0]
    runner = scored[1][0] if len(scored) > 1 else 0
    if best >= 4 and best >= runner + 3 and len({y for n, y in scored if n == best}) == 1:
        return scored[0][1]
    return 0

def _cast_in_desc(desc):
    """Actor names Xumo puts in brackets: "Wendy Darling (Rachel Hurd-Wood)" -> {"rachelhurdwood"}."""
    names = set()
    for grp in re.findall(r"\(([^()]{3,80})\)", desc or ""):
        for n in re.split(r",|\band\b|&|/", grp):
            n = n.strip()
            if re.match(r"^[A-Z][\w.'\-]+(?:\s+[A-Z][\w.'\-]+)+$", n):   # two+ capitalised words
                names.add(_norm(n))
    return names

def _tmdb_cast(movie_id):
    for attempt in range(3):
        time.sleep(TMDB_PAUSE)
        try:
            r = S.get(f"https://api.themoviedb.org/3/movie/{movie_id}/credits", timeout=20,
                      params={"api_key": TMDB_KEY})
        except requests.RequestException:
            continue
        if r.status_code == 200:
            return {_norm(c.get("name")) for c in (r.json().get("cast") or [])[:20]}
        if r.status_code == 404:
            return set()
        time.sleep(2 ** attempt)
    return None

def _pick_by_cast(cands, names):
    """The one candidate whose TMDB cast includes an actor the description names; else 0."""
    hits = set()
    for y, _ov, mid in cands[:6]:
        cast = _tmdb_cast(mid)
        if cast is None:
            return 0
        if names & cast:
            hits.add(y)
    return hits.pop() if len(hits) == 1 else 0

def _tmdb_year(title, desc=""):
    """One clear answer only: the single release year of films whose title matches exactly; if
    several films share it, the one whose summary clearly matches the description."""
    key, saw_reply = _norm(title), False
    for lang in ("en-US", "es-MX"):
        j = None
        for attempt in range(3):
            time.sleep(TMDB_PAUSE)
            try:
                r = S.get("https://api.themoviedb.org/3/search/movie", timeout=20,
                          params={"api_key": TMDB_KEY, "query": title, "language": lang})
            except requests.RequestException:
                continue
            if r.status_code == 200:
                j = r.json(); break
            time.sleep(2 ** attempt)
        if j is None:
            continue
        saw_reply = True
        cands = [(int(x["release_date"][:4]), x.get("overview") or "", x.get("id")) for x in j.get("results") or []
                 if key in (_norm(x.get("title")), _norm(x.get("original_title")))
                 and (x.get("release_date") or "")[:4].isdigit()]
        years = {c[0] for c in cands}
        if len(years) == 1:
            y = years.pop()
            return y if y <= NOW.year else 0
        if len(years) > 1:                             # several films share the title
            names = _cast_in_desc(desc)
            if names:                                  # the description names actors: they decide
                y = _pick_by_cast(cands, names)
                if y:
                    _TIEBREAK[1] += 1
            else:                                      # nobody named: the summaries decide
                y = _pick_by_desc([(c[0], c[1]) for c in cands], desc)
                if y:
                    _TIEBREAK[0] += 1
            return y if y <= NOW.year else 0
    return 0 if saw_reply else None                    # None = TMDB unreachable, ask next run

_TIEBREAK = [0, 0]   # picked by summary, picked by cast
CACHE_VERSION = 3    # entries saved before the cast check (Dec 17 2026) are asked again once

def add_movie_years(fresh):
    films = {}
    for progs in fresh.values():
        for p in progs:
            if p.get("movie") and p["title"] and not _has_year(p["title"]):
                films.setdefault(_norm(p["title"]), []).append(p)
    if not films:
        print("  movie years: no undated films in this guide")
        return
    cache, now_s = _load_years(), int(NOW.timestamp())
    rockyou = _rockyou_years()
    n_cache = n_rockyou = n_tmdb = n_none = asked = 0
    for key, ps in films.items():
        rec = cache.get(key)
        current = rec is not None and len(rec) >= 3 and rec[2] >= CACHE_VERSION
        year = rec[0] if current else 0
        if year:
            n_cache += 1
        elif rockyou.get(key):
            year = rockyou[key]; cache[key] = [year, now_s, CACHE_VERSION]; n_rockyou += 1
        elif TMDB_KEY and asked < TMDB_NEW_PER_RUN and \
                (not current or now_s - rec[1] > MISS_RECHECK_DAYS * 86400):
            asked += 1
            got = _tmdb_year(ps[0]["title"], ps[0].get("desc", ""))
            if got is not None:
                cache[key] = [got, now_s, CACHE_VERSION]
                year = got
                n_tmdb += 1 if got else 0
            elif rec and rec[0]:
                year = rec[0]                          # TMDB unreachable: keep last year we had
        if not year:
            n_none += 1
            continue
        for p in ps:
            p["title"] = one_year(f"{p['title']} ({year})")
    with open(YEARS_FILE + ".tmp", "w", encoding="utf-8") as f:
        json.dump(cache, f, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    os.replace(YEARS_FILE + ".tmp", YEARS_FILE)
    print(f"  movie years: {len(films)} undated film titles -> {n_cache} from cache, {n_rockyou} from Rockyou, "
          f"{n_tmdb} from TMDB ({asked} looked up; of those, {_TIEBREAK[1]} picked by cast, "
          f"{_TIEBREAK[0]} by summary), "
          f"{n_none} left without a year (no clear match)"
          + ("" if TMDB_KEY else " - TMDB_API_KEY not set"))


# ── previous guide + merge ──
def load_previous():
    if not os.path.exists(OUT_XML_GZ):
        return {}, {}
    try:
        with gzip.open(OUT_XML_GZ, "rb") as f:
            root = ET.fromstring(f.read())
    except Exception as e:
        print(f"  previous guide unreadable ({e}); starting fresh")
        return {}, {}
    chans, progs = {}, {}
    for c in root.findall("channel"):
        icon = c.find("icon")
        chans[c.get("id")] = {"name": c.findtext("display-name") or c.get("id"),
                              "logo": icon.get("src") if icon is not None else ""}
    for p in root.findall("programme"):
        season = ep = None
        ns = next((e.text for e in p.findall("episode-num") if e.get("system") == "xmltv_ns" and e.text), "")
        m = re.match(r"\s*(\d*)\s*\.\s*(\d*)", ns)
        if m:
            season = int(m.group(1)) + 1 if m.group(1) else None
            ep = int(m.group(2)) + 1 if m.group(2) else None
        icon = p.find("icon")
        progs.setdefault(p.get("channel"), []).append({
            "start": datetime.strptime(p.get("start")[:14], "%Y%m%d%H%M%S").replace(tzinfo=timezone.utc),
            "stop": datetime.strptime(p.get("stop")[:14], "%Y%m%d%H%M%S").replace(tzinfo=timezone.utc),
            "title": p.findtext("title") or "", "sub": p.findtext("sub-title") or "",
            "season": season, "ep": ep, "desc": p.findtext("desc") or "",
            "rating": p.findtext("rating/value") or "",
            "icon": icon.get("src") if icon is not None else "",
            "category": "|".join(c.text for c in p.findall("category") if c.text)})
    return chans, progs


def merge(chans, fresh, old_chans, old_progs):
    cutoff = NOW - timedelta(hours=KEEP_PAST_H)
    out = {}
    for cid in list(chans) + [c for c in old_chans if c not in chans]:
        meta = chans.get(cid) or old_chans[cid]
        new = fresh.get(cid) or []
        if new:
            lo, hi = new[0]["start"], max(p["stop"] for p in new)
            keep = [p for p in old_progs.get(cid, []) if p["stop"] <= lo or p["start"] >= hi]
        else:
            keep = list(old_progs.get(cid, []))
        merged, last = [], None
        for p in sorted(keep + new, key=lambda p: p["start"]):
            if p["stop"] <= cutoff or (last and p["start"] < last):
                continue
            merged.append(p)
            last = p["stop"]
        if merged:
            out[cid] = {"name": meta["name"], "logo": meta["logo"], "progs": merged}
    return out


# ── write ──
def write_xml(chans):
    tv = ET.Element("tv", {"generator-info-name": "xumo-rolling-epg"})
    for cid, ch in chans.items():
        c = ET.SubElement(tv, "channel", {"id": cid})
        ET.SubElement(c, "display-name").text = ch["name"]
        if ch["logo"]:
            ET.SubElement(c, "icon", {"src": ch["logo"]})
    for cid, ch in chans.items():
        for p in ch["progs"]:
            e = ET.SubElement(tv, "programme", {"start": p["start"].strftime("%Y%m%d%H%M%S +0000"),
                                                "stop": p["stop"].strftime("%Y%m%d%H%M%S +0000"),
                                                "channel": cid})
            ET.SubElement(e, "title", {"lang": "en"}).text = p["title"]
            if p.get("sub"):
                ET.SubElement(e, "sub-title", {"lang": "en"}).text = p["sub"]
            if p.get("desc"):
                ET.SubElement(e, "desc", {"lang": "en"}).text = p["desc"]
            for cat in [c for c in (p.get("category") or "").split("|") if c]:
                ET.SubElement(e, "category", {"lang": "en"}).text = cat
            if p.get("icon"):
                ET.SubElement(e, "icon", {"src": p["icon"]})
            if p.get("ep"):
                s_, e_ = p.get("season"), p["ep"]
                ET.SubElement(e, "episode-num", {"system": "xmltv_ns"}).text = f"{(s_ - 1) if s_ else ''}.{e_ - 1}."
                ET.SubElement(e, "episode-num", {"system": "onscreen"}).text = \
                    f"S{s_:02d} E{e_:02d}" if s_ else f"E{e_:02d}"
            if p.get("rating"):
                ET.SubElement(ET.SubElement(e, "rating"), "value").text = p["rating"]
    body = b'<?xml version="1.0" encoding="UTF-8"?>' + ET.tostring(tv, encoding="utf-8")
    with gzip.open(OUT_XML_GZ + ".tmp", "wb", compresslevel=9) as f:
        f.write(body)
    os.replace(OUT_XML_GZ + ".tmp", OUT_XML_GZ)


def previous_stream_count():
    if not os.path.exists(OUT_M3U):
        return 0
    with open(OUT_M3U, encoding="utf-8") as f:
        return sum(1 for line in f if line.startswith("#EXTINF"))


def write_m3u(chans):
    lines = [f'#EXTM3U url-tvg="{EPG_PUBLIC}" x-tvg-url="{EPG_PUBLIC}"']
    def key(kv):
        n = kv[1]["chno"]
        return (int(n) if n.isdigit() else 99999, kv[1]["name"].lower())
    for cid, ch in sorted(chans.items(), key=key):
        if not ch["url"]:
            continue
        name = ch["name"].replace(",", ";")
        chno = f' tvg-chno="{ch["chno"]}"' if ch["chno"] else ""
        lines.append(f'#EXTINF:-1 tvg-id="{cid}" tvg-name="{name}" tvg-logo="{ch["logo"]}"{chno} '
                     f'group-title="{ch["group"]}",{name}')
        lines.append(ch["url"])
    with open(OUT_M3U + ".tmp", "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    os.replace(OUT_M3U + ".tmp", OUT_M3U)


# ── status page (status.json for PlexTV's status.html, Xumo tab) ──
def write_status(chans, n_streams, epg_written, n_prog=None):
    try:
        from status_page import update_status, epg_stats
    except ImportError:
        print("status_page.py missing - status page skipped"); return
    rows = []
    for cid, ch in chans.items():
        if not ch["url"]:
            continue
        rows.append({"id": cid, "name": ch["name"].replace(" (DRM)", ""), "logo": ch["logo"],
                     "group": ch["group"], "status": "drm" if ch["drm"] else "free", "detail": ""})
    iso = NOW.strftime("%Y-%m-%dT%H:%M:%SZ")
    n_drm = sum(1 for r in rows if r["status"] == "drm")
    notes = [f"{n_streams:,} channels in the playlist ({n_drm} DRM-protected)"]
    if n_prog is not None:
        notes.append(f"Guide holds {n_prog:,} programmes")
    health = {"repo": REPO, "every_h": 2, "m3u_updated": iso,
              "epg_updated": iso if epg_written else None, "notes": notes}
    if epg_written:
        health.update(epg_stats(OUT_XML_GZ))
    update_status("Xumo", {"us": {"name": "United States", "channels": rows}},
                  "status.json", "status_state.json", health=health)


def status_safe(*a, **k):
    try:
        write_status(*a, **k)
    except Exception as e:                      # the playlist matters more than the status page
        print(f"status page skipped: {e}")


def main():
    no_epg = "--no-epg" in sys.argv or os.environ.get("NO_EPG", "").lower() == "true"
    print(f"Xumo US: channel list ({'playlist only' if no_epg else 'playlist + guide'})")
    chans = channel_list()
    print(f"  {len(chans)} live channels ({sum(c['drm'] for c in chans.values())} DRM)")
    if not chans:
        print("ERROR: empty channel list; keeping the previous files")
        sys.exit(1)

    with ThreadPoolExecutor(12) as pool:
        for cid, url in zip(chans, pool.map(stream_for, chans)):
            chans[cid]["url"] = url
    n_streams = sum(1 for c in chans.values() if c["url"])
    prev = previous_stream_count()
    print(f"  streams: {n_streams} of {len(chans)} (previous playlist: {prev})")
    if n_streams == 0 or (prev and n_streams < MIN_RATIO * prev):
        print("ERROR: too few streams; keeping the previous playlist")
        sys.exit(1)
    write_m3u(chans)
    print(f"  wrote {OUT_M3U}")
    if no_epg:
        status_safe(chans, n_streams, False)
        return

    fresh = fetch_guide(set(chans))
    old_chans, old_progs = load_previous()
    with_progs = len(fresh)
    print(f"  guide: {with_progs} channels with programmes; previous guide: {len(old_chans)}")
    if with_progs == 0 or (old_chans and with_progs < MIN_RATIO * len(old_chans)):
        print("ERROR: guide fetch too thin; keeping the previous guide")
        sys.exit(1)
    with open(OUT_FIELDS, "w", encoding="utf-8") as f:
        json.dump(FIELDS, f, ensure_ascii=False, indent=1, sort_keys=True, default=str)
    print(f"  asset fields sent: {', '.join(sorted(FIELDS['asset']))}")
    try:
        add_movie_years(fresh)
    except Exception as e:                      # years are a nicety; never block the guide
        print(f"  movie years skipped: {e}")
    merged = merge(chans, fresh, old_chans, old_progs)
    write_xml(merged)
    allp = [p for c in merged.values() for p in c["progs"]]
    status_safe(chans, n_streams, True, len(allp))
    ends = sorted(max(p["stop"] for p in c["progs"]) for c in merged.values())
    hrs = lambda dt: (dt - NOW).total_seconds() / 3600
    print(f"  wrote {OUT_XML_GZ}: {len(merged)} channels, {len(allp)} programmes; runs out in "
          f"{hrs(ends[0]):.1f} h (earliest) / {hrs(ends[len(ends) // 2]):.1f} h (median)")
    print(f"  with description: {sum(1 for p in allp if p['desc'])}, sub-title: "
          f"{sum(1 for p in allp if p['sub'])}, S/E: {sum(1 for p in allp if p['ep'])}, "
          f"category: {sum(1 for p in allp if p['category'])}, rating: "
          f"{sum(1 for p in allp if p['rating'])}, image: {sum(1 for p in allp if p['icon'])}")


if __name__ == "__main__":
    main()
