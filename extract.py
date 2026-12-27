#!/usr/bin/env python3
"""Human Upgrade reader.

Reads full transcripts of Dave Asprey's podcast "The Human Upgrade" and takes out
every MODALITY said in them: each single thing a person takes, does, uses, applies,
measures or avoids, as one data point of its own, with who said it (Dave does /
Dave did / Dave says / guest does / guest says), the protocol when it was said
(dose, frequency, timing, duration) and the bigger rule it is an example of.

Runs inside GitHub Actions on the Gemini free tier (flash-lite models only).
Nothing readable is published: a transcript is never stored, and each episode's
result is written encrypted with the public key below. Only the owner's assistant
holds the private key. modalities.json holds generic names only ("cold plunge").

Standard library only, plus the `openssl` command that every runner has.
"""
import base64
import difflib
import html
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
import zipfile
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
STATE_FILE = HERE / "state.json"
INDEX_FILE = HERE / "episodes.json"
NAMES_FILE = HERE / "modalities.json"

PUBLIC_KEY_PEM = """-----BEGIN PUBLIC KEY-----
MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAohRjYAzhRif+z1Gaaqam
+0FSGgl8l8gxFaGS7bgLabpVyckm8Ksp2kiMFOqsWjIqo+r220rswbIS/oMNXpvs
6jOX1UCNv/02K+ZCC/fgmQSzg1T2+hBaRBaUhfWKnsj7rmWmjeNhVtbm6glOtIaP
rX1bsYSHIPGeAGel1foGR16KwviFBmT85KmhmpIPeBY2NJ+M2tfUsVHPp2gHBHqm
u2IFOarEDZp2eGwstQ8n6ocv1ylycs8zcaWYIkora45Mq8CCfF5yQKihkH1lkkMl
8TR7/icoMRRuYBBZBUO4XzXw/sCdbPebAxU6KF/IlZTov2euOOFdghhPWS2xE3yO
EQIDAQAB
-----END PUBLIC KEY-----"""

SITE = "https://daveasprey.com"
SITEMAPS = ["/post-sitemap.xml", "/post-sitemap2.xml", "/post-sitemap3.xml"]
API = "https://generativelanguage.googleapis.com/v1beta"
UA = "Mozilla/5.0 (X11; Linux x86_64) personal-notes/1.0"

MAX_EPISODES = int(os.environ.get("HU_MAX_EPISODES") or 60)
MAX_CALLS = int(os.environ.get("HU_MAX_CALLS") or 800)
MAX_MINUTES = int(os.environ.get("HU_MAX_MINUTES") or 125)  # the job itself is cut at 150
ONLY = [s.strip() for s in (os.environ.get("HU_ONLY") or "").split(",") if re.fullmatch(r"[0-9a-z-]{1,12}", s.strip())]
# after an upload of this file: one episode I read myself, one whose host was once mistaken, one with no speaker names
PUSH_TEST = ["1243", "847", "61"]            # three PDF transcripts, from 2025, 2021 and 2013
# episodes whose host I checked by hand: the start of the title -> the label that is Dave Asprey
SPEAKER_FIX = {"1413.": "Speaker 2"}      # the guest there is also called Dave
REDO = {"1413": 1}                        # read these again once, although they are marked done
PROBE = os.environ.get("GITHUB_EVENT_NAME") == "push"      # 27 Dec 2026: an upload of this file runs the probe at the end of it
CHUNK_CHARS = 11000
OVERLAP_CHARS = 700
PAUSE_SECONDS = float(os.environ.get("HU_PAUSE") or 5)
SCHEMA = 4

AREAS = [
    "supplement", "food_drink", "fitness", "teeth_mouth", "skin", "hair", "eyes_vision",
    "sleep", "light", "breath_mind", "brain", "detox", "cell_renewal", "posture_joints",
    "hormones", "environment", "measurement", "spirit_community", "other",
]
GOALS = [
    "vision", "hair", "skin", "energy", "posture", "strength", "cell_renewal", "mitochondria",
    "knees", "lower_back", "brain", "brain_aging", "sleep", "detox", "light", "spirit",
    "community", "longevity", "other",
]
FOCUS_WORDS = [
    "sleep", "brain", "detox", "toxin", "metal", "plastic", "liver", "light",
    "mitochondria", "energy", "vision", "eye", "hair", "skin", "posture",
    "strength", "muscle", "knee", "back", "joint", "spirit", "community",
]
WHO_RANK = {"dave_does": 0, "dave_did": 1, "dave_says": 2, "guest_does": 3, "guest_says": 4, "unclear": 5}

VOICES = {
    True: """Every line starts with who speaks: DAVE is Dave Asprey, the host. GUEST is the guest (the name, when known,
is in brackets). OTHER is an advertisement or an announcer: ignore those lines.""",
    False: """This transcript does NOT say who speaks, and one paragraph can hold both voices. Dave Asprey is the host:
he asks the questions, reacts in short phrases, and speaks of his own companies and books (Danger Coffee, Upgrade
Labs, 40 Years of Zen, TrueDark). The guest is the expert named in the title, who answers at length and speaks
of his own patients, clients, research or products. Decide who says each thing from the content. Use a Dave
value for "who" ONLY when it is clear that the host himself says it; whenever you cannot tell who speaks,
use "unclear".""",
}
UNCLEAR = {True: "", False: ' When you cannot tell who says it: "unclear".'}

PROMPT = """You are reading ONE PART of a transcript of Dave Asprey's podcast "The Human Upgrade".
The owner is building a complete map of every MODALITY in the show: every single thing a person
takes, does, uses, applies, measures or avoids for body, mind or a long life.
Above all he wants to know what DAVE ASPREY HIMSELF DOES.

%(voices)s

WHAT TO RETURN
Every modality in this part that a person does or can do: supplements and foods; exercise and movement;
care of teeth and mouth, of skin, of hair, of eyes; sleep; light; breathing, meditation and practices of
the mind; detox; cell renewal and longevity treatments; devices, wearables and tests; things in the home
(air, water, light, bed); things to stop or avoid.
ONE ITEM PER MODALITY. A sentence that names three supplements gives three items. One modality used in
two different ways (morning and night, two doses, two purposes) gives two items.
The small things said in passing ("what I do is...", "I always...", "I take...", "every morning I...",
"by the way...") are the MOST important items, even when they have nothing to do with the subject of the
episode. Do not skip one because it sounds minor.
SUPPLEMENTS: Dave is often vague about what he takes. Return a supplement item EVERY time one is named or
plainly alluded to, even with no dose, even in half a sentence ("I take that too", "it is in my stack",
"I have been on it for years"). The owner cross-references every mention across all episodes.
KNOWN RULES AND WARNINGS count too. A thing said as common knowledge is an item ("we know that sleeping in
a cold bedroom improves sleep" gives: sleep in a cold bedroom). A warning is an item with direction "avoid"
("try sleeping next to a Wi-Fi router and look at your data, it is not good" gives: do not sleep next to a
Wi-Fi router).

WHAT NOT TO RETURN AS AN ITEM
Opinions, ideas, statistics, study results with no action, explanations of how something works, stories
with no action, product specifications, advertising, discount codes, business or money advice, books and
events. A big idea belongs in "principles" (below), never in "items".
A thing that is only mentioned, asked about ("have you heard of X?"), joked about, listed as an example,
compared with something else, or told as a story about other people is NOT an item. An item needs a speaker
who says that he does it, tells people to do it, or warns against it.
A pure advertisement is not an item. But when a speaker says that he himself uses his own product or a
sponsor's product, that is an item, with the right "tie" (below).

FOR EACH ITEM
- "modality": the exact name of the ONE thing, as specific as the text is, English, lower case, singular,
  1 to 4 words, no brand: "chlorella", "far infrared sauna", "cold plunge", "tongue scraping", "zone 2 cardio".
  Never a whole class such as "supplement", "device" or "therapy" when the text names the thing.
- "base": the family of this thing, used to group it across episodes: the plain substance, movement, practice
  or type of device, 1 or 2 words, with no brand, form, dose or adjective. "magnesium glycinate" gives
  "magnesium"; "far infrared sauna" gives "sauna"; "red light face mask" gives "red light"; "zone 2 cardio"
  gives "cardio". A thing that is already plain keeps its name: "chlorella" gives "chlorella". Never a whole
  class: not "supplement", "device", "therapy", "exercise", "drug" or "food".
- "area": what kind of thing it is, one of: %(areas)s.
- "tool": "none" (done with the body alone), "product" (bought and used up: a supplement, a food, a cream),
  "device" (a machine, wearable or gadget), "clinic" (done by a professional, a clinic or a lab).
- "kind": "habit" (repeated in daily life), "treatment" (a session, a course or a procedure) or
  "one_time" (done once: a test, a change in the home).
- "direction": "do" or "avoid".
- "who": "dave_does" (a DAVE line says, in the first person, that he himself does, takes or uses it now),
  "dave_did" (DAVE says he used to and stopped, or tried it once), "dave_says" (DAVE tells listeners to do it,
  or says plainly that it is good or bad for you, without saying he does it himself), "guest_does" (the GUEST
  says he himself does it) or "guest_says" (the GUEST recommends it).
  When DAVE and the GUEST both say it, use the Dave value.%(unclear)s
- "dave_reaction": for a guest item only, what DAVE says back: "agrees", "does_it_too", "doubts",
  "disagrees" or "none". For a Dave item: "".
- "speaker": the name of the person who says it.
- "quote": the proof. 4 to 12 words copied letter for letter from the ONE line where the speaker says he does
  it, says to do it or warns against it. It is used only to find the place in the text: copy, do not rewrite.
- "dose", "frequency", "timing", "duration": each as said in the text, short ("15 g", "daily",
  "morning, empty stomach", "20 minutes"). Not said: "".
- "product": the brand or product named, or "".
- "form": for a supplement or a food, the form or type when said ("glycinate", "liposomal", "grass-fed"); else "".
- "payment": how it is paid for: "none" (free, nothing to buy), "one_time" (a thing bought once and kept:
  a device, a tool, glasses, a mask, a filter, a mattress), "recurring" (used up and bought again: a supplement,
  a food, a cream; or a subscription) or "per_session" (paid at each visit or session).
- "price": the price as said in the text ("$2,500"), or "".
- "tie": "own" when it is a product or company of the speaker himself (for Dave: Danger Coffee, Upgrade Labs,
  40 Years of Zen, TrueDark, and anything he calls his own), "sponsor" when it is presented as a sponsor
  or with a discount code, otherwise "none".
- "action_en": ONE plain imperative sentence that a person who is not an expert understands. Describe the
  use itself; never write a discount code or an instruction to buy.
- "action_he": the same sentence in simple everyday Hebrew.
- "benefit_en": the benefit claimed, in a few words, or "".
- "goals": what it is for, at most 4 of: %(goals)s.
- "principle_en": when the speaker presents this as one example of a bigger rule he lives by, that rule
  in at most 12 words. Otherwise "".
- "cost": "free", "low", "product", "device" or "clinic".
- "minutes": minutes a day it takes if that was said or is obvious, else null.
- "where": "anywhere" (no special place), "home" (needs things kept at home), "outdoors" or "clinic".
- "space": what a traveller must carry or keep for it: "none", "small" (fits in a bag) or "large" (needs room).
- "effect": when the benefit shows, if said or obvious: "immediate" (the same day), "weeks" or "long_term"; else "".
- "anchor": the moment of the day it attaches to most naturally: "brushing_teeth", "meditation", "morning",
  "walk", "sleep", "meal", "workout", "shower" or "none".
- "caution": true when it involves a prescription drug, a hormone, a peptide, nicotine, extreme fasting,
  stopping a treatment or treating a serious illness; else false.
- "ts": the nearest time stamp in the text, like "00:12:34", or "".

PRINCIPLES
Besides the items, give at most 3 big ideas of this part: a rule of life or a way of thinking that the
speaker states or plainly lives by, of which single habits are only examples. For each:
{"who": "dave" or "guest", "principle_en": "<one sentence>", "examples": ["<modality names from this part>"]}.
Always look for them: most parts have at least one. None in this part: an empty list.

Only what this text says. Invent nothing. Write the action and the benefit in your own words; only "quote" is copied.
Answer with JSON only: {"items": [ ... ], "principles": [ ... ]}

EPISODE: %(title)s
PART %(part)d OF %(parts)d:
%(text)s
"""

FIELDS = PROMPT[PROMPT.index("FOR EACH ITEM"):PROMPT.index("PRINCIPLES\n")]

SECOND_PROMPT = """You are reading ONE PART of a transcript of Dave Asprey's podcast "The Human Upgrade" for the
second time. A first reader already listed the modalities below: the single things a person takes, does, uses,
applies, measures or avoids for body, mind or a long life. Your job is to catch what he missed.

%(voices)s

ALREADY FOUND IN THIS PART:
%(found)s

Do two sweeps of the text.
SWEEP 1, WHAT DAVE HIMSELF DOES. Go through Dave's own words one sentence at a time. Return EVERY thing he says
in the first person that he himself does, did, takes, uses, wears, eats, drinks, measures or avoids, however
small or far from the subject of the episode: "I use...", "I take...", "I always...", "I never...", "I rarely...",
"I've been...", "my ... is...", "what I do is...". Each one is an item with "who" "dave_does", or "dave_did"
when he says he stopped.
SWEEP 2, RULES AND EXACT PROTOCOLS. Return every rule or warning that a speaker states as a fact of healthy
living ("we know that sleeping in a cold bedroom improves sleep", "you are not supposed to exercise before bed",
"never...", "always...", "don't..."), and every exact protocol a speaker gives: a dose, a number of minutes, a
wavelength, a colour of light for a purpose, a time of day, a distance.

Skip anything that is already in the list, even in other words. A thing that is only mentioned, asked about or
joked about is not an item. Every item needs its "quote". Nothing missed: an empty list.

""" + FIELDS + """Only what this text says. Invent nothing. Write the action and the benefit in your own words; only "quote" is copied.
Answer with JSON only: {"items": [ ... ]}

EPISODE: %(title)s
PART %(part)d OF %(parts)d:
%(text)s
"""


class TooLong(RuntimeError):
    """The answer was cut at the output limit: ask again with half the text."""


class QuotaOver(RuntimeError):
    """Every free model is over its quota for now: stop the run, nothing failed."""


class Budget(RuntimeError):
    """The run's own ceiling on calls was reached."""


def log(*a):
    print(*a, flush=True)


def http_get(url, timeout=60):
    if url.startswith("//"):
        url = "https:" + url
    if not url.isascii() or " " in url:            # file names on the site hold dashes and spaces that are not plain ASCII
        url = urllib.parse.quote(url, safe=":/%?=&#+,;@")
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def read_json(path, default):
    try:
        return json.loads(path.read_text())
    except Exception:  # noqa: BLE001
        return default


def load_state():
    state = read_json(STATE_FILE, {})
    for k in ("done", "no_transcript", "failed", "links"):
        state.setdefault(k, {})
    state.setdefault("runs", [])
    return state


def save_state(state):
    STATE_FILE.write_text(json.dumps(state, indent=1, sort_keys=True) + "\n")


# ---------------------------------------------------------------- the site

def sitemap_pages(errors):
    """Numbered episode pages from the site's sitemaps: {number: url}."""
    pages = {}
    for sm in SITEMAPS:
        try:
            xml = http_get(SITE + sm).decode("utf-8", "replace")
        except Exception as e:  # noqa: BLE001
            errors.append("sitemap %s: %s %s" % (sm, type(e).__name__, getattr(e, "code", "")))
            continue
        for m in re.finditer(r"<loc>(https://daveasprey\.com/(\d{2,4})-[^<]+)</loc>", xml):
            n = int(m.group(2))
            if n < 2000:
                pages.setdefault(n, m.group(1))
        time.sleep(1)
    return pages


def meta(page, url):
    t = re.search(r'<meta property="og:title" content="([^"]+)"', page)
    d = re.search(r'<meta property="article:published_time" content="([^"]+)"', page)
    return (html.unescape(t.group(1)) if t else url), (d.group(1)[:10] if d else "")


def probe(page, url):
    """What one page offers: title, date, the kind of transcript (docx / html / inline / '') and its address."""
    title, date = meta(page, url)
    m = re.search(r'href="(https?://[^"]+\.docx)"', page, flags=re.I)
    if m:
        return title, date, "docx", m.group(1)
    m = re.search(r'href="(https?://[^"]+transcript[^"]*\.html?)"', page, flags=re.I)
    if m:
        return title, date, "html", m.group(1)
    if enough(speech(to_text(page), False)):
        return title, date, "inline", ""
    return title, date, "", ""


def all_episodes(errors):
    """{id: {url, title, date, src, link}}: the index that ships with the code, plus pages new on the site."""
    eps = {}
    for k, v in (read_json(INDEX_FILE, {}).get("episodes") or {}).items():
        if isinstance(v, dict) and v.get("url"):
            eps[str(k)] = dict(v)
    known = {v["url"] for v in eps.values()}
    for n, url in sitemap_pages(errors).items():
        if url not in known and str(n) not in eps:
            eps[str(n)] = {"url": url}
    return eps


def name_words(text):
    return {w for w in re.findall(r"[a-z]+", text.lower()) if len(w) > 2} - {
        "transcript", "docx", "html", "final", "pod", "the", "and", "with", "dave", "asprey", "human", "upgrade"}


def file_owner(sn, eps, links):
    """Some pages of the site link ANOTHER episode's transcript file. Returns (the episode the file belongs to, or
    None when it is none of them; every episode that links this file)."""
    link = eps[sn].get("link") or ""
    share = sorted({k for k, v in eps.items() if link and v.get("link") == link} | {k for k, v in links.items() if link and v == link} | {sn})
    share = [k for k in share if k in eps]
    if len(share) < 2:
        return sn, share
    fname = link.rstrip("/").rsplit("/", 1)[-1]
    slug = {k: eps[k]["url"].rstrip("/").rsplit("/", 1)[-1] for k in share}
    by_name = [k for k in share if name_words(fname) & name_words(slug[k])]
    if len(by_name) == 1:
        return by_name[0], share
    num = re.search(r"\d{3,4}", fname)
    by_num = [k for k in share if num and (re.match(r"\d+", slug[k]) or [""])[0] == num.group(0)]
    return (by_num[0] if len(by_num) == 1 else None), share


def choose(eps, state):
    if ONLY:
        return [x for x in ONLY if x in eps]
    skip = {k for k, v in state["done"].items() if v.get("schema", 0) >= SCHEMA and v.get("redo", 0) >= REDO.get(k, 0)}
    skip |= set(state["no_transcript"])
    # a page the index found no transcript on is not an episode we can read
    left = [k for k, v in eps.items() if k not in skip and v.get("src", "?") != ""]
    # an episode that failed three times waits for a person to look
    left = [k for k in left if state["failed"].get(k, 0) < 3]
    # the newest first: what Dave says now counts more than what he said years ago; unknown dates are new pages
    left.sort(key=lambda k: (eps[k].get("date") or "9999", k), reverse=True)
    head = left[:40]
    focus = [k for k in head if any(w in eps[k]["url"].lower() for w in FOCUS_WORDS)]
    rest = [k for k in left if k not in focus]
    return (focus + rest)[:MAX_EPISODES]


def read_episode(ep):
    """Fills title, date and the kind of transcript when the index did not have them; returns the paragraphs or None."""
    page = None
    if "src" not in ep:
        page = http_get(ep["url"]).decode("utf-8", "replace")
        ep["title"], ep["date"], ep["src"], ep["link"] = probe(page, ep["url"])
        time.sleep(2)
    if ep["src"] == "docx":
        return docx_paras(http_get(ep["link"], timeout=120))
    if ep["src"] == "html":
        return speech(to_text(http_get(ep["link"], timeout=120).decode("utf-8", "replace")), True)
    if ep["src"] == "pdf":
        return pdf_paras(http_get(ep["link"], timeout=180))
    if ep["src"] == "inline":
        if page is None:
            page = http_get(ep["url"]).decode("utf-8", "replace")
        return speech(to_text(page), False)
    return None


LABEL = re.compile(r"^((?:Speaker|SPEAKER)(?: ?\d+)?|[A-Z][A-Za-z.'-]+(?: [A-Z][A-Za-z.'-]+){0,3}):\s+")


PDF_NOISE = re.compile(r"^(?:\d{1,3}|page \d+(?: of \d+)?)$", re.I)
OTHER_VOICES = re.compile(r"announcer|advert|sponsor|narrator|voice ?over|commercial|disclaimer", re.I)


def pdf_paras(blob):
    """The speaker turns of a PDF transcript (the older episodes). In a PDF a line break is only a wrap: a turn runs
    from one speaker mark to the next. The PDF library is fetched once, when the first PDF is read."""
    try:
        import pypdf
    except ImportError:
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "pypdf"], check=True, capture_output=True, timeout=300)
        import pypdf
    pages = [(pg.extract_text() or "") for pg in pypdf.PdfReader(io.BytesIO(blob)).pages]
    lines, seen = [], {}
    for pg in pages:
        for ln in pg.split("\n"):
            ln = re.sub(r"[ \t\u00a0]+", " ", ln).strip()
            if ln:
                lines.append(ln)
                seen[ln] = seen.get(ln, 0) + 1
    often = max(3, len(pages) // 2)                 # a short line on most pages is a header or a footer
    lines = [ln for ln in lines if not PDF_NOISE.match(ln) and not (seen[ln] >= often and len(ln) < 90 and not LABEL.match(ln + " "))]
    marks = {}
    for ln in lines:
        m = LABEL.match(ln + " ")
        if m:
            marks.setdefault(m.group(1), [0, 0])
            marks[m.group(1)][0] += 1
            marks[m.group(1)][1] += m.end() >= len(ln)          # the name stands alone on its line
    names = {k for k, (n, alone) in marks.items() if n >= 4 or alone >= 2}
    turns, who, buf = [], "", []
    for ln in lines:
        m = LABEL.match(ln + " ")
        if m and m.group(1) in names:
            if buf:
                turns.append((who, " ".join(buf)))
            who, buf = m.group(1), [ln[m.end():].strip()] if ln[m.end():].strip() else []
        else:
            buf.append(ln)
    if buf:
        turns.append((who, " ".join(buf)))
    if not names:                                   # no speaker marks at all: the text alone, in pieces
        text = " ".join(lines)
        return [("", "", text[i:i + 700]) for i in range(0, len(text), 700)]
    out = []
    for who, text in turns:
        piece = ""
        for sent in re.split(r"(?<=[.?!])\s+", text):
            if piece and len(piece) + len(sent) > 700:
                out.append("%s: %s" % (who or "Announcer", piece))
                piece = ""
            piece = (piece + " " + sent).strip()
        if piece:
            out.append("%s: %s" % (who or "Announcer", piece))
    return speech("\n".join(out), True)


def docx_paras(blob):
    """[(time stamp, speaker label, words)]; a paragraph with no label continues the last speaker."""
    x = zipfile.ZipFile(io.BytesIO(blob)).read("word/document.xml").decode("utf-8")
    raw = []
    for p in re.findall(r"<w:p[ >].*?</w:p>", x, flags=re.S):
        t = html.unescape("".join(re.findall(r"<w:t(?: [^>]*)?>([^<]*)</w:t>", p))).strip()
        if not t:
            continue
        stamps = re.findall(r"\[(\d\d:\d\d:\d\d)\]", t)
        raw.append((stamps[0] if stamps else "", re.sub(r"\[\d\d:\d\d:\d\d\]\s*", "", t).strip()))
    # a name before a colon is a speaker only when it keeps coming back ("Remember: ..." is not one)
    seen = {}
    for _, t in raw:
        m = LABEL.match(t)
        if m:
            seen[m.group(1)] = seen.get(m.group(1), 0) + 1
    real = {k for k, v in seen.items() if v >= 5 or k.lower().startswith("speaker")}
    out, cur = [], ""
    for ts, t in raw:
        m = LABEL.match(t)
        if m and m.group(1) in real:
            cur, t = m.group(1), t[m.end():]
        if t:
            out.append((ts, cur, t))
    return out

TS = re.compile(r"[\[(](\d{1,2}:\d\d(?::\d\d)?)[\])]")
MARK = re.compile("\x01([^\x02]{1,40})\x02")
NAME = re.compile(r"^[A-Z][A-Za-z.'\u2019-]*(?: (?:[A-Z][A-Za-z.'\u2019-]*|\d{1,2})){0,3}$")


def to_text(htm):
    """A web page as plain text. A bold name before a colon becomes a speaker mark."""
    htm = re.sub(r"(?is)<(script|style|noscript|svg|head|nav|footer|form)\b.*?</\1>", " ", htm)
    htm = re.sub(r"(?is)<(b|strong)\b[^>]*>\s*([^<>:]{1,40}?)\s*(?::\s*</\1>|</\1>\s*:)",
                 lambda m: "\x01%s\x02" % m.group(2).strip(), htm)
    htm = re.sub(r"(?i)<(?:br|/p|/div|/h\d|/li|/tr|/section)\b[^>]*>", "\n", htm)
    return html.unescape(re.sub(r"<[^>]+>", " ", htm)).replace("\xa0", " ")


def stamp(s):
    p = s.split(":")
    p = ["0"] + p if len(p) == 2 else p
    return "%02d:%02d:%02d" % (int(p[0]), int(p[1]), int(p[2]))


def speech(text, whole):
    """[(time stamp, speaker label, words)] from text that has speaker marks and time stamps in it.
    whole: the text is a transcript and nothing else, so every mark in it is a speaker."""
    lines = [ln.strip() for ln in text.split("\n")]
    seen = {}
    for ln in lines:
        m = LABEL.match(ln)
        if m:
            seen[m.group(1)] = seen.get(m.group(1), 0) + 1
    plain = {k for k, v in seen.items() if v >= 5 or k.lower().startswith("speaker")}
    if plain:  # "Name: words" at the start of a line, when the name keeps coming back
        for i, ln in enumerate(lines):
            m = LABEL.match(ln)
            if m and m.group(1) in plain:
                lines[i] = "\x01%s\x02 %s" % (m.group(1), ln[m.end():])
    text = "\n".join(lines)
    count = {}
    for m in MARK.finditer(text):
        count[m.group(1)] = count.get(m.group(1), 0) + 1
    main = {k for k, v in count.items() if v >= 5 and NAME.match(k)}
    if not main:
        return []
    marks = [m for m in MARK.finditer(text) if m.group(1) in main]
    start, last = marks[0].start(), marks[-1]
    before = TS.search(text[max(0, start - 24):start])  # a time stamp just before the first mark belongs to it
    if before:
        start = max(0, start - 24) + before.start()
    tail = text[last.end():]
    gap = re.search(r"\n\s*\n\s*\n", tail)
    body = text[start:last.end() + min(gap.start() if gap else len(tail), 3000)] if not whole else text[start:]
    out, state = [], {"who": "", "ts": "", "buf": "", "pending": ""}

    def flush():
        t = re.sub(r"\s+", " ", state["buf"]).strip()
        if t:
            out.append((state["ts"], state["who"], t))
            state["ts"] = ""
        state["buf"] = ""

    for tok in re.split("(\x01[^\x02]{1,40}\x02|[\\[(]\\d{1,2}:\\d\\d(?::\\d\\d)?[\\])]|\n)", body):
        if not tok:
            continue
        m = MARK.fullmatch(tok)
        if m:
            name = m.group(1)
            if name in main or (NAME.match(name) and (whole or count.get(name, 0) >= 2)):
                flush()
                state["who"] = name
            else:
                state["buf"] += name + ": "
        elif TS.fullmatch(tok):
            if len(state["buf"]) >= 600 and state["buf"].rstrip()[-1:] in ".?!\"\u201d":
                flush()
            state["pending"] = stamp(TS.fullmatch(tok).group(1))
        elif tok == "\n":
            if len(state["buf"]) >= 400:
                flush()
            elif state["buf"]:
                state["buf"] += " "
        elif tok.strip():
            if state["pending"] and (not state["buf"].strip() or not state["ts"]):
                state["ts"] = state["pending"]
            state["pending"] = ""
            state["buf"] += tok
        elif state["buf"]:
            state["buf"] += " "
    flush()
    return out


def enough(paras):
    """A real transcript: long, many turns, at least two voices."""
    return (sum(len(b) for _, _, b in paras) >= 8000 and len(paras) >= 20
            and len({lab for _, lab, _ in paras if lab}) >= 2)



# ---------------------------------------------------------------- who speaks

HOST_CUES = re.compile(r"i'?m dave asprey|human upgrade|my guest|welcome to the show|thanks for (?:joining|coming on)"
                       r"|on the show today|upgrade collective|danger coffee|40 years of zen|upgrade labs|truedark", re.I)
SAYS_DAVE = re.compile(r"\bDave\b(?!\s+Asprey)")
QUOTED = re.compile(r'["\u201c][^"\u201d]{0,400}["\u201d]')
TOLD_TO_DAVE = re.compile(r'["\u201c]\s*(?:(?:hey|hi|so|well|oh|okay|ok|yes|no|but|and|listen|look),?\s+)?Dave\b', re.I)
ADDRESS = re.compile(r"(?:(?<=[,.!?] )|^)Dave[,.!?]|,\s+Dave\b|\b(?:thanks|thank you|hi|hey|hello|well|so|yes|yeah|no|right|exactly),? Dave\b", re.I)


HOST_WELCOME = re.compile(r"welcome (?:back )?to (?:the|my) (?:show|podcast|human upgrade)", re.I)


def guess_dave(paras):
    """Without a model: the host asks, names his own companies, and is not the one who says 'Dave'.
    Returns the label, how far ahead it is, all labels, and the label that a direct address points to ('' if none)."""
    st = {}
    for _, lab, body in paras:
        if not lab:
            continue
        plain = QUOTED.sub(" ", body)      # "Dave, you changed my life", told by Dave himself, is not a guest speaking
        a = st.setdefault(lab, {"chars": 0, "q": 0, "host": 0, "voc": 0, "addr": 0, "told": 0})
        a["told"] += len(TOLD_TO_DAVE.findall(body))   # he tells what people said to him: "Dave, ..."
        a["welcome"] = a.get("welcome", 0) + len(HOST_WELCOME.findall(body))
        a["chars"] += len(body)
        a["q"] += body.count("?")
        a["host"] += len(HOST_CUES.findall(body))
        a["voc"] += len(SAYS_DAVE.findall(plain))
        a["addr"] += len(ADDRESS.findall(plain))
    big = {k: v for k, v in st.items() if v["chars"] > 2000}
    if not big:
        return "", 0.0, sorted(st), "", False
    two = len(big) == 2 and all(v["addr"] >= 1 for v in big.values())   # both say "Dave,": the guest is a Dave too
    score = {k: 2000.0 * v["q"] / v["chars"] + 1.5 * v["host"] + 3.0 * v["told"] + 6.0 * v.get("welcome", 0)
                - (0 if two else 3.0 * v["voc"]) for k, v in big.items()}
    order = sorted(score, key=score.get, reverse=True)
    margin = score[order[0]] - (score[order[1]] if len(order) > 1 else -9)
    addressed = ""
    if len(big) == 2:                       # the one who never says "Dave," while the other does, is Dave
        x, y = sorted(big, key=lambda k: big[k]["addr"])
        if big[x]["addr"] == 0 and big[y]["addr"] >= 2:
            addressed = x
    return order[0], margin, sorted(st), addressed, two


WHO_PROMPT = """A podcast transcript labels its speakers only as %(labels)s.
The host is Dave Asprey: he opens and closes the show, introduces and thanks the guest, asks most of the
questions, and speaks of his own companies and books (Danger Coffee, Upgrade Labs, 40 Years of Zen, TrueDark).
The guest is named in the title and often calls the host "Dave".
EPISODE TITLE: %(title)s
SAMPLES:
%(sample)s

Which label is Dave Asprey, and who are the others? Answer with JSON only:
{"dave": "<one label, exactly as written>", "others": {"<label>": "<name, or 'unknown'>"}, "sure": true or false}
"""


def name_speakers(llm, title, paras):
    """Which label is Dave. The model decides; the counting above is the check and the fallback."""
    guess, margin, labels, addressed, two = guess_dave(paras)
    fixed = next((v for k, v in SPEAKER_FIX.items() if title.strip().startswith(k) and v in labels), "")
    if not labels:
        return {}, "no speaker names"
    if len(labels) < 2:
        return {labels[0]: "DAVE"}, "one speaker"
    named = [x for x in labels if re.fullmatch(r"(?:dave(?: asprey)?|host)", x.strip().lower())]
    if named:
        size = {}
        for _, lab, body in paras:
            size[lab] = size.get(lab, 0) + len(body)
        return {x: ("DAVE" if x in named else "OTHER" if size.get(x, 0) < 600 or OTHER_VOICES.search(x) else "GUEST (%s)" % x[:40])
                for x in labels}, "named in the transcript"
    pick = list(paras[:30]) + list(paras[len(paras) // 2:len(paras) // 2 + 10])
    pick += [p for p in paras[30:] if SAYS_DAVE.search(p[2]) or HOST_CUES.search(p[2])][:14] + list(paras[-8:])
    sample = "\n".join("%s: %s" % (lab, body[:220]) for _, lab, body in pick if lab)[:8000]
    said, others = "", {}
    try:
        ans, _ = llm.ask(WHO_PROMPT % {"labels": ", ".join('"%s"' % x for x in labels), "title": title, "sample": sample})
        if isinstance(ans, dict):
            raw = str(ans.get("dave") or "").strip().strip('"').lower()
            low = {x.lower(): x for x in labels}
            said = low.get(raw) or (low.get("speaker") if raw == "speaker 1" else "") or ""
            others = ans.get("others") if isinstance(ans.get("others"), dict) else {}
    except (QuotaOver, Budget):
        raise
    except RuntimeError:
        pass
    if addressed and addressed != guess:      # a direct address is the strongest sign there is
        guess, margin = addressed, 9.0
    if fixed:
        dave, how = fixed, "checked by hand"
    elif said and said == guess:
        dave, how = guess, "model and counting agree"
    elif said and two and margin <= 12:
        dave, how = said, "model (both voices say Dave)"
    elif said and addressed:
        dave, how = addressed, "the guest addresses Dave by name (the model said %s)" % said
    elif said and margin > 6:
        dave, how = guess, "UNSURE: model said %s, counting said %s" % (said, guess)
    elif said:
        dave, how = said, "model (counting was close)"
    elif addressed or margin > 6:
        dave, how = guess, "counting only, clear"
    else:
        dave, how = guess, "UNSURE: counting only"
    names, size = {}, {}
    for _, lab, body in paras:
        size[lab] = size.get(lab, 0) + len(body)
    for lab in labels:
        if lab != dave and size.get(lab, 0) < 600:
            names[lab] = "OTHER"  # an announcer or an advertisement
        elif lab == dave:
            names[lab] = "DAVE"
        else:
            n = str(others.get(lab) or "").strip()
            names[lab] = "GUEST (%s)" % n[:40] if n and n.lower() != "unknown" else "GUEST"
    return names, how


def render(paras, names):
    if not names:                             # a transcript with no speaker names: the text alone
        return "\n".join("%s%s" % (("[%s] " % ts) if ts else "", body) for ts, lab, body in paras)
    return "\n".join("%s%s: %s" % (("[%s] " % ts) if ts else "", names.get(lab, "OTHER"), body) for ts, lab, body in paras)


def chunks(text):
    paras, parts, cur = text.split("\n"), [], ""
    for p in paras:
        if cur and len(cur) + len(p) > CHUNK_CHARS:
            parts.append(cur)
            cur = cur[-OVERLAP_CHARS:]
        cur += p + "\n"
    if cur.strip():
        parts.append(cur)
    return parts


# ---------------------------------------------------------------- the free model

def parse_json(text):
    text = re.sub(r"^```(?:json)?\s*|\s*```$", "", text.strip())
    try:
        return json.loads(text)
    except ValueError:
        a, b = text.find("{"), text.rfind("}")
        if a < 0 or b <= a:
            raise
        return json.loads(text[a:b + 1])


class Gemini:
    """Free tier only: flash-lite models, a hard ceiling on calls, no paid fallback."""

    def __init__(self, key, errors, family="flash-lite"):
        self.key, self.errors = key, errors
        self.calls = 0
        self.dead = set()
        self.plain = set()                    # models that refuse the JSON answer mode: asked in plain text, the JSON is cut out
        self.last = {}                        # model -> when it was last asked
        self.family = family
        self.models = self._models()

    def gap(self, model):
        """Seconds to leave between two calls to one model. Gemma's free limit is 16,000 tokens a minute: three parts."""
        return 21 if "gemma" in model else 0

    def note(self, *a):
        msg = " ".join(str(x) for x in a).replace(self.key, "***")[:200]
        log("  " + msg)
        if len(self.errors) < 40:
            self.errors.append(msg)

    @staticmethod
    def _why(e):
        """The service's own short reason for an error, without anything of ours in it."""
        try:
            return str(json.loads(e.read().decode("utf-8", "replace")).get("error", {}).get("message", ""))[:300]
        except Exception:  # noqa: BLE001
            return ""

    def _models(self):
        req = urllib.request.Request("%s/models?pageSize=200" % API, headers={"x-goog-api-key": self.key})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                raw = json.loads(r.read())
        except urllib.error.HTTPError as e:
            self.note("the list of models answered", e.code, self._why(e)[:120])
            return []
        except Exception as e:  # noqa: BLE001
            self.note("the list of models was not read:", type(e).__name__)
            return []
        names = []
        for m in raw.get("models", []):
            n = m.get("name", "").split("/")[-1]
            if self.family not in n or "generateContent" not in m.get("supportedGenerationMethods", []):
                continue
            if any(w in n for w in ("tts", "image", "embedding", "live", "audio", "transcribe")):
                continue
            names.append(n)

        def version(n):
            v = re.search(r"(?:gemini|gemma)-(\d+)(?:\.(\d+))?", n)
            return (int(v.group(1)), int(v.group(2) or 0)) if v else (0, 0)

        def size(n):                          # gemma-4-31b-it -> 31: the larger model of a family first
            b = re.search(r"-(\d+)b\b", n)
            return int(b.group(1)) if b else 0

        names.sort(key=lambda n: (version(n), size(n), "preview" not in n), reverse=True)
        if self.family == "gemma":
            names = [n for n in names if size(n) >= 20][:3]
        return names

    def budget_left(self):
        return MAX_CALLS - self.calls

    def ask(self, prompt):
        for model in self.models:
            if model in self.dead:
                continue
            for attempt in (1, 2, 3, 4):
                if self.calls >= MAX_CALLS:
                    raise Budget("the run's ceiling on calls was reached")
                config = {"temperature": 0.1, "maxOutputTokens": 8192}
                if model not in self.plain:
                    config["responseMimeType"] = "application/json"
                body = json.dumps({"contents": [{"parts": [{"text": prompt}]}], "generationConfig": config}).encode()
                since = time.time() - self.last.get(model, 0)
                if since < self.gap(model):
                    time.sleep(self.gap(model) - since)
                self.last[model] = time.time()
                self.calls += 1
                req = urllib.request.Request(
                    "%s/models/%s:generateContent" % (API, model),
                    data=body, headers={"Content-Type": "application/json", "x-goog-api-key": self.key})
                wait = PAUSE_SECONDS
                try:
                    with urllib.request.urlopen(req, timeout=180) as r:
                        ans = json.loads(r.read())
                    cand = (ans.get("candidates") or [{}])[0]
                    reason = str(cand.get("finishReason") or "")
                    parts = (cand.get("content") or {}).get("parts") or []
                    text = "".join(p.get("text", "") for p in parts if isinstance(p, dict) and not p.get("thought"))
                    if reason == "MAX_TOKENS":
                        raise TooLong("the answer was cut at the output limit")
                    if not text.strip():
                        self.note(model, "gave no text:", reason or (ans.get("promptFeedback") or {}).get("blockReason") or "empty")
                        break
                    return parse_json(text), model
                except TooLong:
                    raise
                except urllib.error.HTTPError as e:
                    why = self._why(e)
                    if e.code == 400 and model not in self.plain and re.search(r"json|mime", why, flags=re.I):
                        self.plain.add(model)          # no JSON answer mode on this model: ask again in plain text
                        self.note(model, "has no JSON answer mode; asked in plain text")
                        wait = 1
                        continue
                    if e.code == 429:
                        day = "perday" in why.lower().replace(" ", "").replace("_", "")
                        if attempt <= (3 if self.gap(model) else 1) and not day:
                            d = re.search(r"retry in (\d+)", why)
                            wait = min(70, (int(d.group(1)) if d else 40) + 3)  # the per-minute limit
                            continue
                        self.dead.add(model)
                        self.note(model, "is over its quota:", why[:110])
                        break
                    if e.code >= 500 and attempt < 3:
                        wait = 20
                        continue
                    if e.code in (400, 403, 404):
                        self.dead.add(model)
                    self.note(model, "answered", e.code, why[:110])
                    break
                except ValueError:
                    if attempt == 1:
                        wait = 1
                        continue
                    self.note(model, "gave no usable JSON")
                    break
                except Exception as e:  # noqa: BLE001
                    if attempt < 3:
                        wait = 15
                        continue
                    self.note(model, "failed:", type(e).__name__)
                    break
                finally:
                    time.sleep(wait)
        if all(m in self.dead for m in self.models):
            raise QuotaOver("every free model is over its quota or refused")
        raise RuntimeError("no free model gave a usable answer")


# ---------------------------------------------------------------- the items

def short(v, n):
    return re.sub(r"\s+", " ", str(v if v is not None else "")).strip()[:n]


def pick(v, allowed, default):
    return v if v in allowed else default


def clean(item):
    if not isinstance(item, dict):
        return None
    a, mod = short(item.get("action_en"), 400), short(item.get("modality"), 60).lower()
    if len(a) < 8 or len(mod) < 2:
        return None
    who = pick(item.get("who"), WHO_RANK, "guest_says")
    mins = item.get("minutes")
    goals = item.get("goals") if isinstance(item.get("goals"), list) else []
    return {
        "modality": mod,
        "base": short(item.get("base"), 40).lower() or mod,
        "area": pick(item.get("area"), AREAS, "other"),
        "tool": pick(item.get("tool"), ("none", "product", "device", "clinic"), ""),
        "kind": pick(item.get("kind"), ("habit", "treatment", "one_time"), "habit"),
        "direction": pick(item.get("direction"), ("do", "avoid"), "do"),
        "who": who,
        "dave_reaction": short(item.get("dave_reaction"), 20) if who.startswith("guest") else "",
        "speaker": short(item.get("speaker"), 60),
        "quote": short(item.get("quote"), 140),
        "dose": short(item.get("dose"), 80),
        "frequency": short(item.get("frequency"), 80),
        "timing": short(item.get("timing"), 80),
        "duration": short(item.get("duration"), 80),
        "product": short(item.get("product"), 80),
        "form": short(item.get("form"), 60),
        "payment": pick(item.get("payment"), ("none", "one_time", "recurring", "per_session"), ""),
        "price": short(item.get("price"), 40),
        "tie": pick(item.get("tie"), ("own", "sponsor", "none"), "none"),
        "action_en": a,
        "action_he": short(item.get("action_he"), 400),
        "benefit_en": short(item.get("benefit_en"), 200),
        "goals": [g for g in goals if g in GOALS][:4],
        "principle_en": short(item.get("principle_en"), 160),
        "cost": pick(item.get("cost"), ("free", "low", "product", "device", "clinic"), ""),
        "where": pick(item.get("where"), ("anywhere", "home", "outdoors", "clinic"), ""),
        "space": pick(item.get("space"), ("none", "small", "large"), ""),
        "effect": pick(item.get("effect"), ("immediate", "weeks", "long_term"), ""),
        "anchor": pick(item.get("anchor"), ("brushing_teeth", "meditation", "morning", "walk", "sleep", "meal",
                                            "workout", "shower", "none"), ""),
        "minutes": mins if isinstance(mins, (int, float)) and not isinstance(mins, bool) else None,
        "caution": bool(item.get("caution")),
        "ts": short(item.get("ts"), 8),
    }


def clean_principle(p):
    if not isinstance(p, dict):
        return None
    s = short(p.get("principle_en"), 300)
    if len(s) < 12:
        return None
    ex = p.get("examples") if isinstance(p.get("examples"), list) else []
    return {"who": pick(p.get("who"), ("dave", "guest"), "guest"), "principle_en": s,
            "examples": [short(x, 60).lower() for x in ex][:8]}


def norm(s):
    return re.sub(r"[^a-z0-9 ]", "", s.lower())


def detail(it):
    return sum(1 for k in ("dose", "frequency", "timing", "duration", "product") if it[k])


def merge(items):
    """Overlapping parts repeat items: keep one, the Dave version first, then the one with more protocol."""
    kept = []
    for it in items:
        twin = None
        for k in kept:
            r = difflib.SequenceMatcher(None, norm(it["action_en"]), norm(k["action_en"])).ratio()
            same = it["modality"] == k["modality"] and it["direction"] == k["direction"]
            if r > 0.82 or (same and r > 0.6 and (it["dose"], it["timing"]) == (k["dose"], k["timing"])):
                twin = k
                break
        if twin is None:
            kept.append(it)
        elif (not it.get("verified"), WHO_RANK[it["who"]], -detail(it)) < (not twin.get("verified"), WHO_RANK[twin["who"]], -detail(twin)):
            kept[kept.index(twin)] = it
    return kept


def merge_principles(ps):
    kept = []
    for p in ps:
        if not any(difflib.SequenceMatcher(None, norm(p["principle_en"]), norm(k["principle_en"])).ratio() > 0.75 for k in kept):
            kept.append(p)
    return kept


def spelled(name):
    """A name without its spelling noise: 'Blue-Blocking Glasses' and 'blue blocking glass' are one."""
    return frozenset(t[:-1] if len(t) > 3 and t.endswith("s") else t for t in re.findall(r"[a-z0-9]+", name.lower()))


def canon(items, names):
    """The same thing always carries the same spelling of its name and of its family. Nothing else is merged:
    different things, and a thing and its family, stay apart. names: {name: area}, kept in the open."""
    by_spelling = {spelled(k): k for k in names}
    families = {}
    for it in items:
        raw = it["modality"]
        it["modality_raw"] = raw
        key = spelled(raw)
        if key in by_spelling:
            it["modality"] = by_spelling[key]
        else:
            names[raw] = it["area"]
            by_spelling[key] = raw
        it["base"] = families.setdefault(spelled(it["base"]), it["base"])
    return items


FIRST_PERSON = re.compile(r"\b(?:i|i'm|i've|i'd|i'll|my|me|mine|we|our)\b", re.I)
LINE = re.compile(r"^(?:\[(\d{1,2}:\d{2}(?::\d{2})?)\] )?(DAVE|GUEST(?: \([^)]*\))?|OTHER): (.*)$")
BARE = re.compile(r"^(?:\[(\d{1,2}:\d{2}(?::\d{2})?)\] )?()(.*)$")


def flat(text):
    return re.sub(r"[^a-z0-9]+", " ", text.lower()).strip()


def find_line(quote, lines):
    """The line that holds the quote: word for word, or with most of it in one run."""
    q = flat(quote)
    if len(q) < 8:
        return None
    for ln in lines:
        if q in ln[3]:
            return ln
    words = {w for w in q.split() if len(w) > 3}
    best, size = None, 0
    for ln in lines:
        if words and sum(1 for w in words if w in ln[3]) * 2 < len(words):
            continue
        m = difflib.SequenceMatcher(None, q, ln[3], autojunk=False).find_longest_match(0, len(q), 0, len(ln[3]))
        if m.size > size:
            best, size = ln, m.size
    return best if size >= max(12, 0.6 * len(q)) else None


ADDRESSEE = re.compile(r"\byou(?:'re| are| were| was| did| do| use| used| take| took| wear| wore| have(?! to)|'ve got|'ve been| always| still)\b", re.I)
ASKING = re.compile(r"^(?:(?:but|and|so|well|okay|ok|now|um|uh|like|i mean|you know)[, ]+)*(?:have|has|had|do|does|did|is|are|was|were|what|why|how|who"
                    r"|which|when|where|can|could|would|should|will|isn't|aren't|don't|doesn't|remember|ever)\b", re.I)


def only_asked(sentence):
    """A bare question ("have you heard of X?"). A long statement that ends in ", right?" is not one."""
    sent = sentence.strip().rstrip('"\u201d')
    return sent.endswith("?") and (len(sent.split()) <= 6 or bool(ASKING.match(sent)))


def sentence_of(quote, body):
    """The sentence of the line that holds the quote."""
    q = flat(quote)
    best, size = "", 0
    for sent in re.split(r"(?<=[.?!])\s+", body):
        f = flat(sent)
        m = difflib.SequenceMatcher(None, q, f, autojunk=False).find_longest_match(0, len(q), 0, len(f))
        if m.size > size:
            best, size = sent, m.size
    return best


def anchor(items, part, labelled, second):
    """Finds each item's quote in the text. The line it stands in says who spoke: that beats the model's word.
    "I do" makes the speaker the doer; "you do", said to the other, makes the other one the doer; neither makes it
    advice. An added item with no proof, a thing said in an advertisement, and a thing only asked about are not kept."""
    lines = []
    for raw in part.split("\n"):
        m = (LINE if labelled else BARE).match(raw)
        if m and m.group(3).strip():
            lines.append((m.group(1) or "", (m.group(2) or "").split(" ")[0], m.group(3), flat(m.group(3))))
        elif labelled and lines and raw.strip():   # a paragraph that runs over several lines: the same speaker goes on
            ts, who, body, _ = lines[-1]
            lines[-1] = (ts, who, body + " " + raw.strip(), flat(body + " " + raw))
    kept = []
    for it in items:
        ln = find_line(it.get("quote", ""), lines)
        it["verified"] = bool(ln)
        if not ln:
            if not second:
                kept.append(it)
            continue
        if ln[0]:
            it["ts"] = ln[0][:8]
        keys = {w[:3] for w in re.findall(r"[a-z0-9]{3,}", " ".join((it["modality"], it.get("base", ""), it["product"])).lower())}
        it["names_it"] = any(k in ln[3] for k in keys)    # the line of the proof names the thing itself
        if labelled:
            if ln[1] == "OTHER":
                continue
            sent = sentence_of(it["quote"], ln[2])
            does = it["who"].endswith(("_does", "_did"))
            if only_asked(sent) and not does:
                continue
            side = "dave" if ln[1] == "DAVE" else "guest"
            was = it["who"]
            if does:
                if FIRST_PERSON.search(it["quote"] + " " + sent):
                    it["who"] = side + ("_did" if was == "dave_did" and side == "dave" else "_does")
                elif ADDRESSEE.search(it["quote"]):       # "you were wearing them before anybody": the other one is the doer
                    other = "guest" if side == "dave" else "dave"
                    it["who"] = other + "_does"
                else:
                    it["who"] = side + "_says"
            else:
                it["who"] = side + "_says"
            if it["who"] != was:
                it["who_model"] = was
            if it["who"].startswith("dave"):
                it["dave_reaction"] = ""
        kept.append(it)
    return kept


def extract(llm, title, text, sn, labelled=True):
    """Every part of one episode. Returns items, principles, the models used, parts that gave nothing, parts."""
    parts = chunks(text)
    queue = [(i + 1, p) for i, p in enumerate(parts)]
    items, principles, used, bad = [], [], set(), 0
    while queue:
        i, part = queue.pop(0)
        try:
            ans, model = llm.ask(PROMPT % {"areas": ", ".join(AREAS), "goals": ", ".join(GOALS), "title": title,
                                           "voices": VOICES[labelled], "unclear": UNCLEAR[labelled],
                                           "part": i, "parts": len(parts), "text": part})
        except TooLong:
            lines = part.split("\n")
            if len(part) > 3000 and len(lines) > 3:
                h = len(lines) // 2
                queue[:0] = [(i, "\n".join(lines[:h]) + "\n"), (i, "\n".join(lines[h:]))]
            elif len(part) > 3000:                     # one very long paragraph: cut it at a sentence end, same speaker on both halves
                big = max(lines, key=len)
                m = (LINE if labelled else BARE).match(big)
                head = big[:m.start(3)] if m else ""
                sents = re.split(r"(?<=[.?!])\s+", big[len(head):])
                h = max(1, len(sents) // 2)
                a, b = head + " ".join(sents[:h]), head + " ".join(sents[h:])
                k = lines.index(big)
                queue[:0] = [(i, "\n".join(lines[:k] + [a]) + "\n"), (i, "\n".join([b] + lines[k + 1:]))] if len(sents) > 1 else []
                if len(sents) < 2:
                    bad += 1
                    llm.note(sn, "part", i, "is one sentence too long for the model")
            else:
                bad += 1
                llm.note(sn, "part", i, "is too long for the model even in halves")
            continue
        except (QuotaOver, Budget):
            raise
        except RuntimeError as e:
            bad += 1
            llm.note(sn, "part", i, "not done:", e)
            continue
        used.add(model)
        if isinstance(ans, dict):
            got = ans.get("items") if isinstance(ans.get("items"), list) else []
            big = ans.get("principles") if isinstance(ans.get("principles"), list) else []
            first = anchor([c for c in (clean(x) for x in got) if c], part, labelled, False)
            items += first
            principles += [c for c in (clean_principle(x) for x in big) if c]
            if llm.budget_left() > 3:
                found = "\n".join("- %s: %s" % (c["modality"], c["action_en"][:90]) for c in first) or "(nothing)"
                try:
                    more, model2 = llm.ask(SECOND_PROMPT % {"areas": ", ".join(AREAS), "goals": ", ".join(GOALS),
                                                            "voices": VOICES[labelled], "unclear": UNCLEAR[labelled],
                                                            "found": found, "title": title, "part": i,
                                                            "parts": len(parts), "text": part})
                    extra = more.get("items") if isinstance(more, dict) and isinstance(more.get("items"), list) else []
                    add = anchor([c for c in (clean(x) for x in extra) if c], part, labelled, True)
                    for c in add:
                        c["second_look"] = True
                    items += add
                    used.add(model2)
                except (QuotaOver, Budget):
                    raise
                except RuntimeError as e:  # TooLong too: the first reading of this part stands
                    llm.note(sn, "part", i, "second look not done:", type(e).__name__)
    return merge(items), merge_principles(principles), used, bad, len(parts)


def seal(name, obj):
    """Encrypt for the owner's assistant: an AES key per file, wrapped with the RSA public key."""
    DATA.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        plain, key, pub = Path(tmp) / "p.json", Path(tmp) / "k.txt", Path(tmp) / "pub.pem"
        plain.write_text(json.dumps(obj, ensure_ascii=False))
        pub.write_text(PUBLIC_KEY_PEM.strip() + "\n")
        key.write_text(subprocess.run(["openssl", "rand", "-hex", "32"], check=True,
                                      capture_output=True, text=True).stdout.strip())
        subprocess.run(["openssl", "enc", "-aes-256-cbc", "-pbkdf2", "-salt", "-in", str(plain),
                        "-out", str(DATA / (name + ".json.enc")), "-pass", "file:" + str(key)], check=True)
        subprocess.run(["openssl", "pkeyutl", "-encrypt", "-pubin", "-inkey", str(pub),
                        "-pkeyopt", "rsa_padding_mode:oaep", "-in", str(key),
                        "-out", str(DATA / (name + ".key.enc"))], check=True)


def publish(note):
    """Inside GitHub Actions: push what is ready now. A failure here is harmless; the job saves again at its end."""
    if os.environ.get("GITHUB_ACTIONS") != "true":
        return
    try:
        subprocess.run(["git", "add", "state.json", "modalities.json", "data"], cwd=HERE, check=True, capture_output=True)
        if subprocess.run(["git", "diff", "--cached", "--quiet"], cwd=HERE).returncode == 0:
            return
        subprocess.run(["git", "-c", "user.name=human-upgrade-bot", "-c", "user.email=actions@users.noreply.github.com",
                        "commit", "-q", "-m", note], cwd=HERE, check=True, capture_output=True)
        subprocess.run(["git", "push", "-q"], cwd=HERE, check=True, capture_output=True, timeout=120)
    except Exception as e:  # noqa: BLE001
        log("  saving along the way did not work:", type(e).__name__)


def main():
    state = load_state()
    saved = read_json(NAMES_FILE, {})
    names = (saved.get("names") or {}) if saved.get("schema") == SCHEMA else {}
    errors = []
    run = {"at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ"), "event": os.environ.get("GITHUB_EVENT_NAME", ""),
           "episodes": [], "calls": 0, "note": "", "errors": errors}
    llm = None
    try:
        key = (os.environ.get("GEMINI_API_KEY") or "").strip()
        if not key:
            run["note"] = "no GEMINI_API_KEY"
            return
        eps = all_episodes(errors)
        if not eps:
            run["note"] = "no list of episodes: the index is missing and the site's sitemaps were not read"
            return
        state["episodes_known"] = len(eps)
        llm = Gemini(key, errors)
        if not llm.models:
            run["note"] = "no free flash-lite model could be used with this key"
            return
        run["models"] = llm.models[:6]
        began = time.time()
        for sn in choose(eps, state):
            ep = eps[sn]
            if time.time() - began > MAX_MINUTES * 60:
                run["note"] = "stopped: the ceiling on minutes for this run"
                break
            if llm.budget_left() < 18:
                run["note"] = "stopped: the ceiling on calls for this run"
                break
            try:
                paras = read_episode(ep)
            except Exception as e:  # noqa: BLE001
                state["failed"][sn] = state["failed"].get(sn, 0) + 1
                llm.note(sn, "page or transcript not read:", type(e).__name__, getattr(e, "code", ""))
                continue
            state["links"][sn] = ep.get("link") or ""
            owner, share = file_owner(sn, eps, state["links"])
            for k in share:
                if k != owner:                # this page links another episode's transcript: what was read from it is not its own
                    state["no_transcript"][k] = "the page links the transcript file of %s" % (owner or "another episode")
                    if state["done"].pop(k, None) is not None or k == sn:
                        log(k, "set aside:", state["no_transcript"][k])
                    for f in DATA.glob("ep_%s.*" % k):
                        f.unlink()
            if owner != sn:
                save_state(state)
                continue
            if not paras or sum(len(b) for _, _, b in paras) < 3000:
                state["no_transcript"][sn] = ep.get("date", "")
                log(sn, "has no transcript")
                continue
            title = ep.get("title") or ep["url"]
            try:
                who, how = name_speakers(llm, title, paras)
                text = render(paras, who)
                items, principles, used, bad, nparts = extract(llm, title, text, sn, labelled=bool(who))
                if not bad:
                    items = canon(items, names)
            except QuotaOver:
                run["note"] = "stopped: the free models are over their quota; the rest waits for the next run"
                break
            except Budget:
                run["note"] = "stopped: the ceiling on calls for this run"
                break
            if bad:
                state["failed"][sn] = state["failed"].get(sn, 0) + 1
                llm.note(sn, "left for another run:", bad, "of", nparts, "parts gave nothing")
                continue
            seal("ep_" + sn, {"schema": SCHEMA, "episode": sn, "source": ep.get("src", ""), "date": ep.get("date", ""), "title": title,
                              "url": ep["url"], "read_at": run["at"], "chars": len(text), "parts": nparts,
                              "speakers": who, "speakers_how": how, "models": sorted(used),
                              "items": items, "principles": principles})
            state["done"][sn] = {"schema": SCHEMA, "date": ep.get("date", ""), "items": len(items), "parts": nparts,
                                 "dave": sum(1 for x in items if x["who"].startswith("dave")),
                                 "principles": len(principles), "second_look": sum(1 for x in items if x.get("second_look")),
                                 "proven": sum(1 for x in items if x.get("verified")),
                                 "who_fixed": sum(1 for x in items if x.get("who_model")),
                                 "speakers_how": how, "read_at": run["at"], "redo": REDO.get(sn, 0)}
            state["failed"].pop(sn, None)
            run["episodes"].append(sn)
            log(sn, "done:", len(items), "items,", len(principles), "principles,", nparts, "parts")
            NAMES_FILE.write_text(json.dumps({"schema": SCHEMA, "names": dict(sorted(names.items()))}, indent=1, ensure_ascii=False) + "\n")
            save_state(state)
            if len(run["episodes"]) % 3 == 0:
                publish("read: %s (%d episodes so far)" % (run["at"][:10], len(run["episodes"])))
    finally:
        run["calls"] = llm.calls if llm else 0
        state["runs"] = (state.get("runs") or [])[-29:] + [run]
        save_state(state)
        log("run:", json.dumps(run))


# ---------------------------------------------------------------- the probe (27 Dec 2026)
# Runs once, when this file is uploaded. It answers three questions before anything is built on them:
#   1. what the podcast's own feed lists: every episode and where its audio is;
#   2. what the free transcription model returns for an episode's audio, with a label for each speaker;
#   3. how a second free family of models (Gemma) reads two episodes that were also read by hand.
# It changes nothing in the results. The feed list is saved as plain titles and addresses; the rest is sealed.

FEED = "https://rss.art19.com/human-upgrade"
PROBE_EPISODES = ["1463", "1464"]


def feed_items():
    """Every episode the feed lists: title, date, the feed's own number, length, and the address of the audio file."""
    import xml.etree.ElementTree as ET
    from email.utils import parsedate_to_datetime
    root = ET.fromstring(http_get(FEED, timeout=240))
    it = "{http://www.itunes.com/dtds/podcast-1.0.dtd}"
    out = []
    for item in root.iter("item"):
        enc = item.find("enclosure")
        try:
            date = parsedate_to_datetime(item.findtext("pubDate") or "").astimezone(timezone.utc).strftime("%Y-%m-%d")
        except Exception:  # noqa: BLE001
            date = ""
        out.append({"title": short(item.findtext("title"), 300), "date": date,
                    "n": short(item.findtext(it + "episode"), 12), "type": short(item.findtext(it + "episodeType"), 12),
                    "dur": short(item.findtext(it + "duration"), 12), "guid": short(item.findtext("guid"), 120),
                    "mp3": short(enc.get("url") if enc is not None else "", 600)})
    return out


def plain_title(s):
    return re.sub(r"[^a-z0-9]+", " ", re.sub(r"\s*[:|#-]\s*\d{2,4}\s*$", "", s or "").lower()).strip()


def match_feed(ep, feed):
    """The feed's entry for one page of the site, by title; the date decides between two that are close."""
    want, best, score = plain_title(ep.get("title")), None, 0.0
    for f in feed:
        r = difflib.SequenceMatcher(None, want, plain_title(f["title"])).ratio()
        if ep.get("date") and f["date"]:
            try:
                apart = abs((datetime.strptime(ep["date"][:10], "%Y-%m-%d") - datetime.strptime(f["date"], "%Y-%m-%d")).days)
                r += 0.15 if apart <= 4 else 0.0
            except ValueError:
                pass
        if r > score:
            best, score = f, r
    return (best if score >= 0.6 else None), round(score, 2)


def download(url, path, limit=500_000_000):
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    n = 0
    with urllib.request.urlopen(req, timeout=180) as r, open(path, "wb") as f:
        while True:
            b = r.read(1 << 20)
            if not b:
                break
            n += len(b)
            if n > limit:
                raise RuntimeError("the audio file is too large")
            f.write(b)
    return n


def ffmpeg_exe():
    exe = shutil.which("ffmpeg")
    if exe:
        return exe
    try:
        import imageio_ffmpeg
    except ImportError:
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "imageio-ffmpeg"], check=True, capture_output=True, timeout=300)
        import imageio_ffmpeg
    return imageio_ffmpeg.get_ffmpeg_exe()


def cut(exe, src, start, seconds, out):
    """One piece of the audio as a small mono file: speech needs no more, and it fits in one request."""
    subprocess.run([exe, "-nostdin", "-loglevel", "error", "-y", "-ss", str(start), "-t", str(seconds), "-i", str(src),
                    "-ac", "1", "-ar", "16000", "-b:a", "32k", "-f", "mp3", str(out)], check=True, capture_output=True, timeout=900)
    return Path(out).stat().st_size


def call(url, key, body=None, headers=None, data=None, timeout=900, method=None):
    """One request to the model service. Returns (status, answer as JSON or None, the service's short reason, headers)."""
    h = {"x-goog-api-key": key}
    if body is not None:
        h["Content-Type"] = "application/json"
        data = json.dumps(body).encode()
    h.update(headers or {})
    req = urllib.request.Request(url, data=data, headers=h, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read()
            try:
                ans = json.loads(raw) if raw else {}
            except ValueError:
                ans = {"not_json": raw[:300].decode("utf-8", "replace")}
            return r.status, ans, "", dict(r.headers)
    except urllib.error.HTTPError as e:
        return e.code, None, Gemini._why(e), {}
    except Exception as e:  # noqa: BLE001
        return 0, None, type(e).__name__, {}


def upload_file(key, path, mime):
    """The service's file store, for when a request may not carry the audio itself. Returns the file's address or ''."""
    size = Path(path).stat().st_size
    code, _, why, heads = call(API.replace("/v1beta", "/upload/v1beta") + "/files", key, body={"file": {"display_name": "probe"}},
                               headers={"X-Goog-Upload-Protocol": "resumable", "X-Goog-Upload-Command": "start",
                                        "X-Goog-Upload-Header-Content-Length": str(size), "X-Goog-Upload-Header-Content-Type": mime})
    to = next((v for k, v in heads.items() if k.lower() == "x-goog-upload-url"), "")
    if not to:
        return "", "start answered %s %s" % (code, why[:120])
    code, ans, why, _ = call(to, key, data=Path(path).read_bytes(),
                             headers={"Content-Length": str(size), "X-Goog-Upload-Offset": "0", "X-Goog-Upload-Command": "upload, finalize"})
    info = (ans or {}).get("file") or {}
    if not info.get("uri"):
        return "", "upload answered %s %s" % (code, why[:120])
    for _ in range(30):                                   # the file is usable once the service says ACTIVE
        if info.get("state") in (None, "ACTIVE"):
            break
        time.sleep(4)
        code, ans, why, _ = call("%s/%s" % (API, info.get("name")), key)
        info = ans or info
    return info.get("uri", ""), "state %s" % info.get("state")


def transcribe_try(key, model, path, how, tries):
    """One way of asking for a transcript. Appends what happened to `tries`; returns the raw answer or None."""
    audio = {"inlineData": {"mimeType": "audio/mp3", "data": base64.b64encode(Path(path).read_bytes()).decode()}}
    config = {"diarization": True}
    if "en" in how:
        config["languageCodes"] = ["en-US"]
    if "words" in how:
        config["wordTimestamp"] = True
    if "bare" in how:
        config = None
    if "file" in how:
        uri, said = upload_file(key, path, "audio/mp3")
        if not uri:
            tries.append({"how": how, "model": model, "code": 0, "why": "file store: " + said})
            return None
        audio = {"fileData": {"fileUri": uri, "mimeType": "audio/mp3"}}
    body = {"contents": [{"parts": [audio]}]}
    if config is not None:
        body["generationConfig"] = {"audioTranscriptionConfig": config}
    began = time.time()
    code, ans, why, _ = call("%s/models/%s:generateContent" % (API, model), key, body=body)
    tries.append({"how": how, "model": model, "code": code, "why": why[:300], "seconds": round(time.time() - began)})
    time.sleep(8)
    return ans if code == 200 else None


def probe_audio(key, eps, feed, models, out, errors):
    sn = PROBE_EPISODES[0]
    ep = eps.get(sn) or {}
    if "title" not in ep and ep.get("url"):
        try:
            read_episode(ep)
        except Exception as e:  # noqa: BLE001
            errors.append("page of %s not read: %s" % (sn, type(e).__name__))
    item, score = match_feed(ep, feed)
    out["episode"], out["site_title"], out["match"] = sn, ep.get("title", ""), score
    if not item or not item.get("mp3"):
        item = next((f for f in feed if f.get("mp3")), None)       # no match: the newest episode still shows the answer's shape
        out["note"] = "no feed entry matched the page; the newest episode was used"
    if not item:
        errors.append("the feed has no audio address")
        return
    out["feed_title"], out["feed_date"], out["feed_n"], out["dur"] = item["title"], item["date"], item["n"], item["dur"]
    out["host"] = re.sub(r"^https?://([^/]+)/.*$", r"\1", item["mp3"])
    scribes = sorted((m for m in models if "transcribe" in m["name"] and "live" not in m["name"] and "generateContent" in m["methods"]),
                     key=lambda m: ("3.5" in m["name"], m["name"]))
    out["scribes"] = [m["name"] for m in scribes]
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "episode.mp3"
        began = time.time()
        out["bytes"] = download(item["mp3"], src)
        out["download_seconds"] = round(time.time() - began)
        exe = ffmpeg_exe()
        pieces = {"p0": (0, 1440), "p1": (1410, 1440), "short": (300, 180), "ten": (600, 600)}
        for name, (start, seconds) in pieces.items():
            out["piece_" + name] = {"start": start, "seconds": seconds, "bytes": cut(exe, src, start, seconds, Path(tmp) / (name + ".mp3"))}
        path = lambda name: Path(tmp) / (name + ".mp3")
        if scribes:
            first = scribes[0]["name"]
            ways = ["inline en", "inline", "file en", "inline bare"]
            good = None
            tries = out.setdefault("tries", [])
            for how in ways:                               # the short piece first: it shows which way of asking is accepted
                ans = transcribe_try(key, first, path("short"), how, tries)
                if ans is not None:
                    good, out["short"] = how, ans
                    break
            out["way"] = good
            if good:
                out["short_words"] = transcribe_try(key, first, path("short"), good + " words", tries)
                for name in ("p0", "p1"):
                    out[name] = transcribe_try(key, first, path(name), good, tries)
                if len(scribes) > 1:                       # the older transcription model: is its answer the same, is its quota separate
                    out["short_other"] = transcribe_try(key, scribes[-1]["name"], path("short"), good, tries)
        else:
            errors.append("no transcription model is listed for this key")
        lite = next((m["name"] for m in models if "flash-lite" in m["name"] and "generateContent" in m["methods"]
                     and not any(w in m["name"] for w in ("tts", "image", "live", "audio", "transcribe"))), None)
        if lite:                                           # the general model on the same ten minutes, to compare
            ask = ('Transcribe this audio word for word, in English. Two or more people speak. Return JSON only: '
                   '{"segments": [{"speaker": "A" or "B" or "C", "text": "..."}]} with one segment per turn of speech. '
                   'Use the same letter for the same voice throughout. Do not summarise and do not leave anything out.')
            body = {"contents": [{"parts": [{"inlineData": {"mimeType": "audio/mp3", "data": base64.b64encode(path("ten").read_bytes()).decode()}},
                                            {"text": ask}]}],
                    "generationConfig": {"temperature": 0, "maxOutputTokens": 8192, "responseMimeType": "application/json"}}
            began = time.time()
            code, ans, why, _ = call("%s/models/%s:generateContent" % (API, lite), key, body=body)
            out["lite"] = {"model": lite, "code": code, "why": why[:300], "seconds": round(time.time() - began), "answer": ans}


def probe_gemma(key, eps, errors, run):
    llm = Gemini(key, errors, family="gemma")
    run["gemma_models"] = llm.models
    if not llm.models:
        errors.append("no Gemma model is listed for this key")
        return
    for sn in PROBE_EPISODES:
        ep = eps.get(sn)
        if not ep:
            continue
        began, before = time.time(), llm.calls
        try:
            paras = read_episode(ep)
            title = ep.get("title") or ep["url"]
            who, how = name_speakers(llm, title, paras)
            text = render(paras, who)
            items, principles, used, bad, nparts = extract(llm, title, text, sn, labelled=bool(who))
        except Exception as e:  # noqa: BLE001
            errors.append("gemma on %s stopped: %s %s" % (sn, type(e).__name__, str(e)[:120]))
            continue
        seal("probe_gemma_" + sn, {"schema": SCHEMA, "episode": sn, "title": title, "date": ep.get("date", ""), "url": ep["url"],
                                   "speakers": who, "speakers_how": how, "models": sorted(used), "parts": nparts, "bad": bad,
                                   "calls": llm.calls - before, "seconds": round(time.time() - began), "plain": sorted(llm.plain),
                                   "items": items, "principles": principles})
        log("probe gemma", sn, ":", len(items), "items,", nparts, "parts,", llm.calls - before, "calls,", round(time.time() - began), "s")
    run["calls"] = run.get("calls", 0) + llm.calls


def probe_main():
    state = load_state()
    errors = []
    run = {"at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ"), "event": "push", "episodes": [], "calls": 0,
           "note": "probe: feed, audio, gemma", "errors": errors}
    try:
        key = (os.environ.get("GEMINI_API_KEY") or "").strip()
        if not key:
            run["note"] = "no GEMINI_API_KEY"
            return
        DATA.mkdir(exist_ok=True)
        eps = all_episodes(errors)
        feed = []
        try:
            feed = feed_items()
            (DATA / "feed.json").write_text(json.dumps({"read_at": run["at"], "items": feed}, ensure_ascii=False, indent=0) + "\n")
            log("feed:", len(feed), "entries;", sum(1 for f in feed if f["mp3"]), "with audio")
        except Exception as e:  # noqa: BLE001
            errors.append("feed not read: %s %s" % (type(e).__name__, getattr(e, "code", "")))
        code, ans, why, _ = call("%s/models?pageSize=200" % API, key)
        models = [{"name": m.get("name", "").split("/")[-1], "methods": m.get("supportedGenerationMethods", []),
                   "in": m.get("inputTokenLimit"), "out": m.get("outputTokenLimit")} for m in (ans or {}).get("models", [])]
        if not models:
            errors.append("the list of models answered %s %s" % (code, why[:120]))
        out = {"at": run["at"], "models": models, "feed_count": len(feed)}
        try:
            if feed:
                probe_audio(key, eps, feed, models, out, errors)
        except Exception as e:  # noqa: BLE001
            errors.append("audio probe stopped: %s %s" % (type(e).__name__, str(e)[:160]))
        out["errors"] = list(errors)
        seal("probe_audio", out)
        log("probe audio: way =", out.get("way"), "; tries =", json.dumps([[t["how"], t["model"], t["code"], t.get("seconds")] for t in out.get("tries", [])]))
        publish("probe: feed and audio")
        try:
            probe_gemma(key, eps, errors, run)
        except Exception as e:  # noqa: BLE001
            errors.append("gemma probe stopped: %s %s" % (type(e).__name__, str(e)[:160]))
    finally:
        del errors[40:]
        state["runs"] = (state.get("runs") or [])[-29:] + [run]
        save_state(state)
        log("run:", json.dumps(run))


if __name__ == "__main__":
    sys.exit(probe_main() if PROBE else main())
