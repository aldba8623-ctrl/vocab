# -*- coding: utf-8 -*-
# مفكرة الكلمات الإنجليزية V3.3 + PWA
# Flask + SQLite - Termux / Pydroid Android

import csv
import io
import json
import math
import os
import re
import secrets
import shutil
import sqlite3
import subprocess
import urllib.parse
import urllib.request
from contextlib import closing
from datetime import date, datetime, timedelta
from pathlib import Path

from flask import (
    Flask,
    Response,
    redirect,
    render_template_string,
    request,
    session,
    url_for,
)
from flask_wtf import CSRFProtect
from flask_wtf.csrf import CSRFError

BASE_DIR = Path(__file__).resolve().parent
DB_PATH = str(BASE_DIR / "vocab_app.db")
BACKUP_DIR = BASE_DIR / "backups"
SECRET_PATH = BASE_DIR / ".vocab_secret"

REQUEST_TIMEOUT = 7
MAX_UPLOAD_SIZE = 2 * 1024 * 1024
MAX_EXTERNAL_RESPONSE = 1024 * 1024
MAX_IMPORT_ITEMS = 5000
MAX_WORD_LENGTH = 200
MAX_FIELD_LENGTH = 2000
MAX_AUTO_BACKUPS = 10
PAGE_SIZE = 50

CATEGORIES = [
    "عام", "السفر", "العمل", "الدراسة", "الطعام",
    "الصحة", "التكنولوجيا", "المحادثات", "الطبيعة"
]

INTERVALS = [1, 3, 7, 14, 30]
ARABIC_RE = re.compile(r"[\u0600-\u06FF]")
ISO_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")

def load_secret_key():
    env_key = os.environ.get("SECRET_KEY")
    if env_key and len(env_key) >= 32:
        return env_key
    try:
        if SECRET_PATH.exists():
            key = SECRET_PATH.read_text(encoding="utf-8").strip()
            if len(key) >= 32:
                return key
        key = secrets.token_urlsafe(48)
        SECRET_PATH.write_text(key, encoding="utf-8")
        try:
            os.chmod(SECRET_PATH, 0o600)
        except OSError:
            pass
        return key
    except OSError as exc:
        raise RuntimeError("تعذر إنشاء ملف المفتاح السري.") from exc

app = Flask(__name__)
app.secret_key = load_secret_key()

app.config.update(
    MAX_CONTENT_LENGTH=MAX_UPLOAD_SIZE,
    MAX_FORM_MEMORY_SIZE=150 * 1024,
    SESSION_COOKIE_HTTPONLY=True,
    SESSION_COOKIE_SAMESITE="Lax",
    WTF_CSRF_TIME_LIMIT=3600,
)

csrf = CSRFProtect(app)

def get_conn():
    conn = sqlite3.connect(DB_PATH, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    conn.execute("PRAGMA busy_timeout = 10000")
    return conn

def create_sqlite_auto_backup(max_keep=MAX_AUTO_BACKUPS):
    if not Path(DB_PATH).exists():
        return None
    try:
        BACKUP_DIR.mkdir(parents=True, exist_ok=True)
        stamp = datetime.now().strftime("%Y-%m-%d_%H%M%S")
        target = BACKUP_DIR / f"vocab_auto_{stamp}.db"
        with closing(get_conn()) as src, closing(sqlite3.connect(str(target), timeout=10)) as dst:
            src.backup(dst)
        backups = sorted(BACKUP_DIR.glob("vocab_auto_*.db"), key=lambda p: p.name, reverse=True)
        for old_file in backups[max_keep:]:
            try:
                old_file.unlink()
            except OSError:
                pass
        return target
    except Exception:
        app.logger.warning("فشل إنشاء نسخة احتياطية لقاعدة البيانات", exc_info=True)
        return None

def init_db():
    with closing(get_conn()) as conn:
        conn.execute("PRAGMA journal_mode = WAL")
        with conn:
            conn.execute("""
                CREATE TABLE IF NOT EXISTS words (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    word TEXT UNIQUE NOT NULL,
                    meaning TEXT DEFAULT '',
                    example TEXT DEFAULT '',
                    ar_meaning TEXT DEFAULT '',
                    ar_example TEXT DEFAULT '',
                    notes TEXT DEFAULT '',
                    mastery INTEGER DEFAULT 0,
                    review_count INTEGER DEFAULT 0,
                    category TEXT DEFAULT 'عام',
                    interval_days INTEGER DEFAULT 0,
                    last_review TEXT DEFAULT '',
                    next_review TEXT DEFAULT ''
                )
            """)
            columns = {row["name"] for row in conn.execute("PRAGMA table_info(words)").fetchall()}
            needed = {
                "meaning": "TEXT DEFAULT ''", "example": "TEXT DEFAULT ''",
                "ar_meaning": "TEXT DEFAULT ''", "ar_example": "TEXT DEFAULT ''",
                "notes": "TEXT DEFAULT ''", "mastery": "INTEGER DEFAULT 0",
                "review_count": "INTEGER DEFAULT 0", "category": "TEXT DEFAULT 'عام'",
                "interval_days": "INTEGER DEFAULT 0", "last_review": "TEXT DEFAULT ''",
                "next_review": "TEXT DEFAULT ''"
            }
            for name, definition in needed.items():
                if name not in columns:
                    conn.execute(f"ALTER TABLE words ADD COLUMN {name} {definition}")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_words_word ON words(word)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_words_review ON words(next_review)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_words_category ON words(category)")
            conn.execute("CREATE INDEX IF NOT EXISTS idx_words_mastery ON words(mastery)")
            conn.execute("""
                UPDATE words SET next_review = ?
                WHERE next_review IS NULL OR next_review = ''
            """, (date.today().isoformat(),))
    create_sqlite_auto_backup()

def contains_arabic(text):
    return bool(ARABIC_RE.search(text or ""))

def normalize_word(value):
    if not isinstance(value, str):
        return ""
    return " ".join(value.strip().lower().split())

def clean_text(value, maximum=MAX_FIELD_LENGTH):
    if not isinstance(value, str):
        return ""
    value = value.strip()
    if len(value) > maximum:
        raise ValueError(f"النص أطول من الحد المسموح ({maximum}).")
    return value

def sanitize_category(value, allow_custom=False):
    raw = (value or "").strip()
    if not raw:
        return "عام"
    if raw in CATEGORIES:
        return raw
    if allow_custom and len(raw) <= 80:
        return raw
    return "عام"

def sanitize_iso_date(value):
    raw = (value or "").strip()
    if not raw or not ISO_DATE_RE.match(raw):
        return ""
    try:
        datetime.strptime(raw, "%Y-%m-%d")
        return raw
    except ValueError:
        return ""

def safe_integer(value, minimum=0, maximum=100000000):
    if isinstance(value, bool):
        return minimum
    try:
        number = int(value)
    except (TypeError, ValueError):
        return minimum
    return max(minimum, min(number, maximum))

def validate_word_data(data, allow_custom_category=False):
    word = normalize_word(data.get("word", ""))
    if not word:
        raise ValueError("اكتب الكلمة أولاً.")
    if len(word) > MAX_WORD_LENGTH:
        raise ValueError("الكلمة طويلة جداً.")
    fields = {
        "meaning": clean_text(data.get("meaning", "")),
        "example": clean_text(data.get("example", "")),
        "ar_meaning": clean_text(data.get("ar_meaning", "")),
        "ar_example": clean_text(data.get("ar_example", "")),
        "notes": clean_text(data.get("notes", "")),
        "category": sanitize_category(data.get("category", "عام"), allow_custom=allow_custom_category),
    }
    return word, fields

def read_external_response(response):
    raw = response.read(MAX_EXTERNAL_RESPONSE + 1)
    if len(raw) > MAX_EXTERNAL_RESPONSE:
        raise ValueError("رد الخدمة الخارجية كبير جداً.")
    return json.loads(raw.decode("utf-8"))

def translate_text(text, langpair="en|ar"):
    clean = (text or "").strip()
    if not clean:
        return ""
    try:
        query = urllib.parse.quote(clean[:500])
        url = f"https://api.mymemory.translated.net/get?q={query}&langpair={urllib.parse.quote(langpair)}"
        req = urllib.request.Request(url, headers={"User-Agent": "VocabApp/3.3"})
        with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as response:
            data = read_external_response(response)
        if data.get("responseStatus") != 200:
            return ""
        translated = ((data.get("responseData") or {}).get("translatedText") or "").strip()
        if not translated or translated.lower() == clean.lower() or "mymemory warning" in translated.lower():
            return ""
        return translated
    except Exception:
        app.logger.warning("فشل الاتصال بخدمة الترجمة", exc_info=True)
        return ""

def translate_en_to_ar(text):
    return translate_text(text, "en|ar")

def translate_ar_to_en(text):
    translated = translate_text(text, "ar|en")
    if not translated or contains_arabic(translated):
        return ""
    return normalize_word(translated)

def fetch_en_dictionary_and_translation(word):
    clean = normalize_word(word)
    result = {"word": clean, "meaning": "", "example": "", "ar_word": "", "ar_meaning": "", "ar_example": "", "error": ""}
    if not clean:
        result["error"] = "اكتب كلمة أو جملة أولاً."
        return result
    if len(clean) > MAX_WORD_LENGTH:
        result["error"] = "النص طويل جداً."
        return result
    try:
        url = "https://api.dictionaryapi.dev/api/v2/entries/en/" + urllib.parse.quote(clean)
        req = urllib.request.Request(url, headers={"User-Agent": "VocabApp/3.3"})
        with urllib.request.urlopen(req, timeout=REQUEST_TIMEOUT) as response:
            payload = read_external_response(response)
        if isinstance(payload, list) and payload:
            meanings = payload[0].get("meanings") or []
            for meaning in meanings:
                definitions = meaning.get("definitions") or []
                for definition in definitions:
                    if not result["meaning"] and definition.get("definition"):
                        result["meaning"] = str(definition["definition"]).strip()[:MAX_FIELD_LENGTH]
                    if not result["example"] and definition.get("example"):
                        result["example"] = str(definition["example"]).strip()[:MAX_FIELD_LENGTH]
                    if result["meaning"] and result["example"]:
                        break
                if result["meaning"] and result["example"]:
                    break
    except Exception:
        app.logger.warning("فشل جلب بيانات القاموس", exc_info=True)

    result["ar_word"] = translate_en_to_ar(clean)
    if result["meaning"]:
        result["ar_meaning"] = translate_en_to_ar(result["meaning"])
    elif result["ar_word"]:
        result["ar_meaning"] = result["ar_word"]
    if result["example"]:
        result["ar_example"] = translate_en_to_ar(result["example"])
    if not any([result["meaning"], result["example"], result["ar_word"]]):
        result["error"] = "تعذر جلب نتيجة Online. تحقق من الإنترنت."
    return result

def fetch_online_data(query):
    clean_raw = (query or "").strip()
    if not clean_raw:
        return {"is_arabic": False, "word": "", "ar_query": "", "meaning": "", "example": "", "ar_word": "", "ar_meaning": "", "ar_example": "", "error": "اكتب كلمة أولاً."}
    if contains_arabic(clean_raw):
        en_word = translate_ar_to_en(clean_raw)
        if not en_word:
            return {"is_arabic": True, "word": "", "ar_query": clean_raw, "meaning": "", "example": "", "ar_word": "", "ar_meaning": "", "ar_example": "", "error": "تعذر ترجمة البحث العربي."}
        data = fetch_en_dictionary_and_translation(en_word)
        data["is_arabic"] = True
        data["ar_query"] = clean_raw
        if not data["ar_word"]:
            data["ar_word"] = clean_raw
        return data
    data = fetch_en_dictionary_and_translation(clean_raw)
    data["is_arabic"] = False
    data["ar_query"] = ""
    return data

def merge_part(old_value, new_value):
    old_value = (old_value or "").strip()
    new_value = (new_value or "").strip()
    if not new_value: return old_value
    if not old_value: return new_value
    parts = [p.strip() for p in old_value.split(" | ") if p.strip()]
    if new_value not in parts: parts.append(new_value)
    return " | ".join(parts)

def save_or_merge_conn(conn, word, meaning="", example="", ar_meaning="", ar_example="", notes="", category="عام", mastery=None, review_count=None, interval_days=None, last_review="", next_review="", is_import=False):
    row = conn.execute("SELECT * FROM words WHERE word = ?", (word,)).fetchone()
    safe_cat = sanitize_category(category, allow_custom=False)
    clean_last = sanitize_iso_date(last_review)
    clean_next = sanitize_iso_date(next_review)
    if mastery is not None: mastery = safe_integer(mastery, 0, 5)
    if review_count is not None: review_count = safe_integer(review_count)
    if interval_days is not None: interval_days = safe_integer(interval_days, 0, 365)

    if row:
        old_mastery = safe_integer(row["mastery"], 0, 5)
        old_count = safe_integer(row["review_count"])
        old_interval = safe_integer(row["interval_days"], 0, 365)
        new_mastery = max(old_mastery, mastery) if mastery is not None else old_mastery
        new_count = max(old_count, review_count) if review_count is not None else old_count
        if is_import:
            new_interval = interval_days if interval_days is not None else old_interval
            new_last = clean_last or (row["last_review"] or "")
            new_next = clean_next or (row["next_review"] or date.today().isoformat())
        else:
            new_interval = old_interval
            new_last = row["last_review"] or ""
            new_next = row["next_review"] or date.today().isoformat()

        conn.execute("""
            UPDATE words SET
                meaning = ?, example = ?, ar_meaning = ?, ar_example = ?, notes = ?,
                category = ?, mastery = ?, review_count = ?, interval_days = ?,
                last_review = ?, next_review = ?
            WHERE id = ?
        """, (
            merge_part(row["meaning"], meaning), merge_part(row["example"], example),
            merge_part(row["ar_meaning"], ar_meaning), merge_part(row["ar_example"], ar_example),
            merge_part(row["notes"], notes), safe_cat if category else (sanitize_category(row["category"]) or "عام"),
            new_mastery, new_count, new_interval, new_last, new_next, row["id"]
        ))
        return "merged"

    initial_next = clean_next or date.today().isoformat()
    initial_interval = interval_days if interval_days is not None else 0
    conn.execute("""
        INSERT INTO words (word, meaning, example, ar_meaning, ar_example, notes, category, mastery, review_count, interval_days, last_review, next_review)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
    """, (word, meaning, example, ar_meaning, ar_example, notes, safe_cat, mastery if mastery is not None else 0, review_count if review_count is not None else 0, initial_interval, clean_last, initial_next))
    return "inserted"

def save_or_merge_word(data):
    word, fields = validate_word_data(data, allow_custom_category=False)
    with closing(get_conn()) as conn:
        with conn:
            save_or_merge_conn(conn, word, **fields)
    return f"تم حفظ الكلمة: {word}"

def get_word_by_id(word_id):
    with closing(get_conn()) as conn:
        return conn.execute("SELECT * FROM words WHERE id = ?", (word_id,)).fetchone()

def update_word_by_id(word_id, data):
    word, fields = validate_word_data(data, allow_custom_category=False)
    with closing(get_conn()) as conn:
        with conn:
            existing = conn.execute("SELECT id FROM words WHERE id = ?", (word_id,)).fetchone()
            if not existing: return None
            duplicate = conn.execute("SELECT id FROM words WHERE word = ? AND id != ?", (word, word_id)).fetchone()
            if duplicate: raise ValueError(f"الكلمة ({word}) موجودة بالفعل.")
            conn.execute("""
                UPDATE words SET word = ?, meaning = ?, example = ?, ar_meaning = ?, ar_example = ?, notes = ?, category = ?
                WHERE id = ?
            """, (word, fields["meaning"], fields["example"], fields["ar_meaning"], fields["ar_example"], fields["notes"], fields["category"], word_id))
    return word

def reset_word_review(word_id):
    today = date.today().isoformat()
    with closing(get_conn()) as conn:
        with conn:
            row = conn.execute("SELECT word FROM words WHERE id = ?", (word_id,)).fetchone()
            if not row: return None
            conn.execute("UPDATE words SET mastery = 0, interval_days = 0, next_review = ? WHERE id = ?", (today, word_id))
    return row["word"]

def escape_like(text):
    return text.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")

def get_offline_lookup_matches(query):
    clean_raw = (query or "").strip()
    if not clean_raw: return []
    with closing(get_conn()) as conn:
        if contains_arabic(clean_raw):
            like = "%" + escape_like(clean_raw.lower()) + "%"
            return conn.execute("""
                SELECT * FROM words WHERE lower(ar_meaning) LIKE ? ESCAPE '\\' OR lower(ar_example) LIKE ? ESCAPE '\\' OR lower(notes) LIKE ? ESCAPE '\\'
                ORDER BY id DESC LIMIT 8
            """, (like, like, like)).fetchall()
        norm = normalize_word(clean_raw)
        if not norm: return []
        return conn.execute("SELECT * FROM words WHERE word = ?", (norm,)).fetchall()

def get_all_words(search_q="", category="", hard_only=False, page=1, page_size=PAGE_SIZE):
    query = (search_q or "").strip().lower()
    category = (category or "").strip()
    page = max(1, page)
    page_size = max(1, min(page_size, 100))
    offset = (page - 1) * page_size
    conditions, params = [], []

    if query:
        like = "%" + escape_like(query) + "%"
        conditions.append("""(lower(word) LIKE ? ESCAPE '\\' OR lower(meaning) LIKE ? ESCAPE '\\' OR lower(ar_meaning) LIKE ? ESCAPE '\\' OR lower(example) LIKE ? ESCAPE '\\' OR lower(ar_example) LIKE ? ESCAPE '\\' OR lower(notes) LIKE ? ESCAPE '\\')""")
        params.extend([like] * 6)
    if category:
        conditions.append("category = ?")
        params.append(category)
    if hard_only:
        conditions.append("mastery <= 1")

    where = " WHERE " + " AND ".join(conditions) if conditions else ""
    with closing(get_conn()) as conn:
        total = conn.execute("SELECT COUNT(*) FROM words" + where, params).fetchone()[0]
        rows = conn.execute("SELECT * FROM words" + where + " ORDER BY id DESC LIMIT ? OFFSET ?", params + [page_size, offset]).fetchall()
    return rows, total

def get_categories():
    return list(CATEGORIES)

def get_quiz_distractors(current_word_id, limit=3):
    with closing(get_conn()) as conn:
        rows = conn.execute("SELECT word FROM words WHERE id != ? AND trim(word) != '' ORDER BY RANDOM() LIMIT ?", (current_word_id, limit)).fetchall()
    return [row["word"] for row in rows if row["word"]]

def pick_due_word(exclude_id=None):
    today = date.today().isoformat()
    with closing(get_conn()) as conn:
        if exclude_id is not None:
            row = conn.execute("SELECT * FROM words WHERE next_review <= ? AND id != ? ORDER BY mastery ASC, next_review ASC, RANDOM() LIMIT 1", (today, exclude_id)).fetchone()
            if row: return row
        return conn.execute("SELECT * FROM words WHERE next_review <= ? ORDER BY mastery ASC, next_review ASC, RANDOM() LIMIT 1", (today,)).fetchone()

def get_review_word(force_next=False):
    today = date.today().isoformat()
    saved_id = session.get("review_word_id")
    with closing(get_conn()) as conn:
        if force_next:
            row = pick_due_word(exclude_id=saved_id)
            if row: session["review_word_id"] = row["id"]
            else: session.pop("review_word_id", None)
            return row
        if saved_id:
            row = conn.execute("SELECT * FROM words WHERE id = ? AND next_review <= ?", (saved_id, today)).fetchone()
            if row: return row
        row = conn.execute("SELECT * FROM words WHERE next_review <= ? ORDER BY mastery ASC, next_review ASC, RANDOM() LIMIT 1", (today,)).fetchone()
        if row: session["review_word_id"] = row["id"]
        else: session.pop("review_word_id", None)
        return row

def clear_review_session_if_matches(word_id):
    if session.get("review_word_id") == word_id:
        session.pop("review_word_id", None)

def update_review_grade(word_id, grade):
    if grade not in ("good", "hard"): return None
    with closing(get_conn()) as conn:
        with conn:
            row = conn.execute("SELECT * FROM words WHERE id = ?", (word_id,)).fetchone()
            if not row: return None
            mastery = safe_integer(row["mastery"], 0, 5)
            count = safe_integer(row["review_count"])
            interval = safe_integer(row["interval_days"], 0, 365)
            if grade == "good":
                mastery = min(5, mastery + 1)
                new_interval = 1 if interval <= 0 else INTERVALS[min(mastery - 1, len(INTERVALS) - 1)]
                label = "إجابة صحيحة"
            else:
                mastery = max(0, mastery - 1)
                new_interval = 1
                label = "تحتاج إلى مراجعة"
            next_date = (date.today() + timedelta(days=new_interval)).isoformat()
            conn.execute("""
                UPDATE words SET mastery = ?, review_count = ?, interval_days = ?, last_review = ?, next_review = ?
                WHERE id = ?
            """, (mastery, count + 1, new_interval, date.today().isoformat(), next_date, word_id))
            clear_review_session_if_matches(word_id)
            return row["word"], label, next_date

def get_termux_status():
    return {"notify": bool(shutil.which("termux-notification")), "tts": bool(shutil.which("termux-tts-speak"))}

def get_auto_backup_files():
    if not BACKUP_DIR.exists(): return []
    return [p.name for p in sorted(BACKUP_DIR.glob("vocab_auto_*.db"), key=lambda x: x.name, reverse=True)]

def get_statistics():
    today = date.today().isoformat()
    with closing(get_conn()) as conn:
        total = conn.execute("SELECT COUNT(*) FROM words").fetchone()[0]
        mastered = conn.execute("SELECT COUNT(*) FROM words WHERE mastery >= 4").fetchone()[0]
        hard_count = conn.execute("SELECT COUNT(*) FROM words WHERE mastery <= 1").fetchone()[0]
        due = conn.execute("SELECT COUNT(*) FROM words WHERE next_review <= ?", (today,)).fetchone()[0]
        reviewed = conn.execute("SELECT COUNT(*) FROM words WHERE review_count > 0").fetchone()[0]
        categories = conn.execute("SELECT category, COUNT(*) AS amount FROM words GROUP BY category ORDER BY amount DESC").fetchall()
    return {"total": total, "mastered": mastered, "hard_count": hard_count, "due": due, "reviewed": reviewed, "categories": categories, "termux": get_termux_status(), "auto_backups": get_auto_backup_files()}

def delete_word_by_id(word_id):
    with closing(get_conn()) as conn:
        with conn:
            row = conn.execute("SELECT word FROM words WHERE id = ?", (word_id,)).fetchone()
            if not row: return None
            conn.execute("DELETE FROM words WHERE id = ?", (word_id,))
            clear_review_session_if_matches(word_id)
            return row["word"]

def send_reminder_notification(item):
    if not item: return "لا توجد كلمات مستحقة للمراجعة."
    title = f"مراجعة كلمة: {item['word']}"
    body = item["ar_meaning"] or item["meaning"] or "راجع هذه الكلمة الآن"
    command = shutil.which("termux-notification")
    if command:
        try:
            result = subprocess.run([command, "-t", title[:200], "-c", body[:500]], capture_output=True, timeout=5, check=False)
            if result.returncode == 0: return "تم إرسال إشعار المراجعة."
        except Exception:
            app.logger.exception("فشل إرسال الإشعار")
    return f"تذكير: {title} — {body}"

EXPORT_FIELDS = ["id", "word", "meaning", "example", "ar_meaning", "ar_example", "notes", "mastery", "review_count", "category", "interval_days", "last_review", "next_review"]

def export_words():
    with closing(get_conn()) as conn:
        rows = conn.execute("SELECT * FROM words ORDER BY id").fetchall()
    return [dict(row) for row in rows]

def export_words_csv_bytes():
    rows = export_words()
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=EXPORT_FIELDS, extrasaction="ignore")
    writer.writeheader()
    for row in rows: writer.writerow(row)
    return buf.getvalue().encode("utf-8-sig")

def parse_backup_records(uploaded_file):
    if not uploaded_file: raise ValueError("اختر ملف JSON أو CSV.")
    filename = (uploaded_file.filename or "").strip()
    lower_name = filename.lower()
    if not (lower_name.endswith(".json") or lower_name.endswith(".csv")):
        raise ValueError("الملف يجب أن يكون بصيغة JSON أو CSV.")
    raw = uploaded_file.read(MAX_UPLOAD_SIZE + 1)
    if len(raw) > MAX_UPLOAD_SIZE: raise ValueError("حجم الملف أكبر من 2 ميجابايت.")
    try: text = raw.decode("utf-8-sig")
    except UnicodeDecodeError: raise ValueError("ترميز الملف يجب أن يكون UTF-8.")
    if lower_name.endswith(".json"):
        try: items = json.loads(text)
        except json.JSONDecodeError: raise ValueError("ملف JSON غير صالح.")
        if not isinstance(items, list): raise ValueError("يجب أن يكون ملف JSON قائمة كلمات.")
        return items
    stream = io.StringIO(text)
    sample = text[:2048]
    try: dialect = csv.Sniffer().sniff(sample, delimiters=",;\t|")
    except csv.Error: dialect = csv.excel
    reader = csv.DictReader(stream, dialect=dialect)
    if not reader.fieldnames: raise ValueError("ملف CSV فارغ.")
    normalized_headers = {(h or "").strip().lower(): h for h in reader.fieldnames}
    if "word" not in normalized_headers: raise ValueError("يجب أن يحتوي ملف CSV على عمود باسم word.")
    items = []
    for row in reader:
        if not isinstance(row, dict): continue
        mapped = {}
        for k, v in row.items():
            if not k: continue
            mapped[k.strip().lower()] = v if v is not None else ""
        items.append(mapped)
    return items

def import_backup_file(uploaded_file):
    items = parse_backup_records(uploaded_file)
    if len(items) > MAX_IMPORT_ITEMS: raise ValueError("عدد الكلمات أكبر من الحد المسموح.")
    create_sqlite_auto_backup()
    imported, skipped = 0, 0
    with closing(get_conn()) as conn:
        with conn:
            for item in items:
                if not isinstance(item, dict): skipped += 1; continue
                try:
                    word, fields = validate_word_data(item, allow_custom_category=False)
                    mastery = safe_integer(item.get("mastery", 0), 0, 5)
                    review_count = safe_integer(item.get("review_count", 0))
                    interval_days = safe_integer(item.get("interval_days", 0), 0, 365)
                    last_review = sanitize_iso_date(item.get("last_review", ""))
                    next_review = sanitize_iso_date(item.get("next_review", ""))
                    save_or_merge_conn(conn, word, mastery=mastery, review_count=review_count, interval_days=interval_days, last_review=last_review, next_review=next_review, is_import=True, **fields)
                    imported += 1
                except (ValueError, TypeError): skipped += 1
    return imported, skipped

@app.errorhandler(413)
def request_too_large(error):
    return redirect(url_for("index", msg="حجم الطلب أكبر من 2 ميجابايت.", tab="add"))

@app.errorhandler(CSRFError)
def handle_csrf_error(error):
    return redirect(url_for("index", msg="انتهت صلاحية رمز الحماية.", tab="lookup"))

@app.after_request
def security_headers(response):
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    response.headers["Cache-Control"] = "no-store"
    return response

# مسارات PWA
@app.route("/manifest.json")
def manifest():
    return Response(json.dumps({
        "name": "مفكرة الكلمات الإنجليزية",
        "short_name": "الكلمات",
        "start_url": "/",
        "display": "standalone",
        "background_color": "#f1f5f9",
        "theme_color": "#2563eb",
        "icons": [{
            "src": "data:image/svg+xml;utf8,<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 100'><text y='.9em' font-size='90'>📚</text></svg>",
            "sizes": "192x192 512x512",
            "type": "image/svg+xml"
        }]
    }), mimetype="application/json")

@app.route("/sw.js")
def service_worker():
    return Response("""
const CACHE_NAME = 'vocab-v3.3';
self.addEventListener('install', e => { self.skipWaiting(); });
self.addEventListener('activate', e => { self.clients.claim(); });
self.addEventListener('fetch', e => {
    if (e.request.method !== 'GET') return;
    e.respondWith(
        fetch(e.request).catch(() => caches.match(e.request))
    );
});
""", mimetype="application/javascript")

HTML = r"""
<!DOCTYPE html>
<html lang="ar" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="csrf-token" content="{{ csrf_token() }}">
<link rel="manifest" href="/manifest.json">
<meta name="theme-color" content="#2563eb">
<title>مفكرة الكلمات الإنجليزية V3.3</title>

<style>
* { box-sizing:border-box; }
body { margin:0; background:#f1f5f9; color:#172033; font-family:Tahoma,Arial,sans-serif; line-height:1.8; }
.container { max-width:850px; margin:auto; padding:12px; }
h1 { text-align:center; font-size:23px; color:#1746a2; }
.card { background:white; border:1px solid #e2e8f0; border-radius:14px; padding:14px; margin-bottom:13px; box-shadow:0 2px 7px #00000008; }
h2 { font-size:18px; margin-top:0; }
input, textarea, select { width:100%; padding:12px; border:1px solid #cbd5e1; border-radius:9px; margin-bottom:9px; font-size:16px; font-family:inherit; background:white; }
textarea { min-height:75px; }
button, .btn { display:inline-block; border:0; border-radius:9px; padding:9px 13px; margin:3px 2px 3px 0; cursor:pointer; text-decoration:none; font-weight:bold; font-size:14px; }
.btn-sm { padding:6px 10px; font-size:13px; }
.primary { background:#2563eb; color:white; }
.success { background:#15803d; color:white; }
.warning { background:#b45309; color:white; }
.danger { background:#b91c1c; color:white; }
.light { background:#e2e8f0; color:#172033; }
.tabs { display:flex; gap:5px; flex-wrap:wrap; margin-bottom:12px; }
.tab-btn { flex:1; min-width:90px; background:#e2e8f0; }
.tab-btn.active { background:#2563eb; color:white; }
.panel { display:none; }
.panel.active { display:block; }
.banner { background:#dcfce7; color:#14532d; border:1px solid #86efac; border-radius:10px; padding:10px; margin-bottom:12px; }
.result, .review { background:#eff6ff; border-right:4px solid #2563eb; border-radius:10px; padding:12px; margin-top:12px; }
.review { background:#fffbeb; border-color:#d97706; }
.word { background:white; border:1px solid #e2e8f0; padding:12px; border-radius:11px; margin-bottom:9px; }
.word-title { color:#1d4ed8; font-weight:bold; font-size:19px; }
.ltr { direction:ltr; text-align:left; unicode-bidi:plaintext; }
.muted { color:#64748b; font-size:13px; }
.note-box { background:#f8fafc; border-right:3px solid #64748b; padding:8px 10px; border-radius:7px; margin:6px 0; font-size:14px; }
.badge { display:inline-block; background:#dbeafe; color:#1e40af; border-radius:20px; padding:2px 8px; font-size:12px; }
.badge-warn { background:#fef3c7; color:#92400e; }
.stat-grid { display:grid; grid-template-columns:repeat(2,1fr); gap:8px; }
.stat { background:#eff6ff; border-radius:10px; padding:12px; text-align:center; }
.stat strong { display:block; font-size:25px; color:#1d4ed8; }
.hidden-answer { display:none; border-top:1px dashed #d97706; margin-top:10px; padding-top:10px; }
.hidden-answer.show { display:block; }
.hide-meanings .meaning-toggleable { display:none; }
.edit-box { display:none; background:#f8fafc; border:1px solid #cbd5e1; border-radius:10px; padding:12px; margin-top:10px; }
.edit-box.open { display:block; }
.pagination { display:flex; justify-content:center; gap:8px; align-items:center; flex-wrap:wrap; margin-top:15px; }
.actions-inline form { display:inline-block; }
.quiz-feedback { padding:9px 12px; border-radius:9px; margin:8px 0; font-weight:bold; }
.quiz-ok { background:#dcfce7; color:#14532d; }
.quiz-no { background:#fee2e2; color:#991b1b; }
.mcq-grid { display:grid; grid-template-columns:1fr; gap:8px; margin:10px 0; }
.mcq-btn { width:100%; text-align:left; direction:ltr; background:#e2e8f0; color:#172033; }
.tts-status { margin-top:6px; font-size:12px; color:#b45309; min-height:18px; }
@media(max-width:420px) { .tab-btn { min-width:70px; font-size:12px; } }
</style>
</head>

<body>
<div class="container">

<h1>📚 مفكرة الكلمات الإنجليزية V3.3</h1>

{% if msg %}
<div class="banner">{{ msg }}</div>
{% endif %}

<div class="tabs">
<button class="tab-btn {{ 'active' if tab=='lookup' else '' }}" onclick="switchTab('lookup',this)">بحث</button>
<button class="tab-btn {{ 'active' if tab=='review' else '' }}" onclick="switchTab('review',this)">مراجعة</button>
<button class="tab-btn {{ 'active' if tab=='stats' else '' }}" onclick="switchTab('stats',this)">إحصائيات</button>
<button class="tab-btn {{ 'active' if tab=='add' else '' }}" onclick="switchTab('add',this)">إضافة</button>
<button class="tab-btn {{ 'active' if tab=='list' else '' }}" onclick="switchTab('list',this)">الكلمات</button>
</div>

<div id="ttsStatus" class="tts-status"></div>

<!-- البحث -->
<div id="tab-lookup" class="panel {{ 'active' if tab=='lookup' else '' }}">
<div class="card">
<h2>🔎 البحث والترجمة (إنجليزي أو عربي)</h2>
<form method="post" action="{{ url_for('web_lookup') }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<textarea name="query" maxlength="200" placeholder="اكتب كلمة/جملة إنجليزية أو معنى/كلمة عربية..." required>{{ lookup_query }}</textarea>
<button class="primary">بحث Offline</button>
<button class="success" type="submit" name="force_online" value="1">بحث Online</button>
</form>

<form method="post" action="{{ url_for('web_remind') }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<button class="light">🔔 تذكير بالكلمات المستحقة</button>
</form>

{% if lookup_result %}
<div class="result">
<strong>النص:</strong>
<span class="{{ '' if lookup_result.is_arabic else 'ltr' }}">{{ lookup_result.query }}</span>

{% if not lookup_result.is_arabic %}
<button class="light btn-sm" type="button" data-speak="{{ lookup_result.query }}" data-speak-example="{{ (lookup_result.offline.example if lookup_result.offline else '') or (lookup_result.online.example if lookup_result.online else '') }}" onclick="speakWithOptionalExample(this)">نطق</button>
{% endif %}

<div class="card">
<strong>النتيجة Offline</strong>
{% if lookup_result.offline_matches %}
  {% for m in lookup_result.offline_matches %}
  <div class="word" style="margin-top:8px;">
    <div class="word-title ltr">{{ m.word }}</div>
    <button class="light btn-sm" type="button" data-speak="{{ m.word }}" data-speak-example="{{ m.example or '' }}" onclick="speakWithOptionalExample(this)">نطق</button>
    <p>العربية: {{ m.ar_meaning or '—' }}</p>
    <p class="ltr">Definition: {{ m.meaning or '—' }}</p>
    <p class="ltr">Example: {{ m.example or '—' }}</p>
    <p>ترجمة المثال: {{ m.ar_example or '—' }}</p>
    {% if m.notes %}<div class="note-box">ملاحظة: {{ m.notes }}</div>{% endif %}
  </div>
  {% endfor %}
{% else %}
<p class="muted">غير موجودة محلياً.</p>
{% endif %}

{% if not lookup_result.online %}
<form method="post" action="{{ url_for('web_lookup') }}" style="margin-top:8px;">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<input type="hidden" name="query" value="{{ lookup_result.query }}">
<input type="hidden" name="force_online" value="1">
<button class="primary btn-sm">جلب نتيجة Online الآن</button>
</form>
{% endif %}
</div>

{% if lookup_result.online %}
<div class="card">
<strong>النتيجة Online</strong>
{% if lookup_result.online.error %}
<p class="muted">{{ lookup_result.online.error }}</p>
{% else %}
{% if lookup_result.online.is_arabic %}
<p>الكلمة الإنجليزية المقترحة: <strong class="word-title ltr">{{ lookup_result.online.word }}</strong>
<button class="light btn-sm" type="button" data-speak="{{ lookup_result.online.word }}" data-speak-example="{{ lookup_result.online.example or '' }}" onclick="speakWithOptionalExample(this)">نطق</button>
</p>
{% endif %}
<p>ترجمة الكلمة: {{ lookup_result.online.ar_word or '—' }}</p>
<p>المعنى: {{ lookup_result.online.ar_meaning or '—' }}</p>
<p class="ltr">Definition: {{ lookup_result.online.meaning or '—' }}</p>
<p class="ltr">Example: {{ lookup_result.online.example or '—' }}</p>
<p>ترجمة المثال: {{ lookup_result.online.ar_example or '—' }}</p>

<form method="post" action="{{ url_for('web_save_online') }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<input type="hidden" name="word" value="{{ lookup_result.online.word or lookup_result.query }}">
<input type="hidden" name="meaning" value="{{ lookup_result.online.meaning }}">
<input type="hidden" name="example" value="{{ lookup_result.online.example }}">
<input type="hidden" name="ar_meaning" value="{{ lookup_result.online.ar_meaning or lookup_result.online.ar_word or (lookup_result.online.ar_query if lookup_result.online.is_arabic else '') }}">
<input type="hidden" name="ar_example" value="{{ lookup_result.online.ar_example }}">
<input name="notes" maxlength="2000" placeholder="ملاحظة شخصية (اختياري)">
<select name="category">
{% for c in categories %}<option value="{{ c }}">{{ c }}</option>{% endfor %}
</select>
<button class="success">حفظ النتيجة</button>
</form>
{% endif %}
</div>
{% endif %}
</div>
{% endif %}
</div>
</div>

<!-- المراجعة -->
<div id="tab-review" class="panel {{ 'active' if tab=='review' else '' }}">
<div class="card">
<h2>🧠 المراجعة المتباعدة واختبار Quiz</h2>
<p class="muted">الكلمة المستحقة تبقى مثبتة حتى تقيّمها أو تطلب كلمة أخرى.</p>
<div class="row-actions" style="margin-bottom:10px;">
<button type="button" class="primary btn-sm" id="modeQuizTypeBtn" onclick="setReviewMode('quiz_type')">Quiz كتابة</button>
<button type="button" class="light btn-sm" id="modeQuizMcqBtn" onclick="setReviewMode('quiz_mcq')">Quiz اختيارات</button>
<button type="button" class="light btn-sm" id="modeCardBtn" onclick="setReviewMode('card')">بطاقة مراجعة</button>
<label style="display:inline-flex;align-items:center;gap:6px;margin:0;cursor:pointer;" class="muted">
<input type="checkbox" id="autoSpeakExample" style="width:auto;margin:0;" checked>
<span>نطق تلقائي للجملة عند كشف الإجابة</span>
</label>
</div>

{% if review_item %}
<div class="review" data-expected-word="{{ review_item.word }}">
<div id="cardPrompt" style="display:none;">
<div class="word-title ltr">{{ review_item.word }}</div>
<button type="button" class="light btn-sm" data-speak="{{ review_item.word }}" onclick="speakFromButton(this)">🔊 نطق الكلمة</button>
</div>

<div id="quizTypePrompt">
<p><strong>اكتب الكلمة الإنجليزية المناسبة للمعنى التالي:</strong></p>
<p style="font-size:18px;font-weight:bold;">{{ review_item.ar_meaning or review_item.meaning or 'اكتب الكلمة' }}</p>
{% if review_item.ar_example %}<p class="muted">تلميح من المثال: {{ review_item.ar_example }}</p>{% endif %}
<input type="text" id="quizInput" class="ltr" placeholder="اكتب الكلمة الإنجليزية هنا..." autocomplete="off">
<button type="button" class="primary btn-sm" onclick="checkQuizTypeAnswer()">تحقق من الإجابة</button>
</div>

<div id="quizMcqPrompt" style="display:none;">
<p><strong>اختر الكلمة الإنجليزية الصحيحة للمعنى التالي:</strong></p>
<p style="font-size:18px;font-weight:bold;">{{ review_item.ar_meaning or review_item.meaning or 'اختر الكلمة' }}</p>
{% if review_item.ar_example %}<p class="muted">تلميح من المثال: {{ review_item.ar_example }}</p>{% endif %}
<div class="mcq-grid" id="mcqOptions">
{% for opt in quiz_options %}
<button type="button" class="mcq-btn" data-option="{{ opt }}" onclick="checkQuizMcqAnswer(this)">{{ opt }}</button>
{% endfor %}
</div>
</div>

<div id="quizFeedback"></div>

<p>
<span class="badge">الإتقان {{ review_item.mastery }}/5</span>
<span class="badge">المراجعات {{ review_item.review_count }}</span>
<span class="badge">التصنيف: {{ review_item.category }}</span>
</p>

<button class="light" type="button" onclick="showAnswer()">إظهار الإجابة</button>
<a class="btn light" href="{{ url_for('web_review', next='1') }}">كلمة أخرى</a>

<div id="answer" class="hidden-answer">
<p>الكلمة: <strong class="word-title ltr">{{ review_item.word }}</strong>
<button type="button" class="light btn-sm" data-speak="{{ review_item.word }}" data-speak-example="{{ review_item.example or '' }}" onclick="speakWithOptionalExample(this)">🔊 نطق الكلمة والمثال</button>
</p>
<p>العربية: {{ review_item.ar_meaning or '—' }}</p>
<p class="ltr">Definition: {{ review_item.meaning or '—' }}</p>
<p class="ltr">Example: {{ review_item.example or '—' }}</p>
<p>ترجمة المثال: {{ review_item.ar_example or '—' }}</p>
{% if review_item.notes %}<div class="note-box">ملاحظة: {{ review_item.notes }}</div>{% endif %}

<form method="post" action="{{ url_for('web_review_grade', word_id=review_item.id) }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<button class="success" name="grade" value="good">عرفتها كويس</button>
<button class="warning" name="grade" value="hard">أحتاج مراجعة</button>
</form>
</div>
</div>
{% else %}
<p>🎉 لا توجد كلمات مستحقة للمراجعة الآن.</p>
{% endif %}
<a class="btn light" href="{{ url_for('web_review') }}">تحديث المراجعة</a>
</div>
</div>

<!-- الإحصائيات -->
<div id="tab-stats" class="panel {{ 'active' if tab=='stats' else '' }}">
<div class="card">
<h2>📊 إحصائيات التعلم</h2>
<div class="stat-grid">
<div class="stat"><strong>{{ stats.total }}</strong>إجمالي الكلمات</div>
<div class="stat"><strong>{{ stats.mastered }}</strong>كلمات متقنة</div>
<div class="stat"><strong>{{ stats.due }}</strong>مستحقة اليوم</div>
<div class="stat"><strong>{{ stats.hard_count }}</strong>كلمات تحتاج تركيز</div>
</div>
<p class="muted" style="margin-top:10px;">الكلمات التي تمت مراجعتها: <strong>{{ stats.reviewed }}</strong></p>

<h3>حالة أدوات Termux</h3>
<p class="muted">
الإشعارات (<code>termux-notification</code>): <strong>{{ 'متوفر' if stats.termux.notify else 'غير متوفر' }}</strong><br>
النطق (<code>termux-tts-speak</code>): <strong>{{ 'متوفر' if stats.termux.tts else 'غير متوفر' }}</strong>
</p>

<h3>النسخ الاحتياطية التلقائية</h3>
{% if stats.auto_backups %}
{% for b in stats.auto_backups %}<p class="muted ltr">{{ b }}</p>{% endfor %}
{% else %}<p class="muted">لا توجد نسخ بعد.</p>{% endif %}

<h3>التصنيفات</h3>
{% for c in stats.categories %}<p>{{ c.category }} : {{ c.amount }} كلمة</p>{% else %}<p class="muted">لا توجد تصنيفات بعد.</p>{% endfor %}
</div>
</div>

<!-- الإضافة والنسخ -->
<div id="tab-add" class="panel {{ 'active' if tab=='add' else '' }}">
<div class="card">
<h2>➕ إضافة كلمة</h2>
<form method="post" action="{{ url_for('web_add') }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<input name="word" maxlength="200" placeholder="English word" required>
<input name="ar_meaning" maxlength="2000" placeholder="المعنى بالعربية">
<input name="meaning" maxlength="2000" placeholder="English definition">
<textarea name="example" maxlength="2000" placeholder="Example sentence"></textarea>
<input name="ar_example" maxlength="2000" placeholder="ترجمة المثال">
<input name="notes" maxlength="2000" placeholder="ملاحظة شخصية / قاعدة">
<select name="category">
{% for c in categories %}<option value="{{ c }}">{{ c }}</option>{% endfor %}
</select>
<button class="success">حفظ الكلمة</button>
</form>
</div>

<div class="card">
<h2>💾 النسخة الاحتياطية (JSON و CSV)</h2>
<a class="btn primary" href="{{ url_for('web_export_json') }}">تصدير JSON</a>
<a class="btn success" href="{{ url_for('web_export_csv') }}">تصدير CSV</a>

<form method="post" action="{{ url_for('web_import_json') }}" enctype="multipart/form-data" style="margin-top:12px;">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<input type="file" name="backup_file" accept=".json,.csv,application/json,text/csv" required>
<button class="primary">استيراد ودمج JSON / CSV</button>
</form>
</div>

<div class="card">
<h2>🔔 التذكير</h2>
<form method="post" action="{{ url_for('web_remind') }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<button class="warning">إرسال تذكير الآن</button>
</form>
</div>
</div>

<!-- قائمة الكلمات -->
<div id="tab-list" class="panel {{ 'active' if tab=='list' else '' }}">
<div class="card">
<h2>📖 الكلمات المحفوظة</h2>
<form method="get" action="{{ url_for('index') }}">
<input type="hidden" name="tab" value="list">
<input name="q" value="{{ q }}" placeholder="ابحث عن كلمة أو معنى أو ملاحظة">
<select name="category">
<option value="">كل التصنيفات</option>
{% for c in categories %}<option value="{{ c }}" {{ 'selected' if selected_category==c else '' }}>{{ c }}</option>{% endfor %}
</select>

<label style="display:flex;align-items:center;gap:8px;margin-bottom:10px;cursor:pointer;">
<input type="checkbox" name="hard_only" value="1" style="width:auto;margin:0;" {{ 'checked' if hard_only else '' }}>
<span>عرض الكلمات الصعبة فقط</span>
</label>

<button class="primary">بحث وتصفية</button>
<a class="btn light" href="{{ url_for('index', tab='list') }}">إعادة تعيين</a>
<button class="light" type="button" id="toggleMeaningsBtn" onclick="toggleAllMeanings()">إخفاء المعاني للاختبار</button>
</form>

<p class="muted">عدد النتائج: {{ total_words }}</p>

<div id="wordsListContainer">
{% for w in words %}
<div class="word">
<div class="word-title ltr">{{ w.word }}</div>
<span class="badge">{{ w.category }}</span>
<span class="badge {{ 'badge-warn' if (w.mastery or 0) <= 1 else '' }}">الإتقان {{ w.mastery }}/5</span>

<div class="meaning-toggleable">
<p>العربية: {{ w.ar_meaning or '—' }}</p>
<p class="ltr">Definition: {{ w.meaning or '—' }}</p>
<p class="ltr">Example: {{ w.example or '—' }}</p>
<p>ترجمة المثال: {{ w.ar_example or '—' }}</p>
{% if w.notes %}<div class="note-box">ملاحظة: {{ w.notes }}</div>{% endif %}
</div>

<p class="muted">عدد المراجعات: {{ w.review_count }} | المراجعة القادمة: {{ w.next_review or 'غير محددة' }}</p>

<div class="actions-inline">
<button class="light btn-sm" type="button" data-speak="{{ w.word }}" data-speak-example="{{ w.example or '' }}" onclick="speakWithOptionalExample(this)">نطق</button>
<button class="primary btn-sm" type="button" onclick="toggleEditBox('edit-{{ w.id }}')">تعديل</button>

<form method="post" action="{{ url_for('web_reset_review', word_id=w.id) }}" onsubmit="return confirm('إعادة ضبط مراجعة هذه الكلمة؟')">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<button class="warning btn-sm">إعادة ضبط</button>
</form>

<form method="post" action="{{ url_for('web_delete', word_id=w.id) }}" onsubmit="return confirm('هل تريد حذف الكلمة؟')">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<button class="danger btn-sm">حذف</button>
</form>
</div>

<div id="edit-{{ w.id }}" class="edit-box">
<form method="post" action="{{ url_for('web_edit_word', word_id=w.id) }}">
<input type="hidden" name="csrf_token" value="{{ csrf_token() }}">
<input type="hidden" name="return_q" value="{{ q }}">
<input type="hidden" name="return_category" value="{{ selected_category }}">
<input type="hidden" name="return_hard_only" value="{{ '1' if hard_only else '' }}">
<input type="hidden" name="return_page" value="{{ page }}">

<label class="muted">الكلمة</label>
<input name="word" value="{{ w.word }}" maxlength="200" required>
<label class="muted">المعنى بالعربية</label>
<input name="ar_meaning" value="{{ w.ar_meaning or '' }}" maxlength="2000">
<label class="muted">English definition</label>
<input name="meaning" value="{{ w.meaning or '' }}" maxlength="2000">
<label class="muted">Example sentence</label>
<textarea name="example" maxlength="2000">{{ w.example or '' }}</textarea>
<label class="muted">ترجمة المثال</label>
<input name="ar_example" value="{{ w.ar_example or '' }}" maxlength="2000">
<label class="muted">ملاحظة شخصية</label>
<input name="notes" value="{{ w.notes or '' }}" maxlength="2000">
<label class="muted">التصنيف</label>
<select name="category">
{% for c in categories %}<option value="{{ c }}" {{ 'selected' if w.category == c else '' }}>{{ c }}</option>{% endfor %}
</select>
<button class="success btn-sm">حفظ التعديلات</button>
<button class="light btn-sm" type="button" onclick="toggleEditBox('edit-{{ w.id }}')">إلغاء</button>
</form>
</div>
</div>
{% else %}
<p>لا توجد كلمات مطابقة.</p>
{% endfor %}
</div>

{% if total_pages > 1 %}
<div class="pagination">
{% if page > 1 %}<a class="btn light" href="{{ url_for('index', tab='list', q=q, category=selected_category, hard_only=('1' if hard_only else ''), page=page-1) }}">السابق</a>{% endif %}
<span>صفحة {{ page }} من {{ total_pages }}</span>
{% if page < total_pages %}<a class="btn light" href="{{ url_for('index', tab='list', q=q, category=selected_category, hard_only=('1' if hard_only else ''), page=page+1) }}">التالي</a>{% endif %}
</div>
{% endif %}
</div>
</div>

</div>

<script>
if ('serviceWorker' in navigator) {
    navigator.serviceWorker.register('/sw.js').catch(function(){});
}

function setTtsStatus(message) {
    const el = document.getElementById("ttsStatus");
    if (el) el.textContent = message || "";
}

function switchTab(name, button) {
    document.querySelectorAll(".panel").forEach(p => p.classList.remove("active"));
    document.querySelectorAll(".tab-btn").forEach(b => b.classList.remove("active"));
    const panel = document.getElementById("tab-" + name);
    if (panel) panel.classList.add("active");
    if (button) button.classList.add("active");
    const url = new URL(window.location);
    url.searchParams.set("tab", name);
    window.history.replaceState({}, "", url);
}

function setReviewMode(mode) {
    const cardPrompt = document.getElementById("cardPrompt");
    const quizTypePrompt = document.getElementById("quizTypePrompt");
    const quizMcqPrompt = document.getElementById("quizMcqPrompt");
    const cardBtn = document.getElementById("modeCardBtn");
    const typeBtn = document.getElementById("modeQuizTypeBtn");
    const mcqBtn = document.getElementById("modeQuizMcqBtn");

    if (!cardPrompt || !quizTypePrompt || !quizMcqPrompt) return;
    cardPrompt.style.display = mode === "card" ? "block" : "none";
    quizTypePrompt.style.display = mode === "quiz_type" ? "block" : "none";
    quizMcqPrompt.style.display = mode === "quiz_mcq" ? "block" : "none";

    if (typeBtn) typeBtn.className = mode === "quiz_type" ? "primary btn-sm" : "light btn-sm";
    if (mcqBtn) mcqBtn.className = mode === "quiz_mcq" ? "primary btn-sm" : "light btn-sm";
    if (cardBtn) cardBtn.className = mode === "card" ? "primary btn-sm" : "light btn-sm";

    if (mode === "quiz_type") {
        const input = document.getElementById("quizInput");
        if (input) input.focus();
    }
}

function normalizeQuizText(val) {
    return (val || "").trim().toLowerCase().replace(/\s+/g, " ");
}

function showQuizFeedback(ok, text) {
    const feedback = document.getElementById("quizFeedback");
    if (!feedback) return;
    feedback.className = "quiz-feedback " + (ok ? "quiz-ok" : "quiz-no");
    feedback.textContent = text;
}

function checkQuizTypeAnswer() {
    const reviewBox = document.querySelector(".review");
    const input = document.getElementById("quizInput");
    if (!reviewBox || !input) return;
    const rawExpected = reviewBox.getAttribute("data-expected-word") || "";
    const expected = normalizeQuizText(rawExpected);
    const actual = normalizeQuizText(input.value);

    if (!actual) { showQuizFeedback(false, "اكتب الكلمة أولاً."); return; }
    if (actual === expected) {
        showQuizFeedback(true, "إجابة صحيحة! (" + rawExpected + ")");
        showAnswer(true);
    } else {
        showQuizFeedback(false, "غير مطابقة. حاول مرة أخرى أو أظهر الإجابة.");
    }
}

function checkQuizMcqAnswer(btn) {
    const reviewBox = document.querySelector(".review");
    if (!reviewBox || !btn) return;
    const rawExpected = reviewBox.getAttribute("data-expected-word") || "";
    const expected = normalizeQuizText(rawExpected);
    const chosenRaw = btn.getAttribute("data-option") || "";
    const chosen = normalizeQuizText(chosenRaw);

    if (chosen === expected) {
        btn.style.background = "#15803d";
        btn.style.color = "white";
        showQuizFeedback(true, "اختيار صحيح! (" + rawExpected + ")");
        showAnswer(true);
    } else {
        btn.style.background = "#fee2e2";
        btn.style.color = "#991b1b";
        showQuizFeedback(false, "اختيار غير صحيح (" + chosenRaw + ").");
    }
}

function showAnswer(skipAutoSpeak) {
    const answer = document.getElementById("answer");
    if (!answer) return;
    const wasShown = answer.classList.contains("show");
    answer.classList.toggle("show");
    const autoCheckbox = document.getElementById("autoSpeakExample");
    const reviewBox = document.querySelector(".review");
    if (!skipAutoSpeak && !wasShown && autoCheckbox && autoCheckbox.checked && reviewBox) {
        const word = reviewBox.getAttribute("data-expected-word") || "";
        const btn = answer.querySelector("[data-speak-example]");
        const example = btn ? (btn.getAttribute("data-speak-example") || "") : "";
        speakSequence(word, example);
    }
}

function toggleEditBox(id) {
    const box = document.getElementById(id);
    if (box) box.classList.toggle("open");
}

function toggleAllMeanings() {
    const container = document.getElementById("wordsListContainer");
    const btn = document.getElementById("toggleMeaningsBtn");
    if (!container || !btn) return;
    const hidden = container.classList.toggle("hide-meanings");
    btn.textContent = hidden ? "إظهر المعاني" : "إخفاء المعاني للاختبار";
}

function speakFromButton(button) {
    speakText(button.getAttribute("data-speak"));
}

function speakWithOptionalExample(button) {
    const word = button.getAttribute("data-speak") || "";
    const example = button.getAttribute("data-speak-example") || "";
    speakSequence(word, example);
}

function hasBrowserSpeech() {
    return ("speechSynthesis" in window && typeof SpeechSynthesisUtterance !== "undefined");
}

function speakSequence(word, example) {
    const cleanWord = (word || "").trim();
    const cleanExample = (example || "").trim();
    if (!cleanWord && !cleanExample) { setTtsStatus("لا يوجد نص متاح للنطق."); return; }
    if (hasBrowserSpeech()) {
        setTtsStatus("");
        window.speechSynthesis.cancel();
        if (cleanWord) {
            const u1 = new SpeechSynthesisUtterance(cleanWord);
            u1.lang = "en-US";
            u1.onerror = function() { sendTermuxTts([cleanWord, cleanExample].filter(Boolean).join(". ")); };
            window.speechSynthesis.speak(u1);
        }
        if (cleanExample) {
            const u2 = new SpeechSynthesisUtterance(cleanExample);
            u2.lang = "en-US";
            window.speechSynthesis.speak(u2);
        }
        return;
    }
    sendTermuxTts([cleanWord, cleanExample].filter(Boolean).join(". "));
}

function speakText(text) {
    const clean = (text || "").trim();
    if (!clean) { setTtsStatus("لا يوجد نص متاح للنطق."); return; }
    if (hasBrowserSpeech()) {
        setTtsStatus("");
        window.speechSynthesis.cancel();
        const utterance = new SpeechSynthesisUtterance(clean);
        utterance.lang = "en-US";
        utterance.onerror = function() { sendTermuxTts(clean); };
        window.speechSynthesis.speak(utterance);
        return;
    }
    sendTermuxTts(clean);
}

function sendTermuxTts(text) {
    const clean = (text || "").trim().substring(0, 300);
    if (!clean) return;
    const tokenElement = document.querySelector('meta[name="csrf-token"]');
    if (!tokenElement) return;
    const data = new FormData();
    data.append("text", clean);
    fetch("/tts", {
        method: "POST",
        headers: { "X-CSRFToken": tokenElement.content },
        body: data
    }).then(res => {
        if (res.status === 204) setTtsStatus("");
        else setTtsStatus("خدمة النطق غير متوفرة حالياً.");
    }).catch(() => setTtsStatus("تعذر الوصول لخدمة النطق."));
}

document.addEventListener("DOMContentLoaded", function() {
    setReviewMode("quiz_type");
    const quizInput = document.getElementById("quizInput");
    if (quizInput) {
        quizInput.addEventListener("keydown", function(e) {
            if (e.key === "Enter") {
                e.preventDefault();
                checkQuizTypeAnswer();
            }
        });
    }
});
</script>
</body>
</html>
"""

def build_quiz_options(review_item):
    if not review_item: return []
    correct = review_item["word"]
    distractors = get_quiz_distractors(review_item["id"], limit=3)
    pool = [correct] + [d for d in distractors if normalize_word(d) != normalize_word(correct)]
    return sorted(pool[:4], key=lambda x: (len(x), x.lower()))

def render_page(tab="lookup", msg="", lookup_query="", lookup_result=None, q="", category="", hard_only=False, page=1, force_next_review=False):
    stats = get_statistics()
    review_item = get_review_word(force_next=force_next_review)
    quiz_options = build_quiz_options(review_item)
    words, total_words = get_all_words(q, category, hard_only, page, PAGE_SIZE)
    total_pages = max(1, math.ceil(total_words / PAGE_SIZE))
    page = min(page, total_pages)
    if page > 1 and not words:
        page = 1
        words, total_words = get_all_words(q, category, hard_only, page, PAGE_SIZE)

    return render_template_string(
        HTML, tab=tab, msg=msg, lookup_query=lookup_query, lookup_result=lookup_result,
        review_item=review_item, quiz_options=quiz_options, stats=stats, words=words,
        total_words=total_words, total_pages=total_pages, page=page, q=q,
        categories=get_categories(), selected_category=category, hard_only=bool(hard_only)
    )

@app.route("/", methods=["GET"])
def index():
    tab = request.args.get("tab", "lookup")
    if tab not in ("lookup", "review", "stats", "add", "list"): tab = "lookup"
    q = request.args.get("q", "")
    category = request.args.get("category", "")
    hard_only = request.args.get("hard_only") in ("1", "true", "on")
    page = safe_integer(request.args.get("page", 1), 1, 100000)
    force_next = request.args.get("next") == "1"
    return render_page(tab=tab, msg=request.args.get("msg", ""), q=q, category=category, hard_only=hard_only, page=page, force_next_review=force_next)

@app.route("/lookup", methods=["POST"])
def web_lookup():
    query = (request.form.get("query") or "").strip()
    force_online = request.form.get("force_online") == "1"
    if not query: return redirect(url_for("index", msg="اكتب كلمة أولاً.", tab="lookup"))
    if len(query) > MAX_WORD_LENGTH: return redirect(url_for("index", msg="النص أطول من 200 حرف.", tab="lookup"))
    is_ar = contains_arabic(query)
    offline_matches = get_offline_lookup_matches(query)
    online_data = fetch_online_data(query) if (force_online or not offline_matches) else None
    return render_page(tab="lookup", lookup_query=query, lookup_result={"query": query, "is_arabic": is_ar, "offline": offline_matches[0] if (offline_matches and not is_ar) else None, "offline_matches": offline_matches, "online": online_data})

@app.route("/save-online", methods=["POST"])
def web_save_online():
    try:
        data = {
            "word": request.form.get("word", ""), "meaning": request.form.get("meaning", ""),
            "example": request.form.get("example", ""), "ar_meaning": request.form.get("ar_meaning", ""),
            "ar_example": request.form.get("ar_example", ""), "notes": request.form.get("notes", ""),
            "category": request.form.get("category", "عام")
        }
        return redirect(url_for("index", msg=save_or_merge_word(data), tab="lookup"))
    except ValueError as error:
        return redirect(url_for("index", msg=str(error), tab="lookup"))

@app.route("/add", methods=["POST"])
def web_add():
    try:
        data = {
            "word": request.form.get("word", ""), "meaning": request.form.get("meaning", ""),
            "example": request.form.get("example", ""), "ar_meaning": request.form.get("ar_meaning", ""),
            "ar_example": request.form.get("ar_example", ""), "notes": request.form.get("notes", ""),
            "category": request.form.get("category", "عام")
        }
        return redirect(url_for("index", msg=save_or_merge_word(data), tab="add"))
    except ValueError as error:
        return redirect(url_for("index", msg=str(error), tab="add"))

@app.route("/edit/<int:word_id>", methods=["POST"])
def web_edit_word(word_id):
    return_q = request.form.get("return_q", "")
    return_category = request.form.get("return_category", "")
    return_hard_only = "1" if request.form.get("return_hard_only") == "1" else ""
    return_page = safe_integer(request.form.get("return_page", 1), 1, 100000)
    try:
        data = {
            "word": request.form.get("word", ""), "meaning": request.form.get("meaning", ""),
            "example": request.form.get("example", ""), "ar_meaning": request.form.get("ar_meaning", ""),
            "ar_example": request.form.get("ar_example", ""), "notes": request.form.get("notes", ""),
            "category": request.form.get("category", "عام")
        }
        updated_word = update_word_by_id(word_id, data)
        msg = f"تم تحديث الكلمة: {updated_word}" if updated_word else "الكلمة غير موجودة."
        return redirect(url_for("index", msg=msg, tab="list", q=return_q, category=return_category, hard_only=return_hard_only, page=return_page))
    except ValueError as error:
        return redirect(url_for("index", msg=str(error), tab="list", q=return_q, category=return_category, hard_only=return_hard_only, page=return_page))

@app.route("/reset-review/<int:word_id>", methods=["POST"])
def web_reset_review(word_id):
    reset_word = reset_word_review(word_id)
    return redirect(url_for("index", msg=f"تمت إعادة ضبط مراجعة الكلمة: {reset_word}" if reset_word else "الكلمة غير موجودة.", tab="list"))

@app.route("/review", methods=["GET"])
def web_review():
    return redirect(url_for("index", tab="review", next="1" if request.args.get("next") == "1" else ""))

@app.route("/review/<int:word_id>/grade", methods=["POST"])
def web_review_grade(word_id):
    updated = update_review_grade(word_id, request.form.get("grade", ""))
    if not updated: return redirect(url_for("index", msg="تعذر تسجيل المراجعة.", tab="review"))
    word, label, next_date = updated
    return redirect(url_for("index", msg=f"{label}: {word} — المراجعة القادمة {next_date}", tab="review"))

@app.route("/delete/<int:word_id>", methods=["POST"])
def web_delete(word_id):
    word = delete_word_by_id(word_id)
    return redirect(url_for("index", msg=f"تم حذف الكلمة: {word}" if word else "الكلمة غير موجودة.", tab="list"))

@app.route("/remind", methods=["POST"])
def web_remind():
    return redirect(url_for("index", msg=send_reminder_notification(get_review_word()), tab="review"))

@app.route("/tts", methods=["POST"])
def api_tts():
    text = (request.form.get("text") or "").strip()[:300]
    if not text: return ("", 204)
    command = shutil.which("termux-tts-speak")
    if command:
        try:
            result = subprocess.run([command, text], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=5, check=False)
            if result.returncode == 0: return ("", 204)
        except Exception: pass
    return ("", 503)

@app.route("/export.json", methods=["GET"])
def web_export_json():
    content = json.dumps(export_words(), ensure_ascii=False, indent=2).encode("utf-8")
    return Response(content, mimetype="application/json", headers={"Content-Disposition": f'attachment; filename="vocab_backup_{date.today().isoformat()}.json"'})

@app.route("/export.csv", methods=["GET"])
def web_export_csv():
    return Response(export_words_csv_bytes(), mimetype="text/csv; charset=utf-8", headers={"Content-Disposition": f'attachment; filename="vocab_backup_{date.today().isoformat()}.csv"'})

@app.route("/import-json", methods=["POST"])
def web_import_json():
    try:
        imported, skipped = import_backup_file(request.files.get("backup_file"))
        msg = f"تم استيراد {imported} كلمة." + (f" تم تجاهل {skipped} سجل." if skipped else "")
        return redirect(url_for("index", msg=msg, tab="add"))
    except ValueError as error:
        return redirect(url_for("index", msg=str(error), tab="add"))

if __name__ == "__main__":
    init_db()
    print("=" * 45)
    print("مفكرة الكلمات الإنجليزية V3.3 + PWA")
    print("الرابط: http://127.0.0.1:5000")
    print("=" * 45)
    app.run(host="0.0.0.0", port=int(__import__("os").environ.get("PORT", 5000), debug=False, threaded=True)
