r"""
BulkFileGenerator.py: starts the Bulk File Generator.

Double-click the .exe (or run `python BulkFileGenerator.py`): the app opens in its own
window (Microsoft Edge WebView2, part of Windows 10 and 11). The page calls this program
directly through the window: no web server is started and no network port is opened.
Closing the window stops the app; if a batch is still running, it asks first.
Nothing leaves this computer.

The project list (config.json) and the page (ui.html) are built INTO the .exe by
build_exe.bat (see make_bundle.py), so people using the .exe see no .py, .json or
.html files. To change the projects: edit config.json in the build folder and build again.

Where projects are kept: Projects\<project>\ next to the .exe (or in
Documents\BulkFileGenerator when that folder can't be written to), or in the shared
folder from config.json. Each project has its Tracker\ (numbers used), Output\ (default
place for generated files) and its saved settings.
"""
import csv
import json
import multiprocessing
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import uuid
import zipfile
import base64
import io
import logging
from urllib.parse import parse_qs, urlparse

import bulk_engine as be
import replace_support as rsup

try:
    # _bundled.py only exists while build_exe.bat runs (make_bundle.py writes it, then it is packed into
    # the .exe and deleted), so code editors can't find it. That's expected: the line below tells them so.
    import _bundled  # type: ignore  # noqa: F401  (project list + page, compiled into the .exe)
except ImportError:      # running from source: read config.json and ui.html from this folder
    _bundled = None

APP_NAME = "Bulk File Generator"
REQUIRED_ENGINE_VERSION = 27


def engine_mismatch():
    """bulk_engine.py, BulkFileGenerator.py and ui.html must come from the same version."""
    found = getattr(be, "ENGINE_VERSION", None)
    if found != REQUIRED_ENGINE_VERSION:
        return (f"The app's files don't match: bulk_engine.py is version {found or 'old'}, "
                f"BulkFileGenerator.py needs version {REQUIRED_ENGINE_VERSION}. Replace bulk_engine.py, "
                f"BulkFileGenerator.py and ui.html with the same latest copies, then run build_exe.bat again.")
    return None
MAX_UPLOAD_BYTES = 100 * 1024 * 1024


# ----------------------------------------------------------------- paths
def app_dir():
    """Folder of the .exe when frozen, else folder of this script."""
    if getattr(sys, "frozen", False):
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))


def resource_path(name):
    """Bundled read-only files (ui.html) live in _MEIPASS when frozen."""
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, name)


def _is_temporary(path):
    """Windows runs an .exe opened from inside a zip (or a download preview) from a temp folder
    that is deleted afterwards; projects saved there would be lost."""
    if os.name != "nt":
        return False
    p = os.path.normcase(os.path.abspath(path))
    tmp = os.path.normcase(os.path.abspath(tempfile.gettempdir()))
    return (p == tmp or p.startswith(tmp + os.sep)
            or any(m in p for m in ("\\temp\\", "\\rar$", "\\7zo", "\\inetcache\\", "\\temporary internet files\\")))


def _writable(folder):
    try:
        os.makedirs(folder, exist_ok=True)
        probe = os.path.join(folder, f".write_test_{os.getpid()}")
        with open(probe, "w") as f:
            f.write("ok")
        os.remove(probe)
        return True
    except OSError:
        return False


def data_dir():
    """Where Projects\\ lives: next to the .exe, unless that folder is temporary or read-only;
    then Documents\\BulkFileGenerator, so projects and counters are never lost."""
    base = app_dir()
    if not _is_temporary(base) and _writable(os.path.join(base, "Projects")):
        return base
    alt = os.path.join(os.path.expanduser("~"), "Documents", "BulkFileGenerator")
    os.makedirs(alt, exist_ok=True)
    return alt


BASE_DIR = app_dir()
DATA_DIR = data_dir()
CONFIG_PATH = os.path.join(BASE_DIR, "config.json")
PROJECTS_ROOT = os.path.join(DATA_DIR, "Projects")
KNOWN_TYPES = (".xlsx", ".xls", ".txt", ".csv", ".dat", ".in")
PROJECT_FILE = "project.json"
DEFAULT_PROJECT_START = 99999999
NETPAY_SEED = 9_999_999_999_999   # Netpay TxnIDs and file numbers: 13 digits, counting down
UPLOAD_DIR = tempfile.mkdtemp(prefix="bulkgen_uploads_")

UPDATE_TASK = "Update file names / column data"
CREATE_TASK = "Create new bulk files"
BUILT_IN_TASKS = {
    "Create new bulk files": {"extensions": [".xlsx", ".xls", ".txt", ".csv"], "kind": "create"},
    UPDATE_TASK: {"extensions": [".xlsx", ".xls", ".txt", ".csv"], "kind": "update"},
}
DEFAULT_SHARED = {"use": False, "path": "\\\\fileserver\\Teams\\BulkFileGenerator"}
DEFAULT_SHARED_COUNTER = {"use": False, "path": "\\\\fileserver\\Teams\\BulkFileGenerator\\Counters"}
DEFAULT_CONFIG = {
    "projects": ["Project Alpha", "Project Beta", "Project Gamma"],
    "tasks": BUILT_IN_TASKS,
}


def _complete_config(cfg):
    """Fills in defaults and any built-in task the config doesn't list yet.
    Returns (cfg, whether a built-in task had to be added)."""
    cfg.setdefault("projects", DEFAULT_CONFIG["projects"])
    shared = cfg.setdefault("shared_folder", dict(DEFAULT_SHARED))
    if not isinstance(shared, dict):
        cfg["shared_folder"] = shared = dict(DEFAULT_SHARED)
    for k, v in DEFAULT_SHARED.items():
        shared.setdefault(k, v)
    counter = cfg.setdefault("shared_counter", dict(DEFAULT_SHARED_COUNTER))
    if not isinstance(counter, dict):
        cfg["shared_counter"] = counter = dict(DEFAULT_SHARED_COUNTER)
    for k, v in DEFAULT_SHARED_COUNTER.items():
        counter.setdefault(k, v)
    free = cfg.setdefault("free_projects", {})
    if not isinstance(free, dict):
        cfg["free_projects"] = free = {}
    for name in free:
        if name not in cfg["projects"]:
            cfg["projects"].append(name)
    tasks = cfg.setdefault("tasks", {})
    added = False
    for name, spec in BUILT_IN_TASKS.items():
        if name not in tasks:
            tasks[name] = dict(spec)
            added = True
    for name, spec in tasks.items():
        spec.setdefault("kind", "update" if name == UPDATE_TASK else "create")
        spec.setdefault("extensions", [".xlsx"])
        # the built-in tasks also handle .xls (since engine 8) and .txt (since engine 9)
        if name in BUILT_IN_TASKS:
            for x in (".xls", ".txt", ".csv"):
                if x not in spec["extensions"]:
                    spec["extensions"].append(x)
    return cfg, added


def load_config():
    """Projects and tasks for the dropdowns. In the .exe they come from inside the .exe
    (nothing to see or edit next to it); from source, config.json in this folder is used."""
    if _bundled is not None:
        return _complete_config(json.loads(json.dumps(_bundled.CONFIG)))[0]
    if not os.path.exists(CONFIG_PATH):
        with open(CONFIG_PATH, "w", encoding="utf-8") as f:
            json.dump(DEFAULT_CONFIG, f, indent=2)
        return json.loads(json.dumps(DEFAULT_CONFIG))
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as f:
            cfg = json.load(f)
    except Exception:
        return json.loads(json.dumps(DEFAULT_CONFIG))
    cfg, added = _complete_config(cfg)
    if added:
        try:
            with open(CONFIG_PATH, "w", encoding="utf-8") as f:
                json.dump(cfg, f, indent=2)
        except OSError:
            pass
    return cfg


SHARED = {"folder": "", "root": None, "ok": None, "error": "", "last": "", "pending": set(), "busy": False}
SHARED_LOCK = threading.Lock()
MIRROR_SKIP_DIRS = {"Output"}            # generated files stay on this computer only


def use_shared_folder(cfg):
    r"""With "shared_folder": {"use": true, "path": ...} in the config, the app keeps working in
    its local Projects folder as always, and also keeps a copy of every project's trackers,
    saved settings and project details in the shared folder, under this computer's name:
    <path>\<computer>\Projects\<project>. The copy is made in the background after each
    change; if the folder can't be reached, the app carries on locally and copies later."""
    shared = cfg.get("shared_folder") or {}
    path = os.path.expandvars(str(shared.get("path") or "").strip())
    if not shared.get("use") or not path:
        SHARED.update(folder="", root=None)
        return
    SHARED.update(folder=path, root=os.path.join(path, socket.gethostname(), "Projects"))
    mirror_later()


SHARED_COUNTER = {"path": ""}
SYNCED_FOLDERS = ("onedrive", "sharepoint", "dropbox", "google drive", "icloud")


def use_shared_counter(cfg):
    r"""With "shared_counter": {"use": true, "path": "\\server\share\..."} in the config, every
    computer takes Netpay numbers from one Counter_tracker.csv in that folder, one batch at a
    time. Off by default."""
    sc = cfg.get("shared_counter") or {}
    path = os.path.expandvars(str(sc.get("path") or "").strip())
    SHARED_COUNTER["path"] = path if sc.get("use") and path else ""


def shared_counter_error():
    """Why the shared counter can't be used right now ("" when it can, or when it is off)."""
    path = SHARED_COUNTER["path"]
    if not path:
        return ""
    if any(w in path.lower() for w in SYNCED_FOLDERS):
        return (f"The shared counter folder {path} is a synced folder (OneDrive, Teams/SharePoint ...). Synced "
                f"folders copy changes with a delay, so two laptops could take the same numbers. Use a network "
                f"folder (\\\\server\\share) for the shared counter. Nothing was made.")
    if not os.path.isdir(path):
        return (f"The shared counter folder {path} can't be reached (network or VPN off?). Netpay numbers are only "
                f"taken from there, so nothing was made. Connect and try again.")
    return ""


def mirror_later():
    """Marks every project to be copied to the shared folder and starts the copy if it isn't
    already running. Only files that changed are copied."""
    if not SHARED["root"]:
        return
    try:
        names = [n for n in os.listdir(PROJECTS_ROOT) if os.path.isdir(os.path.join(PROJECTS_ROOT, n))]
    except OSError:
        names = []
    with SHARED_LOCK:
        SHARED["pending"].update(names)
        if SHARED["busy"]:
            return
        SHARED["busy"] = True
    threading.Thread(target=_mirror, daemon=True).start()


def _copy_project(src, dst):
    for root, dirs, files in os.walk(src):
        rel = os.path.relpath(root, src)
        if rel == ".":
            dirs[:] = [d for d in dirs if d not in MIRROR_SKIP_DIRS]
        target = dst if rel == "." else os.path.join(dst, rel)
        os.makedirs(target, exist_ok=True)
        for name in files:
            if name == LOCK_NAME or name.endswith(".lock"):
                continue
            a, b = os.path.join(root, name), os.path.join(target, name)
            st = os.stat(a)
            try:
                bt = os.stat(b)
                if bt.st_size == st.st_size and int(bt.st_mtime) == int(st.st_mtime):
                    continue
            except OSError:
                pass
            shutil.copy2(a, b)


def _mirror():
    while True:
        with SHARED_LOCK:
            if not SHARED["pending"] or not SHARED["root"]:
                SHARED["busy"] = False
                return
            todo = sorted(SHARED["pending"])
            SHARED["pending"].clear()
        try:
            if not os.path.isdir(SHARED["folder"]):
                raise OSError(f"{SHARED['folder']} can't be reached")
            for project in todo:
                src = os.path.join(PROJECTS_ROOT, project)
                if os.path.isdir(src):
                    _copy_project(src, os.path.join(SHARED["root"], project))
            SHARED.update(ok=True, error="", last=time.strftime("%d/%m/%Y %H:%M"))
        except OSError as e:
            LOG.warning("copy to the shared folder failed: %s", e)
            with SHARED_LOCK:
                SHARED["pending"].update(todo)
                SHARED["busy"] = False
            SHARED.update(ok=False, error=str(e))
            return


def shared_status():
    if not SHARED["root"]:
        return {"on": False}
    return {"on": True, "folder": SHARED["root"], "ok": SHARED["ok"], "error": SHARED["error"], "last": SHARED["last"]}


def who():
    """The Windows user and computer, written into each tracker line."""
    user = os.environ.get("USERNAME") or os.environ.get("USER") or ""
    return f"{user} on {socket.gethostname()}" if user else socket.gethostname()


def slug(text):
    return re.sub(r"[^A-Za-z0-9_]+", "_", str(text)).strip("_") or "default"


def custom_projects():
    """Projects made with 'Create a project': folders in Projects\\ that hold a project.json."""
    try:
        names = [n for n in os.listdir(PROJECTS_ROOT)
                 if os.path.isfile(os.path.join(PROJECTS_ROOT, n, PROJECT_FILE))]
    except OSError:
        return []
    builtin = {b.lower() for b in load_config()["projects"]}
    return sorted((n for n in names if n.lower() not in builtin), key=str.lower)


OWN_PROJECT_EXTRA = (be.ANY_FILE,)


def free_builtin():
    """Built-in projects without fixed rules (BPH): {name: [file types]}."""
    return {k: [str(x).lower() for x in v] for k, v in (load_config().get("free_projects") or {}).items()}


def is_custom(project):
    """True for projects without fixed rules: the ones made with Create a project, and BPH."""
    return project in free_builtin() or project in custom_projects()


def allowed_types(project, task):
    """The file types step 3 offers for this project and task."""
    free = free_builtin()
    if project in free:
        return list(free[project])
    base = list((load_config()["tasks"].get(task) or {}).get("extensions") or [])
    return base + (list(OWN_PROJECT_EXTRA) if project in custom_projects() else [])


def all_projects():
    built_in = load_config()["projects"]
    return built_in + [p for p in custom_projects() if p.lower() not in {b.lower() for b in built_in}]


def project_dir(project):
    return os.path.join(PROJECTS_ROOT, project if is_custom(project) else be.safe_name(project))


def type_key(extension):
    """The file type a tracker folder is for: xlsx, xls, txt, csv, dat, in, or other."""
    x = str(extension or "").lower()
    if x == be.ANY_FILE:
        return "other"
    if not x.startswith(".") or os.sep in x or "/" in x:
        x = os.path.splitext(x)[1]
    return x.lstrip(".") if x in KNOWN_TYPES else "other"


def selected_type(data, fallback_path):
    """The extension chosen in step 3 (sent by the page), else the file's own."""
    x = str(data.get("extension") or "").lower()
    if x == be.ANY_FILE or x in KNOWN_TYPES:
        return x
    x = os.path.splitext(str(fallback_path))[1].lower()
    return x if x in KNOWN_TYPES else be.ANY_FILE


def tracker_dir_for(project, extension):
    return os.path.join(tracker_root(project), "Tracker_" + type_key(extension))


def _project_meta(project):
    try:
        with open(os.path.join(PROJECTS_ROOT, project, PROJECT_FILE), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def start_values(project, extension):
    """The numbers a new tracker folder starts from (and the reset setting suggests)."""
    if is_custom(project):
        meta = _project_meta(project)
        return {"fn": int(meta.get("file_start") or DEFAULT_PROJECT_START),
                "txn": int(meta.get("txn_start") or DEFAULT_PROJECT_START),
                "pfn": int(meta.get("prefix_file_start") or meta.get("file_start") or DEFAULT_PROJECT_START),
                "ptxn": int(meta.get("prefix_txn_start") or meta.get("txn_start") or DEFAULT_PROJECT_START)}
    return {"fn": NETPAY_SEED, "txn": NETPAY_SEED, "pfn": None, "ptxn": None}


def _counter_files(project, extension):
    """[(file name, key in start_values)] of a tracker folder."""
    if is_custom(project):
        return [("filename_Numbercounter.txt", "fn"), ("TxnID_columnNumberCounter.txt", "txn"),
                (be.PREFIX_FILENAME_TRACKER, "pfn"), (be.PREFIX_TXNID_TRACKER, "ptxn")]
    kind = be.tracker_kind(extension)
    if kind == "txt":
        return [(be.TXT_FILENAME_TRACKER, "fn")]
    if kind == "csv":
        return [(be.CSV_FILENAME_TRACKER, "fn")]
    return [("filename_Numbercounter.txt", "fn")]


def ensure_tracker(project, extension):
    """Projects\\<project>\\Tracker\\Tracker_<type>, made on first use with the starting numbers."""
    tdir = tracker_dir_for(project, extension)
    custom = is_custom(project)
    if not _tracker_ready(project, extension, tdir):
        root = tracker_root(project)
        os.makedirs(root, exist_ok=True)
        if not custom:
            _hide(root)
        with be._FileLock(os.path.join(root, ".tracker.lock")):
            if not _tracker_ready(project, extension, tdir):
                _make_tracker(project, extension, tdir, custom)
    if not custom:
        share_txn_counter(project, tdir)
    return tdir


MAKING_MARK = ".being_created"


def _tracker_ready(project, extension, tdir):
    """The folder has its counters and nobody is still filling it."""
    try:
        names = os.listdir(tdir)
    except OSError:
        return False
    return bool(names) and MAKING_MARK not in names


def _make_tracker(project, extension, tdir, custom):
    os.makedirs(tdir, exist_ok=True)
    making = os.path.join(tdir, MAKING_MARK)
    open(making, "w").close()
    starts = start_values(project, extension)
    for fname, key in _counter_files(project, extension):
        path = os.path.join(tdir, fname)
        if not os.path.isfile(path):
            be.Tracker._write(path, starts[key])
    if custom and not os.path.isfile(os.path.join(tdir, be.ONE_TRACKER_MARK)):
        with open(os.path.join(tdir, be.ONE_TRACKER_MARK), "w", encoding="utf-8") as f:
            f.write("Counters of your own project for this file type. Numbers at the start of a value or "
                    "file name come from the prefix counters.\n")
    os.remove(making)


COUNTER_FILE = "Counter_tracker.csv"
COUNTER_COLUMNS = ["Kind", "Text", "File type", "Next number", "Last used", "Last used by"]
COUNTER_BACKUP = "counter_backup.csv"
REPAIRED = {}          # project -> what a read put back from the app's own copy (written at the next save)
TXN_KIND, NAME_KIND = "TxnID", "File name"


class CounterFileError(be.TrackerError):
    pass


def txn_text(u):
    """Netpay: the text in front of the TxnID number, exactly as it appears in the files."""
    if u.get("txt"):
        return str(u.get("prefix") or "") if u.get("type") == "txn" and str(u.get("prefix") or "").strip() else None
    logic = u.get("logic") or {}
    if logic.get("mode") == be.MODE_TXN and str(logic.get("txn_prefix") or "").strip():
        return be.txn_prefix_of({**logic, "txn_prefix": str(logic["txn_prefix"]).strip()})
    return None


def new_text_hint(errors, custom):
    """Netpay: when a TxnID text has run out, the way on is a new text."""
    if custom:
        return errors
    return [e + f" Use a new TxnID text: it starts again at {NETPAY_SEED:,}." if "TxnIDs but only" in e else e
            for e in errors]


def batch_texts(updates):
    return sorted({t for t in (txn_text(u) for u in updates or []) if t})


def tkey(text):
    """Counters don't depend on upper/lower case: ABC_ and abc_ are one text."""
    return str(text).lower()


def _read_json(path):
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else None
    except (OSError, ValueError):
        return None


def _write_json(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = f"{path}.{os.getpid()}.{threading.get_ident()}.tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    os.replace(tmp, path)


def local_counters_path(project):
    return os.path.join(project_dir(project), COUNTER_FILE)


def counters_path(project):
    """Netpay's Counter_tracker.csv: in the shared counter folder when that is on, else in the project."""
    if SHARED_COUNTER["path"] and not is_custom(project):
        return os.path.join(SHARED_COUNTER["path"], project, COUNTER_FILE)
    return local_counters_path(project)


def _check_shared(project):
    err = shared_counter_error() if not is_custom(project) else ""
    if err:
        raise CounterFileError(err)


def _num_cell(n):
    """Long numbers written so Excel shows every digit (not 1E+13)."""
    return f'="{n}"'


def _parse_num(cell):
    text = str(cell or "").strip()
    if text.startswith("="):
        text = text[1:]
    text = text.strip('"').replace(",", "").strip()
    if not text.isdigit():
        raise ValueError(cell)
    return int(text)


def _read_counter_file(path):
    with open(path, encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        rows = [dict(r) for r in reader]
        if reader.fieldnames is not None and not {"Kind", "Text", "Next number"} <= set(reader.fieldnames):
            raise ValueError(reader.fieldnames)
    for r in rows:
        r["Next number"] = _parse_num(r.get("Next number"))
        if r.get("Kind") not in (TXN_KIND, NAME_KIND) or not str(r.get("Text") or "").strip():
            raise ValueError(r)
    return rows


def counter_backup_path(project):
    return os.path.join(tracker_root(project), COUNTER_BACKUP)


def counter_rows(project, path=None):
    """The rows of Counter_tracker.csv. The app keeps its own copy in the hidden .work folder: a
    deleted file, a deleted row or a number typed higher is put back from it (each text keeps the
    lower number), so no number is handed out twice. Without a copy, a file that can't be read
    stops the app from taking numbers."""
    if path is not None:
        return _read_counter_file(path) if os.path.exists(path) else []
    _check_shared(project)
    path = counters_path(project)
    backup = counter_backup_path(project) if path == local_counters_path(project) and not is_custom(project) else None
    saved = []
    if backup and os.path.exists(backup):
        try:
            saved = _read_counter_file(backup)
        except (OSError, ValueError, csv.Error):
            saved = []
    problem = None
    try:
        rows = _read_counter_file(path) if os.path.exists(path) else []
        if not os.path.exists(path) and saved:
            problem = "missing"
    except (OSError, ValueError, csv.Error):
        if not saved:
            raise CounterFileError(f"{path} can't be read (was it changed or saved from Excel?). Put back the last good "
                                   f"copy, or fix the row that changed, then try again. The app won't hand out numbers "
                                   f"until then, so nothing is made twice.")
        rows, problem = [], "unreadable"
    index = {_row_key(r["Kind"], r.get("File type"), r["Text"]): r for r in rows}
    fixed = []
    for r in saved:
        k = _row_key(r["Kind"], r.get("File type"), r["Text"])
        mine = index.get(k)
        if mine is None:
            index[k] = dict(r)
            rows.append(index[k])
            fixed.append(f"{r['Kind']} {r['Text']} {r.get('File type') or ''}".strip() + f": put back at {r['Next number']}")
        elif mine["Next number"] > r["Next number"]:
            fixed.append(f"{r['Kind']} {r['Text']} {r.get('File type') or ''}".strip()
                         + f": {mine['Next number']} -> {r['Next number']}")
            mine["Next number"] = r["Next number"]
    if fixed or problem:
        REPAIRED[project] = {"problem": problem, "fixed": fixed}
    return rows


def _row_key(kind, typ, text):
    return (kind, "" if kind == TXN_KIND else str(typ or ""), tkey(text))


def save_counters(project, changes):
    """changes: [(kind, file type or None, text as typed, next number)]. Writes Counter_tracker.csv
    in one go; if it is open in Excel (Windows then doesn't let other programs write it), says so."""
    rows = counter_rows(project)
    index = {_row_key(r["Kind"], r.get("File type"), r["Text"]): r for r in rows}
    who = _who()
    stamp = f"{who['date']} {who['time']}"
    for kind, ext, text, value in changes:
        typ = "" if kind == TXN_KIND else (ext if str(ext).startswith(".") else "." + str(ext))
        k = _row_key(kind, typ, text)
        r = index.get(k)
        if r is None:
            r = {"Kind": kind, "Text": text, "File type": "any" if kind == TXN_KIND else typ}
            index[k] = r
            rows.append(r)
        if r.get("Next number") != value:
            r["Next number"] = value
            r["Last used"], r["Last used by"] = stamp, f"{who['user_id']} on {who['computer']}"
    path = counters_path(project)
    rows = sorted(rows, key=lambda r: (r["Kind"] != NAME_KIND, tkey(r["Text"]), r.get("File type", "")))
    repaired = REPAIRED.pop(project, None)
    if repaired and repaired.get("problem") == "unreadable":
        try:
            shutil.copy2(path, path[:-4] + time.strftime("_unreadable_%Y%m%d_%H%M%S.csv"))
        except OSError:
            pass
    if not _write_counters(path, rows):
        raise CounterFileError(f"{path} is open in another program (Excel?). Close it and try again; nothing was made.")
    if path != local_counters_path(project):
        _write_counters(local_counters_path(project), rows)     # this computer keeps a copy
    elif not is_custom(project):
        _write_counters(counter_backup_path(project), rows)     # the app's own copy, in .work
    if repaired:
        what = {"missing": "Counter_tracker.csv was missing", "unreadable": "Counter_tracker.csv couldn't be read (kept aside)"}
        lines = ([what[repaired["problem"]]] if repaired.get("problem") else []) + repaired.get("fixed", [])
        row = _base_row(_who(), project, "Repair counters", "Done")
        row["Notes"] = "Put back from the app's own copy: " + "; ".join(lines)
        row["Details (for the app)"] = json.dumps({"kind": "repair"}, ensure_ascii=False)
        app_log_add(row)


def _write_counters(path, rows):
    tmp = f"{path}.{os.getpid()}.{threading.get_ident()}.tmp"
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(tmp, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.DictWriter(f, fieldnames=COUNTER_COLUMNS, extrasaction="ignore")
            w.writeheader()
            for r in rows:
                n = int(r["Next number"])
                w.writerow({**r, "Next number": _num_cell(n)})
        os.replace(tmp, path)
        return True
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass
        return False


def bring_in_local(project):
    """Shared counter on: numbers this computer took on its own (before it was switched on) are
    added, so the shared counter carries on below them."""
    local = local_counters_path(project)
    if counters_path(project) != local and os.path.exists(local):
        try:
            rows = counter_rows(project, local)
        except CounterFileError:
            return
        merge_counter_rows(project, rows)


def load_txn_texts(project):
    """{TxnID text (lower case): next number}. A text that isn't here yet starts at the beginning."""
    return {tkey(r["Text"]): r["Next number"] for r in counter_rows(project) if r["Kind"] == TXN_KIND}


def load_name_texts(project):
    """{file type: {file name text (lower case): next file number}}."""
    out = {}
    for r in counter_rows(project):
        if r["Kind"] == NAME_KIND:
            out.setdefault(type_key(r.get("File type") or ""), {})[tkey(r["Text"])] = r["Next number"]
    return out


def merge_counter_rows(project, rows):
    """Imported counters: each text keeps the lower number (counters count down)."""
    mine = {_row_key(r["Kind"], r.get("File type"), r["Text"]): r["Next number"] for r in counter_rows(project)}
    changes = []
    for r in rows:
        try:
            kind, text, typ, n = r.get("Kind"), str(r.get("Text") or ""), r.get("File type"), _parse_num(r.get("Next number"))
        except ValueError:
            continue
        if kind not in (TXN_KIND, NAME_KIND) or not text.strip():
            continue
        typ = "" if kind == TXN_KIND else typ
        cur = mine.get(_row_key(kind, typ, text))
        if cur is None or n < cur:
            changes.append((kind, typ or None, text, n))
    if changes:
        save_counters(project, changes)
    return len(changes)


def name_text(naming):
    """Netpay: the file name in front of the file number, e.g. Filename1_."""
    return be.naming_spec(naming)["name"]


def _type_fn_file(project, ext):
    for fname, key in _counter_files(project, ext):
        if key == "fn":
            return os.path.join(tracker_dir_for(project, ext), fname)
    return None


def name_seed(project, ext):
    return start_values(project, ext)["fn"]


def txn_next_for(project, texts):
    """The next TxnID number for these texts: where the lowest of them got to (a new text starts at
    the beginning)."""
    data = load_txn_texts(project)
    return min((data.get(tkey(t), NETPAY_SEED) for t in texts), default=NETPAY_SEED)


def fn_next_for(project, ext, naming):
    data = load_name_texts(project)
    return data.get(type_key(ext), {}).get(tkey(name_text(naming)), name_seed(project, ext))


def tracker_root(project):
    """Own projects: Projects\\<project>\\Tracker. Netpay: a hidden .work folder (the engine's working
    copies; Counter_tracker.csv keeps the numbers)."""
    return os.path.join(project_dir(project), "Tracker" if is_custom(project) else ".work")


def _hide(path):
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.kernel32.SetFileAttributesW(str(path), 0x02)
        except Exception:
            pass


def shared_txn_path(project):
    return os.path.join(tracker_root(project), be.SHARED_TXN_FILE)


def share_txn_counter(project, tdir):
    """Netpay: the engine takes TxnIDs from one working file shared by every file type; before each
    batch the app puts the number of the batch's TxnID text there."""
    mark = os.path.join(tdir, be.SHARED_TXN_MARK)
    shared = shared_txn_path(project)
    if os.path.exists(mark) and os.path.exists(shared):
        return
    with be._FileLock(os.path.join(os.path.dirname(shared), ".tracker.lock")):
        if not os.path.exists(shared):
            be.Tracker._write(shared, NETPAY_SEED)
        if not os.path.exists(mark):
            with open(mark, "w", encoding="utf-8") as f:
                f.write("Working copy for the engine. The numbers are kept in Counter_tracker.csv.\n")


def tracker_for(project, extension):
    tdir = ensure_tracker(project, extension)
    return be.Tracker(tdir, kind="excel" if is_custom(project) else be.tracker_kind(extension))


def default_output_for(project):
    return os.path.join(project_dir(project), "Output")


def reset_counters(project, extension, everything, values):
    """Sets the counters of one file type (or every file type of the project) to new numbers,
    and writes what changed to the app log."""
    clean = {}
    for key in ("fn", "txn", "pfn", "ptxn"):
        if values.get(key) in (None, ""):
            continue
        try:
            v = int(values[key])
        except (TypeError, ValueError):
            raise ValueError("The new numbers must be whole numbers.")
        if v < be.LOWEST_ALLOWED_NUMBER:
            raise ValueError(f"The new numbers must be {be.LOWEST_ALLOWED_NUMBER} or more.")
        clean[key] = v
    if not clean:
        raise ValueError("Type at least one new number.")
    root = tracker_root(project)
    if everything:
        exts = [n[len("Tracker_"):] for n in sorted(os.listdir(root)) if n.startswith("Tracker_")] if os.path.isdir(root) else []
        exts = [("." + e) if e != "other" else be.ANY_FILE for e in exts] or [extension]
    else:
        exts = [extension]
    lines = []
    if not is_custom(project) and ("txn" in clean or "fn" in clean):
        with numbers_lock(project):
            todo = []
            if "txn" in clean:
                texts = [str(t) for t in (values.get("texts") or []) if str(t).strip()]
                if not texts:
                    raise ValueError("Type the TxnID text in step 6 first; its counter is the one that is reset.")
                data = load_txn_texts(project)
                for t in texts:
                    lines.append(f"TxnID counter for {t}: {data.get(tkey(t), 'new')} -> {clean['txn']}")
                    todo.append((TXN_KIND, None, t, clean["txn"]))
            if "fn" in clean:
                nm_text = str(values.get("name_text") or "").strip()
                if not nm_text.strip("_ "):
                    raise ValueError("Type the file name (naming prefix) first; its file number counter is the one that is reset.")
                data = load_name_texts(project)
                k = tkey(name_text(nm_text))
                for ext in exts:
                    lines.append(f"File number counter for {name_text(nm_text)} ({type_key(ext)}): "
                                 f"{data.get(type_key(ext), {}).get(k, 'new')} -> {clean['fn']}")
                    todo.append((NAME_KIND, ext, name_text(nm_text), clean["fn"]))
            save_counters(project, todo)
    for ext in exts:
        tdir = ensure_tracker(project, ext)
        with be._FileLock(os.path.join(root if not is_custom(project) else tdir, ".tracker.lock")):
            for fname, key in _counter_files(project, ext):
                if key not in clean or (key in ("txn", "fn") and not is_custom(project)):
                    continue
                path = os.path.join(tdir, fname)
                try:
                    old = be.Tracker._read(path)
                except be.TrackerError:
                    old = "?"
                be.Tracker._write(path, clean[key])
                lines.append(f"Tracker_{type_key(ext)}\\{fname}: {old} -> {clean[key]}")
    if everything and is_custom(project):
        meta_path = os.path.join(PROJECTS_ROOT, project, PROJECT_FILE)
        meta = _project_meta(project)
        for key, mk in (("fn", "file_start"), ("txn", "txn_start"), ("pfn", "prefix_file_start"), ("ptxn", "prefix_txn_start")):
            if key in clean:
                meta[mk] = clean[key]
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2, ensure_ascii=False)
    log_reset(project, lines)
    return len(exts)


def create_project(name, file_start, txn_start, p_file_start=None, p_txn_start=None):
    if not name.strip():
        raise ValueError("Type a name for the project.")
    name = be.safe_name(name)
    folder = os.path.join(PROJECTS_ROOT, name)
    if (name.lower() not in {p.lower() for p in all_projects()} and os.path.isfile(os.path.join(folder, REMOVED_FILE))
            and not os.path.exists(os.path.join(folder, PROJECT_FILE))):
        os.replace(os.path.join(folder, REMOVED_FILE), os.path.join(folder, PROJECT_FILE))
        return folder
    if name.lower() in {p.lower() for p in all_projects()} or os.path.exists(os.path.join(PROJECTS_ROOT, name)):
        raise ValueError(f"A project called {name} already exists.")
    p_file_start = file_start if p_file_start is None else p_file_start
    p_txn_start = txn_start if p_txn_start is None else p_txn_start
    for label, v in (("First file number", file_start), ("First TxnID number", txn_start),
                     ("First prefix file number", p_file_start), ("First prefix number", p_txn_start)):
        if not isinstance(v, int) or v < be.LOWEST_ALLOWED_NUMBER:
            raise ValueError(f"{label} must be a whole number from {be.LOWEST_ALLOWED_NUMBER}.")
    folder = os.path.join(PROJECTS_ROOT, name)
    os.makedirs(os.path.join(folder, "Tracker"))
    os.makedirs(os.path.join(folder, "Output"), exist_ok=True)
    with open(os.path.join(folder, PROJECT_FILE), "w", encoding="utf-8") as f:
        json.dump({"name": name, "created": time.strftime("%Y-%m-%d %H:%M:%S"),
                   "file_start": file_start, "txn_start": txn_start,
                   "prefix_file_start": p_file_start, "prefix_txn_start": p_txn_start}, f, indent=2,
                  ensure_ascii=False)
    return folder


REMOVED_FILE = "project.removed.json"


def removed_projects():
    """Projects taken out of the list whose folders are still there."""
    try:
        names = [n for n in os.listdir(PROJECTS_ROOT)
                 if os.path.isfile(os.path.join(PROJECTS_ROOT, n, REMOVED_FILE))
                 and not os.path.isfile(os.path.join(PROJECTS_ROOT, n, PROJECT_FILE))]
    except OSError:
        return []
    return sorted(names, key=str.lower)


def restore_project(name):
    folder = os.path.join(PROJECTS_ROOT, name)
    if name not in removed_projects():
        raise ValueError("That project can't be restored: its folder is gone.")
    if name.lower() in {p.lower() for p in all_projects()}:
        raise ValueError(f"A project called {name} already exists.")
    os.replace(os.path.join(folder, REMOVED_FILE), os.path.join(folder, PROJECT_FILE))
    return folder


def recycle_bin_ok(path):
    """True when Windows can put this folder in the Recycle Bin (not on a network drive)."""
    if os.name != "nt":
        return True
    full = os.path.abspath(path)
    if full.startswith("\\\\"):
        return False
    try:
        import ctypes
        return ctypes.windll.kernel32.GetDriveTypeW(os.path.splitdrive(full)[0] + "\\") == 3
    except Exception:
        return False


def open_files(folder, limit=5):
    """Files in the folder that another program has open (Windows), so nothing is deleted halfway."""
    if os.name != "nt":
        return []
    import ctypes
    from ctypes import wintypes
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.CreateFileW.restype = wintypes.HANDLE
    k32.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, wintypes.LPVOID,
                                wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
    k32.CloseHandle.argtypes = [wintypes.HANDLE]
    bad = wintypes.HANDLE(-1).value
    found = []
    for root, _dirs, files in os.walk(folder):
        for fn in files:
            path = os.path.join(root, fn)
            h = k32.CreateFileW(path, 0x80000000, 0, None, 3, 0x80, None)
            if h == bad:
                if ctypes.get_last_error() in (32, 33):
                    found.append(os.path.relpath(path, folder))
                    if len(found) >= limit:
                        return found
            else:
                k32.CloseHandle(h)
    return found


def to_recycle_bin(folder):
    """Moves the folder to the Recycle Bin. Elsewhere than Windows it goes to a Recycle Bin folder
    next to Projects."""
    if os.name != "nt":
        bin_dir = os.path.join(os.path.dirname(PROJECTS_ROOT), "Recycle Bin")
        os.makedirs(bin_dir, exist_ok=True)
        shutil.move(folder, os.path.join(bin_dir, f"{os.path.basename(folder)} {time.strftime('%Y%m%d-%H%M%S')}"))
        return
    import ctypes
    from ctypes import wintypes

    class SHFILEOPSTRUCTW(ctypes.Structure):
        _fields_ = [("hwnd", wintypes.HWND), ("wFunc", wintypes.UINT), ("pFrom", wintypes.LPCWSTR),
                    ("pTo", wintypes.LPCWSTR), ("fFlags", ctypes.c_ushort), ("fAnyOperationsAborted", wintypes.BOOL),
                    ("hNameMappings", wintypes.LPVOID), ("lpszProgressTitle", wintypes.LPCWSTR)]
    op = SHFILEOPSTRUCTW(None, 3, os.path.abspath(folder) + "\0", None, 0x0040 | 0x0010 | 0x0004 | 0x0400, False, None, None)
    rc = ctypes.windll.shell32.SHFileOperationW(ctypes.byref(op))
    if rc or op.fAnyOperationsAborted or os.path.exists(folder):
        raise OSError(f"Windows couldn't move the folder to the Recycle Bin (code {rc}). Close any program or File Explorer window using it and try again.")


def delete_project(project, delete_folder):
    """Takes one of your own projects out of the app. With delete_folder its whole folder
    (trackers, setups and its Output folder) goes to the Recycle Bin; without, the folder stays
    and the project is listed under Removed projects."""
    if project in free_builtin() or not is_custom(project):
        raise ValueError("Only projects you created can be deleted.")
    folder = os.path.realpath(project_dir(project))
    root = os.path.realpath(PROJECTS_ROOT)
    if os.path.dirname(folder) != root:
        raise ValueError("This project's folder isn't inside the Projects folder, so it isn't deleted.")
    lock = os.path.join(folder, "Tracker", LOCK_NAME)
    if os.path.exists(lock) and time.time() - os.path.getmtime(lock) < LOCK_STALE:
        raise ValueError("A batch for this project is running. Wait for it to finish, then delete the project.")
    if delete_folder:
        busy = open_files(folder)
        if busy:
            names = ", ".join(busy[:-1]) + (" and " if len(busy) > 1 else "") + busy[-1]
            raise ValueError(f"{names} {'is' if len(busy) == 1 else 'are'} open in another program. Close "
                             f"{'it' if len(busy) == 1 else 'them'} and try again. Nothing was deleted.")
        to_recycle_bin(folder)
    else:
        os.replace(os.path.join(folder, PROJECT_FILE), os.path.join(folder, REMOVED_FILE))
    return folder


def setups_path(project):
    return os.path.join(PROJECTS_ROOT, project, "setups.json")


def load_setups(project):
    try:
        with open(setups_path(project), encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def save_setups(project, data):
    _write_json(setups_path(project), data)


def preview_tracker(project, extension):
    """A throwaway copy of the project's tracker, so a preview uses the next numbers without
    taking them."""
    trk = tracker_for(project, extension)
    fn_next, txn_next = trk.peek()
    pfn_next, ptxn_next = trk.peek_prefix()
    tdir = tempfile.mkdtemp(prefix="bulkgen_preview_trk_")
    be.Tracker._write(os.path.join(tdir, "filename_Numbercounter.txt"), fn_next)
    be.Tracker._write(os.path.join(tdir, "TxnID_columnNumberCounter.txt"), txn_next)
    be.Tracker._write(os.path.join(tdir, be.PREFIX_FILENAME_TRACKER), pfn_next)
    be.Tracker._write(os.path.join(tdir, be.PREFIX_TXNID_TRACKER), ptxn_next)
    with open(os.path.join(tdir, be.ONE_TRACKER_MARK), "w") as f:
        f.write("preview")
    return tdir


def run_preview(kind, payload):
    out_dir = tempfile.mkdtemp(prefix="bulkgen_preview_out_")
    tdir = preview_tracker(payload["project"], payload["extension"])
    try:
        if kind == "update":
            src = os.path.join(payload["folder"], payload["names"][0])
            summary = be.run_update(folder=payload["folder"], file_names=payload["names"][:1], what=payload["what"],
                                    naming_prefix=payload["naming_prefix"], updates=payload["updates"],
                                    tracker_dir=tdir, save_mode=be.SAVE_COPIES, output_dir=out_dir, parallel=False,
                                    replaces=payload.get("replaces"), name_replaces=payload.get("name_replaces"))
            if summary["failed"]:
                raise be.TemplateError(summary["failed"][0]["error"])
        else:
            src = payload["template_path"]
            summary = be.run_batch(template_path=src, n_files=1, naming_prefix=payload["naming_prefix"],
                                   updates=payload["updates"], output_dir=out_dir, tracker_dir=tdir, parallel=False)
        out = summary["files"][0]
        changing = kind != "update" or payload["what"] in (be.WHAT_DATA, be.WHAT_BOTH)
        return {"name": os.path.relpath(out, out_dir), "size_before": os.path.getsize(src),
                "size_after": os.path.getsize(out),
                "changes": be.preview_changes(src, out, payload["updates"]) if changing else []}
    finally:
        shutil.rmtree(out_dir, ignore_errors=True)
        shutil.rmtree(tdir, ignore_errors=True)


def resolve_sources(updates):
    """Your own projects: a rule set to "Same numbers as" another rule gets that rule's Start/End
    numbers and a link to it, so it writes the same number row by row."""
    out = [dict(u, logic=dict(u["logic"])) if isinstance(u.get("logic"), dict) else dict(u) for u in updates or []]

    def where(u):
        return u if u.get("txt") else u.setdefault("logic", {})

    for u in out:
        src = str(where(u).get("source") or "new")
        if not src.startswith("rule:"):
            continue
        seen, j = set(), None
        while src.startswith("rule:"):
            try:
                j = int(src[5:])
            except ValueError:
                j = None
                break
            if j in seen or not 0 <= j < len(out):
                j = None
                break
            seen.add(j)
            src = str(where(out[j]).get("source") or "new")
        if j is None or src != "new" or not where(out[j]).get("range"):
            where(u)["source"] = "new"
            continue
        where(u)["range"] = dict(where(out[j])["range"])
        where(u)["link"] = j
        if not str(where(u).get("pad") or "").strip():
            where(u)["pad"] = where(out[j]).get("pad") or ""
    return out


def free_updates(updates, custom):
    """Your own projects have no fixed rules; Netpay keeps its rules. Decided here, not by the page."""
    out = []
    if custom:
        updates = resolve_sources(updates)
    for u in updates or []:
        u = dict(u)
        if u.get("txt"):
            u["free"] = bool(custom)
        elif isinstance(u.get("logic"), dict):
            u["logic"] = {**u["logic"], "free": bool(custom)}
        if not custom:
            u.pop("range", None)
            if isinstance(u.get("logic"), dict):
                u["logic"].pop("range", None)
        out.append(be.number_position(u) if custom else u)
    return out


RANGES_FILE = "number_ranges.json"
DAY_PREFIX = "Tracker_"
NUM_MARK = "#"
_NUM_RE = re.compile(r"(?<!\{)\{[np](?::\d+)?\}(?!\})")
_FILE_RE = re.compile(r"(?<!\{)\{file(?::\d+)?\}(?!\})")


def range_key(u, extension):
    """Where a rule writes, for the log."""
    if u.get("txt"):
        like = u.get("like")
        if isinstance(like, dict):
            return f"Lines like {str(like.get('before') or '').strip()}…{str(like.get('after') or '').strip()}"
        if str(extension).lower() == ".csv":
            return f"Column {u.get('col_from')}, rows {u.get('line_from')}-{u.get('line_to')}"
        return f"Lines {u.get('line_from')}-{u.get('line_to')}, columns {u.get('col_from')}-{u.get('col_to')}"
    return f"Column {str(u.get('col') or '').strip().upper()}, rows {u.get('start')}-{u.get('end')}"


def _unbrace(text):
    return str(text).replace("{{", "{").replace("}}", "}")


def _shape(pattern, file_mark=False):
    """A pattern as its values look on the day: # for the number, today's date filled in."""
    try:
        parts = be.pat.parse(pattern)
    except Exception:
        return _unbrace(_NUM_RE.sub(NUM_MARK, str(pattern))), False
    out, has_file = [], False
    for kind, arg in parts:
        if kind == "lit":
            out.append(arg)
        elif kind in ("n", "p"):
            out.append(NUM_MARK)
        elif kind == "date":
            out.append(be.pat.format_date(arg))
        elif kind == "file" and file_mark:
            out.append(NUM_MARK)
            has_file = True
        else:
            out.append("{" + kind + "}")
    return "".join(out), has_file


def _pad_int(v):
    try:
        return max(0, min(30, int(str(v or "0").strip() or 0)))
    except ValueError:
        return 0


def value_key(u):
    """Numbers inside the files are one series when the text, where the number goes, the padding
    and the separator are all the same: "data:REF-#|6" (# = the number, 6 = padded to 6 digits)."""
    where = u if u.get("txt") else (u.get("logic") or {})
    sep, pad = str(where.get("sep") or ""), _pad_int(where.get("pad"))
    if u.get("txt"):
        if u.get("type") == "txn":
            text = str(u.get("prefix") or "")
            shape = NUM_MARK + sep + text if u.get("number_at") == "start" else text + sep + NUM_MARK
        else:
            shape = _shape(str(u.get("value") or ""))[0]
    elif where.get("mode") == be.MODE_TXN:
        text = str(where.get("txn_prefix") or "")
        shape = NUM_MARK + sep + text if where.get("number_at") == "start" else text + sep + NUM_MARK
    else:
        shape = _shape(str(where.get("pattern") or ""))[0]
    return f"data:{shape}|{pad}"


def name_key(naming):
    """File names are one series when the name, where the number goes, the padding and the
    separator are all the same: "name:Pay_#|3"."""
    name, sep, pad = str(naming.get("name") or ""), str(naming.get("sep") or ""), _pad_int(naming.get("pad"))
    if naming.get("number") == "format":
        body, has_file = _shape(name, file_mark=True)
        shape = body if has_file else body + NUM_MARK
    else:
        text = _unbrace(name)
        shape = NUM_MARK + sep + text if naming.get("number") == "prefix" else text + sep + NUM_MARK
    return f"name:{shape}|{pad}"


def range_info(payload_updates, naming, extension, renaming=True):
    """What the tracker line says about each numbered rule and the file names."""
    def between(sep):
        return "nothing" if not sep else "space" if sep == " " else f'"{sep}"'
    out = {}
    if isinstance(naming, dict) and naming.get("range") and renaming and naming.get("mode") != "same":
        num = naming.get("number")
        out["name"] = {"label": "File name", "text": str(naming.get("name") or ""),
                       "position": "own format" if num == "format" else "before the name" if num == "prefix" else "after the name",
                       "pad": _pad_int(naming.get("pad")), "between": "nothing" if num == "format" else between(str(naming.get("sep") or ""))}
    for i, u in enumerate(payload_updates or []):
        where = u if u.get("txt") else (u.get("logic") or {})
        src = str(where.get("source") or "new")
        if not ((where.get("range") and src == "new") or src.startswith("rule:")):
            continue
        affix = u.get("type") == "txn" if u.get("txt") else where.get("mode") == be.MODE_TXN
        at_start = (u.get("number_at") if u.get("txt") else where.get("number_at")) == "start"
        text = (u.get("prefix") if u.get("txt") else where.get("txn_prefix")) if affix else (u.get("value") if u.get("txt") else where.get("pattern"))
        out[str(i)] = {"label": "In", "where": range_key(u, extension), "text": str(text or ""),
                       "position": ("before the text" if at_start else "after the text") if affix else "own format",
                       "pad": _pad_int(where.get("pad")), "between": between(str(where.get("sep") or "")) if affix else "nothing"}
    return out


def _day_dirs(tdir):
    try:
        names = sorted(os.listdir(tdir))
    except OSError:
        return []
    return [os.path.join(tdir, n) for n in names
            if n.startswith(DAY_PREFIX) and os.path.isdir(os.path.join(tdir, n))]


_LINE_RE = re.compile(r"^From (\d+) to (\d+) \| ([0-9-]+ [0-9:]+)(?: \| (.*?))?(?: \| for: (.*))?$")
_COL_RE = re.compile(r"^Column ([A-Za-z]+|\d+),")
_TXTCOL_RE = re.compile(r"^Lines \d+-\d+, columns (\d+-\d+)$")


def column_id(where):
    """The column a log line's numbers were written to (xlsx/xls letter, csv number, text columns);
    None for file names."""
    m = _COL_RE.match(where or "")
    if m:
        return "col:" + m.group(1).upper()
    m = _TXTCOL_RE.match(where or "")
    if m:
        return "cols:" + m.group(1)
    return "like:" + where[len("Lines like "):] if (where or "").startswith("Lines like ") else None


TRACKER_TXT = "tracker.txt"
_NEW_RE = re.compile(r"Numbers: (\d+) to (\d+) \| Date: (\d\d)/(\d\d)/(\d{4}) \| Time: (\d\d:\d\d:\d\d)([^|]*)")


def _field(line, name):
    m = re.search(rf"(?:^|\| ){re.escape(name)}: (.*?)(?= \| [A-Z][A-Za-z ]*: |$)", line)
    return m.group(1).strip() if m else ""


def _read_logs(tdir):
    """Every line of the dated tracker folders: [{key, first, last, stamp, where, info}].
    Reads tracker.txt (one line per batch) and the older one-file-per-value logs."""
    out = []
    for d in _day_dirs(tdir):
        try:
            files = sorted(os.listdir(d))
        except OSError:
            continue
        for fn in files:
            if not fn.lower().endswith(".txt"):
                continue
            try:
                with open(os.path.join(d, fn), encoding="utf-8") as f:
                    lines = f.read().splitlines()
            except (OSError, UnicodeDecodeError):
                continue
            if fn == TRACKER_TXT:
                for line in lines:
                    m = _NEW_RE.search(line)
                    if not m or " | Key: " not in line:
                        continue
                    key = line.rsplit(" | Key: ", 1)[1].strip()
                    dd, mm, yyyy = m.group(3), m.group(4), m.group(5)
                    info = {"project": _field(line, "Project"), "type": _field(line, "Type"), "files": _field(line, "Files"),
                            "date": f"{dd}/{mm}/{yyyy}", "time": (m.group(6) + m.group(7)).strip(), "by": _field(line, "By")}
                    out.append({"key": key, "first": int(m.group(1)), "last": int(m.group(2)),
                                "stamp": f"{yyyy}-{mm}-{dd} {m.group(6)}", "where": _field(line, "In") or "File names", "info": info})
                continue
            if not lines or not lines[0].startswith("Numbers for: "):
                continue
            head = lines[0][len("Numbers for: "):]
            for line in lines[1:]:
                m = _LINE_RE.match(line.strip())
                if m:
                    old = m.group(5) or head
                    key = ("name:" + old[len("File name: "):] if old.startswith("File name: ") else "data:" + old) + "|0"
                    out.append({"key": key, "first": int(m.group(1)), "last": int(m.group(2)), "stamp": m.group(3),
                                "where": m.group(4) or "", "info": {"date": m.group(3)[8:10] + "/" + m.group(3)[5:7] + "/" + m.group(3)[:4],
                                                                     "time": m.group(3)[11:], "project": "", "type": "", "files": ""}})
    out.sort(key=lambda e: e["stamp"])
    return out


def load_ranges_all(tdir):
    """The number series the page checks against, one per key. File names count within this file
    type; numbers inside the files count across all the project's file types."""
    try:
        with open(os.path.join(tdir, RANGES_FILE), encoding="utf-8") as f:
            saved = json.load(f)
        saved = saved if isinstance(saved, dict) else {}
    except (OSError, ValueError):
        saved = {}
    parent, own = os.path.dirname(tdir), os.path.basename(tdir)
    try:
        types = sorted(n for n in os.listdir(parent) if n.startswith(DAY_PREFIX) and os.path.isdir(os.path.join(parent, n)))
    except OSError:
        types = [own]
    series = {}
    for name in types:
        mine = name == own
        for e in _read_logs(os.path.join(parent, name)):
            if not mine and not e["key"].startswith("data:"):
                continue
            series.setdefault(e["key"], []).append(e)
    out = []
    for key, g in series.items():
        g.sort(key=lambda e: e["stamp"])
        last = g[-1]
        info = saved.get(key)
        step = -1 if (info and int(info.get("end", 0)) < int(info.get("start", 0))) or last["last"] < last["first"] else 1
        lo, hi = min(min(e["first"], e["last"]) for e in g), max(max(e["first"], e["last"]) for e in g)
        nxt = hi + 1 if step > 0 else lo - 1
        end = int(info["end"]) if info and "end" in info else None
        if end is not None and ((step > 0 and nxt > end) or (step < 0 and nxt < end)):
            nxt = None
        if nxt is not None and nxt < 0:
            nxt = None
        out.append({"keys": [key], "cols": [], "next": nxt, "end": end, "step": step,
                    "history": [[min(e["first"], e["last"]), max(e["first"], e["last"]), e["stamp"], e["where"], key, e["info"]]
                                for e in g][-200:]})
    return out


def _now_stamp():
    """Date and time from this computer's clock, with its time zone (e.g. IST, UTC+05:30)."""
    now = time.localtime()
    zone = time.tzname[now.tm_isdst > 0] if time.tzname else ""
    if " " in zone:
        zone = "".join(w[0] for w in zone.split() if w[:1].isalpha()).upper()
    off = time.strftime("%z", now)
    off = f"UTC{off[:3]}:{off[3:]}" if re.match(r"^[+-]\d{4}$", off or "") else ""
    return time.strftime("%Y-%m-%d %H:%M:%S", now), time.strftime("%d/%m/%Y", now), time.strftime("%H:%M:%S", now), \
        " ".join(x for x in (zone, f"({off})" if off else "") if x)


def _log_line(tdir, payload, key, first, last, info):
    """Adds one line for this batch to today's tracker file, Tracker_<type>\\Tracker_<date>\\tracker.txt."""
    stamp, date, clock, zone = _now_stamp()
    day = os.path.join(tdir, DAY_PREFIX + stamp[:10])
    os.makedirs(day, exist_ok=True)
    pad = str(info.get("pad") or 0) if info.get("pad") else "none"
    fields = [f"Project: {payload.get('project') or ''}", f"Type: {payload.get('extension') or ''}",
              f"Files: {payload.get('file_count') or ''}"]
    if info.get("label") == "File name":
        fields.append(f"File name: {info.get('text', '')}")
    else:
        fields += [f"In: {info.get('where', '')}", f"Text: {info.get('text', '')}"]
    fields += [f"Number: {info.get('position', '')}", f"Pad: {pad}", f"Between: {info.get('between', 'nothing')}",
               f"Numbers: {first} to {last}", f"Date: {date}", f"Time: {clock}{(' ' + zone) if zone else ''}", f"By: {who()}", f"Key: {key}"]
    with open(os.path.join(day, TRACKER_TXT), "a", encoding="utf-8", newline="\r\n") as f:
        f.write(" | ".join(x.replace("\r", " ").replace("\n", " ") for x in fields) + "\n")


def save_ranges(payload, summary):
    """After a batch: the numbers each range used are added to today's log
    (Tracker_<type>\\Tracker_<date>\\<what the values look like>.txt), and number_ranges.json keeps
    where each range got to (the file-name numbers also in filename_Numbercounter.txt)."""
    tdir = payload.get("tracker_dir")
    keys = payload.get("range_keys") or {}
    if not tdir or not keys:
        return
    try:
        with open(os.path.join(tdir, RANGES_FILE), encoding="utf-8") as f:
            data = json.load(f)
        data = data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        data = {}
    stamp = time.strftime("%Y-%m-%d %H:%M:%S")
    infos = payload.get("range_info") or {}

    def note(key, rg, used, info):
        start, end = int(rg["start"]), int(rg["end"])
        step = be.pat.range_step(start, end)
        nxt = used[1] + step
        done = (step > 0 and nxt > end) or (step < 0 and nxt < end)
        data[key] = {"start": start, "end": end, "last_used": used, "next": None if done else nxt, "updated": stamp}
        try:
            _log_line(tdir, payload, key, used[0], used[1], info)
        except OSError:
            pass
        return None if done else nxt

    naming = payload.get("naming_prefix")
    if isinstance(naming, dict) and naming.get("range") and summary.get("fn_range") and "name" in keys:
        nxt = note(keys["name"], naming["range"], summary["fn_range"], infos.get("name") or {"label": "File name"})
        if nxt is not None:
            be.Tracker._write(os.path.join(tdir, "filename_Numbercounter.txt"), nxt)
    for r, used in (summary.get("rule_ranges") or {}).items():
        key = keys.get(str(r))
        u = payload["updates"][int(r)]
        rg = u.get("range") if u.get("txt") else (u.get("logic") or {}).get("range")
        if key and rg:
            note(key, rg, used, infos.get(str(r)) or {"label": "In"})
    try:
        _write_json(os.path.join(tdir, RANGES_FILE), data)
    except OSError:
        pass


# ----------------------------------------------------------------- app log
APP_LOG_FILE = "App_log.csv"
APP_LOG_COLUMNS = ["Date", "Time", "Time zone", "Country", "User ID", "Computer", "Project", "Task", "Status",
                   "File type", "File name convention", "File numbers used", "File numbers left", "TxnID text",
                   "TxnIDs used", "TxnIDs left", "Files made", "TxnIDs made", "Time taken (seconds)", "Saved in",
                   "Template or folder", "Notes", "Details (for the app)"]
APP_LOG_LOCK = threading.Lock()
CELL_MAX = 32000          # Excel keeps at most 32,767 characters in a cell


def app_log_path():
    return os.path.join(PROJECTS_ROOT, APP_LOG_FILE)


def _pending_path():
    return os.path.join(PROJECTS_ROOT, ".app_log_waiting.jsonl")


def app_log_add(row):
    """Adds one row to Projects\\App_log.csv. If the file is open in Excel (it can't be written then),
    the row waits and is written with the next one."""
    row = {k: ("" if row.get(k) is None else str(row.get(k))) for k in APP_LOG_COLUMNS}
    with APP_LOG_LOCK:
        os.makedirs(PROJECTS_ROOT, exist_ok=True)
        waiting = []
        try:
            with open(_pending_path(), encoding="utf-8") as f:
                waiting = [json.loads(x) for x in f if x.strip()]
        except (OSError, ValueError):
            waiting = []
        rows = waiting + [row]
        path = app_log_path()
        try:
            new = not os.path.exists(path) or os.path.getsize(path) == 0
            with open(path, "a", encoding="utf-8-sig" if new else "utf-8", newline="") as f:
                w = csv.DictWriter(f, fieldnames=APP_LOG_COLUMNS, extrasaction="ignore")
                if new:
                    w.writeheader()
                w.writerows(rows)
            if waiting:
                os.remove(_pending_path())
            return True
        except OSError:
            try:
                with open(_pending_path(), "a", encoding="utf-8") as f:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
            except OSError:
                pass
            return False


def app_log_rows():
    """Every row of the app log (and rows still waiting to be written), oldest first."""
    rows = []
    try:
        with open(app_log_path(), encoding="utf-8-sig", newline="") as f:
            rows = [dict(r) for r in csv.DictReader(f)]
    except OSError:
        rows = []
    try:
        with open(_pending_path(), encoding="utf-8") as f:
            rows += [json.loads(x) for x in f if x.strip()]
    except (OSError, ValueError):
        pass
    return rows


def _details(row):
    try:
        d = json.loads(row.get("Details (for the app)") or "{}")
        return d if isinstance(d, dict) else {}
    except ValueError:
        return {}


def _base_row(who, project="", task="", status=""):
    return {"Date": who.get("date"), "Time": who.get("time"),
            "Time zone": f"{who.get('timezone', '')} (UTC{who.get('utc_offset', '')})".strip(),
            "Country": who.get("country"), "User ID": who.get("user_id"), "Computer": who.get("computer"),
            "Project": project, "Task": task, "Status": status}


def _country():
    if os.name == "nt":
        try:
            import ctypes
            k = ctypes.windll.kernel32
            geo = k.GetUserGeoID(16)
            buf = ctypes.create_unicode_buffer(128)
            if k.GetGeoInfoW(geo, 8, buf, 128, 0):
                return buf.value
        except Exception:
            pass
    try:
        import locale
        loc = locale.getlocale()[0] or ""
    except Exception:
        loc = ""
    if "_" in loc:
        return loc.split("_", 1)[1].split(".")[0]
    return "" if loc in ("C", "POSIX") else loc


def _who():
    import getpass
    import platform
    try:
        user = getpass.getuser()
    except Exception:
        user = os.environ.get("USERNAME") or os.environ.get("USER") or ""
    lt = time.localtime()
    off = time.strftime("%z", lt)
    zone = time.tzname[lt.tm_isdst > 0] if time.tzname else ""
    return {
        "date": time.strftime("%d-%m-%Y", lt), "time": time.strftime("%H:%M:%S", lt),
        "timezone": zone, "utc_offset": f"{off[:3]}:{off[3:]}" if len(off) == 5 else off,
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "country": _country(), "user_id": user, "domain": os.environ.get("USERDOMAIN", ""),
        "computer": os.environ.get("COMPUTERNAME") or socket.gethostname(),
        "windows": platform.platform(),
        "app": {"name": APP_NAME, "engine": getattr(be, "ENGINE_VERSION", None),
                "window": "own window" if "WindowApi" in globals() else "Edge"},
    }


class AppLogHandler(logging.Handler):
    """Errors go into the app log as a row of their own."""

    def emit(self, record):
        try:
            text = record.getMessage()
            last = [x for x in text.strip().splitlines() if x.strip()][-1:] or [""]
            row = _base_row(_who(), task="Error", status="Failed")
            row["Notes"] = (text.splitlines()[0][:300] + (" | " + last[0][:300] if last[0] not in text.splitlines()[0] else ""))
            row["Details (for the app)"] = json.dumps({"kind": "error", "text": text[:CELL_MAX - 200]}, ensure_ascii=False)
            app_log_add(row)
        except Exception:
            pass


def _file_sha256(path):
    import hashlib
    h = hashlib.sha256()
    try:
        with open(path, "rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
    except OSError:
        return ""
    return h.hexdigest()


def _without_ranges(obj):
    if isinstance(obj, dict):
        return {k: _without_ranges(v) for k, v in obj.items() if k not in ("range", "rKey", "touched")}
    if isinstance(obj, list):
        return [_without_ranges(v) for v in obj]
    return obj


def _signature(parts):
    import hashlib
    return hashlib.sha256(json.dumps(parts, sort_keys=True, ensure_ascii=False, default=str).encode("utf-8")).hexdigest()[:20]


def _numbered(u):
    where = u if u.get("txt") else (u.get("logic") or {})
    if u.get("txt"):
        if u.get("type") == "txn":
            return (True, False)
        if u.get("type") == "pattern":
            return be.pat.n_roles(str(u.get("value") or ""))
        return (False, False)
    if where.get("mode") == be.MODE_TXN:
        return (True, False)
    if where.get("mode") == be.MODE_PATTERN:
        return be.pat.n_roles(str(where.get("pattern") or ""))
    return (False, False)


def _own_range(u):
    rg = u.get("range") if u.get("txt") else (u.get("logic") or {}).get("range")
    return rg if isinstance(rg, dict) and str(rg.get("start", "")).strip() != "" else None


def _rows_of(u):
    try:
        if u.get("txt"):
            return int(u.get("line_to")) - int(u.get("line_from")) + 1
        return int(u.get("end")) - int(u.get("start")) + 1
    except (TypeError, ValueError):
        return 1


def _name_series(naming):
    return name_key(naming) if isinstance(naming, dict) else f"name:{be.naming_spec(naming)['name']}#"


def _shown_key(key):
    p = key.endswith("|p")
    key = key[:-2] if p else key
    k = key.split(":", 1)[-1].rsplit("|", 1)[0] if key.startswith(("data:", "name:")) else key
    return k.replace(NUM_MARK, "#") + (" (prefix numbers)" if p else "")


def history_plan(kind, data, project, ext, naming, updates, renaming, n, folder=None, template=None):
    """What the app log needs to know about this run before it starts (to warn about repeats)."""
    raw = list(data.get("updates") or []) if updates else []
    sig_parts = {"kind": kind, "project": project, "type": ext, "what": data.get("what"),
                 "naming": _without_ranges(naming) if renaming else None, "updates": _without_ranges(raw),
                 "replaces": data.get("replaces") or [], "name_replaces": data.get("name_replaces") or []}
    if kind == "create":
        sig_parts.update({"template": (template or {}).get("sha256"), "n_files": n})
    else:
        sig_parts["folder"] = os.path.normcase(os.path.abspath(folder or ""))
    return {"kind": kind, "project": project, "type": ext, "signature": _signature(sig_parts),
            "folder": folder, "template": template, "renaming": renaming}


def read_history():
    """The app log's batch rows as dictionaries the checks use."""
    out = []
    for r in app_log_rows():
        if r.get("Task") not in ("Create", "Update"):
            continue
        d = _details(r)
        out.append({"date": r.get("Date"), "time": r.get("Time"), "project": r.get("Project"),
                    "file_type": r.get("File type"), "task": r.get("Task", "").lower(),
                    "status": "done" if r.get("Status") == "Done" else "failed",
                    "files_done": int(r.get("Files made") or 0) if str(r.get("Files made") or "").isdigit() else 0,
                    "output_dir": r.get("Saved in"), "folder": d.get("folder"),
                    "signature": d.get("sig"), "own": d.get("own") or []})
    return out


def history_warnings(plan):
    """Earlier batches in the app log that this one would repeat."""
    warns = []
    today = time.strftime("%d-%m-%Y")
    for e in reversed(read_history()):
        if e.get("status") != "done" or e.get("project") != plan["project"] or e.get("file_type") != plan["type"]:
            continue
        if e.get("signature") != plan["signature"]:
            continue
        where = e.get("output_dir") or e.get("folder") or ""
        if plan["kind"] == "create" and e.get("date") == today:
            warns.append(f"Same template and same settings: {e.get('files_done', 0):,} files were already made this "
                         f"way today at {e.get('time', '')}" + (f" (in {where})" if where else "") + ".")
        elif plan["kind"] == "update":
            warns.append(f"Same update: this change was already made to the files in {plan['folder']} on "
                         f"{e.get('date', '')} {e.get('time', '')}.")
        if warns:
            break
    return warns


def _arrow(first, last):
    return f"{first}" if first == last else f"{first} → {last}"


def _left(last, end=None):
    """What is still free after the last number used: towards End, or down to 1."""
    if end is None:
        nxt = last - 1
        return "none" if nxt < 1 else _arrow(nxt, 1)
    step = 1 if end >= last else -1
    nxt = last + step
    return "none" if (step > 0 and nxt > end) or (step < 0 and nxt < end) else _arrow(nxt, end)


def history_add(payload, summary=None, error=None, files=None):
    """One row in the app log for this batch: who, when, what was made, the numbers used and left."""
    plan = payload.get("history") or {}
    try:
        who = payload.get("who") or _who()
        project, ext = payload.get("project"), payload.get("extension")
        row = _base_row(who, project, "Create" if plan.get("kind") == "create" else "Update",
                        "Failed" if error else "Done")
        row["File type"] = ext
        naming = payload.get("naming_prefix")
        if plan.get("renaming") and naming:
            row["File name convention"] = _shown_key(_name_series(naming)) + (ext if ext != be.ANY_FILE else "")
        elif plan.get("kind") == "update":
            row["File name convention"] = "names kept" if not payload.get("name_replaces") else "part of the names replaced"
        row["Saved in"] = (summary or {}).get("output_dir") or payload.get("output_dir")
        row["Template or folder"] = (plan.get("template") or {}).get("name") if plan.get("kind") == "create" else plan.get("folder")
        notes = []
        if error:
            notes.append(str(error))
        if payload.get("warnings"):
            notes.append("Went ahead after a warning: " + " ".join(payload["warnings"]))
        if payload.get("numbers_mode") == "skip":
            notes.append("Used numbers were skipped.")
        elif payload.get("numbers_mode") == "reuse":
            notes.append("Numbers already used were used again (chosen).")
        raw = (payload.get("inputs") or {}).get("updates") or []
        own = []
        if summary:
            names = [os.path.basename(str(x)) for x in (files or [])]
            row["Files made"] = len(names)
            row["Time taken (seconds)"] = round(summary.get("total") or 0, 2)
            fr = summary.get("fn_range")
            if fr and plan.get("renaming"):
                own_names = be.range_file_numbers(naming, 1) is not None if isinstance(naming, dict) else False
                end = int(naming["range"]["end"]) if own_names and str(naming["range"].get("end") or "").strip() else None
                row["File numbers used"] = _arrow(fr[0], fr[1])
                row["File numbers left"] = _left(fr[1], end) if (end is not None or not own_names) else "no limit"
            texts = list(payload.get("txn_texts") or [])
            used, left, made = [], [], 0
            tr = summary.get("txn_range")
            if tr:
                used.append(_arrow(tr[0], tr[1]))
                left.append(_left(tr[1]))
                made += abs(tr[0] - tr[1]) + 1
            for i, rng in sorted((summary.get("rule_ranges") or {}).items(), key=lambda x: int(x[0])):
                i = int(i)
                if i >= len(raw):
                    continue
                u = payload["updates"][i]
                if be.rule_link(u) is not None:
                    continue
                key = value_key(raw[i])
                skip = be.rule_skip(u)
                spans = [list(x) for x in be.pat.FreeRange(rng[0], rng[1], skip).free] if skip else [[rng[0], rng[1]]]
                own.append({"series": key, "spans": spans})
                rg = _own_range(raw[i]) or {}
                shown = _shown_key(key)
                texts.append(shown) if shown not in texts else None
                used.append(f"{shown}: " + ", ".join(_arrow(a, b) for a, b in spans))
                try:
                    left.append(f"{shown}: {_left(rng[1], int(rg['end']))}")
                except (KeyError, TypeError, ValueError):
                    pass
                made += sum(abs(b - a) + 1 for a, b in spans)
            row["TxnID text"] = ", ".join(texts)
            row["TxnIDs used"] = "; ".join(used)
            row["TxnIDs left"] = "; ".join(left)
            row["TxnIDs made"] = made if (used or texts) else ""
        row["Notes"] = " ".join(notes)
        series = []
        if summary and is_custom(project):
            series = [{"kind": "data", "key": o["series"], "spans": o["spans"]} for o in own]
            for i, u in enumerate(raw):
                where = u if u.get("txt") else (u.get("logic") or {})
                if i in {int(k) for k in (summary.get("rule_ranges") or {})} or str(where.get("source") or "new") != "new":
                    continue
                n_role, p_role = _numbered(u)
                for on, rng in ((n_role, summary.get("txn_range")), (p_role, summary.get("prefix_range"))):
                    if on and rng:
                        series.append({"kind": "data", "key": value_key(u), "spans": [sorted(rng)]})
            fr = summary.get("fn_range")
            if fr and plan.get("renaming") and isinstance(naming, dict):
                series.append({"kind": "name", "key": name_key(naming), "ext": ext, "spans": [sorted(fr)]})
        details = {"kind": plan.get("kind"), "sig": plan.get("signature"), "folder": plan.get("folder"), "own": own,
                   "series": series,
                   "counter": None if is_custom(project) else counters_path(project),
                   "utc": who.get("utc"), "domain": who.get("domain"), "windows": who.get("windows"),
                   "app": who.get("app"), "save_mode": payload.get("save_mode"), "inputs": payload.get("inputs")}
        text = json.dumps(details, ensure_ascii=False, default=str)
        if len(text) > CELL_MAX:
            details["inputs"] = "(too long to keep)"
            text = json.dumps(details, ensure_ascii=False, default=str)
        row["Details (for the app)"] = text
        app_log_add(row)
    except Exception:
        LOG.error("app log row not written: %s", traceback.format_exc())


def log_reset(project, lines):
    """Resets go into the app log too, with the old and new numbers."""
    who = _who()
    row = _base_row(who, project, "Reset counters", "Done")
    row["Notes"] = "; ".join(lines)
    row["Details (for the app)"] = json.dumps({"kind": "reset", "utc": who.get("utc")}, ensure_ascii=False)
    app_log_add(row)


def history_rows(limit=200):
    rows = []
    for r in reversed(app_log_rows()):
        rows.append({k: r.get(k, "") for k in APP_LOG_COLUMNS[:-1]})
        if len(rows) >= limit:
            break
    return rows


# ----------------------------------------------------------------- own-project numbers (from the app log)
def numbers_used(project, key):
    """[[first, last], ...] already used for this series in this project, from the app log."""
    spans = []
    for e in read_history():
        if e.get("project") == project and e.get("status") == "done":
            for o in e.get("own") or []:
                if o.get("series") == key:
                    spans += [s for s in o.get("spans") or [] if isinstance(s, list) and len(s) == 2]
    return spans


def _merge(spans):
    out = []
    for a, b in sorted((min(a, b), max(a, b)) for a, b in spans):
        if out and a <= out[-1][1] + 1:
            out[-1][1] = max(out[-1][1], b)
        else:
            out.append([a, b])
    return out


def _span_text(spans, limit=6):
    if not spans:
        return "none"
    shown = [f"{a}" if a == b else f"{a}–{b}" for a, b in spans[:limit]]
    more = len(spans) - limit
    return ", ".join(shown) + (f" and {more} more" if more > 0 else "")


def _id_text(key, num):
    """A number as it appears in the files: "data:TX#|3" and 7 -> "TX007"."""
    body = key.split(":", 1)[-1]
    shape, _, pad = body.rpartition("|")
    try:
        pad = int(pad or 0)
    except ValueError:
        shape, pad = body, 0
    return shape.replace(NUM_MARK, str(num).zfill(pad))


def _ids_text(key, spans, limit=4):
    """[[7, 9], [13, 15]] -> "TX7 to TX9, and TX13 to TX15"."""
    parts = [_id_text(key, a) if a == b else f"{_id_text(key, a)} to {_id_text(key, b)}" for a, b in spans[:limit]]
    more = len(spans) - limit
    if more > 0:
        parts.append(f"{more} more group{'s' if more > 1 else ''}")
    return parts[0] if len(parts) == 1 else ", ".join(parts[:-1]) + " and " + parts[-1]


def numbers_review(project, raw, updates, n, mode):
    """Own projects: numbers of rules with their own Start/End that were already used in this project.
    Returns (duplicates to show, errors). With mode "skip" the used numbers are left out of the rules."""
    if not is_custom(project):
        return [], []
    dups, errors = [], []
    for i, u in enumerate(raw or []):
        where = u if u.get("txt") else (u.get("logic") or {})
        if str(where.get("source") or "new") != "new" or not any(_numbered(u)):
            continue
        rg = _own_range(u)
        if not rg:
            continue
        try:
            start, end = int(rg["start"]), int(rg["end"])
        except (TypeError, ValueError, KeyError):
            continue
        key = value_key(u)
        used = numbers_used(project, key)
        if not used:
            continue
        lo, hi = min(start, end), max(start, end)
        used_here = _merge([[max(a, lo), min(b, hi)] for a, b in _merge(used) if a <= hi and b >= lo])
        if not used_here:
            continue
        step = be.pat.range_step(start, end)
        need = n * _rows_of(u)
        last = start + step * (need - 1)
        last = min(last, end) if step > 0 else max(last, end)
        p_lo, p_hi = min(start, last), max(start, last)
        dup = [[max(a, p_lo), min(b, p_hi)] for a, b in used_here if a <= p_hi and b >= p_lo]
        if not dup:
            continue
        fr = be.pat.FreeRange(start, end, used_here)
        label = (f"Lines {u.get('line_from')}–{u.get('line_to')}" if u.get("txt")
                 else f"Column {str(u.get('col') or '').upper()}, rows {u.get('start')}–{u.get('end')}")
        if step < 0:
            dup = [[b, a] for a, b in reversed(dup)]
            used_here = [[b, a] for a, b in reversed(used_here)]
        dup_count = sum(abs(b - a) + 1 for a, b in dup)
        item = {"rule": i, "label": label, "series": _shown_key(key), "need": need,
                "range": [start, end], "dup_count": dup_count,
                "dup": _span_text(dup), "used": _span_text(used_here),
                "free": _span_text([list(x) for x in fr.free]), "free_count": fr.free_count,
                "enough": fr.free_count >= need,
                "batch_ids": _ids_text(key, [[start, last]]),
                "dup_ids": _ids_text(key, dup),
                "range_from": _id_text(key, start), "range_to": _id_text(key, end),
                "free_ids": _ids_text(key, [list(x) for x in fr.free]) if fr.free else "",
                "skip_ids": _ids_text(key, fr.spans(0, need)) if fr.free_count >= need else ""}
        dups.append(item)
        if mode == "skip":
            if fr.free_count < need:
                errors.append(f"{label} ({item['series']}) needs about {need:,} numbers but only {fr.free_count:,} "
                              f"numbers from {start} to {end} are not used yet. Raise the End number (or change the "
                              f"Start number) and try again.")
            else:
                target = updates[i] if updates[i].get("txt") else updates[i]["logic"]
                target["range"] = {**(target.get("range") or {}), "skip": [[min(a, b), max(a, b)] for a, b in used_here]}
    return dups, errors


# ----------------------------------------------------------------- numbers that could match Netpay's
def _series_parts(key):
    """"data:REF-#|6" -> ("REF-", "", 6): the text before the number, after it, and the padding."""
    body, _, pad = key.split(":", 1)[-1].rpartition("|")
    before, mark, after = body.partition(NUM_MARK)
    return (before, after, _pad_int(pad)) if mark and NUM_MARK not in after else None


def _value(extra, pad, n):
    return int(extra + str(n).zfill(pad))


def _meet(extra, pad, lo, hi, ulo, uhi):
    """The first n in lo..hi whose value (extra digits + padded n, as a number) is in ulo..uhi."""
    lo, hi = min(lo, hi), max(lo, hi)
    if lo > hi or _value(extra, pad, hi) < ulo or _value(extra, pad, lo) > uhi:
        return None
    a, b = lo, hi
    while a < b:
        m = (a + b) // 2
        if _value(extra, pad, m) < ulo:
            a = m + 1
        else:
            b = m
    return a if _value(extra, pad, a) <= uhi else None


def _netpay_match(before, after, text):
    """When the series writes Netpay's text followed only by digits, the digits in front of the
    number (else None)."""
    if after or not before.lower().startswith(text.lower()):
        return None
    extra = before[len(text):]
    return extra if extra == "" or extra.isdigit() else None


def netpay_used():
    """[(kind, file type or "", text, first used, last used, project)] of every built-in project
    with fixed rules: everything from the start number down to the counter's next number."""
    out = []
    for project in all_projects():
        if is_custom(project):
            continue
        try:
            rows = counter_rows(project)
        except be.TrackerError:
            continue
        for r in rows:
            seed = NETPAY_SEED
            nxt = int(r["Next number"])
            if nxt < seed:
                kind = "data" if r["Kind"] == TXN_KIND else "name"
                out.append((kind, "" if kind == "data" else str(r.get("File type") or ""), r["Text"], nxt + 1, seed, project))
    return out


def own_batch_series(raw, naming, ext, n, trk, per_file, p_per, mode, renaming=True):
    """What an own-project batch is about to write: [(kind, key, file type, first, last, where)]."""
    out = []
    fn_next, txn_next = trk.peek()
    pfn_next, ptxn_next = trk.peek_prefix()
    for u in raw or []:
        where = u if u.get("txt") else (u.get("logic") or {})
        if str(where.get("source") or "new") != "new" or not any(_numbered(u)):
            continue
        label = (f"lines {u.get('line_from')}–{u.get('line_to')}" if u.get("txt")
                 else f"column {str(u.get('col') or '').upper()}")
        rg = _own_range(u)
        if rg:
            try:
                start, end = int(rg["start"]), int(rg["end"])
            except (TypeError, ValueError, KeyError):
                continue
            step = be.pat.range_step(start, end)
            last = start + step * (n * _rows_of(u) - 1)
            last = end if mode == "skip" else (min(last, end) if step > 0 else max(last, end))
            out.append(("data", value_key(u), "", start, last, label))
        else:
            n_role, p_role = _numbered(u)
            if n_role and per_file:
                out.append(("data", value_key(u), "", txn_next, txn_next - per_file * n + 1, label))
            if p_role and p_per:
                out.append(("data", value_key(u), "", ptxn_next, ptxn_next - p_per * n + 1, label))
    if renaming and isinstance(naming, dict) and naming.get("mode") != "same":
        own = be.range_file_numbers(naming, n)
        if own:
            first, last = own[0], own[-1]
        else:
            first = pfn_next if be.prefix_file_numbers(naming) else fn_next
            last = first - n + 1
        out.append(("name", name_key(naming), ext, first, last, "file names"))
    return out


def _shown_value(before, after, pad, num):
    return f"{before}{str(num).zfill(pad)}{after}"


def netpay_clash_own(series):
    """Own project or BPH: values this batch would write that Netpay has already made."""
    warns = []
    used = netpay_used()
    for kind, key, ext, first, last, label in series:
        parts = _series_parts(key)
        if not parts:
            continue
        before, after, pad = parts
        for k, typ, text, ulo, uhi, project in used:
            if k != kind or (kind == "name" and typ.lower() != str(ext).lower()):
                continue
            extra = _netpay_match(before, after, text)
            if extra is None:
                continue
            hit = _meet(extra, pad, first, last, ulo, uhi)
            if hit is not None:
                what = "file names" if kind == "name" else "TxnIDs"
                tail = ext if kind == "name" and ext != be.ANY_FILE else ""
                top = min(max(first, last), uhi) if extra == "" else hit
                shown = _shown_value(before, after, pad, top) + tail
                if top != hit:
                    shown += " … " + _shown_value(before, after, pad, hit) + tail
                where = f" ({label})" if kind == "data" else ""
                warns.append(f"These {what}{where} can match {what} already made in {project}: "
                             f"{project} already used {text}{ulo if ulo == uhi else f'{uhi} … {text}{ulo}'}, "
                             f"and this batch would make {shown}. Use another text or other numbers.")
                break
    return warns


def netpay_clash_others(project, ext, texts, txn_first, txn_last, name, fn_first, fn_last):
    """Netpay: TxnIDs and file names this batch would make that another project already wrote."""
    warns, seen = [], set()
    for r in app_log_rows():
        other = r.get("Project")
        if other == project or not is_custom(other or "") or r.get("Status") != "Done":
            continue
        for s in _details(r).get("series") or []:
            parts = _series_parts(str(s.get("key") or ""))
            if not parts:
                continue
            before, after, pad = parts
            if s.get("kind") == "name":
                if not name or str(s.get("ext") or "").lower() != str(ext).lower():
                    continue
                checks = [(name, fn_first, fn_last, "file names")]
            else:
                checks = [(t, txn_first, txn_last, "TxnIDs") for t in texts]
            for text, a, b, what in checks:
                if a is None or (other, text, what) in seen:
                    continue
                extra = _netpay_match(before, after, text)
                if extra is None:
                    continue
                for lo, hi in s.get("spans") or []:
                    hit = _meet(extra, pad, lo, hi, min(a, b), max(a, b))
                    if hit is not None:
                        seen.add((other, text, what))
                        shown = _shown_value(before, after, pad, hit) + (ext if what == "file names" and ext != be.ANY_FILE else "")
                        warns.append(f"Project {other} already made {shown} on {r.get('Date', '')} {r.get('Time', '')}, "
                                     f"and this batch would make the same {what[:-1]}. Use another text.")
                        break
    return warns


def netpay_clash(project, ext, raw, naming, n, trk, per_file, p_per, mode, renaming, updates,
                 txn_total=None, p_total=None):
    """Warnings when this batch could make a TxnID or file name that Netpay (or, for Netpay,
    another project) already made."""
    try:
        if is_custom(project):
            if txn_total is not None:
                per_file = -(-txn_total // max(n, 1))
                p_per = -(-(p_total or 0) // max(n, 1))
            return netpay_clash_own(own_batch_series(raw, naming, ext, n, trk, per_file, p_per, mode, renaming))
        texts = batch_texts(updates)
        total = txn_total if txn_total is not None else per_file * n
        start = txn_next_for(project, texts) if texts and total else None
        fn = fn_next_for(project, ext, naming) if renaming and naming else None
        return netpay_clash_others(project, ext, texts, start, None if start is None else start - total + 1,
                                   name_text(naming) if fn else None, fn, None if fn is None else fn - n + 1)
    except Exception:
        LOG.error("Netpay number check failed: %s", traceback.format_exc())
        return []


# ----------------------------------------------------------------- a new copy of the app
STARTED_MARK = ".started"


def _has_history(root):
    """True when a Projects folder has been used: an app log, Netpay counters or a project of its own."""
    try:
        names = os.listdir(root)
    except OSError:
        return False
    if APP_LOG_FILE in names:
        return True
    for n in names:
        d = os.path.join(root, n)
        if os.path.isfile(os.path.join(d, COUNTER_FILE)) or os.path.isfile(os.path.join(d, PROJECT_FILE)):
            return True
    return False


def first_run():
    """A copy of the app with an unused Projects folder: earlier copies it can bring numbers from."""
    if os.path.exists(os.path.join(PROJECTS_ROOT, STARTED_MARK)) or _has_history(PROJECTS_ROOT):
        return {"show": False}
    home = os.path.expanduser("~")
    bases = {os.path.dirname(BASE_DIR), os.path.dirname(os.path.dirname(BASE_DIR))}
    bases |= {os.path.join(home, x) for x in ("Downloads", "Desktop", "Documents", "OneDrive")}
    seen, found = {os.path.normcase(os.path.abspath(PROJECTS_ROOT))}, []
    direct = [os.path.join(home, "Documents", "BulkFileGenerator", "Projects")]
    for base in sorted(bases):
        for d1 in _subdirs(base):
            direct.append(os.path.join(d1, "Projects"))
            for d2 in _subdirs(d1):
                direct.append(os.path.join(d2, "Projects"))
    for cand in direct:
        key = os.path.normcase(os.path.abspath(cand))
        if key in seen or not os.path.isdir(cand):
            continue
        seen.add(key)
        if _has_history(cand):
            log = os.path.join(cand, APP_LOG_FILE)
            when = os.path.getmtime(log) if os.path.exists(log) else os.path.getmtime(cand)
            found.append({"path": cand, "last": time.strftime("%d-%m-%Y %H:%M", time.localtime(when)), "t": when})
        if len(found) >= 8:
            break
    found.sort(key=lambda f: -f["t"])
    return {"show": True, "root": PROJECTS_ROOT, "found": [{k: v for k, v in f.items() if k != "t"} for f in found]}


def _subdirs(path):
    try:
        return [os.path.join(path, n) for n in sorted(os.listdir(path))[:200]
                if not n.startswith(".") and os.path.isdir(os.path.join(path, n))]
    except OSError:
        return []


def mark_started():
    os.makedirs(PROJECTS_ROOT, exist_ok=True)
    with open(os.path.join(PROJECTS_ROOT, STARTED_MARK), "w", encoding="utf-8") as f:
        f.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n")
    _hide(os.path.join(PROJECTS_ROOT, STARTED_MARK))


def bring_in(folder):
    """Takes what an earlier copy of the app used: its app log rows, its Netpay counters (each text
    keeps the lower number) and its own projects that aren't here. The old folder isn't changed."""
    folder = os.path.abspath(os.path.expandvars(os.path.expanduser(str(folder or "").strip().strip('"'))))
    if os.path.isdir(os.path.join(folder, "Projects")) and not _has_history(folder):
        folder = os.path.join(folder, "Projects")
    if os.path.normcase(folder) == os.path.normcase(os.path.abspath(PROJECTS_ROOT)):
        raise ValueError("That is this copy's own Projects folder. Choose the folder of the earlier copy.")
    if not os.path.isdir(folder) or not _has_history(folder):
        raise ValueError(f"No earlier work found in {folder}. Choose the Projects folder of the earlier copy "
                         f"(it holds App_log.csv or a Netpay folder).")
    done = {"rows": 0, "counters": 0, "projects": [], "skipped": []}
    try:
        with open(os.path.join(folder, APP_LOG_FILE), encoding="utf-8-sig", newline="") as f:
            old_rows = [dict(r) for r in csv.DictReader(f)]
    except OSError:
        old_rows = []
    have = {json.dumps([r.get(k, "") for k in APP_LOG_COLUMNS], ensure_ascii=False) for r in app_log_rows()}
    for r in old_rows:
        k = json.dumps([str(r.get(c, "") or "") for c in APP_LOG_COLUMNS], ensure_ascii=False)
        if k not in have:
            have.add(k)
            app_log_add(r)
            done["rows"] += 1
    for project in all_projects():
        if is_custom(project):
            continue
        rows = []
        for f in (os.path.join(folder, project, COUNTER_FILE), os.path.join(folder, project, ".work", COUNTER_BACKUP)):
            try:
                rows += counter_rows(project, f)
            except (OSError, ValueError, csv.Error, be.TrackerError):
                pass
        lowest = {}
        for r in rows:
            k = _row_key(r["Kind"], r.get("File type"), r["Text"])
            if k not in lowest or r["Next number"] < lowest[k]["Next number"]:
                lowest[k] = r
        if lowest:
            with numbers_lock(project):
                done["counters"] += merge_counter_rows(project, list(lowest.values()))
    for name in _subdirs(folder):
        base = os.path.basename(name)
        if not os.path.isfile(os.path.join(name, PROJECT_FILE)):
            continue
        if os.path.exists(os.path.join(PROJECTS_ROOT, base)):
            done["skipped"].append(base)
            continue
        shutil.copytree(name, os.path.join(PROJECTS_ROOT, base),
                        ignore=shutil.ignore_patterns("Output", "*.lock", "*.tmp", MAKING_MARK))
        done["projects"].append(base)
    mark_started()
    row = _base_row(_who(), "", "Bring in earlier copy", "Done")
    row["Template or folder"] = folder
    row["Notes"] = (f"{done['rows']} app log rows, {done['counters']} counters"
                    + (f", projects {', '.join(done['projects'])}" if done["projects"] else "")
                    + (f" (already here: {', '.join(done['skipped'])})" if done["skipped"] else ""))
    row["Details (for the app)"] = json.dumps({"kind": "bring_in"}, ensure_ascii=False)
    app_log_add(row)
    done["folder"] = folder
    return done


def shared_counter_start():
    """When the app starts with the shared counter on: this computer's own Netpay numbers go into
    it (each text keeps the lower number)."""
    if not SHARED_COUNTER["path"] or shared_counter_error():
        return
    for project in all_projects():
        if not is_custom(project) and os.path.exists(local_counters_path(project)):
            try:
                with numbers_lock(project):
                    bring_in_local(project)
            except (be.TrackerError, OSError):
                LOG.error("shared counter: numbers of this computer not added: %s", traceback.format_exc())


def numbers_lock(project):
    """Only one batch at a time, in any window on this computer (or on any computer, with the shared
    counter), takes numbers for a project; it is held for a moment and let go before the files are
    written (Windows lets go of it if the app stops)."""
    _check_shared(project)
    root = os.path.dirname(counters_path(project)) if SHARED_COUNTER["path"] and not is_custom(project) else tracker_root(project)
    os.makedirs(root, exist_ok=True)
    return be._FileLock(os.path.join(root, ".numbers.lock"), timeout=600)


def export_logs():
    counters = {}
    for project in all_projects():
        if not is_custom(project) and os.path.exists(counters_path(project)):
            counters[project] = counter_rows(project)
    return {"bulk_file_generator_logs": 2, "exported": _who(), "app_log": app_log_rows(), "counters": counters}


def import_logs(data):
    """Adds the app log rows of an exported file that aren't here yet (they keep their own user and
    computer names) and merges the counters: each text keeps the lower number."""
    if not isinstance(data, dict) or not data.get("bulk_file_generator_logs"):
        raise ValueError("That isn't a logs file from this app (use Export logs to make one).")
    have = {json.dumps([r.get(k, "") for k in APP_LOG_COLUMNS], ensure_ascii=False) for r in app_log_rows()}
    added = {"rows": 0, "counters": 0}
    for r in data.get("app_log") or []:
        if not isinstance(r, dict):
            continue
        k = json.dumps([str(r.get(c, "") or "") for c in APP_LOG_COLUMNS], ensure_ascii=False)
        if k not in have:
            have.add(k)
            app_log_add(r)
            added["rows"] += 1
    for project, rows in (data.get("counters") or {}).items():
        if project not in all_projects() or is_custom(project) or not isinstance(rows, list):
            continue
        with numbers_lock(project):
            added["counters"] += merge_counter_rows(project, rows)
    who = data.get("exported") or {}
    return {"added": added, "from": f"{who.get('user_id', '')} on {who.get('computer', '')}".strip(" on")}


def ranges_for(payload_updates, naming, extension, renaming=True):
    keys = {}
    if isinstance(naming, dict) and naming.get("range") and renaming and naming.get("mode") != "same":
        keys["name"] = name_key(naming)
    for i, u in enumerate(payload_updates or []):
        where = u if u.get("txt") else (u.get("logic") or {})
        src = str(where.get("source") or "new")
        if (where.get("range") and src == "new") or src.startswith("rule:"):
            keys[str(i)] = value_key(u)
    return keys


def range_errors(updates, naming, renaming=True):
    """Start/End numbers of the file name and of every rule that uses a number."""
    errors = []
    spec = naming if isinstance(naming, dict) else None
    if spec and renaming and spec.get("mode") != "same":
        err = be.range_error(spec.get("range"), "File name numbers")
        if err:
            errors.append(err)
    for i, u in enumerate(updates or []):
        logic = u.get("logic") or {}
        numbered = (u.get("type") == "txn" or (u.get("type") == "pattern" and any(be.pat.n_roles(str(u.get("value") or ""))))
                    if u.get("txt") else
                    logic.get("mode") == be.MODE_TXN or (logic.get("mode") == be.MODE_PATTERN
                                                         and any(be.pat.n_roles(str(logic.get("pattern") or "")))))
        if not numbered:
            continue
        src = str((u if u.get("txt") else logic).get("source") or "new")
        if src == "file" or src.startswith("rule:"):
            continue
        rg = u.get("range") if u.get("txt") else logic.get("range")
        err = be.range_error(rg, f"Rule {i + 1} numbers")
        if err:
            errors.append(err)
    return errors


# ----------------------------------------------------------------- state
UPLOADS = {}   # token -> {"path", "name"}
SCANS = {}     # token -> {"folder", "names"}  (folders searched for the update task)
JOBS = {}      # job id -> dict
TRACKER_LOCK = threading.Lock()   # one batch at a time touches the counters


def open_folder(path):
    if sys.platform.startswith("win"):
        os.startfile(path)  # noqa: S606 (Windows only)
    elif sys.platform == "darwin":
        subprocess.Popen(["open", path])
    else:
        subprocess.Popen(["xdg-open", path])


LOCK_NAME = "batch_running.lock"
LOCK_STALE = 12 * 3600


def take_lock(project):
    """One batch at a time per project, also across app windows and computers sharing the folder.
    Returns the lock file's path, or raises ValueError with who is running one."""
    path = os.path.join(project_dir(project), "Tracker", LOCK_NAME)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    me = socket.gethostname()
    for _ in range(2):
        try:
            fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                f.write(f"{me}\n{os.getpid()}\n{time.strftime('%Y-%m-%d %H:%M:%S')}\n")
            return path
        except FileExistsError:
            try:
                with open(path, encoding="utf-8") as f:
                    host, pid, when = (f.read().splitlines() + ["", "", ""])[:3]
                age = time.time() - os.path.getmtime(path)
            except OSError:
                continue
            stale = age > LOCK_STALE or (host == me and pid.isdigit() and not _alive(int(pid)))
            if not stale:
                raise ValueError(f"A batch for this project is already running (started {when} on {host or 'another computer'}). "
                                 "Wait for it to finish, then try again, so both batches don't use the same numbers.")
            try:
                os.remove(path)
            except OSError:
                pass
    raise ValueError("Couldn't start the batch: the project's lock file can't be written.")


def _alive(pid):
    if pid == os.getpid():
        return True
    try:
        if os.name == "nt":
            import ctypes
            h = ctypes.windll.kernel32.OpenProcess(0x1000, False, pid)
            if not h:
                return False
            code = ctypes.c_ulong()
            ctypes.windll.kernel32.GetExitCodeProcess(h, ctypes.byref(code))
            ctypes.windll.kernel32.CloseHandle(h)
            return code.value == 259
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def free_lock(path):
    if path:
        try:
            os.remove(path)
        except OSError:
            pass


def _run_engine(payload, on_progress, on_stage):
    if payload.get("kind") == "update":
        return be.run_update(
            folder=payload["folder"],
            file_names=payload["names"],
            what=payload["what"],
            naming_prefix=payload["naming_prefix"],
            updates=payload["updates"],
            tracker_dir=payload["tracker_dir"],
            save_mode=payload["save_mode"],
            output_dir=payload["output_dir"],
            parallel=payload["parallel"],
            progress_cb=on_progress,
            stage_cb=on_stage,
            replaces=payload.get("replaces"),
            name_replaces=payload.get("name_replaces"),
        )
    else:
        return be.run_batch(
            template_path=payload["template_path"],
            n_files=payload["n_files"],
            naming_prefix=payload["naming_prefix"],
            updates=payload["updates"],
            output_dir=payload["output_dir"],
            tracker_dir=payload["tracker_dir"],
            parallel=payload["parallel"],
            progress_cb=on_progress,
            stage_cb=on_stage,
        )


def run_job(job_id, payload):
    job = JOBS[job_id]

    def on_progress(done, total):
        job["done"], job["total"] = done, total

    def on_stage(text):
        job["stage"] = text

    project, ext = payload.get("project"), payload.get("extension")
    texts = payload.get("txn_texts") or []
    fn_text = payload.get("fn_text")
    held = {"lock": None, "taken": False, "before": [], "fn_path": None, "start": None, "fn_start": None}

    def changes(txn_value, fn_value):
        out = [(TXN_KIND, None, t, txn_value) for t in texts] if texts else []
        if fn_text:
            out.append((NAME_KIND, ext, name_text(fn_text), fn_value))
        return out

    def book_ahead():
        """Netpay: Counter_tracker.csv moves on by the whole batch before anything is made, so a
        file open in Excel stops the batch here and no number can be handed out twice."""
        bring_in_local(project)
        held["start"] = txn_next_for(project, texts) if texts else None
        if fn_text:
            held["fn_path"] = _type_fn_file(project, ext)
            held["fn_start"] = fn_next_for(project, ext, fn_text)
        data, names = load_txn_texts(project), load_name_texts(project).get(type_key(ext), {})
        held["before"] = ([(TXN_KIND, None, t, data.get(tkey(t), NETPAY_SEED)) for t in texts]
                          + ([(NAME_KIND, ext, name_text(fn_text), names.get(tkey(name_text(fn_text)), held["fn_start"]))]
                             if fn_text else []))
        save_counters(project, changes(max((held["start"] or 0) - int(payload.get("txn_total") or 0), 0),
                                       max((held["fn_start"] or 0) - int(payload.get("fn_total") or 0), 0)))
        if texts:
            be.Tracker._write(shared_txn_path(project), held["start"])
        if fn_text:
            be.Tracker._write(held["fn_path"], held["fn_start"])

    def settle():
        """After the engine took its numbers: the counters show exactly where they got to. If the
        batch stopped before taking any, they go back."""
        try:
            if held["taken"]:
                save_counters(project, changes(be.Tracker._read(shared_txn_path(project)) if texts else None,
                                               be.Tracker._read(held["fn_path"]) if fn_text else None))
            elif held["before"]:
                save_counters(project, held["before"])
        except (be.TrackerError, OSError):
            LOG.error("Counter_tracker.csv not brought up to date: %s", traceback.format_exc())

    def let_go():
        """Other windows may take numbers again (the files are still being written)."""
        lock, held["lock"] = held["lock"], None
        if lock is None:
            return
        try:
            settle()
        finally:
            lock.__exit__(None, None, None)
            if job.get("stage", "").startswith("Taking"):
                job["stage"] = "Writing files..."

    def taken():
        held["taken"] = True
        let_go()

    try:
        with TRACKER_LOCK:
            job["status"] = "running"
            if texts or fn_text:
                job["stage"] = "Taking numbers (waiting if another window is taking its numbers)..."
                held["lock"] = numbers_lock(project).__enter__()
            try:
                if held["lock"] is not None:
                    book_ahead()
                    be.on_reserved(payload["tracker_dir"], taken)
                summary = _run_engine(payload, on_progress, on_stage)
            finally:
                be.RESERVED_HOOKS.pop(os.path.normcase(os.path.abspath(payload.get("tracker_dir") or "")), None)
                let_go()
        job["files"] = summary.pop("files")
        save_ranges(payload, summary)
        job["summary"] = summary
        job["status"] = "done"
        job["stage"] = "Done"
        history_add(payload, summary, files=job["files"])
    except Exception as e:  # report everything back to the page
        job["status"] = "error"
        if isinstance(e, (be.TrackerError, be.TemplateError)):
            job["error"] = str(e)          # plain-language message, shown as-is
        else:
            job["error"] = f"{type(e).__name__}: {e}"
        job["trace"] = traceback.format_exc()
        if not isinstance(e, (be.TrackerError, be.TemplateError)):
            LOG.error("batch %s failed: %s", job_id, job["trace"])
        history_add(payload, error=job["error"])
    finally:
        free_lock(payload.get("lock"))
        mirror_later()


# ----------------------------------------------------------------- HTTP
MISMATCH_TEXT = ("This screen and the app are from different versions. Close the app and start it again; "
                 "if it keeps happening, build the .exe again from one complete copy of the project.")


def page_html():
    if _bundled is not None:
        return _bundled.UI_HTML
    with open(resource_path("ui.html"), encoding="utf-8") as f:
        return f.read()


def job_zip(job):
    """The finished batch as one .zip (made once, then reused)."""
    zip_path = os.path.join(UPLOAD_DIR, f"{job['id']}.zip")
    if not os.path.exists(zip_path):
        with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
            for fp in job["files"]:
                zf.write(fp, arcname=os.path.relpath(fp, job["summary"]["output_dir"]))
    return zip_path


class _Headers(dict):
    """Request headers sent by the page (looked up in any case)."""
    def get(self, key, default=None):
        return super().get(str(key).lower(), default)


class Request:
    """One request from the page, answered in memory. The page calls the app through its
    window (WindowApi.request); nothing listens on a network port."""

    def __init__(self, method, path, headers, body):
        self.command, self.path = method, path
        self.headers = _Headers({str(k).lower(): str(v) for k, v in (headers or {}).items()})
        self.rfile = body
        self.status, self.body = 200, b"{}"

    def _json(self, obj, status=200):
        self.status, self.body = status, json.dumps(obj).encode("utf-8")

    def _read_json(self):
        length = int(self.headers.get("Content-Length") or 0)
        return json.loads(self.rfile.read(length) or b"{}")

    def _safely(self, route):
        """Runs a request; any unexpected error is logged and reported to the page as a
        message, instead of the connection just dropping ("Failed to fetch")."""
        try:
            route()
            if self.command == "POST":
                mirror_later()                    # copy any change to the shared folder too
        except Exception as e:
            LOG.error("request %s %s failed: %s", self.command, self.path, traceback.format_exc())
            try:
                self._json({"error": f"Something went wrong in the app ({type(e).__name__}: {e}). "
                                     f"It is written in {app_log_path()}"}, 500)
            except Exception:
                pass

    # routes
    def _get(self):
        url = urlparse(self.path)
        q = parse_qs(url.query)
        p = url.path

        if p == "/api/sheet-rows":
            token = (q.get("token") or [""])[0]
            if token in UPLOADS:
                path = UPLOADS[token]["path"]
            elif token in SCANS and SCANS[token]["names"]:
                path = os.path.join(SCANS[token]["folder"], SCANS[token]["names"][0])
            else:
                return self._json({"error": "Upload the template again (session expired)."}, 400)
            try:
                start = int((q.get("from") or ["1"])[0])
                count = int((q.get("count") or ["200"])[0])
                rows, dims, sheet = be.sheet_page(path, start, count)
            except ValueError:
                return self._json({"error": "Row numbers must be whole numbers."}, 400)
            except be.TemplateError as e:
                return self._json({"error": str(e)}, 400)
            return self._json({"start": max(1, start), "rows": rows, "max_row": dims[0], "max_col": dims[1], "sheet": sheet})

        if p == "/api/first-run":
            return self._json(first_run())

        if p == "/api/history":
            return self._json({"rows": history_rows(), "columns": APP_LOG_COLUMNS[:-1], "path": app_log_path(),
                               "counters": {p: counters_path(p) for p in all_projects() if not is_custom(p)},
                               "who": _who()})

        if p == "/api/logs/export":
            return self._json(export_logs())

        if p == "/api/config":
            cfg = load_config()
            return self._json({
                "projects": all_projects(),
                "custom_projects": custom_projects(), "removed_projects": removed_projects(),
                "custom_extensions": list(OWN_PROJECT_EXTRA),
                "free_projects": free_builtin(),
                "projects_root": PROJECTS_ROOT,
                "shared_folder": shared_status(),
                "shared_counter": {"on": bool(SHARED_COUNTER["path"]), "path": SHARED_COUNTER["path"],
                                   "error": shared_counter_error()},
                "tasks": cfg["tasks"],
                "limits": {
                    "prefix_max": be.MAX_PREFIX_LENGTH,
                    "txn_min": be.TXN_PREFIX_MIN,
                    "txn_max": be.TXN_PREFIX_MAX,
                    "lowest": be.LOWEST_ALLOWED_NUMBER,
                },
                "config_path": None if _bundled is not None else CONFIG_PATH,
            })

        if p == "/api/tracker":
            project = (q.get("project") or [""])[0]
            ext = (q.get("ext") or [""])[0]
            if not project:
                return self._json({"error": "project required"}, 400)
            if project not in all_projects():
                return self._json({"error": "Select a valid project."}, 400)
            if not ext:                        # no file type chosen yet: no tracker folder is made
                return self._json({"fn_next": None, "txn_next": None, "pfn_next": None, "ptxn_next": None,
                                   "tracker_dir": None, "type": None, "starts": start_values(project, ".xlsx"),
                                   "project_dir": project_dir(project),
                                   "recycle_ok": recycle_bin_ok(project_dir(project)) if is_custom(project) else False,
                                   "default_output": default_output_for(project), "custom": is_custom(project)})
            try:
                trk = tracker_for(project, ext)
                fn_next, txn_next = trk.peek()
                pfn_next, ptxn_next = trk.peek_prefix() if is_custom(project) else (None, None)
            except (be.TrackerError, OSError) as e:
                return self._json({"error": str(e)}, 500)
            return self._json({
                "fn_next": fn_next, "txn_next": txn_next, "pfn_next": pfn_next, "ptxn_next": ptxn_next,
                "tracker_dir": trk.tracker_dir, "txn_file": trk.txnid_file if is_custom(project) else counters_path(project),
                "txn_by_text": None if is_custom(project) else load_txn_texts(project), "txn_seed": NETPAY_SEED,
                "fn_by_text": None if is_custom(project) else load_name_texts(project).get(type_key(ext), {}),
                "fn_seed": start_values(project, ext)["fn"],
                "type": type_key(ext), "starts": start_values(project, ext),
                "ranges": load_ranges_all(trk.tracker_dir) if is_custom(project) else [],
                "project_dir": project_dir(project),
                "recycle_ok": recycle_bin_ok(project_dir(project)) if is_custom(project) else False,
                "default_output": default_output_for(project),
                "custom": is_custom(project),
            })

        if p == "/api/setups":
            project = (q.get("project") or [""])[0]
            if not is_custom(project):
                return self._json({"setups": {}})
            return self._json({"setups": load_setups(project)})

        if p == "/api/txt-match":
            token = (q.get("token") or [""])[0]
            src = UPLOADS.get(token) or SCANS.get(token)
            if not src:
                return self._json({"error": "Upload or find the files again."}, 404)
            path = src["path"] if "path" in src else os.path.join(src["folder"], src["names"][0])
            try:
                rule = {"free": True, "like": {"before": (q.get("before") or [""])[0], "after": (q.get("after") or [""])[0]}}
                lf, lt = int((q.get("from") or ["1"])[0]), int((q.get("to") or ["1"])[0])
                lines = be.txt.split_lines(be.txt.read_text(path))
                like = be.txt.like_of(rule)
                hits = [li + 1 for li in range(max(0, lf - 1), min(lt, len(lines)))
                        if be.txt.span(lines[li][0], rule, 1, 1, like) is not None]
            except (ValueError, OSError, be.txt.TxtError) as e:
                return self._json({"error": str(e)}, 400)
            return self._json({"count": len(hits), "lines": hits[:8]})

        if p == "/api/txt-lines":
            token = (q.get("token") or [""])[0]
            src = UPLOADS.get(token) or SCANS.get(token)
            if not src:
                return self._json({"error": "Upload or find the files again."}, 404)
            path = src["path"] if "path" in src else os.path.join(src["folder"], src["names"][0])
            try:
                start = int((q.get("from") or ["1"])[0])
                count = min(500, int((q.get("count") or ["200"])[0]))
                mod = be.text_module(path)
                info = mod.view(mod.read_text(path), start, count)
            except (ValueError, OSError, be.txt.TxtError, be.csvf.CsvError) as e:
                return self._json({"error": str(e)}, 400)
            info.pop("lengths", None)
            info.pop("field_counts", None)
            return self._json(info)

        if p.startswith("/api/job/"):
            job = JOBS.get(p.rsplit("/", 1)[-1])
            if not job:
                return self._json({"error": "unknown job"}, 404)
            public = {k: v for k, v in job.items() if k not in ("files", "trace")}
            public["file_count"] = len(job.get("files") or [])
            return self._json(public)

        self._json({"error": MISMATCH_TEXT}, 404)

    def _post(self):
        p = urlparse(self.path).path

        if p == "/api/upload":
            mismatch = engine_mismatch()
            if mismatch:
                return self._json({"error": mismatch}, 500)
            length = int(self.headers.get("Content-Length") or 0)
            name = os.path.basename(self.headers.get("X-Filename", "template.xlsx"))
            if length <= 0:
                return self._json({"error": "Empty file."}, 400)
            if length > MAX_UPLOAD_BYTES:
                return self._json({"error": "File is larger than 100 MB."}, 400)
            token = uuid.uuid4().hex
            folder = os.path.join(UPLOAD_DIR, token)
            os.makedirs(folder)
            path = os.path.join(folder, name)
            with open(path, "wb") as f:
                remaining = length
                while remaining:
                    chunk = self.rfile.read(min(1 << 20, remaining))
                    if not chunk:
                        break
                    f.write(chunk)
                    remaining -= len(chunk)
            want = str(self.headers.get("X-Extension") or "").lower()
            have = os.path.splitext(name)[1].lower()
            if want == be.ANY_FILE:
                why = be.other_file_error(name) or ("Images, video and audio files can't be used as templates."
                                                    if be.is_media_file(path) else None)
                if why:
                    return self._json({"error": why}, 400)
            elif want and have != want:
                return self._json({"error": f"This is a {have or 'file without an extension'} file, but "
                                            f"{want} is selected in step 3. Choose a {want} file, or change "
                                            f"the file extension in step 3."}, 400)
            if be.is_text_path(name):
                mod = be.text_module(name)
                try:
                    info = mod.view(mod.read_text(path))
                except (be.txt.TxtError, be.csvf.CsvError) as e:
                    return self._json({"error": str(e)}, 400)
                UPLOADS[token] = {"path": path, "name": name}
                extra = {} if be.is_csv_path(name) else {"rows": []}
                return self._json({"token": token, "name": name, "kind": "csv" if be.is_csv_path(name) else "txt", **info,
                                   **extra, "sheet": None, "max_row": info["line_count"], "max_col": 0})
            try:
                rows, dims, sheet_name = be.preview_template(path)
                be.check_template(path)          # make sure the exact-copy engine can use it
            except be.TemplateError as e:
                return self._json({"error": str(e)}, 400)
            except Exception as e:
                return self._json({"error": f"Could not read this file as Excel: {e}"}, 400)
            UPLOADS[token] = {"path": path, "name": name}
            return self._json({"token": token, "name": name, "rows": rows, "sheet": sheet_name,
                               "max_row": dims[0], "max_col": dims[1]})

        if p == "/api/logs/import":
            try:
                return self._json(import_logs((self._read_json() or {}).get("data")))
            except ValueError as e:
                return self._json({"error": str(e)}, 400)

        if p == "/api/first-run/bring-in":
            data = self._read_json()
            if any(j.get("status") in ("queued", "running") for j in JOBS.values()):
                return self._json({"error": "Wait until the files being made now are finished."}, 400)
            try:
                done = bring_in(data.get("folder"))
            except (ValueError, OSError, be.TrackerError) as e:
                return self._json({"error": str(e)}, 400)
            return self._json({**done, "projects_now": all_projects(), "custom_projects": custom_projects()})

        if p == "/api/first-run/fresh":
            mark_started()
            return self._json({"ok": True})

        if p == "/api/tracker/reset":
            data = self._read_json()
            project = str(data.get("project") or "")
            if project not in all_projects():
                return self._json({"error": "Select a valid project."}, 400)
            if any(j.get("status") in ("queued", "running") for j in JOBS.values()):
                return self._json({"error": "Wait until the files being made now are finished."}, 400)
            try:
                n = reset_counters(project, str(data.get("extension") or ".xlsx"), bool(data.get("all")),
                                   data.get("values") or {})
            except (ValueError, OSError, be.TrackerError) as e:
                return self._json({"error": str(e)}, 400)
            return self._json({"ok": True, "folders": n})

        if p in ("/api/setups/save", "/api/setups/delete"):
            data = self._read_json()
            project, name = str(data.get("project") or ""), str(data.get("name") or "").strip()
            if not is_custom(project):
                return self._json({"error": "Saved setups are for your own projects."}, 400)
            if not name:
                return self._json({"error": "Give the setup a name."}, 400)
            setups = load_setups(project)
            if p.endswith("save"):
                setups[name] = {**(data.get("setup") or {}), "saved": time.strftime("%Y-%m-%d %H:%M")}
            else:
                setups.pop(name, None)
            try:
                save_setups(project, setups)
            except OSError as e:
                return self._json({"error": f"Couldn't save: {e}"}, 500)
            return self._json({"setups": setups})

        if p == "/api/projects/delete":
            data = self._read_json()
            try:
                folder = delete_project(str(data.get("name") or ""), bool(data.get("delete_folder")))
            except (ValueError, OSError) as e:
                return self._json({"error": f"Couldn't delete the project: {e}" if isinstance(e, OSError) else str(e)}, 400)
            return self._json({"folder": folder, "deleted_folder": bool(data.get("delete_folder")),
                               "projects": all_projects(), "custom_projects": custom_projects(),
                               "removed_projects": removed_projects()})

        if p == "/api/projects/restore":
            data = self._read_json()
            try:
                folder = restore_project(str(data.get("name") or ""))
            except (ValueError, OSError) as e:
                return self._json({"error": str(e)}, 400)
            return self._json({"name": os.path.basename(folder), "projects": all_projects(),
                               "custom_projects": custom_projects(), "removed_projects": removed_projects()})

        if p == "/api/projects/create":
            data = self._read_json()
            name = str(data.get("name") or "")
            try:
                file_start = int(data.get("file_start") or DEFAULT_PROJECT_START)
                txn_start = int(data.get("txn_start") or DEFAULT_PROJECT_START)
                p_file_start = int(data.get("prefix_file_start") or DEFAULT_PROJECT_START)
                p_txn_start = int(data.get("prefix_txn_start") or DEFAULT_PROJECT_START)
            except (TypeError, ValueError):
                return self._json({"error": "Starting numbers must be whole numbers."}, 400)
            try:
                folder = create_project(name, file_start, txn_start, p_file_start, p_txn_start)
            except (ValueError, OSError) as e:
                return self._json({"error": str(e)}, 400)
            return self._json({"name": os.path.basename(folder), "folder": folder, "projects": all_projects(),
                               "custom_projects": custom_projects(), "removed_projects": removed_projects()})

        if p == "/api/generate":
            data = self._read_json()
            errors = []
            upload = UPLOADS.get(data.get("token"))
            if not upload:
                errors.append("Upload the template again (session expired).")
            project = data.get("project") or ""
            if project not in all_projects():
                errors.append("Select a valid project.")
            custom = is_custom(project)
            try:
                n_files = int(data.get("n_files"))
                if n_files < 1:
                    raise ValueError
            except (TypeError, ValueError):
                errors.append("Total files must be a positive whole number.")
                n_files = 0
            if custom:
                prefix = data.get("naming") or {}
                range_errs = range_errors(data.get("updates"), prefix)
                errors += range_errs
                err = None if range_errs else be.validate_naming(prefix)
            else:
                prefix = str(data.get("naming_prefix") or "").strip()
                err = be.validate_name(prefix)
            if err:
                errors.append(f"File name: {err}" if custom else f"Naming prefix: {err}")
            updates = free_updates(data.get("updates") or [], custom)
            is_txt = bool(upload) and be.is_text_path(upload["path"])
            errors += (be.validate_txt(updates, None, upload["path"]) if is_txt
                       else be.validate_updates(updates, free=custom))
            output_dir = str(data.get("output_dir") or "").strip()
            if not output_dir:
                errors.append("Output folder is required.")
            sel = selected_type(data, upload["path"] if upload else "")
            if project in all_projects() and sel not in allowed_types(project, data.get("task") or CREATE_TASK):
                errors.append(f"{'Other files' if sel == be.ANY_FILE else sel + ' files'} can't be made in {project}.")
            if not errors:
                # no negative numbers: check there is room left in the counters
                try:
                    trk = tracker_for(project, sel)
                    fn_next, txn_next = trk.peek()
                    if custom:
                        fn_next = be.file_numbers_next(trk, prefix)
                    else:
                        txn_next = txn_next_for(project, batch_texts(updates))
                        fn_next = fn_next_for(project, sel, prefix)
                    if is_txt:
                        errors += be.validate_txt(updates, txn_next, upload["path"])
                        per_file = be.txt_slots(upload["path"], updates) if not errors else 0
                        p_per = be.txt_slots(upload["path"], updates, True) if custom and not errors else 0
                    else:
                        per_file = be.txn_ids_per_file(updates)
                        p_per = be.txn_ids_per_file(updates, True) if custom else 0
                    errors += be.check_capacity(fn_next, txn_next, n_files, per_file)
                    if custom:
                        errors += be.prefix_capacity(trk, n_files * p_per)
                except be.TrackerError as e:
                    errors.append(str(e))
            if errors:
                return self._json({"errors": new_text_hint(errors, custom)}, 400)

            job_id = uuid.uuid4().hex[:12]
            JOBS[job_id] = {
                "id": job_id, "status": "queued", "stage": "Waiting...",
                "done": 0, "total": n_files,
                "zip_name": f"{slug(project)}_{slug(be.naming_spec(prefix)['name'])}_bulk_files.zip",
            }
            if data.get("preview"):
                if not custom:
                    return self._json({"error": "Preview is for your own projects."}, 400)
                try:
                    return self._json(run_preview("create", {
                        "project": project, "extension": sel, "template_path": upload["path"],
                        "naming_prefix": prefix, "updates": updates}))
                except (be.TemplateError, be.TrackerError, ValueError) as e:
                    return self._json({"errors": [str(e)]}, 400)
            mode = data.get("numbers_mode")
            dups, num_errs = numbers_review(project, data.get("updates") or [], updates, n_files, mode)
            if num_errs:
                JOBS.pop(job_id, None)
                return self._json({"errors": num_errs}, 400)
            if dups and mode not in ("skip", "reuse"):
                JOBS.pop(job_id, None)
                return self._json({"number_dups": dups})
            template = {"name": upload.get("name"), "sha256": _file_sha256(upload["path"]),
                        "size": os.path.getsize(upload["path"]) if os.path.exists(upload["path"]) else None}
            plan = history_plan("create", data, project, sel, prefix, updates, True, n_files, template=template)
            warns = history_warnings(plan)
            warns += netpay_clash(project, sel, data.get("updates") or [], prefix, n_files, trk, per_file,
                                  p_per if custom else 0, mode, True, updates)
            if warns and not data.get("history_ok"):
                JOBS.pop(job_id, None)
                return self._json({"history_warnings": warns})
            payload = {
                "history": plan, "warnings": warns, "who": _who(), "numbers_mode": mode if dups else None,
                "inputs": {k: v for k, v in data.items() if k not in ("token", "preview", "history_ok")},
                "txn_texts": [] if custom else batch_texts(updates), "fn_text": None if custom else prefix,
                "txn_total": n_files * per_file, "fn_total": n_files,
                "template_path": upload["path"], "n_files": n_files, "project": project,
                "naming_prefix": prefix, "updates": updates,
                "output_dir": os.path.abspath(os.path.expanduser(output_dir)),
                "tracker_dir": ensure_tracker(project, sel),
                "range_keys": ranges_for(data.get("updates"), prefix, sel) if custom else {}, "extension": sel,
                "range_info": range_info(data.get("updates"), prefix, sel) if custom else {}, "file_count": n_files,
                "parallel": bool(data.get("parallel", True)),
            }
            if custom:
                try:
                    payload["lock"] = take_lock(project)
                except (ValueError, OSError) as e:
                    JOBS.pop(job_id, None)
                    return self._json({"errors": [str(e)]}, 409)
            threading.Thread(target=run_job, args=(job_id, payload), daemon=True).start()
            return self._json({"job": job_id})

        if p == "/api/scan-folder":
            mismatch = engine_mismatch()
            if mismatch:
                return self._json({"error": mismatch}, 500)
            data = self._read_json()
            ext = str(data.get("extension") or ".xlsx")
            try:
                scan = be.scan_folder(str(data.get("folder") or ""), ext)
            except be.TemplateError as e:
                return self._json({"error": str(e)}, 400)
            except OSError as e:
                return self._json({"error": f"Can't read that folder: {e}"}, 400)
            files = scan["files"]
            good = [f for f in files if not f.get("error")]
            bad = [f for f in files if f.get("error")]
            preview = None
            if good and be.is_text_path(ext):
                try:
                    first = os.path.join(scan["folder"], good[0]["name"])
                    mod = be.text_module(first)
                    info = mod.view(mod.read_text(first))
                    preview = {"name": good[0]["name"], "kind": "csv" if be.is_csv_path(first) else "txt",
                               **info, **({} if be.is_csv_path(first) else {"rows": []})}
                except Exception:
                    preview = None
            elif good:
                try:
                    rows, dims, sheet = be.preview_template(os.path.join(scan["folder"], good[0]["name"]))
                    preview = {"name": good[0]["name"], "rows": rows, "sheet": sheet,
                               "max_row": dims[0], "max_col": dims[1]}
                except Exception:
                    preview = None
            token = uuid.uuid4().hex
            SCANS[token] = {"folder": scan["folder"], "names": [f["name"] for f in good]}
            row_counts = [f["rows"] for f in good if f.get("rows")]
            return self._json({
                "token": token, "folder": scan["folder"], "count": len(good),
                "total_size": sum(f["size"] for f in good),
                "first": [f["name"] for f in good[:3]], "last": good[-1]["name"] if good else None,
                "rows_min": min(row_counts) if row_counts else None,
                "rows_max": max(row_counts) if row_counts else None,
                "sheets": sorted({f.get("sheet") for f in good if f.get("sheet")}),
                "skipped": [f["name"] for f in bad][:5], "skipped_count": len(bad),
                "preview": preview,
            })

        if p == "/api/replace-count":
            data = self._read_json()
            scan = SCANS.get(data.get("token"))
            if not scan:
                return self._json({"error": "Search the folder again (the list of files has expired)."}, 400)
            rules, errs = rsup.clean_rules([data.get("rule") or {}])
            if errs:
                return self._json({"error": errs[0].split(": ", 1)[-1]}, 400)
            rule = rules[0]
            started, per_file = time.time(), []
            for nm in scan["names"]:
                if time.time() - started > 20 and per_file:
                    break
                try:
                    inside, anywhere = be.count_replace(os.path.join(scan["folder"], nm), rule)
                    per_file.append({"name": nm, "inside": inside, "anywhere": anywhere})
                except (be.TemplateError, OSError, ValueError) as e:
                    per_file.append({"name": nm, "error": str(e)})
            ok = [f for f in per_file if "error" not in f]
            return self._json({
                "files": len(scan["names"]), "checked": len(per_file),
                "first": per_file[0] if per_file else None,
                "inside": sum(f["inside"] for f in ok), "anywhere": sum(f["anywhere"] for f in ok),
                "with": sum(1 for f in ok if f["inside"]), "without": [f["name"] for f in ok if not f["inside"]][:5],
                "without_count": sum(1 for f in ok if not f["inside"]),
                "unreadable": [f["name"] for f in per_file if "error" in f][:3],
            })

        if p == "/api/replace-names":
            data = self._read_json()
            scan = SCANS.get(data.get("token"))
            if not scan:
                return self._json({"error": "Search the folder again (the list of files has expired)."}, 400)
            rules, errs = rsup.clean_rules(data.get("rules") or [])
            if errs or not rules:
                return self._json({"error": (errs[0].split(": ", 1)[-1]) if errs else "type the text to find."}, 400)
            old = list(scan["names"])
            new = rsup.new_names(old, rules)
            changed = [[a, b] for a, b in zip(old, new) if a != b]
            problems = rsup.name_problems(old, rules)
            batch = {x.lower() for x in old}
            try:
                existing = {x.lower() for x in os.listdir(scan["folder"])}
            except OSError:
                existing = set()
            taken = [b for a, b in changed if b.lower() in existing and b.lower() not in batch][:3]
            return self._json({"files": len(old), "changed": len(changed), "examples": changed[:5],
                               "problems": problems, "taken": taken})

        if p == "/api/update":
            data = self._read_json()
            errors = []
            scan = SCANS.get(data.get("token"))
            if not scan:
                errors.append("Search the folder again (the list of files has expired).")
            project = data.get("project") or ""
            if project not in all_projects():
                errors.append("Select a valid project.")
            custom = is_custom(project)
            if scan and not custom and any(not nm.lower().endswith(be.STANDARD_EXTENSIONS) for nm in scan["names"]):
                errors.append(f"{project} works with {', '.join(allowed_types(project, UPDATE_TASK))} files only.")
            what = data.get("what")
            if what not in (be.WHAT_NAMES, be.WHAT_DATA, be.WHAT_BOTH):
                errors.append("Choose what to update: file names, data, or both.")
            renaming = what in (be.WHAT_NAMES, be.WHAT_BOTH)
            changing_data = what in (be.WHAT_DATA, be.WHAT_BOTH)
            prefix = (data.get("naming") or {}) if custom else str(data.get("naming_prefix") or "").strip()
            range_errs = range_errors((data.get("updates") or []) if changing_data else [], prefix, renaming) if custom else []
            errors += range_errs
            if renaming and not range_errs:
                err = be.validate_naming(prefix) if custom else be.validate_name(prefix)
                if err:
                    errors.append(f"File name: {err}" if custom else f"Naming prefix: {err}")
            updates = free_updates((data.get("updates") or []) if changing_data else [], custom)
            replaces, rep_errs = rsup.clean_rules(data.get("replaces")) if changing_data else ([], [])
            errors += rep_errs
            name_replaces, nrep_errs = rsup.clean_rules(data.get("name_replaces"))
            errors += [e.replace("Find and replace", "Find and replace in file names") for e in nrep_errs]
            if name_replaces and renaming:
                errors.append("File names come from your naming settings here; find and replace in file names "
                              "works with 'Data only'.")
            elif name_replaces and scan:
                errors += rsup.name_problems(list(scan["names"]), name_replaces)
            is_txt = bool(scan) and bool(scan["names"]) and be.is_text_path(scan["names"][0])
            if changing_data and is_txt:
                if updates or not (replaces or name_replaces):
                    errors += be.validate_txt(updates, None, scan["names"][0])
            elif changing_data:
                if not updates and not replaces and not name_replaces:
                    errors.append("Add at least one column to update, or a find and replace.")
                if updates:
                    errors += be.validate_updates(updates, free=custom)
            save_mode = data.get("save_mode")
            if save_mode not in (be.SAVE_IN_PLACE, be.SAVE_COPIES):
                errors.append("Choose where to save the updated files.")
            output_dir = str(data.get("output_dir") or "").strip()
            if save_mode == be.SAVE_COPIES and not output_dir:
                errors.append("Choose the folder for the updated copies.")
            n = len(scan["names"]) if scan else 0
            if scan and not n:
                errors.append("That folder has no files to update.")
            trk, hist_txn, hist_p = None, 0, 0
            if (custom and renaming and be.naming_spec(prefix)["mode"] == "same" and save_mode == be.SAVE_IN_PLACE
                    and n > 1 and not be.validate_naming(prefix)
                    and any(os.sep in x for x in be.planned_names(prefix, n, [""] * n, [1] * n))):
                errors.append("Giving every file the same name needs 'Save copies in another folder' "
                              "(each file goes in its own subfolder).")
            sel = selected_type(data, scan["names"][0] if scan and scan["names"] else "")
            if project in all_projects() and sel not in allowed_types(project, UPDATE_TASK):
                errors.append(f"{'Other files' if sel == be.ANY_FILE else sel + ' files'} can't be updated in {project}.")
            if not errors:
                try:
                    trk = tracker_for(project, sel)
                    fn_next, txn_next = trk.peek()
                    if custom and renaming:
                        fn_next = be.file_numbers_next(trk, prefix)
                    if not custom:
                        txn_next = txn_next_for(project, batch_texts(updates))
                        if renaming:
                            fn_next = fn_next_for(project, sel, prefix)
                    if is_txt and changing_data and not updates:
                        pass                               # find and replace only: no numbers needed
                    elif is_txt and changing_data:
                        errors += be.validate_txt(updates, txn_next, scan["names"][0])
                        need = 0 if errors else sum(be.txt_slots(os.path.join(scan["folder"], nm), updates)
                                                    for nm in scan["names"])
                        if custom and not errors:
                            hist_p = sum(be.txt_slots(os.path.join(scan["folder"], nm), updates, True) for nm in scan["names"])
                            errors += be.prefix_capacity(trk, hist_p)
                        errors += be.check_capacity(fn_next if renaming else 10 ** 12, txn_next, 1, need)
                        hist_txn = need
                        if renaming:
                            errors += be.check_capacity(fn_next, txn_next, n, 0)
                    else:
                        per_file = be.txn_ids_per_file(updates) if changing_data else 0
                        errors += be.check_capacity(fn_next if renaming else 10 ** 12, txn_next, n, per_file)
                        hist_txn = n * per_file
                        if custom and changing_data:
                            hist_p = n * be.txn_ids_per_file(updates, True)
                            errors += be.prefix_capacity(trk, hist_p)
                except be.TrackerError as e:
                    errors.append(str(e))
            if errors:
                return self._json({"errors": new_text_hint(errors, custom)}, 400)

            if data.get("preview"):
                if not custom:
                    return self._json({"error": "Preview is for your own projects."}, 400)
                try:
                    return self._json(run_preview("update", {
                        "project": project, "extension": sel, "folder": scan["folder"], "names": list(scan["names"]), "what": what,
                        "naming_prefix": prefix, "updates": updates, "replaces": replaces, "name_replaces": name_replaces}))
                except (be.TemplateError, be.TrackerError, ValueError) as e:
                    return self._json({"errors": [str(e)]}, 400)
            mode = data.get("numbers_mode")
            dups, num_errs = numbers_review(project, (data.get("updates") or []) if changing_data else [], updates, n, mode)
            if num_errs:
                return self._json({"errors": num_errs}, 400)
            if dups and mode not in ("skip", "reuse"):
                return self._json({"number_dups": dups})
            plan = history_plan("update", data, project, sel, prefix, updates, renaming, n, folder=scan["folder"])
            warns = history_warnings(plan)
            warns += netpay_clash(project, sel, (data.get("updates") or []) if changing_data else [], prefix, n, trk,
                                  hist_txn // max(n, 1) if not is_txt else 0, hist_p // max(n, 1) if not is_txt else 0,
                                  mode, renaming, updates, txn_total=hist_txn, p_total=hist_p)
            if warns and not data.get("history_ok"):
                return self._json({"history_warnings": warns})
            job_id = uuid.uuid4().hex[:12]
            JOBS[job_id] = {
                "id": job_id, "status": "queued", "stage": "Waiting...", "done": 0, "total": n,
                "zip_name": f"{slug(project)}_updated_files.zip",
            }
            payload = {
                "history": plan, "warnings": warns, "who": _who(), "numbers_mode": mode if dups else None,
                "inputs": {k: v for k, v in data.items() if k not in ("token", "preview", "history_ok")},
                "txn_texts": [] if custom else batch_texts(updates), "fn_text": prefix if renaming and not custom else None,
                "txn_total": hist_txn, "fn_total": n if renaming else 0,
                "kind": "update", "folder": scan["folder"], "names": list(scan["names"]),
                "what": what, "naming_prefix": prefix, "updates": updates, "replaces": replaces, "name_replaces": name_replaces,
                "tracker_dir": ensure_tracker(project, sel), "save_mode": save_mode,
                "range_keys": ranges_for((data.get("updates") or []) if changing_data else [], prefix, sel, renaming) if custom else {}, "extension": sel,
                "range_info": range_info((data.get("updates") or []) if changing_data else [], prefix, sel, renaming) if custom else {},
                "file_count": len(scan["names"]), "project": project,
                "output_dir": os.path.abspath(os.path.expanduser(output_dir)) if output_dir else None,
                "parallel": bool(data.get("parallel", True)),
            }
            if custom:
                try:
                    payload["lock"] = take_lock(project)
                except (ValueError, OSError) as e:
                    JOBS.pop(job_id, None)
                    return self._json({"errors": [str(e)]}, 409)
            threading.Thread(target=run_job, args=(job_id, payload), daemon=True).start()
            return self._json({"job": job_id})

        if p == "/api/open-folder":
            data = self._read_json()
            job = JOBS.get(data.get("job"))
            if not job or job.get("status") != "done":
                return self._json({"error": "unknown job"}, 404)
            try:
                open_folder(job["summary"]["output_dir"])
                return self._json({"ok": True})
            except Exception as e:
                return self._json({"error": str(e)}, 500)

        self._json({"error": MISMATCH_TEXT}, 404)


def _setup_log():
    """Errors are written as rows of the app log (no window shows errors in the .exe)."""
    log = logging.getLogger("bulkgen")
    log.setLevel(logging.ERROR)
    log.propagate = False
    h = AppLogHandler()
    h.setLevel(logging.ERROR)
    log.addHandler(h)
    return log


LOG = _setup_log()


def batch_running():
    return any(j.get("status") in ("queued", "running") for j in JOBS.values())


# ---------------------------------------------------------------- the app window
class WindowApi:
    """What the page can call inside the app window (window.pywebview.api.*)."""

    def __init__(self):
        self._window = None
        self._quitting = False
        self._parts = os.path.join(UPLOAD_DIR, "_parts")

    def request(self, method, path, headers=None, body=None, part=None):
        headers = dict(headers or {})
        if part:                                            # a template sent in pieces
            src = os.path.join(self._parts, os.path.basename(str(part)))
            headers["Content-Length"] = str(os.path.getsize(src))
            stream = open(src, "rb")
        else:
            data = (body or "").encode("utf-8")
            headers["Content-Length"] = str(len(data))
            stream = io.BytesIO(data)
        try:
            req = Request(str(method).upper(), str(path), headers, stream)
            if req.command == "GET":
                req._safely(req._get)
            else:
                req._safely(req._post)
        finally:
            stream.close()
            if part:
                try:
                    os.remove(os.path.join(self._parts, os.path.basename(str(part))))
                except OSError:
                    pass
        return {"status": req.status, "body": req.body.decode("utf-8", "replace")}

    def upload_part(self, part, data, first=False):
        """Receives the chosen template in pieces (base64), so a large file never has to
        travel to Python in one go."""
        os.makedirs(self._parts, exist_ok=True)
        path = os.path.join(self._parts, os.path.basename(str(part)))
        with open(path, "wb" if first else "ab") as f:
            f.write(base64.b64decode(data))
        size = os.path.getsize(path)
        if size > MAX_UPLOAD_BYTES:
            os.remove(path)
            return {"error": "File is larger than 100 MB."}
        return {"size": size}

    def save_zip(self, job_id):
        """Asks where to save the batch as a .zip, then saves it there."""
        job = JOBS.get(str(job_id))
        if not job or job.get("status") != "done":
            return {"error": "Nothing to save yet."}
        try:
            import webview
            picked = self._window.create_file_dialog(webview.SAVE_DIALOG, save_filename=job["zip_name"],
                                                     file_types=("ZIP files (*.zip)",))
        except Exception as e:
            return {"error": f"Couldn't open the Save dialog: {e}"}
        if not picked:
            return {"cancelled": True}
        target = picked if isinstance(picked, str) else picked[0]
        if not target.lower().endswith(".zip"):
            target += ".zip"
        try:
            shutil.copyfile(job_zip(job), target)
        except OSError as e:
            return {"error": f"Couldn't save the .zip: {e}"}
        return {"saved": target}

    def save_text(self, filename, text):
        """Asks where to save a small text file (saved settings, logs), then saves it there."""
        try:
            import webview
            picked = self._window.create_file_dialog(webview.SAVE_DIALOG, save_filename=os.path.basename(str(filename)),
                                                     file_types=("JSON files (*.json)",))
        except Exception as e:
            return {"error": f"Couldn't open the Save dialog: {e}"}
        if not picked:
            return {"cancelled": True}
        target = picked if isinstance(picked, str) else picked[0]
        if not target.lower().endswith(".json"):
            target += ".json"
        try:
            with open(target, "w", encoding="utf-8") as f:
                f.write(str(text))
        except OSError as e:
            return {"error": f"Couldn't save the file: {e}"}
        return {"saved": target}

    def quit(self):
        self._quitting = True                  # the page already asked about a running batch
        if self._window is not None:
            threading.Timer(0.3, self._window.destroy).start()
        return {"ok": True}


def _message_box(title, text):
    if sys.platform.startswith("win"):
        try:
            import ctypes
            ctypes.windll.user32.MessageBoxW(None, text, title, 0x10)
            return
        except Exception:
            pass
    print(f"{title}: {text}")


def webview2_installed():
    """True when Windows has Microsoft Edge WebView2 Runtime, False when it doesn't, None when it
    can't be told (not Windows)."""
    if not sys.platform.startswith("win"):
        return None
    try:
        import winreg
    except ImportError:
        return None
    key = r"Microsoft\EdgeUpdate\Clients\{F3017226-FE2A-4295-8BDF-00C3A9A7E4C5}"
    for hive, path in ((winreg.HKEY_LOCAL_MACHINE, "SOFTWARE\\WOW6432Node\\" + key),
                       (winreg.HKEY_LOCAL_MACHINE, "SOFTWARE\\" + key),
                       (winreg.HKEY_CURRENT_USER, "Software\\" + key)):
        try:
            with winreg.OpenKey(hive, path) as k:
                version = str(winreg.QueryValueEx(k, "pv")[0] or "")
                if version and version != "0.0.0.0":
                    return True
        except OSError:
            continue
    return False


def run_in_window():
    """Shows the page in the app's own window (Microsoft Edge WebView2 inside the app).
    The page talks to Python directly; no web server is started and no port is opened."""
    import webview
    api = WindowApi()
    window = webview.create_window(APP_NAME, html=page_html(), js_api=api, width=1180, height=920,
                                   min_size=(720, 600), text_select=True)
    api._window = window

    def closing():
        if api._quitting or not batch_running():
            return True
        try:
            return bool(window.create_confirmation_dialog(
                "Quit the app?", "A batch is still running. If you close the app now, it stops part way. Close anyway?"))
        except Exception:
            return True

    window.events.closing += closing
    storage = os.path.join(os.environ.get("LOCALAPPDATA") or os.path.expanduser("~"), "BulkFileGenerator", "window")
    os.makedirs(storage, exist_ok=True)
    webview.start(gui="edgechromium" if sys.platform.startswith("win") else None,
                  private_mode=False, storage_path=storage)


def self_check(report_path):
    """Used by the automatic build check: answers one request from the page the same way the
    window does, loads the window component (on Windows also its .NET and WebView2 parts),
    writes the result to report_path and quits. No window opens."""
    result = {"ok": False}
    try:
        answer = WindowApi().request("GET", "/api/config")
        result["config"] = answer["status"] == 200 and "projects" in json.loads(answer["body"])
        import webview  # noqa: F401
        if sys.platform.startswith("win"):
            result["webview2"] = webview2_installed()
            import importlib
            importlib.import_module("webview.platforms.winforms")   # loads the .NET bridge and WebView2 parts
        result["window"] = True
        result["ok"] = bool(result["config"])
    except Exception as e:
        result["error"] = f"{type(e).__name__}: {e}"
    with open(report_path, "w", encoding="utf-8") as f:
        json.dump(result, f)
    if not result["ok"]:
        sys.exit(1)


def main():
    cfg = load_config()
    use_shared_folder(cfg)
    use_shared_counter(cfg)
    threading.Thread(target=shared_counter_start, daemon=True).start()
    mismatch = engine_mismatch()
    if mismatch:
        print("WARNING: " + mismatch)
    try:
        if os.environ.get("BULKGEN_SELF_CHECK"):
            self_check(os.environ["BULKGEN_SELF_CHECK"])
            return
        try:
            import webview  # noqa: F401
        except ImportError:
            _message_box(APP_NAME, "The app's window component (pywebview) is missing. "
                                   "Run build_exe.bat again, or from source: pip install -r requirements.txt")
            return
        try:
            run_in_window()
        except Exception as e:
            LOG.error("the app window could not start: %s", traceback.format_exc())
            reason = f"{type(e).__name__}: {e}".strip()
            if len(reason) > 400:
                reason = reason[:400] + "…"
            if webview2_installed() is False:
                text = ("The app window could not start: Microsoft Edge WebView2 Runtime isn't installed on this "
                        "computer. Ask IT to install it (Microsoft's free Evergreen WebView2 Runtime).")
            else:
                text = ("The app window could not start.\n\n" + reason +
                        "\n\nWebView2 is installed, so the .exe may be missing part of its window component: "
                        "build it again with build_exe.bat.")
            _message_box(APP_NAME, f"{text}\n\nIt is written in {app_log_path()}")
    finally:
        shutil.rmtree(UPLOAD_DIR, ignore_errors=True)


if __name__ == "__main__":
    multiprocessing.freeze_support()   # required for multiprocessing inside a .exe
    main()
