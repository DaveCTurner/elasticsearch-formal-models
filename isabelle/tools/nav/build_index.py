#!/usr/bin/env python3
"""Build the nav index (SQLite) from an Isabelle session database written by `isabelle build -o export_theory`.

Usage:  python3 -I build_index.py [--dir SESSION_DIR] [--session NAME] [--no-build] [--threads N]

The index goes to <session_dir>/.index/index.db.  See README.md for the schema and the caveats.
"""

import argparse
import bisect
import datetime
import glob
import lzma
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import time

X, Y = "\x05", "\x06"

# Entity kinds worth navigating.  Everything else (fixed, bound, case, calculation, method,
# attribute, command, ...) is a local or a Pure/HOL tool and is dropped.
DECL_KINDS = {"constant", "fact", "type_name", "locale", "class", "theory"}

# For each command, the entity kind that the command mainly defines.  `kind` in the index is the
# command name; entities of another kind get a marker (`fun/fact`, `datatype/const`) when printed.
PRIMARY_EKIND = {
    "lemma": "fact", "theorem": "fact", "corollary": "fact", "proposition": "fact",
    "schematic_goal": "fact", "lemmas": "fact",
    "definition": "constant", "fun": "constant", "function": "constant", "primrec": "constant",
    "abbreviation": "constant", "inductive": "constant", "axiomatization": "constant",
    "datatype": "type_name", "record": "type_name", "typedecl": "type_name",
    "type_synonym": "type_name", "typedef": "type_name", "codatatype": "type_name",
    "locale": "locale", "class": "class", "theory": "theory",
}

HEADER_STOP = re.compile(r"\s*(proof|by|using|apply|unfolding|done|sorry|qed)\b")
HEADER_CAP = 15

SCHEMA = """
create table meta(key text primary key, value text);
create table theories(name text primary key, file text, parents text);
create table decls(
  id integer primary key, theory text, qualified text, short text, kind text, ekind text,
  file text, line int, end_line int, header text, group_id int, generated int);
create table refs(decl_id int, theory text, line int, in_decl_id int);
create index decls_short on decls(short);
create index decls_qualified on decls(qualified);
create index decls_theory on decls(theory, line);
create index refs_decl on refs(decl_id);
create index refs_in on refs(in_decl_id);
"""


class IndexFailure(Exception):
    pass


# ---------------------------------------------------------------- decoding and YXML


def decode(body):
    """Decompress an export body: Zstd (via the zstd command), XZ (lzma), or plain."""
    if body[:6] == bytes.fromhex("fd377a585a00"):
        return lzma.decompress(body)
    if body[:4] == bytes.fromhex("28b52ffd"):
        if shutil.which("zstd") is None:
            raise IndexFailure("the `zstd` command line tool is needed to decode the exports (brew install zstd)")
        return subprocess.run(["zstd", "-dc"], input=body, capture_output=True, check=True).stdout
    return body


def yxml_tokens(s):
    """Yield ('open', name, props) / ('close',) / ('text', str) from a YXML string."""
    i, n = 0, len(s)
    while i < n:
        if s[i] == X:
            j = s.find(X, i + 1)
            if j < 0:
                break
            parts = s[i + 1 : j].split(Y)  # parts[0] is '' (text before the first Y)
            if len(parts) == 2 and parts[1] == "":
                yield ("close",)
            elif len(parts) >= 2:
                props = dict(p.split("=", 1) for p in parts[2:] if "=" in p)
                yield ("open", parts[1], props)
            i = j + 1
        else:
            j = s.find(X, i)
            if j < 0:
                j = n
            yield ("text", s[i:j])
            i = j


def is_continuation(kind):
    """Command kinds that belong to the proof of the preceding goal command."""
    return kind.startswith("prf_") or kind.startswith("qed") or kind == "next_block"


def parse_markup(s):
    """Parse one PIDE/markup export.  Returns a list of command spans:
    dict(start, end, name, kind, defs=[(ekind, name, serial, text)],
         refs=[(serial, name, ekind, def_file, def_line, line)])."""
    line = 1
    spans, span = [], None
    stack = []  # entries [tag name, capture or None]
    active = []  # captures collecting text
    for tok in yxml_tokens(s):
        if tok[0] == "text":
            t = tok[1]
            for cap in active:
                cap[4].append(t)
            line += t.count("\n")
        elif tok[0] == "open":
            _, name, props = tok
            cap = None
            if name == "command_span" and span is None:
                span = dict(start=line, end=line, name=props.get("name", ""), kind=props.get("kind", ""), defs=[], refs=[])
            elif name == "entity" and span is not None:
                ekind = props.get("kind", "")
                if "def" in props and ekind in DECL_KINDS:
                    cap = (ekind, props.get("name", ""), props["def"], line, [])
                    span["defs"].append(cap)
                    active.append(cap)
                elif "ref" in props and ekind in DECL_KINDS:
                    try:
                        def_line = int(props.get("def_line", "0"))
                    except ValueError:
                        def_line = 0
                    span["refs"].append((props["ref"], props.get("name", ""), ekind, props.get("def_file", ""), def_line, line))
            stack.append([name, cap])
        else:
            if not stack:
                continue
            name, cap = stack.pop()
            if cap is not None:
                active.remove(cap)
            if name == "command_span" and span is not None:
                span["end"] = line
                spans.append(span)
                span = None
    for sp in spans:
        sp["defs"] = [(e, n, ser, "".join(t)) for (e, n, ser, _l, t) in sp["defs"]]
    return spans


def slice_header(lines, start, end=None, cap=HEADER_CAP):
    """The declaration without its proof, from source lines (a list, line 1 at index 0).

    Heuristic: the lines from `start` (1-based) to `end` (the end of the command span, if known),
    cut before the first later line that starts, after indentation, with proof, by, using, apply,
    unfolding, done, sorry or qed, and capped at `cap` lines (a final line `  ...` marks a cut by the cap).
    """
    last = len(lines) if end is None else min(end, len(lines))
    out = []
    for no in range(start, last + 1):
        text = lines[no - 1]
        if no > start and HEADER_STOP.match(text):
            break
        out.append(text.rstrip())
    while len(out) > 1 and not out[-1]:
        out.pop()
    if len(out) > cap:
        out = out[:cap] + ["  ..."]
    return "\n".join(out)


# ---------------------------------------------------------------- locating things


def find_isabelle():
    for cand in (os.environ.get("ISABELLE"), shutil.which("isabelle")):
        if cand and os.path.exists(cand):
            return cand
    found = sorted(glob.glob("/Applications/Isabelle*.app/bin/isabelle"))
    return found[-1] if found else None


def sessions_in_root(session_dir):
    root = os.path.join(session_dir, "ROOT")
    if not os.path.exists(root):
        return []
    with open(root, encoding="utf8", errors="replace") as f:
        return re.findall(r'^session\s+"?([\w.\-]+)"?', f.read(), re.M)


def find_session_db(session, isabelle):
    """The newest <session>.db under the Isabelle heaps directories."""
    patterns = []
    if isabelle:
        try:
            heaps = subprocess.run([isabelle, "getenv", "-b", "ISABELLE_HEAPS"], capture_output=True, text=True, timeout=120).stdout.strip()
            if heaps:
                patterns.append(os.path.join(heaps, "*", "log", session + ".db"))
        except (OSError, subprocess.SubprocessError):
            pass
    patterns.append(os.path.expanduser("~/.isabelle/*/heaps/*/log/" + session + ".db"))
    cands = [p for pattern in patterns for p in glob.glob(pattern)]
    return max(cands, key=os.path.getmtime) if cands else None


def git(args, cwd):
    try:
        r = subprocess.run(["git", "-C", cwd] + args, capture_output=True, text=True, timeout=60)
        return r.stdout.strip() if r.returncode == 0 else None
    except (OSError, subprocess.SubprocessError):
        return None


def expand_path(path):
    if path.startswith("~~"):
        return None  # Isabelle home, not a session source
    return os.path.realpath(os.path.expanduser(path))


# ---------------------------------------------------------------- the index


def build(session_dir, session, db_path, out_path, isabelle_version=None):
    """Build the index from session database `db_path`.  Returns a summary dict."""
    session_dir = os.path.realpath(session_dir)
    repo_root = git(["rev-parse", "--show-toplevel"], session_dir)
    base = os.path.realpath(repo_root) if repo_root else session_dir

    def rel(path):
        return os.path.relpath(path, base) if path.startswith(base + os.sep) else path

    src = sqlite3.connect("file:%s?mode=ro" % db_path, uri=True)
    markup, files, parents, seen = {}, {}, {}, set()
    for th, name, body in src.execute("select theory_name, name, body from isabelle_exports"):
        seen.add(th)
        if name == "PIDE/markup":
            markup[th] = body
        elif name == "PIDE/files":
            m = re.search(r"[^\x05\x06\n]+\.thy", decode(body).decode("utf8", "replace"))
            if m:
                files[th] = m.group(0)
        elif name == "theory/parents":
            parents[th] = [p for p in decode(body).decode("utf8", "replace").split("\n") if p]
    src.close()
    if not markup:
        raise IndexFailure("no PIDE/markup exports in %s: build the session with `-o export_theory`" % db_path)
    missing = sorted(seen - set(markup))
    prefix = session + "."

    def short_theory(th):
        return th[len(prefix) :] if th.startswith(prefix) else th

    # source file per theory
    on_disk = {}
    for dirpath, dirnames, filenames in os.walk(session_dir):
        dirnames[:] = [d for d in dirnames if not d.startswith(".")]
        for fn in filenames:
            if fn.endswith(".thy"):
                on_disk.setdefault(fn[:-4], []).append(os.path.join(dirpath, fn))
    theory_file = {}
    for th in markup:
        path = expand_path(files[th]) if th in files else None
        if not (path and os.path.exists(path)):
            cands = on_disk.get(short_theory(th).split(".")[-1], [])
            path = os.path.realpath(cands[0]) if len(cands) == 1 else path
        theory_file[th] = path
    # theories of other sessions (HOL-Library, ...) are exported too when this session imports them
    foreign = [th for th in markup if not (theory_file[th] and theory_file[th].startswith(session_dir + os.sep))]
    for th in foreign:
        del markup[th]
    file_theory = {p: th for th, p in theory_file.items() if p and any(p == theory_file[t] for t in markup)}

    parsed = {th: parse_markup(decode(markup[th]).decode("utf8", "replace")) for th in sorted(markup)}

    decl_rows = []  # tuples, id = index + 1
    by_serial = {}  # serial -> decl id
    by_key = {}  # (name, ekind) -> decl id
    extent_primary = {}  # (theory, extent index) -> decl id
    extents, span_extent, head_spans, source_lines = {}, {}, {}, {}

    def lines_of(th):
        if th not in source_lines:
            try:
                with open(theory_file.get(th), encoding="utf8", errors="replace") as f:
                    source_lines[th] = f.read().split("\n")
            except (OSError, TypeError):
                source_lines[th] = []
        return source_lines[th]

    # an extent is a goal or declaration command together with the proof commands that follow it
    for th, spans in parsed.items():
        ext_list, mapping = [], []
        for idx, sp in enumerate(spans):
            if ext_list and is_continuation(sp["kind"]):
                ext_list[-1]["end"] = max(ext_list[-1]["end"], sp["end"])
            else:
                ext_list.append(dict(head=idx, end=sp["end"]))
            mapping.append(len(ext_list) - 1)
        extents[th], span_extent[th] = ext_list, mapping
        head_spans[th] = [(spans[e["head"]]["start"], spans[e["head"]]["end"], i) for i, e in enumerate(ext_list)]

    def add_decl(th, ei, qualified, short, ekind, generated):
        sp = parsed[th][extents[th][ei]["head"]]
        text = lines_of(th)
        header = slice_header(text, sp["start"], sp["end"]) if text else ""
        did = len(decl_rows) + 1
        primary = extent_primary.setdefault((th, ei), did)
        decl_rows.append(
            (did, short_theory(th), qualified, short, sp["name"], ekind, rel(theory_file[th]) if theory_file.get(th) else "",
             sp["start"], extents[th][ei]["end"], header, primary, generated)
        )
        by_key.setdefault((qualified, ekind), did)
        return did

    # declarations that have definition markup.  A definition whose source text is not the name
    # (datatype internals such as `map_pre_role`, which carry the datatype's own text) is marked generated.
    for th, spans in parsed.items():
        for ei, ext in enumerate(extents[th]):
            cands = []
            for ekind, name, serial, text in spans[ext["head"]]["defs"]:
                if not name or name.startswith("local.") or (ekind == "fact" and "." not in name):
                    continue  # local facts (assumes names, ...)
                last = name.rsplit(".", 1)[-1]
                written = bool(re.fullmatch(r"[\w'.]+", text or "")) and text.rsplit(".", 1)[-1] == last
                cands.append((0 if written else 1, ekind, name, serial, text if written else last))
            for generated, ekind, name, serial, short in sorted(cands, key=lambda c: c[0]):
                if (name, ekind) in by_key:
                    by_serial.setdefault(serial, by_key[(name, ekind)])
                else:
                    by_serial[serial] = add_decl(th, ei, name, short, ekind, generated)
    n_defined = len(decl_rows)

    # declarations without definition markup (record fields, fun/datatype auxiliaries, `foo_def`),
    # found through references whose definition position lies in a command of this session
    for th, spans in parsed.items():
        for sp in spans:
            for serial, name, ekind, def_file, def_line, _line in sp["refs"]:
                if serial in by_serial or (name, ekind) in by_key or not def_file or not def_line or name.startswith("local."):
                    continue
                path = expand_path(def_file)
                dth = file_theory.get(path) if path else None
                if dth is None:
                    continue
                heads = head_spans[dth]
                k = bisect.bisect_right(heads, (def_line, 10**9, 10**9)) - 1
                if k < 0 or not (heads[k][0] <= def_line <= heads[k][1]):
                    continue
                add_decl(dth, heads[k][2], name, name.rsplit(".", 1)[-1], ekind, 1)
    n_generated = sum(1 for r in decl_rows if r[11])

    # references, attributed to the declaration whose extent contains the use
    ref_rows = set()
    for th, spans in parsed.items():
        mapping = span_extent[th]
        for idx, sp in enumerate(spans):
            if not sp["refs"]:
                continue
            in_decl = extent_primary.get((th, mapping[idx]))
            for serial, name, ekind, _f, _l, line in sp["refs"]:
                target = by_serial.get(serial) or by_key.get((name, ekind))
                if target is None:
                    continue
                if in_decl is not None and decl_rows[target - 1][10] == in_decl:
                    continue  # a declaration mentioning itself or a sibling it defines
                ref_rows.add((target, short_theory(th), line, in_decl))

    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    tmp_path = out_path + ".tmp"
    if os.path.exists(tmp_path):
        os.remove(tmp_path)
    db = sqlite3.connect(tmp_path)
    db.executescript(SCHEMA)
    db.executemany("insert into decls values(?,?,?,?,?,?,?,?,?,?,?,?)", decl_rows)
    db.executemany("insert into refs values(?,?,?,?)", sorted(ref_rows, key=lambda r: (r[0], r[1], r[2], r[3] or 0)))
    for th in sorted(markup):
        db.execute(
            "insert into theories values(?,?,?)",
            (short_theory(th), rel(theory_file[th]) if theory_file.get(th) else "", ",".join(short_theory(p) for p in parents.get(th, []))),
        )
    meta = {
        "git_head": git(["rev-parse", "HEAD"], session_dir) or "",
        "built": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
        "session": session,
        "isabelle_version": isabelle_version or "",
        "session_dir": session_dir,
        "repo_root": base,
        "session_db": db_path,
        "session_db_mtime": str(os.path.getmtime(db_path)),
    }
    db.executemany("insert into meta values(?,?)", meta.items())
    db.commit()
    db.close()
    os.replace(tmp_path, out_path)
    return dict(
        theories=len(markup), decls=len(decl_rows), generated=n_generated, refs=len(ref_rows), missing=missing,
        size=os.path.getsize(out_path),
    )


# ---------------------------------------------------------------- command line


def main(argv=None):
    ap = argparse.ArgumentParser(prog="nav build", description=__doc__.split("\n")[0])
    ap.add_argument("--dir", default=os.getcwd(), help="session directory (the one with the ROOT file); default: cwd")
    ap.add_argument("--session", help="session name; default: the only session in ROOT")
    ap.add_argument("--no-build", action="store_true", help="do not run isabelle build, use the existing session database")
    ap.add_argument("--threads", type=int, default=6, help="threads for isabelle build (default 6)")
    args = ap.parse_args(argv)
    session_dir = os.path.realpath(args.dir)
    session = args.session
    if session is None:
        names = sessions_in_root(session_dir)
        if len(names) != 1:
            sys.exit("build_index: %s: give --session (sessions in ROOT: %s)" % (session_dir, ", ".join(names) or "none, no ROOT file?"))
        session = names[0]
    isabelle = find_isabelle()
    version = ""
    if isabelle:
        version = subprocess.run([isabelle, "version"], capture_output=True, text=True).stdout.strip()
    t0 = time.time()
    if not args.no_build:
        if not isabelle:
            sys.exit("build_index: isabelle not found (set ISABELLE or put it on PATH), or use --no-build")
        cmd = [isabelle, "build", "-d", session_dir, "-b", "-o", "export_theory", "-o", "threads=%d" % args.threads, session]
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit("build_index: isabelle build failed:\n" + (r.stdout + r.stderr)[-3000:])
    t_build = time.time() - t0
    db_path = find_session_db(session, isabelle)
    if not db_path:
        sys.exit("build_index: no session database for %s under the Isabelle heaps (build it first)" % session)
    t1 = time.time()
    try:
        info = build(session_dir, session, db_path, os.path.join(session_dir, ".index", "index.db"), version)
    except IndexFailure as e:
        sys.exit("build_index: %s" % e)
    if info["missing"]:
        print("build_index: theories without PIDE/markup export: " + ", ".join(info["missing"]), file=sys.stderr)
    print(
        "index %s/.index/index.db: %d theories, %d declarations (%d generated names), %d references, %.1f MB; "
        "isabelle build %.0fs, indexing %.1fs"
        % (session_dir, info["theories"], info["decls"], info["generated"], info["refs"], info["size"] / 1e6, t_build, time.time() - t1)
    )


if __name__ == "__main__":
    main()
