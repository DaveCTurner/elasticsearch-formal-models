#!/usr/bin/env python3
"""nav: navigate the declarations and references of an Isabelle session from a SQLite index.

  python3 -I nav.py build [--dir SESSION_DIR] [--session NAME] [--no-build]   build or refresh the index
  python3 -I nav.py where PATTERN       declaration by exact name, glob (* ? [..]) or substring
  python3 -I nav.py stmt NAME           the statement (header) with file:line
  python3 -I nav.py uses NAME           declarations that mention NAME, grouped by theory
  python3 -I nav.py deps NAME           names that the declaration NAME mentions
  python3 -I nav.py outline THEORY      the declarations of one theory in order
  python3 -I nav.py sql 'SELECT ...'    read-only query on the index

The index is <session_dir>/.index/index.db.  Give --dir, set NAV_DIR, or run from inside the session
directory (or from a directory that contains exactly one session directory with an index, up to 3 levels down).
Every list command takes --limit N (default 40).
"""

import argparse
import os
import sqlite3
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from build_index import PRIMARY_EKIND  # noqa: E402

EKIND_SHORT = {"constant": "const", "fact": "fact", "type_name": "type", "locale": "locale", "class": "class", "theory": "theory"}


# ---------------------------------------------------------------- finding and opening the index


def find_index(explicit=None):
    cand = explicit or os.environ.get("NAV_DIR")
    if cand:
        path = os.path.join(cand, ".index", "index.db")
        if not os.path.exists(path):
            sys.exit("nav: no index at %s (build it: nav.py build --dir %s)" % (path, cand))
        return path
    here = os.path.realpath(os.getcwd())
    probe = here
    while True:
        path = os.path.join(probe, ".index", "index.db")
        if os.path.exists(path):
            return path
        parent = os.path.dirname(probe)
        if parent == probe:
            break
        probe = parent
    found = []
    for dirpath, dirnames, _files in os.walk(here):
        dirnames[:] = [d for d in dirnames if not d.startswith(".")]
        if dirpath[len(here) :].count(os.sep) >= 3:
            dirnames[:] = []
        if os.path.exists(os.path.join(dirpath, ".index", "index.db")):
            found.append(os.path.join(dirpath, ".index", "index.db"))
    if len(found) == 1:
        return found[0]
    sys.exit(
        "nav: no unique index found (%s); give --dir SESSION_DIR or set NAV_DIR, and build it with `nav.py build`"
        % (", ".join(found) if found else "none")
    )


def open_index(path):
    conn = sqlite3.connect("file:%s?mode=ro" % path, uri=True)
    conn.execute("pragma query_only = on")
    return conn


def meta(conn):
    return dict(conn.execute("select key, value from meta"))


def freshness_warning(conn):
    """One line about stale data, or None."""
    m = meta(conn)
    problems = []
    session_dir, repo, head = m.get("session_dir", ""), m.get("repo_root", ""), m.get("git_head", "")
    if head and repo:
        try:
            r = subprocess.run(["git", "-C", repo, "diff", head, "--name-only"], capture_output=True, text=True, timeout=30)
            changed = [
                os.path.relpath(os.path.join(repo, p), session_dir)
                for p in r.stdout.split("\n")
                if p.endswith(".thy") and os.path.join(repo, p).startswith(session_dir + os.sep)
            ]
            if changed:
                problems.append(
                    ".thy changed since %s (%s%s): line numbers may have drifted"
                    % (head[:8], ", ".join(changed[:3]), ", +%d more" % (len(changed) - 3) if len(changed) > 3 else "")
                )
        except (OSError, subprocess.SubprocessError):
            pass
    db = m.get("session_db", "")
    if db and os.path.exists(db):
        db_time = os.path.getmtime(db)
        newest = 0.0
        for (f,) in conn.execute("select file from theories where file != ''"):
            p = os.path.join(repo, f)
            if os.path.exists(p):
                newest = max(newest, os.path.getmtime(p))
        if newest > db_time:
            problems.append("session database is older than the sources (rebuild: nav.py build)")
        if str(db_time) != m.get("session_db_mtime"):
            problems.append("session database was rebuilt after the index (nav.py build --no-build)")
    elif db:
        problems.append("session database %s is gone" % db)
    return "nav: stale index: " + "; ".join(problems) if problems else None


# ---------------------------------------------------------------- formatting


class Display:
    def __init__(self, conn):
        m = meta(conn)
        self.repo, self.session_dir = m.get("repo_root", ""), m.get("session_dir", "")

    def path(self, file):
        if not file:
            return "?"
        absolute = file if os.path.isabs(file) else os.path.join(self.repo, file)
        return os.path.relpath(absolute, self.session_dir) if absolute.startswith(self.session_dir + os.sep) else file


def kind_label(kind, ekind):
    if ekind and PRIMARY_EKIND.get(kind) != ekind:
        return "%s/%s" % (kind, EKIND_SHORT.get(ekind, ekind))
    return kind


def short_name(qualified, theory):
    if qualified.endswith("." + theory) and qualified.count(".") == 1:
        return theory  # a theory entity: Session.Theory
    return qualified[len(theory) + 1 :] if qualified.startswith(theory + ".") else qualified


def decl_line(disp, row, with_end=False):
    """row: (id, theory, qualified, short, kind, ekind, file, line, end_line, ...)."""
    where = "%s:%d" % (disp.path(row["file"]), row["line"])
    if with_end and row["end_line"] and row["end_line"] != row["line"]:
        where += "-%d" % row["end_line"]
    return "%s  %s  %s" % (where, kind_label(row["kind"], row["ekind"]), short_name(row["qualified"], row["theory"]))


def lines_text(lines, cap=8):
    lines = sorted(set(lines))
    shown = ",".join(str(n) for n in lines[:cap])
    return shown + (",+%d" % (len(lines) - cap) if len(lines) > cap else "")


def more(shown, total, noun="results"):
    if total > shown:
        print("... %d more %s (raise --limit)" % (total - shown, noun))


# ---------------------------------------------------------------- lookup


COLUMNS = "id, theory, qualified, short, kind, ekind, file, line, end_line, header, group_id, generated"


def lookup(conn, pattern):
    """Declarations matching PATTERN: #ID, exact short or qualified name, else glob, else substring."""
    conn.row_factory = sqlite3.Row
    order = " order by file, line, id"
    if pattern.startswith("#") and pattern[1:].isdigit():
        return conn.execute("select %s from decls where id = ?" % COLUMNS, (int(pattern[1:]),)).fetchall()
    rows = conn.execute("select %s from decls where short = ? or qualified = ?%s" % (COLUMNS, order), (pattern, pattern)).fetchall()
    if rows:
        return rows
    if any(c in pattern for c in "*?["):
        return conn.execute("select %s from decls where short glob ? or qualified glob ?%s" % (COLUMNS, order), (pattern, pattern)).fetchall()
    like = "%" + pattern.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_") + "%"
    return conn.execute(
        "select %s from decls where short like ? escape '\\' or qualified like ? escape '\\'%s" % (COLUMNS, order), (like, like)
    ).fetchall()


def resolve(conn, disp, name):
    """The one declaration NAME denotes, or print the candidates and exit."""
    rows = lookup(conn, name)
    if not rows:
        sys.exit("nav: no declaration matches %r (try `nav where '*%s*'`)" % (name, name))
    if len(rows) > 1:
        print("nav: %r is ambiguous, give a qualified name or #id:" % name)
        for row in rows[:15]:
            print("  #%d  %s" % (row["id"], decl_line(disp, row)))
        more(15, len(rows), "candidates")
        sys.exit(2)
    return rows[0]


# ---------------------------------------------------------------- commands


def cmd_where(conn, disp, args):
    rows = lookup(conn, args.pattern)
    if not rows:
        print("no declaration matches %r" % args.pattern)
        return
    for row in rows[: args.limit]:
        print(decl_line(disp, row))
    more(min(len(rows), args.limit), len(rows))


def cmd_stmt(conn, disp, args):
    rows = lookup(conn, args.name)
    if not rows:
        sys.exit("nav: no declaration matches %r" % args.name)
    for row in rows[: args.limit]:
        print(decl_line(disp, row, with_end=True))
        print(row["header"])
    more(min(len(rows), args.limit), len(rows))


def cmd_uses(conn, disp, args):
    target = resolve(conn, disp, args.name)
    total_refs, total_decls = conn.execute(
        "select count(*), count(distinct in_decl_id) from refs where decl_id = ?", (target["id"],)
    ).fetchone()
    print("uses of %s (%s:%d): %d references in %d declarations" % (target["qualified"], disp.path(target["file"]), target["line"], total_refs, total_decls))
    rows = conn.execute(
        "select r.theory as theory, r.in_decl_id as in_id, group_concat(r.line) as uses, "
        "d.theory as dtheory, d.qualified as qualified, d.kind as kind, d.ekind as ekind, d.file as file, d.line as line "
        "from refs r left join decls d on d.id = r.in_decl_id where r.decl_id = ? group by r.theory, r.in_decl_id "
        "order by r.theory, coalesce(d.line, min(r.line)), r.in_decl_id",
        (target["id"],),
    ).fetchall()
    theory_files = dict(conn.execute("select name, file from theories"))
    last = None
    for row in rows[: args.limit]:
        if row["theory"] != last:
            last = row["theory"]
            print("%s" % disp.path(theory_files.get(last, last)))
        uses = lines_text(int(n) for n in row["uses"].split(","))
        if row["in_id"] is None:
            print("  -  (outside named declarations)  @%s" % uses)
        else:
            print("  %d  %s  %s  @%s" % (row["line"], kind_label(row["kind"], row["ekind"]), short_name(row["qualified"], row["dtheory"]), uses))
    more(min(len(rows), args.limit), len(rows), "declarations")


def cmd_deps(conn, disp, args):
    source = resolve(conn, disp, args.name)
    rows = conn.execute(
        "select %s, group_concat(r.line) as uses from refs r join decls d on d.id = r.decl_id where r.in_decl_id = ? "
        "group by d.id order by d.file, d.line, d.id" % ", ".join("d." + c.strip() for c in COLUMNS.split(",")),
        (source["group_id"],),
    ).fetchall()
    print("%s (%s:%d) mentions %d declarations" % (source["qualified"], disp.path(source["file"]), source["line"], len(rows)))
    for row in rows[: args.limit]:
        print("%s  @%s" % (decl_line(disp, row), lines_text(int(n) for n in row["uses"].split(","))))
    more(min(len(rows), args.limit), len(rows), "declarations")


def cmd_outline(conn, disp, args):
    conn.row_factory = sqlite3.Row
    names = [r[0] for r in conn.execute("select name from theories where name = ? or file like ?", (args.theory, "%/" + args.theory + ".thy"))]
    if not names:
        names = [r[0] for r in conn.execute("select name from theories where name like ?", ("%" + args.theory + "%",))]
    if len(names) != 1:
        sys.exit("nav: theory %r %s: %s" % (args.theory, "is ambiguous" if names else "not found", ", ".join(names) or ", ".join(r[0] for r in conn.execute("select name from theories"))))
    theory = names[0]
    where = "theory = ?" + ("" if args.all else " and id = group_id and generated = 0")
    rows = conn.execute("select %s from decls where %s order by line, id" % (COLUMNS, where), (theory,)).fetchall()
    file = conn.execute("select file from theories where name = ?", (theory,)).fetchone()[0]
    print("%s: %d declarations" % (disp.path(file), len(rows)))
    for row in rows[: args.limit]:
        span = "%d-%d" % (row["line"], row["end_line"]) if row["end_line"] != row["line"] else str(row["line"])
        print("%s  %s  %s" % (span, kind_label(row["kind"], row["ekind"]), short_name(row["qualified"], row["theory"])))
    more(min(len(rows), args.limit), len(rows), "declarations")


def cmd_sql(conn, disp, args):
    conn.row_factory = None
    try:
        cur = conn.execute(args.query)
    except sqlite3.Error as e:
        sys.exit("nav: sql: %s" % e)
    if cur.description is None:
        return
    print("\t".join(c[0] for c in cur.description))
    rows = cur.fetchmany(args.limit + 1)
    for row in rows[: args.limit]:
        print("\t".join("" if v is None else str(v).replace("\n", "\\n") for v in row))
    if len(rows) > args.limit:
        print("... more rows (raise --limit)")


# ---------------------------------------------------------------- main


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "build":
        import build_index

        return build_index.main(argv[1:])
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--dir", help="session directory (default: $NAV_DIR, or found from the current directory)")
    common.add_argument("--limit", type=int, default=40, help="maximum result lines (default 40)")
    ap = argparse.ArgumentParser(prog="nav", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("build", parents=[common], help="build the index (see: nav.py build --help)")
    p = sub.add_parser("where", parents=[common], help="declaration by exact name, glob or substring")
    p.add_argument("pattern")
    p.set_defaults(fn=cmd_where)
    p = sub.add_parser("stmt", parents=[common], help="statement of a declaration")
    p.add_argument("name")
    p.set_defaults(fn=cmd_stmt)
    p = sub.add_parser("uses", parents=[common], help="declarations that mention NAME")
    p.add_argument("name")
    p.set_defaults(fn=cmd_uses)
    p = sub.add_parser("deps", parents=[common], help="names mentioned by declaration NAME")
    p.add_argument("name")
    p.set_defaults(fn=cmd_deps)
    p = sub.add_parser("outline", parents=[common], help="declarations of a theory in order")
    p.add_argument("theory")
    p.add_argument("--all", action="store_true", help="include generated names and secondary definitions")
    p.set_defaults(fn=cmd_outline)
    p = sub.add_parser("sql", parents=[common], help="read-only SQL query")
    p.add_argument("query")
    p.set_defaults(fn=cmd_sql)
    args = ap.parse_args(argv)
    conn = open_index(find_index(args.dir))
    warning = freshness_warning(conn)
    if warning:
        print(warning, file=sys.stderr)
    try:
        args.fn(conn, Display(conn), args)
    finally:
        conn.close()


if __name__ == "__main__":
    main()
