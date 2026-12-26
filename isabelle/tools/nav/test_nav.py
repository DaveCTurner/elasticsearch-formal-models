#!/usr/bin/env python3
"""Tests for nav and build_index.  Run: python3 -I isabelle/tools/nav/test_nav.py"""

import contextlib
import io
import lzma
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import build_index as bi  # noqa: E402
import nav  # noqa: E402

X, Y = bi.X, bi.Y


def el(name, props, *body):
    """One YXML element."""
    head = X + Y + name + "".join(Y + k + "=" + v for k, v in props.items()) + X
    return head + "".join(body) + X + Y + X


def span(name, kind, *body):
    return el("command_span", {"name": name, "kind": kind}, *body)


def define(ekind, qualified, serial, text):
    return el("entity", {"def": serial, "name": qualified, "kind": ekind}, text)


def ref(ekind, qualified, serial, text, def_file="", def_line=0):
    props = {"ref": serial, "name": qualified, "kind": ekind}
    if def_file:
        props.update(def_file=def_file, def_line=str(def_line))
    return el("entity", props, text)


T_THY = """theory T
  imports Main
begin

definition foo :: nat where
  "foo = 1"

lemma foo_pos:
  "foo > 0"
  unfolding foo_def by simp

end
"""

U_THY = """theory U
  imports T
begin

lemma uses_foo: "foo = 1" by simp

end
"""


def t_markup(path):
    return "".join(
        [
            span("theory", "thy_begin", "theory ", define("theory", "S.T", "1", "T"), "\n  imports Main\nbegin"),
            "\n\n",
            span("definition", "thy_defn", "definition ", define("constant", "T.foo", "2", "foo"), ' :: nat where\n  "foo = 1"'),
            "\n\n",
            span("lemma", "thy_goal_stmt", "lemma ", define("fact", "T.foo_pos", "3", "foo_pos"), ':\n  "', ref("constant", "T.foo", "2", "foo"), ' > 0"'),
            "\n  ",
            span("unfolding", "prf_decl", "unfolding ", ref("fact", "T.foo_def", "99", "foo_def", path, 5)),
            " ",
            span("by", "qed", "by simp"),
            "\n\n",
            span("end", "thy_end", "end"),
            "\n",
        ]
    )


def u_markup():
    return "".join(
        [
            span("theory", "thy_begin", "theory ", define("theory", "S.U", "10", "U"), "\n  imports T\nbegin"),
            "\n\n",
            span("lemma", "thy_goal_stmt", "lemma ", define("fact", "U.uses_foo", "11", "uses_foo"), ': "', ref("constant", "T.foo", "2", "foo"), ' = 1" '),
            span("by", "qed", "by simp"),
            "\n\n",
            span("end", "thy_end", "end"),
            "\n",
        ]
    )


def make_session(tmp):
    """A synthetic session directory and session database; returns (session_dir, db_path)."""
    session_dir = os.path.join(tmp, "sess")
    os.makedirs(session_dir)
    paths = {}
    for name, text in (("T", T_THY), ("U", U_THY)):
        paths[name] = os.path.join(session_dir, name + ".thy")
        with open(paths[name], "w") as f:
            f.write(text)
    db_path = os.path.join(tmp, "S.db")
    db = sqlite3.connect(db_path)
    db.execute("create table isabelle_exports(session_name text, theory_name text, name text, executable int, compressed int, body blob)")
    rows = [
        ("S.T", "PIDE/markup", t_markup(os.path.realpath(paths["T"])).encode()),
        ("S.U", "PIDE/markup", lzma.compress(u_markup().encode())),
        ("S.T", "theory/parents", b"Main\n"),
        ("S.U", "theory/parents", b"S.T\n"),
        ("S.V", "theory/consts", b"x"),  # a theory without markup
    ]
    db.executemany("insert into isabelle_exports values('S', ?, ?, 0, 0, ?)", rows)
    db.commit()
    db.close()
    return session_dir, db_path


def run_nav(session_dir, *args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            nav.main(list(args) + ["--dir", session_dir])
        except SystemExit as e:
            if e.code not in (None, 0):
                out.write("EXIT %s\n" % (e.code,))
    return out.getvalue(), err.getvalue()


class YxmlTests(unittest.TestCase):
    def test_tokens(self):
        s = "a" + el("x", {"k": "v", "e": "a=b"}, "hello", el("y", {}, "in")) + "z"
        self.assertEqual(
            list(bi.yxml_tokens(s)),
            [
                ("text", "a"),
                ("open", "x", {"k": "v", "e": "a=b"}),
                ("text", "hello"),
                ("open", "y", {}),
                ("text", "in"),
                ("close",),
                ("close",),
                ("text", "z"),
            ],
        )

    def test_decode_plain_xz_zstd(self):
        self.assertEqual(bi.decode(b"plain"), b"plain")
        self.assertEqual(bi.decode(lzma.compress(b"xz text")), b"xz text")
        if shutil.which("zstd"):
            z = subprocess.run(["zstd", "-c"], input=b"zstd text", capture_output=True).stdout
            self.assertEqual(bi.decode(z), b"zstd text")

    def test_parse_markup_lines_and_entities(self):
        spans = bi.parse_markup(t_markup("/x/T.thy"))
        self.assertEqual([(s["name"], s["start"], s["end"]) for s in spans], [
            ("theory", 1, 3), ("definition", 5, 6), ("lemma", 8, 9), ("unfolding", 10, 10), ("by", 10, 10), ("end", 12, 12)])
        self.assertEqual(spans[1]["defs"], [("constant", "T.foo", "2", "foo")])
        self.assertEqual(spans[2]["refs"], [("2", "T.foo", "constant", "", 0, 9)])
        self.assertEqual(spans[3]["refs"][0][3:5], ("/x/T.thy", 5))

    def test_continuation(self):
        for kind in ("prf_decl", "prf_block", "qed", "qed_block", "next_block", "prf_script"):
            self.assertTrue(bi.is_continuation(kind), kind)
        for kind in ("thy_goal_stmt", "thy_defn", "thy_decl", "document_body", "thy_end"):
            self.assertFalse(bi.is_continuation(kind), kind)


class HeaderTests(unittest.TestCase):
    def lines(self, text):
        return text.split("\n")

    def test_stops_before_proof_keywords(self):
        src = self.lines('lemma foo:\n  assumes "a"\n  shows "b"\nproof -\n  show ?thesis by simp\nqed')
        self.assertEqual(bi.slice_header(src, 1), 'lemma foo:\n  assumes "a"\n  shows "b"')
        for kw in ("by", "using", "apply", "unfolding", "done", "sorry", "qed"):
            src = self.lines('lemma foo: "a"\n  %s x\nmore' % kw)
            self.assertEqual(bi.slice_header(src, 1), 'lemma foo: "a"', kw)

    def test_first_line_kept_and_end_respected(self):
        src = self.lines('lemma foo: "a" by simp\nlemma bar: "b"\n')
        self.assertEqual(bi.slice_header(src, 1), 'lemma foo: "a" by simp\nlemma bar: "b"')
        self.assertEqual(bi.slice_header(src, 1, 1), 'lemma foo: "a" by simp')
        self.assertEqual(bi.slice_header(self.lines("by foo\n  x"), 1), "by foo\n  x")

    def test_word_boundary_and_blank_lines(self):
        src = self.lines('definition d where\n  byte_count = 1\n  "x"\n\n')
        self.assertEqual(bi.slice_header(src, 1), 'definition d where\n  byte_count = 1\n  "x"')

    def test_cap(self):
        src = ["datatype t ="] + ["  | C%d" % i for i in range(40)]
        out = bi.slice_header(src, 1, cap=5).split("\n")
        self.assertEqual(len(out), 6)
        self.assertEqual(out[-1], "  ...")


class QueryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        cls.dir, cls.db = make_session(cls.tmp)
        cls.info = bi.build(cls.dir, "S", cls.db, os.path.join(cls.dir, ".index", "index.db"), "Isabelle-test")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def test_build_summary(self):
        self.assertEqual(self.info["theories"], 2)
        self.assertEqual(self.info["missing"], ["S.V"])
        self.assertEqual(self.info["generated"], 1)  # foo_def, known only from a reference

    def test_where(self):
        out, _ = run_nav(self.dir, "where", "foo")
        self.assertEqual(out, "T.thy:5  definition  foo\n")
        self.assertEqual(run_nav(self.dir, "where", "T.foo_pos")[0], "T.thy:8  lemma  foo_pos\n")
        self.assertEqual(run_nav(self.dir, "where", "*_pos")[0], "T.thy:8  lemma  foo_pos\n")
        out = run_nav(self.dir, "where", "foo")[0] + run_nav(self.dir, "where", "oo_p")[0]
        self.assertIn("foo_pos", out)
        self.assertIn("no declaration", run_nav(self.dir, "where", "nonexistent")[0])

    def test_generated_name_found_with_marker(self):
        self.assertEqual(run_nav(self.dir, "where", "foo_def")[0], "T.thy:5  definition/fact  foo_def\n")

    def test_limit_hint(self):
        out, _ = run_nav(self.dir, "where", "*", "--limit", "2")
        self.assertEqual(len(out.strip().split("\n")), 3)
        self.assertIn("more results", out)

    def test_stmt(self):
        out, _ = run_nav(self.dir, "stmt", "foo_pos")
        self.assertEqual(out, 'T.thy:8-10  lemma  foo_pos\nlemma foo_pos:\n  "foo > 0"\n')

    def test_uses_across_theories(self):
        out, _ = run_nav(self.dir, "uses", "foo")
        self.assertIn("2 references in 2 declarations", out)
        self.assertIn("T.thy\n  8  lemma  foo_pos  @9", out)
        self.assertIn("U.thy\n  5  lemma  uses_foo  @5", out)

    def test_uses_of_generated_name(self):
        out, _ = run_nav(self.dir, "uses", "foo_def")
        self.assertIn("  8  lemma  foo_pos  @10", out)

    def test_deps(self):
        out, _ = run_nav(self.dir, "deps", "foo_pos")
        self.assertIn("mentions 2 declarations", out)
        self.assertIn("T.thy:5  definition  foo  @9", out)
        self.assertIn("T.thy:5  definition/fact  foo_def  @10", out)
        self.assertIn("mentions 1 declarations", run_nav(self.dir, "deps", "uses_foo")[0])

    def test_outline(self):
        out, _ = run_nav(self.dir, "outline", "T")
        self.assertEqual(out.split("\n")[:4], ["T.thy: 3 declarations", "1-3  theory  T", "5-6  definition  foo", "8-10  lemma  foo_pos"])
        self.assertNotIn("foo_def", out)
        self.assertIn("foo_def", run_nav(self.dir, "outline", "T", "--all")[0])

    def test_sql_is_read_only(self):
        out, _ = run_nav(self.dir, "sql", "select count(*) from decls")
        self.assertEqual(out, "count(*)\n6\n")
        out, _ = run_nav(self.dir, "sql", "delete from decls")
        self.assertTrue(out.startswith("EXIT"))
        self.assertEqual(run_nav(self.dir, "sql", "select count(*) from decls")[0], "count(*)\n6\n")

    def test_meta(self):
        conn = sqlite3.connect(os.path.join(self.dir, ".index", "index.db"))
        meta = dict(conn.execute("select key, value from meta"))
        self.assertEqual(meta["session"], "S")
        self.assertEqual(meta["isabelle_version"], "Isabelle-test")
        self.assertIn("git_head", meta)

    def test_rebuild_is_idempotent(self):
        path = os.path.join(self.dir, ".index", "index.db")
        before = bi.build(self.dir, "S", self.db, path)
        after = bi.build(self.dir, "S", self.db, path)
        self.assertEqual({k: v for k, v in before.items() if k != "size"}, {k: v for k, v in after.items() if k != "size"})


class RealSessionTest(unittest.TestCase):
    """Builds the index of the model session in this repository, if its database is present."""

    def test_declaration_lines_match_sources(self):
        session_dir = os.path.realpath(os.path.join(HERE, "..", "..", "cluster-coordination"))
        session = "Elasticsearch_Cluster_Coordination"
        db_path = bi.find_session_db(session, None)
        if not db_path or not os.path.exists(os.path.join(session_dir, "ROOT")):
            self.skipTest("session database for %s not present" % session)
        tmp = tempfile.mkdtemp()
        try:
            out = os.path.join(tmp, "index.db")
            try:
                bi.build(session_dir, session, db_path, out)
            except bi.IndexFailure as e:
                self.skipTest(str(e))
            conn = sqlite3.connect(out)
            base = dict(conn.execute("select key, value from meta"))["repo_root"]
            rows = conn.execute("select qualified, kind, file, line from decls where generated = 0 and kind in ('lemma', 'definition', 'theorem')").fetchall()
            self.assertGreater(len(rows), 100)
            for qualified, kind, file, line in rows:
                with open(os.path.join(base, file), encoding="utf8") as f:
                    text = f.read().split("\n")[line - 1]
                self.assertTrue(text.lstrip().startswith(kind), "%s at %s:%d is %r" % (qualified, file, line, text))
        finally:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    unittest.main()
