# nav: navigate an Isabelle session without grep

`nav` answers "where is X defined", "what is its statement", "which declarations use X" and "what does X mention" from a
SQLite index of one Isabelle session. It is not tied to a model: it needs a session directory (the one with the `ROOT` file)
and a session name. Python 3 standard library only; the `zstd` command line tool is needed to read the exports
(`brew install zstd`).

The index is built from the session database that `isabelle build -o export_theory` writes (`PIDE/markup` of every theory,
exported as Zstd or XZ compressed YXML). Names are therefore resolved by Isabelle, not matched as text: `nav uses` finds uses
of the constant or fact and skips comments, prose and look-alike names.

## Build the index

```sh
python3 -I isabelle/tools/nav/nav.py build --dir isabelle/cluster-coordination [--session NAME] [--no-build]
```

* `--dir` defaults to the current directory, `--session` to the only session in its `ROOT`.
* Unless `--no-build`, it first runs `isabelle build -d DIR -b -o export_theory -o threads=6 SESSION` (never `-f`), which does
  nothing if the session is up to date with the same options. Isabelle is found through `$ISABELLE`, `PATH`, or
  `/Applications/Isabelle*.app`.
* The session database is found through `isabelle getenv ISABELLE_HEAPS`, falling back to
  `~/.isabelle/*/heaps/*/log/SESSION.db` (newest wins).
* Output: `<session dir>/.index/index.db` (gitignored via `.index/`). Rebuilding replaces it; it is idempotent.
* Theories that have no `PIDE/markup` export are listed on stderr. Theories of other sessions that the session imports
  (HOL-Library, ...) are left out.
* The model session `Elasticsearch_Cluster_Coordination` (27 theories) indexes in about 6 s after the build: 1700 declarations
  (of which 400 under generated names), 62000 references, 4 MB.

## Commands

Find the index with `--dir SESSION_DIR`, `$NAV_DIR`, by walking up from the current directory, or by looking up to 3 levels
down for exactly one index. Every list command takes `--limit N` (default 40) and prints `... N more` when it cuts.
Paths are relative to the session directory. A line is `path:line  kind  name`; `line` is the first line of the command,
`line-end` (in `stmt` and `outline`) runs to the end of its proof.

```
nav where PATTERN         exact short or qualified name; otherwise glob (* ? [..]); otherwise substring (case-insensitive)
nav stmt NAME             header text of the declaration (see below), with file:line-end
nav uses NAME             declarations that mention NAME, grouped by theory file: "  line  kind  name  @use lines"
nav deps NAME             declarations that NAME mentions, "path:line  kind  name  @lines inside NAME"
nav outline THEORY        declarations of one theory in order (primary names; --all adds generated names)
nav sql 'SELECT ...'      read-only query (index opened read-only), tab separated with a header line
```

If a name is ambiguous (for example a datatype and its constructor), `uses` and `deps` list the candidates with `#id`;
pass `#id` or the qualified name. `nav build` accepts the build options above. `kind` is the command name (`lemma`,
`definition`, `fun`, `datatype`, ...); entities that the command defines besides its main one are marked, for example
`fun/fact`, `datatype/const`, `record/const`.

## Schema

```
meta(key, value)      git_head (full), built, session, isabelle_version, session_dir, repo_root, session_db, session_db_mtime
theories(name, file, parents)
decls(id, theory, qualified, short, kind, ekind, file, line, end_line, header, group_id, generated)
refs(decl_id, theory, line, in_decl_id)
```

* `decls`: constants, facts, types, locales, classes and theories defined at top level; `file` relative to the repository root.
  `ekind` is Isabelle's entity kind (`constant`, `fact`, `type_name`, `locale`, `class`, `theory`). `end_line` is the last
  line of the declaration including its proof (the command and the proof commands that follow it). `group_id` is the first
  declaration of the same command (itself for most rows). `generated` is 1 for names that the source does not write:
  record fields, `foo_def`, `foo.simps`, datatype internals.
* `refs`: one row per (use line, used declaration, using declaration); `in_decl_id` is the first declaration of the
  top-level command (with its proof) that contains the use, NULL for uses outside named commands (`text`, `declare`,
  `context` headers, anonymous lemmas). Only references to rows of `decls` are kept: references to Pure and HOL, and to
  locals (fixed and bound variables, local facts, cases), are dropped. A declaration mentioning itself or one of its siblings
  (for example its own recursive calls) is dropped as well.
* Example: `nav sql "select d.qualified, count(*) from refs r join decls d on d.id = r.decl_id group by 1 order by 2 desc"`.

## Freshness

`meta.git_head` is the commit at build time. Each `nav` call warns on stderr, in one line, when `git diff <git_head>
--name-only` shows `.thy` files of the session changed (committed or not) since then, when the session database is older
than a source file, and when the session database was rebuilt after the index. The index does not see unsaved jEdit
buffers.

## Caveats

* It reflects the last green build of what is on disk. After edits line numbers drift: use it to find the place, then read the
  current range (or `read_theory find` for the open buffer). Rebuild after each green build you rely on.
* Names that Isabelle generates (locale-instantiated facts, `fun` auxiliaries, record fields, `foo_def`, `foo.cases`) exist in
  the index only when a definition marker or a reference exposes them, and are stored under the generated name with
  `generated = 1`. Facts inside `context` blocks and locales carry the locale name (`copies_state.guarantee_rise`); the plain
  name still matches in `where`.
* The header is a heuristic. It is the text of the command span (statement without the proof commands), cut before the first
  line after the first that starts, after indentation, with `proof`, `by`, `using`, `apply`, `unfolding`, `done`, `sorry` or
  `qed`, and capped at 15 lines (a final `  ...` line marks the cut). So long statements, `inductive` rule lists and `datatype`
  bodies are truncated, and a statement line that starts with one of those words would end the header early. It is sliced from the
  `.thy` file on disk, so it is wrong if the file changed since the build.
* `uses` ignores mentions in prose (`text` blocks, comments), counting only antiquotations that name an entity, and attributes a use to the whole top-level
  command including a following `proof ... qed`, so for facts inside long proofs it names the enclosing lemma.
* Anonymous goals (`lemma "..."`, `instance`, `interpretation`) have no row; their uses are listed as "outside named declarations".

## Tests

`python3 -I isabelle/tools/nav/test_nav.py`: the YXML parser, header slicing and the queries on a synthetic session database;
one test builds the index of the model session and checks that line numbers match the sources, and skips if the session
database is not there.
