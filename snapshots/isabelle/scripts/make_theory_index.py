#!/usr/bin/env python3
"""Build an agent-readable index of the theories from Isabelle's theory export.

For every theory of the session it lists each definition, type, locale and theorem with its
source line range, so an agent can read exactly those lines instead of whole theory files.

    scripts/make_theory_index.py --build        # rebuild the session with -o export_theory, then index
    scripts/make_theory_index.py                # index from an existing export (-n: no build)

Output: doc/theory-index.md (one line per theory) and doc/index/<Theory>.txt (one line per entity:
`kind name Lstart-Lend`). Look things up with grep, for example
`grep -rn "delete_removals" doc/index`. The index may drift from the sources between runs;
run it again at the end of an agent run (CLAUDE.md).

`--build` removes the heap and database of the session (never of its parents, never `build -f`), which
is how CLAUDE.md says to force a recheck of this session only, builds with `-o export_theory`, indexes, and then
removes the heap again and rebuilds without `export_theory` (so the heap is written by a build with `-b`, without `export_theory`). About 90 seconds.
Do not run it while another agent is building the same session.
"""
import argparse, glob, os, re, shutil, subprocess, sys, tempfile

ISABELLE = "/Applications/Isabelle2025-2.app/bin/isabelle"
X, Y = "\x05", "\x06"
# export name -> default kind
KINDS = {"consts": "const", "types": "type", "thms": "theorem", "locales": "locale",
         "typedefs": "typedef"}
# Commands that generate many auxiliary entities on one line: their auxiliary theorems and constants are dropped.
GENERATING = {"datatype", "codatatype", "record", "typedef", "type_synonym", "primrec", "fun", "function",
              "inductive", "inductive_set", "coinductive", "definition", "abbreviation"}
GENERATED_CONST = re.compile(r"(^|\.)(alg_|min_alg_|str_init_|mor_|ctor_|dtor_|rec_|case_|size_|map_pre|rel_pre|set_pre|"
                             r"pred_pre|wit_pre|random_|typerep|narrowing|term_of|equal_|full_exhaustive|partial_term_of|"
                             r"Abs_|Rep_)|_inst\.|IITN|\.intros?$|_def$")


NOISE = re.compile(r"(_update$|\\.make$|\\.extend$|\\.truncate$|\\.fields$|\\.iso_tuple|\\.more$|\\.ext_|_inst|arity_|_pre_|_triv$|\\.[a-z_]*_def$|\\.[a-z_]*_simps?$)")


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, **kwargs)


def entities(path):
    """Yield (name, offset, end_offset, file, label) for every entity record in an export file."""
    data = open(path, encoding="utf-8", errors="replace").read()
    for match in re.finditer(re.escape(X + Y) + r"entity" + re.escape(Y) + r"([^" + X + r"]*)" + re.escape(X), data):
        attrs = dict(part.split("=", 1) for part in match.group(1).split(Y) if "=" in part)
        if "name" in attrs and "offset" in attrs and "file" in attrs:
            yield (attrs["name"], int(attrs["offset"]), int(attrs.get("end_offset", attrs["offset"])),
                   os.path.expanduser(attrs["file"]), attrs.get("label", ""))


SYMBOL = re.compile(r"\\<\^?[A-Za-z][A-Za-z0-9_']*>")
COMMAND = re.compile(r"^(lemma|lemmas|theorem|corollary|definition|primrec|fun|function|abbreviation|datatype|record|"
                     r"type_synonym|inductive|locale|context|text|section|subsection|subsubsection|declare|"
                     r"named_theorems|method|notation|setup|end|theory|instantiation|instance|termination)\b")


def line_table(file):
    """Offsets of Isabelle are in symbols (`\\<Rightarrow>` counts as one), so decode the symbols first."""
    raw = open(file, encoding="utf-8", errors="replace").read()
    text = SYMBOL.sub("?", raw)
    starts = [0] + [i + 1 for i, char in enumerate(text) if char == "\n"]
    return text, starts, raw.split("\n")


def line_of(starts, offset):
    low, high = 0, len(starts)
    while low + 1 < high:
        middle = (low + high) // 2
        if starts[middle] <= offset - 1:
            low = middle
        else:
            high = middle
    return low + 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--session", default="Snapshots")
    parser.add_argument("--dir", default=".", help="session directory (-d)")
    parser.add_argument("--build", action="store_true", help="rebuild the session with export_theory first")
    parser.add_argument("--out", default="doc", help="output directory")
    args = parser.parse_args()

    if args.build:
        heaps = glob.glob(os.path.expanduser("~/.isabelle/Isabelle2025-2/heaps/*"))
        for heap in heaps:
            for path in (os.path.join(heap, args.session),
                         os.path.join(heap, "log", args.session + ".db"),
                         os.path.join(heap, "log", args.session + ".gz")):
                if os.path.exists(path):
                    os.remove(path)
        run([ISABELLE, "build", "-b", "-o", "export_theory", "-o", "threads=8", "-o", "parallel_proofs=1",
             "-o", "timeout=300", "-o", "quick_and_dirty=false", "-d", args.dir, args.session])

    export_dir = tempfile.mkdtemp(prefix="theory-export-")
    try:
        patterns = []
        for name in KINDS:
            patterns += ["-x", "*:theory/" + name]
        run([ISABELLE, "export", "-d", args.dir, "-n", "-O", export_dir] + patterns + [args.session],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

        index_dir = os.path.join(args.out, "index")
        shutil.rmtree(index_dir, ignore_errors=True)
        os.makedirs(index_dir)
        summary = []
        for theory_dir in sorted(glob.glob(os.path.join(export_dir, args.session + ".*"))):
            theory = os.path.basename(theory_dir)[len(args.session) + 1:]
            found, source, lines = {}, None, 0
            for kind_name, kind in KINDS.items():
                path = os.path.join(theory_dir, "theory", kind_name)
                if not os.path.exists(path):
                    continue
                for name, offset, end_offset, file, label in entities(path):
                    if not os.path.exists(file):
                        continue
                    source = file
                    if file not in found:
                        found[file] = line_table(file)
                    text, starts, raw_lines = found[file]
                    start, end = line_of(starts, offset), line_of(starts, max(end_offset, offset))
                    kind_label = label.replace("command.", "") if label else kind
                    # the whole block: from the command line holding the name to the line before the next command
                    while start > 1 and not COMMAND.match(raw_lines[start - 1]):
                        start -= 1
                    end = start
                    while end < len(raw_lines) and not COMMAND.match(raw_lines[end]):
                        end += 1
                    while end > start and not raw_lines[end - 1].strip():
                        end -= 1
                    command = COMMAND.match(raw_lines[start - 1]).group(1)
                    found.setdefault(("rows", theory), set()).add((start, end, command, name, kind))
                    lines = len(starts)
            rows = sorted(found.get(("rows", theory), []))
            def keep(row):
                start, end, command, name, kind = row
                short = name.split(".", 1)[1] if name.startswith(theory + ".") else name
                if command in ("lemma", "lemmas", "theorem", "corollary"):
                    return kind == "theorem"
                if command in ("section", "subsection", "text", "declare", "end", "theory"):
                    return False
                # a generating command (datatype, record, definition, primrec, ...): its own names only
                return kind != "theorem" and not GENERATED_CONST.search(short) and not NOISE.search(short)
            rows = sorted({(start, end, command if kind != "type" else "type", name)
                           for start, end, command, name, kind in rows if keep((start, end, command, name, kind))})
            with open(os.path.join(index_dir, theory + ".txt"), "w") as out:
                out.write("# %s: kind name Lstart-Lend (generated by scripts/make_theory_index.py)\n" % theory)
                for start, end, kind, name in rows:
                    short = name.split(".", 1)[1] if name.startswith(theory + ".") else name
                    out.write("%s %s L%d-L%d\n" % (kind, short, start, end))
            summary.append((theory, lines, len(rows), os.path.basename(source) if source else "?"))
        with open(os.path.join(args.out, "theory-index.md"), "w") as out:
            out.write("# Theory index (generated by `scripts/make_theory_index.py`; may drift from the sources)\n\n"
                      "One file per theory in `doc/index/<Theory>.txt`, one line per definition, type, locale or theorem: "
                      "`kind name Lstart-Lend`. Use `grep -rn NAME doc/index` to find where something is defined, and read only that line "
                      "range of the theory. Entity names are shown without the theory prefix.\n\n"
                      "| Theory | Lines | Entities |\n| --- | ---: | ---: |\n")
            for theory, lines, count, _ in summary:
                out.write("| %s | %d | %d |\n" % (theory, lines, count))
        print("indexed %d theories into %s" % (len(summary), args.out))
    finally:
        shutil.rmtree(export_dir, ignore_errors=True)
        if args.build:
            # Leave a clean heap (written with -b, without export_theory) for process_theories.
            for heap in glob.glob(os.path.expanduser("~/.isabelle/Isabelle2025-2/heaps/*")):
                for path in (os.path.join(heap, args.session),
                             os.path.join(heap, "log", args.session + ".db"),
                             os.path.join(heap, "log", args.session + ".gz")):
                    if os.path.exists(path):
                        os.remove(path)
            run([ISABELLE, "build", "-b", "-o", "threads=8", "-o", "parallel_proofs=1", "-o", "timeout=300",
                 "-o", "quick_and_dirty=false", "-d", args.dir, args.session],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


if __name__ == "__main__":
    sys.exit(main())
