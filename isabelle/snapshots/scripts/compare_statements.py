"""Compare the declarations of the theories of the working tree with those of a git revision.

Run from the snapshot model directory: python3 scripts/compare_statements.py REVISION [--rename-markers]
With --rename-markers the revision text is first passed through scripts/rename_markers.py (D64), so only
non-renaming differences show.
Every top-level declaration (lemma, definition, primrec, locale, ...) is normalised (whitespace) and
compared as a multiset over all *.thy files (and growth/*.thy at the revision). Prints the declarations
that were added or removed, and `unchanged` when there is none.
"""
import collections, glob, re, subprocess, sys

rev = sys.argv[1]
apply = (lambda text: text)
if "--rename-markers" in sys.argv:
    sys.path.insert(0, "scripts")
    import rename_markers
    apply = rename_markers.rename
KINDS = ("lemma theorem corollary definition primrec fun function abbreviation datatype type_synonym record "
         "locale context inductive lemmas declare named_theorems method notation setup fixes").split()
START = re.compile(r"^(theory|imports|begin|end|section|subsection|subsubsection|text|" + "|".join(KINDS) + r")\b")

def blocks(text):
    out, cur = [], None
    for line in text.split("\n"):
        m = START.match(line)
        if m:
            if cur: out.append(cur)
            cur = [m.group(1), line]
        elif cur is not None:
            cur.append(line)
    if cur: out.append(cur)
    return [" ".join(" ".join(b[1:]).split()) for b in out if b[0] in KINDS]

def revision_files():
    current = subprocess.check_output(["git", "rev-parse", "--show-prefix"], text=True).strip()
    # Older revisions stored the snapshot session under snapshots/isabelle.
    for directory in (current, "snapshots/isabelle/"):
        names = subprocess.check_output(
            ["git", "ls-tree", "--full-tree", "-r", "--name-only", rev, "--", directory], text=True
        ).splitlines()
        if names:
            break
    for name in names:
        if name.endswith(".thy"):
            yield subprocess.check_output(["git", "show", rev + ":" + name], text=True)

old = collections.Counter()
for text in revision_files():
    old.update(blocks(apply(text)))
new = collections.Counter()
for path in glob.glob("*.thy") + glob.glob("growth/*.thy"):
    new.update(blocks(open(path).read()))
removed, added = old - new, new - old
for label, diff in (("REMOVED", removed), ("ADDED", added)):
    for block, count in diff.items():
        print(label, count, block[:150])
print("unchanged" if not removed and not added else "DIFFERENT")
print(sum(old.values()), "declarations at", rev, "and", sum(new.values()), "now")
