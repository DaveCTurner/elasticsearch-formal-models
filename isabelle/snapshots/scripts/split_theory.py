"""Split a theory at given line numbers into a chain of theories.

usage: split_theory.py FILE.thy SPEC.json
SPEC: list of {"start": line, "name": theory, "overview": text[, "title": section title if the line is not a section]}; the first start is the line after
`begin` (content of the first piece keeps its section and text); every other piece begins at the
given line (a `section` or `subsection` command), which becomes a `section`.
The pieces import each other in a chain; the first keeps the original imports.
"""
import json, re, sys

path, spec_path = sys.argv[1:3]
lines = open(path).read().split("\n")
spec = json.load(open(spec_path))
imports = lines[1]
end = max(i for i, l in enumerate(lines) if l.strip() == "end")
body_start = next(i for i, l in enumerate(lines) if l.strip() == "begin") + 1
prev_import = None
for k, piece in enumerate(spec):
    start = body_start if k == 0 else piece["start"] - 1
    stop = (spec[k + 1]["start"] - 1) if k + 1 < len(spec) else end
    chunk = lines[start:stop]
    while chunk and not chunk[0].strip():
        chunk.pop(0)
    while chunk and not chunk[-1].strip():
        chunk.pop()
    out = ["theory " + piece["name"]]
    out.append(imports if k == 0 else "  imports " + prev_import)
    out += ["begin", ""]
    if k > 0:
        first = chunk[0]
        m = re.match(r"(sub)?section (.*)$", first)
        if m:
            chunk[0] = "section " + m.group(2)
        else:
            assert "title" in piece, (piece["name"], first)
            chunk[0:0] = ["section \\<open>" + piece["title"] + "\\<close>"]
        chunk[1:1] = ["", "text \\<open>", "  " + piece["overview"], "\\<close>"]
    out += chunk + ["", "end", ""]
    open(piece["name"] + ".thy", "w").write("\n".join(out))
    prev_import = piece["name"]
