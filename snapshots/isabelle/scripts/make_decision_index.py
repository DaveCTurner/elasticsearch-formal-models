#!/usr/bin/env python3
"""Regenerate the index table at the top of doc/decisions.md from the entry headings.

Usage: python3 -I scripts/make_decision_index.py
The table sits between the markers <!-- index:start --> and <!-- index:end -->; the script
inserts the markers after the title block on the first run. Titles are cut to six words.
"""
import re
import sys
from pathlib import Path

PATH = Path(__file__).resolve().parent.parent / "doc" / "decisions.md"
START, END = "<!-- index:start -->", "<!-- index:end -->"
HEADING = re.compile(r"^- \*\*D(\d+): (.*?)\*\*(?: \(([^)]*)\))?")
MILESTONE = re.compile(r"\bM\d+(?:\.\d+)?(?:-[A-Z])?\b|\bH1\b")


def short(title):
    title = re.sub(r"[`*]", "", title)
    words = title.split()
    return " ".join(words[:6]) + (" ..." if len(words) > 6 else "")


def main():
    text = PATH.read_text()
    rows = []
    for line in text.splitlines():
        match = HEADING.match(line)
        if match:
            number, title, paren = match.group(1), match.group(2), match.group(3) or ""
            found = MILESTONE.search(paren) or MILESTONE.search(title)
            rows.append((int(number), short(title), found.group(0) if found else "(see entry)"))
    table = ["| D | Title | Milestone |", "| --- | --- | --- |"]
    table += [f"| D{n} | {t.replace('|', '/')} | {m} |" for n, t, m in rows]
    block = f"## Index\n\n{START}\n" + "\n".join(table) + f"\n{END}\n"
    if START in text:
        head, rest = text.split(START, 1)
        head = head[: head.rindex("## Index")]
        tail = rest.split(END, 1)[1].lstrip("\n")
        text = head + block + "\n" + tail
    else:
        marker = "## Entries"
        text = text.replace(marker, block + "\n" + marker, 1)
    PATH.write_text(text)
    print(f"{len(rows)} decisions indexed", file=sys.stderr)


main()
