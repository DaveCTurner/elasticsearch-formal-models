#!/bin/sh
# usage: err.sh THEORY LINE : print the error message of wip/go.log whose location is that line
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
python3 - "$1" "$2" <<'P'
import sys,re
t,l=sys.argv[1],sys.argv[2]
txt=open('wip/go.log').read()
blocks=re.split(r'(?=\*\*\* Failed|\*\*\* Timeout|\*\*\* Outer syntax|\*\*\* Undefined|\*\*\* Bad|\*\*\* Type)',txt)
for b in blocks:
    if re.search(r'At command "[a-z_]*" \(line %s of ".*%s.thy"\)'%(l,t),b):
        print(b[:2500]); break
P
