#!/bin/sh
# development build WITH quick_and_dirty (allows sorry), writes the heap
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
/Applications/Isabelle2025-2.app/bin/isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=true -D . > wip/build.log 2>&1
grep -n "^\*\*\* .*(line [0-9]* of\|^\*\*\* At command\|FAILED\|Finished" wip/build.log | sed 's#/Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle/##' | head -${1:-40}
