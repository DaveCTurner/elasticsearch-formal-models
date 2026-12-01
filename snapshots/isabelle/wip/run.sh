#!/bin/sh
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
timeout ${2:-300} /Applications/Isabelle2025-2.app/bin/isabelle process_theories -d . -D wip -l Snapshots -o threads=1 -o parallel_proofs=0 -o timeout=60 -o quick_and_dirty=false -O $1 2>&1 | grep -v "^$" | grep -v "^Output\|^consts\|^  [a-z_]* ::\|^  \"\|^    \"\|^     \\\\" | tail -${3:-40}
