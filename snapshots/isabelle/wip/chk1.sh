#!/bin/sh
# usage: chk1.sh THEORY : check one wip theory against the built heap (fast loop)
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
timeout 600 /Applications/Isabelle2025-2.app/bin/isabelle process_theories -d . -D wip -l Snapshots -o threads=1 -o parallel_proofs=0 -o timeout=60 -o quick_and_dirty=false -O $1 2>&1 | tail -${N:-60}
