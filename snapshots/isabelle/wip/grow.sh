#!/bin/sh
# usage: grow.sh THEORY... : append the theories to the temporary Snapshots_Base session in ROOT and rebuild its heap. Scratch only; never commit ROOT.
export PATH=/Applications/Isabelle2025-2.app/bin:$PATH
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
for t in "$@"; do printf '    "%s"\n' "$t" >> ROOT; done
timeout 1500 isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=900 -o quick_and_dirty=true -d . Snapshots_Base 2>&1 | tail -${N:-8}
