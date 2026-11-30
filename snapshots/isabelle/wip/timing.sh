#!/bin/sh
# usage: timing.sh THEORY : process_theories with command timing
export PATH=/Applications/Isabelle2025-2.app/bin:$PATH
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
timeout 900 isabelle process_theories -d . -l Snapshots -o threads=1 -o parallel_proofs=0 -o timeout=${TO:-300} -o quick_and_dirty=false  -D wip -O $1 2>&1 | tail -${N:-40}
