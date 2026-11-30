#!/bin/sh
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
timeout 400 /Applications/Isabelle2025-2.app/bin/isabelle process_theories -d . -D wip -l Snapshots -o threads=1 -o parallel_proofs=0 -o timeout=120 -o quick_and_dirty=true -O ${1:-Wip_Unresolved} 2>&1 | grep -v "^$" | tail -${2:-40}
