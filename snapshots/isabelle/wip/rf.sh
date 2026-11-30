#!/bin/sh
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
timeout 900 /Applications/Isabelle2025-2.app/bin/isabelle process_theories -d . -l HOL-Library -o threads=1 -o timeout=${2:-30} -o parallel_proofs=0 -o quick_and_dirty=false Snapshots.${1:-Root_Protocol_Faults} 2>&1 | grep -v "^$" | grep "At command\|Timeout\|rror\|Finished\|Failed" | sed 's#/Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle/##' | head -${3:-20}
