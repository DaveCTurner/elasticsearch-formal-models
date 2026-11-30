#!/bin/sh
# check one theory (and its imports) from source at one thread; usage: sh wip/pt.sh Theory [secs]
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
timeout 590 /Applications/Isabelle2025-2.app/bin/isabelle process_theories -d . -l HOL -o threads=1 -o parallel_proofs=0 -o timeout=${2:-900} -o quick_and_dirty=false Snapshots.$1 2>&1 | grep -v "^$" | sed 's#/Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle/##' | head -${3:-40}
