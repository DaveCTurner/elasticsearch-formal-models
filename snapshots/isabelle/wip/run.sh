#!/bin/sh
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
timeout 300 /Applications/Isabelle2025-2.app/bin/isabelle process_theories -d . -D wip -l Snapshots -o threads=1 -o parallel_proofs=0 -o timeout=300 -o quick_and_dirty=false -O ${2:-Wip_Theory} 2>&1 > /tmp/wip_out.txt
grep -v "^Output\|^$" /tmp/wip_out.txt | grep -E "^\*\*\*|FAILED|Finished|Unfinished" | head -${1:-60}
