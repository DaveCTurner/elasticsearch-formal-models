#!/bin/sh
# build, stop at the first error or at the first command running for more than 12 seconds
cd /Users/davidturner/src/elasticsearch-formal-models/snapshots/isabelle
/Applications/Isabelle2025-2.app/bin/isabelle build -v -b -o threads=8 -o parallel_proofs=1 -o timeout=600 -o quick_and_dirty=false -D . > wip/build.log 2>&1 &
pid=$!
while kill -0 $pid 2>/dev/null; do
  if grep -q 'running for [0-9][0-9]\|^\*\*\* \|Finished' wip/build.log; then break; fi
  sleep 2
done
if kill -0 $pid 2>/dev/null; then
  pkill -TERM -P $pid; kill $pid 2>/dev/null; sleep 3
fi
grep -v "^Snapshots: command .* running for" wip/build.log | tail -${1:-25}
grep "running for" wip/build.log | tail -1
