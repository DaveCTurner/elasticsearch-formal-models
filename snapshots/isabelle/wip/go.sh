#!/bin/sh
# run next.sh in the background to the scratch log, wait up to ~165 s, print the log
L=/private/tmp/claude-501/-Users-davidturner-src-elasticsearch-formal-models/9839b4a4-3400-4b51-bee1-89ac81c8b8fb/scratchpad/next.log
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
pgrep -f "wip/next.sh" >/dev/null || (sh wip/next.sh > $L 2>&1 &)
for i in $(seq 1 32); do sleep 5; pgrep -f "wip/next.sh" >/dev/null || break; done
pgrep -f "wip/next.sh" >/dev/null && echo STILL RUNNING
cat $L
