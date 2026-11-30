#!/bin/sh
# usage: go.sh : build all theories after the Snapshots_Base split; list the failing places (theory:line)
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
T=900 CT=60 N=3000 sh wip/rest.sh System_Remote_Reader System_Zombies > wip/go.log 2>&1
grep -o 'At command "[a-z_]*" (line [0-9]* of ".*/System_[A-Za-z_]*.thy")\|Timeout\|Unfinished.*\|Finished.*\|elapsed.*' wip/go.log | sed 's|of ".*/wip/rest/|of |' | sort -u | head -${H:-40}
