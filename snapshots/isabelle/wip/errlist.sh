#!/bin/sh
# usage: errlist.sh : run rest.sh on the leaf theories and list failing locations
S=/private/tmp/claude-501/-Users-davidturner-src-elasticsearch-formal-models/9839b4a4-3400-4b51-bee1-89ac81c8b8fb/scratchpad
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
N=6000 T=1500 CT=20 sh wip/rest.sh ${@:-System_Remote_Reader System_Zombies System_Failed_Shards} > $S/r1.log 2>&1
grep -o 'At command "[a-z_]*" (line [0-9]* of "[^"]*")\|Failed to finish proof (line [0-9]* of "[^"]*")\|Failed to apply[^(]*(line [0-9]* of "[^"]*")\|Outer syntax[^(]*(line [0-9]* of "[^"]*")\|Undefined[^(]*(line [0-9]* of "[^"]*")\|Type unification[^(]*' $S/r1.log | sed 's#~/src/elasticsearch-formal-models/snapshots/isabelle/wip/rest/##' | sort | uniq
tail -2 $S/r1.log
