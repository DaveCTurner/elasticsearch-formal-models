#!/bin/sh
# usage: fast.sh THEORY : recopy THEORY into wip/rest and check it on top of the Snapshots_Rest heap (built by rest.sh up to its predecessor)
export PATH=/Applications/Isabelle2025-2.app/bin:$PATH
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
python3 - "$1" <<'P'
import sys,re
base=set(re.findall(r'^    "([^"]+)"',open('ROOT').read(),flags=re.M))
n=sys.argv[1]
s=open(n+'.thy').read()
def fix(m):
    def q(x):
        y=x.strip('"')
        if y.startswith('Snapshots.'): y=y[10:]
        return 'Snapshots_Base.'+y if y in base else y
    return 'imports '+' '.join(q(x) for x in m.group(1).split())
s=re.sub(r'imports\s+(.*?)(?=\n\s*(begin|keywords))',lambda m:fix(m),s,count=1,flags=re.S)
open('wip/rest/'+n+'.thy','w').write(s)
P
timeout ${T:-300} isabelle process_theories -d . -d wip/rest -l Snapshots_Rest -o threads=1 -o parallel_proofs=0 -o timeout=${CT:-40} -o quick_and_dirty=${Q:-true} Snapshots_Rest.$1 2>&1 | grep -v "^$" | tail -${N:-30}
