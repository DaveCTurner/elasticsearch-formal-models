#!/bin/sh
# usage: dupall.sh THEORY : run the scratch build, duplicate the failed case at every error site
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
T=900 N=2 wip/rest.sh $1 >/dev/null 2>&1
python3 wip/errs.py > /tmp/errs.txt 2>&1
python3 - <<'P'
import collections,subprocess
d=collections.defaultdict(list)
for l in open('/tmp/errs.txt'):
    p=l.split()
    if len(p)>1 and p[0].endswith('.thy'): d[p[0]].append(p[1])
for f,ns in d.items():
    print(subprocess.run(['python3','wip/dupm.py',f]+ns,capture_output=True,text=True).stdout.strip())
P
