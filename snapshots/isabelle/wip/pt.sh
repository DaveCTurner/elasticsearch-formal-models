#!/bin/sh
# usage: pt.sh (process_theories variant of rest.sh; one thread, per-command timeout CT, shows the failing line)   THEORY...  : copy the theories (source dir) into wip/rest with imports of Snapshots_Base theories qualified, build session Snapshots_Rest over heap Snapshots_Base. Scratch only.
export PATH=/Applications/Isabelle2025-2.app/bin:$PATH
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
python3 - "$@" <<'P'
import sys,re,os,glob
base=set(re.findall(r'^    "([^"]+)"',open('ROOT').read(),flags=re.M))
for f in glob.glob('wip/rest/*.thy'): os.remove(f)
# copy every theory not in base
for f in glob.glob('*.thy'):
    n=f[:-4]
    if n in base: continue
    s=open(f).read()
    def fix(m):
        def q(x):
            y=x.strip('"')
            if y.startswith('Snapshots.'): y=y[10:]
            return 'Snapshots_Base.'+y if y in base else '"%s"'%y
        return 'imports '+' '.join(q(x) for x in m.group(1).split())
    s=re.sub(r'imports\s+(.*?)(?=\n\s*(begin|keywords))',lambda m:fix(m),s,count=1,flags=re.S)
    open('wip/rest/'+f,'w').write(s)
roots='session Snapshots_Rest = Snapshots_Base +\n  options [document = false]\n  theories\n'+''.join('    "%s"\n'%t for t in sys.argv[1:])
open('wip/rest/ROOT','w').write(roots)
P
timeout ${T:-900} isabelle process_theories -d . -d wip/rest -l Snapshots_Base -o threads=1 -o parallel_proofs=0 -o timeout=${CT:-40} -o quick_and_dirty=${Q:-true} $(for t in "$@"; do echo Snapshots_Rest.$t; done) 2>&1 | grep -v "^$" | tail -${N:-25}
