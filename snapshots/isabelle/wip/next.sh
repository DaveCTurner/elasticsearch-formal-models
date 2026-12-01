#!/bin/sh
# usage: next.sh : check each theory not yet in the temporary base, in the real ROOT order (git show HEAD:snapshots/isabelle/ROOT); grow the base with each that passes; stop at the first failure and print it. Scratch only.
export PATH=/Applications/Isabelle2025-2.app/bin:$PATH
cd ~/src/elasticsearch-formal-models/snapshots/isabelle
git show HEAD:snapshots/isabelle/ROOT | grep '^    "' | tr -d ' "' > wip/real_order.txt
while true; do
  nxt=$(python3 - <<'P'
import re
import os
base=set(re.findall(r'^    "([^"]+)"',open('ROOT').read(),flags=re.M))
if os.path.exists('wip/nogrow.txt'): base|=set(open('wip/nogrow.txt').read().split())
for l in open('wip/real_order.txt'):
    l=l.strip()
    if l and l not in base: print(l); break
P
)
  [ -z "$nxt" ] && { echo ALLDONE; break; }
  out=$(N=70 CT=45 T=400 sh wip/pt.sh $nxt 2>&1 | cut -c1-220 | grep -v "^\*\*\*   *\(system\|sys\|⦇\|root\|takeover\|then\|else\|if\|generation\|pending\)")
  if echo "$out" | grep -q "^Finished Draft"; then echo "ok $nxt"; if grep -q "imports.*Snapshots\." $nxt.thy; then echo "$nxt" >> wip/nogrow.txt; else sh wip/grow.sh $nxt >/dev/null 2>&1; fi; else echo "FAIL $nxt"; echo "$out" | head -45; break; fi
done
