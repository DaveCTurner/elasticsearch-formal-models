import sys
# usage: inscase.py THEORY LINE "proof text after 'case master_takeover'"   : insert before the 'qed' at LINE (indent of that qed + 2)
f,l,text=sys.argv[1],int(sys.argv[2]),sys.argv[3]
L=open(f+'.thy').read().split('\n')
q=L[l-1]
assert q.strip()=='qed',q
ind=q[:len(q)-len(q.lstrip())]
new=[ind+'next',ind+'  case master_takeover']+[ind+'  '+t for t in text.split('\\n')]
L[l-1:l-1]=new
open(f+'.thy','w').write('\n'.join(L))
