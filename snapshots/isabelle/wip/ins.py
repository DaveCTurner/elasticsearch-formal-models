import sys
# usage: ins.py file line indent  (body from stdin); inserts before line (1-based) "next\n case ..." with indent
p,line,indent=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
body=sys.stdin.read().rstrip('\n').split('\n')
L=open(p).read().split('\n')
assert L[line-1].strip().startswith('qed') or L[line-1].strip().startswith('next'),(p,L[line-1])
sp=' '*indent
blk=[sp+'next']+[sp+'  '+b for b in body]
if L[line-1].strip().startswith('next'): blk=[sp+'next']+[sp+'  '+b for b in body]; L[line-1:line-1]=blk
else: L[line-1:line-1]=blk
open(p,'w').write('\n'.join(L))
