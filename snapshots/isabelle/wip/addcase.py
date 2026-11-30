import sys
# usage: addcase.py FILE N [ANCHOR]  body from stdin ("case (...)" first line)
p,n=sys.argv[1],int(sys.argv[2]); anchor=sys.argv[3] if len(sys.argv)>3 else "case (finish_delete_failed"
body=sys.stdin.read().rstrip('\n').split('\n')
L=open(p).read().split('\n')
idx=[i for i,l in enumerate(L) if l.strip().startswith(anchor)]
i=idx[n-1]; ind=len(L[i])-len(L[i].lstrip())
j=i+1
while True:
    s=L[j].strip(); ji=len(L[j])-len(L[j].lstrip())
    if ji<=ind and (s=='next' or s.startswith('qed')): break
    j+=1
sp=' '*ji
L[j:j]=[sp+'next']+[sp+'  '+b for b in body]
open(p,'w').write('\n'.join(L))
print("inserted at",j+1)
