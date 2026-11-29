import re,sys
f,n=sys.argv[1],int(sys.argv[2])
L=open(f).read().split('\n')
i=n-1
ind=len(re.match(r'\s*',L[i]).group(0))
src=open('Snapshots_In_Progress.thy').read()
body=src[src.index('inductive sip_step'):]
names=re.findall(r'^\s*(?:\|\s*)?([a-z_]+):\s*$',body[:body.index('definition sip_initial')],flags=re.M)
rx=re.compile(r'\s*case\s*\(?(?:%s)\b'%'|'.join(names))
def ind_of(s): return len(re.match(r'\s*',s).group(0))
j=i+1
while True:
    s=L[j]
    if re.match(r'\s*next\b',s) and ind_of(s)<=ind and rx.match(L[j+1]): break
    if re.match(r'\s*qed\b',s) and ind_of(s)<ind: break
    j+=1
assert re.match(r'\s*next\b',L[i-1]), L[i-1]
del L[i-1:j]
open(f,'w').write('\n'.join(L))
