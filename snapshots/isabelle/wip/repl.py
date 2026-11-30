# usage: repl.py FILE LINE TEXTFILE : replace the `case (mark_shard_missing ...)` block of the lemma enclosing LINE with the text (the text includes its own `case` line and no trailing next)
import re,sys
f,line,tf=sys.argv[1],int(sys.argv[2]),sys.argv[3]
L=open(f).read().split('\n')
st=line-1
while st>0 and not re.match(r'^(lemma|theorem|corollary)\b',L[st]): st-=1
i=st
while i<len(L) and not re.match(r'^\s*case \(mark_shard_missing',L[i]): i+=1
assert i<len(L),'no case'
ind=re.match(r'^(\s*)',L[i]).group(1)
j=i+1
def stop(x):
    mm=re.match(r'^(\s*)(case \(|qed\b)',x)
    return mm is not None and (len(mm.group(1))<len(ind) if mm.group(2).startswith('qed') else len(mm.group(1))<=len(ind))
while j<len(L) and not stop(L[j]): j+=1
# j is next case or qed; keep a `next` separator before next case if the old block had trailing next
k=j
while k>i and L[k-1].strip()=='' : k-=1
trail = re.match(r'^\s*next\s*$',L[k-1]) is not None
new=open(tf).read().rstrip('\n').split('\n')
new=[ind+x if x.strip() else x for x in new]
if trail: new.append(ind+'next')
L[i:k]=new
open(f,'w').write('\n'.join(L))
print('replaced',f,i+1)
