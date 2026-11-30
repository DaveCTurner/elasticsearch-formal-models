# usage: fixmiss.py FILE LINE: in the `case (mark_shard_missing ...)` block at/after LINE (first one at or after LINE's enclosing lemma start), rewrite the failed-case idioms
import re,sys
f=sys.argv[1]; line=int(sys.argv[2])
L=open(f).read().split('\n')
st=line-1
while st>0 and not re.match(r'^(lemma|theorem|corollary)\b',L[st]): st-=1
i=st
while i<len(L) and not re.match(r'^\s*case \(mark_shard_missing',L[i]): i+=1
ind=len(re.match(r'^(\s*)',L[i]).group(1))
j=i+1
def stop(x):
    mm=re.match(r'^(\s*)(case \(|qed\b)',x)
    return mm is not None and (len(mm.group(1))<ind if mm.group(2).startswith('qed') else len(mm.group(1))<=ind)
while j<len(L) and not stop(L[j]): j+=1
blk='\n'.join(L[i:j])
blk=re.sub(r'hand_over_shard\s*\(index, shard\)\s*previous\s*after','after',blk)
blk=blk.replace('Shard_failed','Shard_missing')
blk=blk.replace('Some (Shard_Snapshot_Status.Shard_init previous)','Some Shard_Snapshot_Status.Shard_queued').replace('Some (Shard_init previous)','Some Shard_queued')
L[i:j]=blk.split('\n')
open(f,'w').write('\n'.join(L))
print('fixed',f,i+1)
