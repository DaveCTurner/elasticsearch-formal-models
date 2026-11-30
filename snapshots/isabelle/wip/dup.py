# usage: dup.py FILE LINE : in the lemma enclosing LINE, duplicate each `case (update_shard_snapshot_status ...)` block as the failed case
import re,sys
f=sys.argv[1]; line=int(sys.argv[2])
L=open(f).read().split('\n')
st=line-1
while st>0 and not re.match(r'^(lemma|theorem|corollary)\b',L[st]): st-=1
en=st+1
while en<len(L) and not re.match(r'^(lemma|theorem|corollary|definition|text|section|subsection|end)\b',L[en]): en+=1
body=L[st:en]
out=[];i=0;done=0
while i<len(body):
    m=re.match(r'^(\s*)case \(update_shard_snapshot_status ([^)]*)\)',body[i])
    if not m:
        out.append(body[i]); i+=1; continue
    j=i+1
    while j<len(body) and not re.match(r'^\s*case \(',body[j]) and not re.match(r'^qed',body[j]): j+=1
    blk=body[i:j]
    k=len(blk)
    while k>0 and blk[k-1].strip()=='' : k-=1
    if k>0 and re.match(r'^\s*next\s*$',blk[k-1]):
        sep=blk[k-1]; blk=blk[:k-1]; trailing=True
    else:
        sep='next'; trailing=False
    out+=blk
    # the dup
    txt='\n'.join(blk)
    args=[t for t in m.group(2).split() if t!='generation']
    txt=txt.replace('case (update_shard_snapshot_status '+m.group(2)+')','case (update_shard_snapshot_failed '+' '.join(args)+')')
    txt=txt.replace('update_shard_snapshot_status','update_shard_snapshot_failed')
    txt=re.sub(r'(Shard_Snapshot_Status\.)?Shard_success generation','Shard_failed',txt)
    txt=txt.replace('hand_over_shard (index, shard) generation','hand_over_shard (index, shard) previous')
    txt=txt.replace('hand_over_shard (index,shard) generation','hand_over_shard (index,shard) previous')
    out.append(sep)
    out+=txt.split('\n')
    if trailing: out.append(sep)
    i=j; done+=1
open(f,'w').write('\n'.join(L[:st]+out+L[en:]))
print(f,line,'duplicated',done)
