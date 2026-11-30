# usage: addab.py FILE LINE: in the lemma enclosing LINE, for each `assume "fail_read_history ..."` case of a `proof (elim disjE)`, add the abandon case (copy of the read case)
import re,sys
f=sys.argv[1]; line=int(sys.argv[2])
L=open(f).read().split('\n')
st=line-1
while st>0 and not re.match(r'^(lemma|theorem|corollary)\b',L[st]): st-=1
en=st+1
while en<len(L) and not re.match(r'^(lemma|theorem|corollary|definition|text|section|subsection|end)\b',L[en]): en+=1
i=st
n=0
while i<en:
    m=re.match(r'^(\s*)assume "fail_read_history',L[i])
    if m:
        ind=m.group(1)
        j=i+1
        while j<en and not (re.match(r'^\s*next\s*$',L[j]) and len(re.match(r'^(\s*)',L[j]).group(1))<=len(ind)): j+=1
        blk=L[i:j]
        # closing qed of the elim: first line with indent < len(ind) that is qed
        k=j
        while k<en and not (re.match(r'^\s*qed\b',L[k]) and len(re.match(r'^(\s*)',L[k]).group(1))<len(ind)): k+=1
        txt=[x.replace('fail_read_history','abandon_shard_snapshot') for x in blk]
        L[k:k]=[re.match(r'^(\s*)',L[k]).group(1)+'next']+txt
        en+= len(txt)+1
        n+=1
        i=k+len(txt)+2
    else: i+=1
open(f,'w').write('\n'.join(L))
print(f,line,'added',n)
