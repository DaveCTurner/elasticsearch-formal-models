# usage: dupr.py FILE [LINE...] : duplicate each `case master_takeover` block (in the lemma enclosing each LINE, or all if no LINE) as a `case full_cluster_restart` block
import re,sys
f=sys.argv[1]; lines=[int(x) for x in sys.argv[2:]]
L=open(f).read().split('\n')
def lemma_range(line):
    st=line-1
    while st>0 and not re.match(r'^(lemma|theorem|corollary|proposition)\b',L[st]): st-=1
    en=st+1
    while en<len(L) and not re.match(r'^(lemma|theorem|corollary|proposition|definition|text|section|subsection|end)\b',L[en]): en+=1
    return st,en
ranges=[lemma_range(l) for l in lines] if lines else [(0,len(L))]
ranges=sorted(set(ranges),reverse=True)
for st,en in ranges:
    body=L[st:en]; out=[]; i=0; done=0
    while i<len(body):
        m=re.match(r'^(\s*)case master_takeover\b',body[i])
        if not m: out.append(body[i]); i+=1; continue
        ind=len(m.group(1)); j=i+1
        while j<len(body) and not (re.match(r'^(\s*)(next|qed)\b',body[j]) and len(re.match(r'^(\s*)',body[j]).group(1))<=ind): j+=1
        # block is body[i:j]; separator at body[j] (next or qed at same-or-lower indent)
        blk=body[i:j]
        txt='\n'.join(blk).replace('master_takeover','full_cluster_restart').replace('system_takeover_def','system_restart_def')
        sepline=body[j] if j<len(body) else None
        if sepline is not None and re.match(r'^\s*next\b',sepline):
            out+=blk; out.append(sepline); out+=txt.split('\n')
            # keep following `next` as separator for the following case
            i=j  # the `next` will be appended by loop as normal line
        else:
            out+=blk; out.append(' '*ind+'next'); out+=txt.split('\n'); i=j
        done+=1
    L[st:en]=out
    print(f,st+1,'dup',done)
open(f,'w').write('\n'.join(L))
