import re,sys
# usage: patch_sip_events.py FILE : for every use of system_step_sip_events with a two-way proof, make it three-way
f=sys.argv[1]
L=open(f).read().split('\n')
i=0;n=0
while i<len(L):
    if 'system_step_sip_events[OF' in L[i]:
        # find 'proof' line (alone) following
        j=i
        while j<len(L) and not re.match(r'^\s*proof\s*$',L[j]): j+=1
        if j>=len(L) or j-i>12: i+=1; continue
        ind=re.match(r'^(\s*)',L[j]).group(1)
        L[j]=ind+'proof (elim disjE)'
        # first alternative: lines j+1 .. k-1 where L[k]==ind+'next'
        k=j+1
        while L[k]!=ind+'next': k+=1
        first=L[j+1:k]
        a=[m for m,l in enumerate(first) if l.strip().startswith('assume "system_sip sys\' = system_sip sys')]
        if not a: print('no assume',f,i+1); i=k; continue
        a=a[0]
        ass=re.match(r'^(\s*)',first[a]).group(1)
        new=[ass+'assume "system_takeover sys sys\' \\<and> system_created sys\' = system_created sys',
             ass+'        \\<and> Finalize_component \\<in> participants \\<and> Delete_component \\<in> participants"']
        blk=first[:a]+new+first[a+1:]
        L[k:k]=[ind+'next']+blk
        n+=1
        i=k+len(blk)+2
    else: i+=1
open(f,'w').write('\n'.join(L))
print(f,n)
