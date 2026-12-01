# usage: dupa.py FILE LINE : duplicate the `assume "system_takeover sys sys'"` block starting at LINE as a `system_restart` block right after it
import re,sys
f=sys.argv[1]; line=int(sys.argv[2])
L=open(f).read().split('\n')
i=line-1
m=re.match(r'^(\s*)assume "system_takeover sys sys\'"',L[i]); assert m, L[i]
ind=len(m.group(1)); j=i+1
while j<len(L) and not re.match(r'^(\s*)(next|qed)\b',L[j]): j+=1
blk=L[i:j]
txt='\n'.join(blk).replace("system_takeover sys sys'","system_restart sys sys'")
if re.match(r'^\s*next\b',L[j]):
    L[j:j]=[L[j]]+txt.split('\n')   # next, dup block ; original next follows
else:
    L[j:j]=[' '*(ind-2 if ind>=2 else 0)+'next']+txt.split('\n')
open(f,'w').write('\n'.join(L))
