# usage: blank.py FILE KEEP_NAME... : replace the proof of every lemma except KEEP names by sorry (scratch only, never commit the result)
import re,sys
f=sys.argv[1]; keep=set(sys.argv[2:])
L=open(f).read().split('\n'); out=[]; i=0
top=re.compile(r'^(lemma|theorem|definition|fun|inductive|primrec|abbreviation|end|datatype|record|type_synonym|text|context)\b')
while i<len(L):
    m=re.match(r'^(lemma|theorem) (\w+)',L[i])
    if not m or m.group(2) in keep: out.append(L[i]); i+=1; continue
    j=i+1
    while j<len(L) and not re.match(r'^ {0,2}(proof|by |apply|using|unfolding|including)',L[j]) and not top.match(L[j]): j+=1
    out+=L[i:j]
    k=j
    while k<len(L) and not top.match(L[k]): k+=1
    # keep trailing blank lines
    e=k
    while e>j and L[e-1].strip()=='' : e-=1
    out.append('  sorry'); out+=L[e:k]; i=k
open(f,'w').write('\n'.join(out))
