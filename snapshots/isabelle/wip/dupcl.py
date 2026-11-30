# usage: dupcl.py FILE LINE... : in the lemma enclosing each LINE, duplicate each `case (delete_list ...)` block as a `repository_cleanup_list` case (premise numbers shifted)
import re,sys,os
SRC=os.environ.get('SRC','delete_list')
f=sys.argv[1]; lines=sorted({int(x) for x in sys.argv[2:]},reverse=True)
for line in lines:
    L=open(f).read().split('\n')
    st=line-1
    while st>0 and not re.match(r'^(lemma|theorem|corollary)\b',L[st]): st-=1
    en=st+1
    while en<len(L) and not re.match(r'^(lemma|theorem|corollary|definition|text|section|subsection|end)\b',L[en]): en+=1
    body=L[st:en]
    out=[];i=0;done=0
    while i<len(body):
        m=re.match(r'^(\s*)case \('+SRC+' ([^)]*)\)',body[i])
        if not m:
            out.append(body[i]); i+=1; continue
        j=i+1
        ind=len(m.group(1))
        def stop(x):
            mm=re.match(r'^(\s*)(case \(|qed\b)',x)
            return mm is not None and (len(mm.group(1))<ind if mm.group(2).startswith('qed') else len(mm.group(1))<=ind)
        while j<len(body) and not stop(body[j]): j+=1
        blk=body[i:j]
        k=len(blk)
        while k>0 and blk[k-1].strip()=='' : k-=1
        if k>0 and re.match(r'^\s*next\s*$',blk[k-1]):
            sep=blk[k-1]; blk=blk[:k-1]; trailing=True
        else:
            sep=m.group(1)+'next'; trailing=False
        out+=blk
        txt='\n'.join(blk)
        txt=txt.replace('case ('+SRC+' '+m.group(2)+')','case (repository_cleanup_list old blobs containers removal_after)',1)
        if SRC=='delete_list': txt=txt.replace('delete_list(4)','repository_cleanup_list(5)').replace('delete_list(3)','repository_cleanup_list(4)')
        txt=txt.replace(SRC,'repository_cleanup_list')
        out.append(sep); out+=txt.split('\n')
        if trailing: out.append(sep)
        i=j; done+=1
    open(f,'w').write('\n'.join(L[:st]+out+L[en:]))
    print(f,line,'dup',done)
