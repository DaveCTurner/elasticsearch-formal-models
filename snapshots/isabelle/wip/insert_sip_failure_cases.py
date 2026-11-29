import re,glob,sys
src=open('Snapshots_In_Progress.thy').read()
body=src[src.index('inductive sip_step'):]
names=re.findall(r'^\s*(?:\|\s*)?([a-z_]+):\s*$',body[:body.index('definition sip_initial')],flags=re.M)
rx=re.compile(r'\s*case\s*\(?(?:%s)\b'%'|'.join(names))
def ind_of(s): return len(re.match(r'\s*',s).group(0))
files=sys.argv[1:]
for f in files:
    L=open(f).read().split('\n')
    out=[];i=0;changed=0
    while i<len(L):
        l=L[i]
        m=re.match(r'(\s*)case \((finalize_snapshot_done|finish_delete_snapshots)\b',l)
        if m and any('sip_step.cases' in x for x in L[max(0,i-400):i]) and not any(re.match(r'\s*case \((finalize_snapshot_failed|finish_delete_failed)',x) for x in L[i:i+60]):
            ind=len(m.group(1))
            j=i+1
            def end(j):
                s=L[j]
                if re.match(r'\s*next\b',s) and ind_of(s)<=ind and j+1<len(L) and rx.match(L[j+1]) : return True
                if re.match(r'\s*qed\b',s) and ind_of(s)<ind: return True
                return False
            while j<len(L) and not end(j): j+=1
            if j>=len(L): out.append(l); i+=1; continue
            block=L[i:j]
            out.extend(block)
            txt='\n'.join(block)
            if m.group(2)=='finalize_snapshot_done':
                new=txt.replace('finalize_snapshot_done','finalize_snapshot_failed')
                head,rest=(new.split('\n',1)+[''])[:2]
                head=head.replace('generation','expected')
                rest=re.sub(r'(?<![\w.])generation(?![\w])','"safe_generation state"',rest) if False else re.sub(r'(?<![\w.])generation(?![\w])','(safe_generation state)',rest)
                new=head+'\n'+rest
            else:
                new=txt.replace('finish_delete_snapshots','finish_delete_failed').replace('finish_delete_state','fail_delete_state')
                new=new.replace('deletions_without_snapshots (deletion_snapshots deletion) (before @ after)','(before @ after)')
                head,rest=(new.split('\n',1)+[''])[:2]
                head=head.replace('generation','expected')
                new=head+'\n'+rest
            out.append(' '*ind+'next')
            out.extend(new.split('\n'))
            changed+=1
            i=j
            continue
        out.append(l); i+=1
    if changed:
        open(f,'w').write('\n'.join(out)); print('edited',f,changed)
