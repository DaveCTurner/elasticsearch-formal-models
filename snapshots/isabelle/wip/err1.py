import subprocess,sys,re
log=subprocess.run(['/Applications/Isabelle2025-2.app/bin/isabelle','build_log','-H','Error','Snapshots_Rest'],capture_output=True,text=True).stdout
f,l=sys.argv[1],sys.argv[2]; n=int(sys.argv[3]) if len(sys.argv)>3 else 45
lines=log.split('\n')
for i,x in enumerate(lines):
    if x.startswith('*** ') and ('(line %s of'%l in x) and f in x and 'At command' not in x:
        print('\n'.join(lines[i:i+n])); break
else:
    for i,x in enumerate(lines):
        if 'At command' in x and 'line %s of'%l in x and f in x:
            print('\n'.join(lines[max(0,i-n):i+1])); break
