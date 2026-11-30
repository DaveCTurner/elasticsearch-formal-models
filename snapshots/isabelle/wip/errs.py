import re,subprocess,sys
log=subprocess.run(['/Applications/Isabelle2025-2.app/bin/isabelle','build_log','-H','Error','Snapshots_Rest'],capture_output=True,text=True).stdout
blocks=re.split(r'(?=^\*\*\* (?:Failed|Bad|Outer|Type|Undefined|Extra|Illegal|Inner))',log,flags=re.M)
seen=set()
for b in blocks:
    m=re.findall(r'At command "(\w+)" \(line (\d+) of "[^"]*/([A-Za-z_]+\.thy)"\)',b)
    if not m: continue
    cmd,line,f=m[-1]
    kinds=[k for k in ['update_shard_snapshot_failed','Receive_shard_result','fail_shard_snapshot','Shard_failed','Shard_missing','completed'] if k in b]
    key=(f,line)
    if key in seen: continue
    seen.add(key)
    print(f,line,cmd,kinds)
