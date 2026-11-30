#!/usr/bin/env python3
"""Copy Lean closure (from git-archive of CWFlow@ac25485) and records into the hairclip clone. Writes copied.tsv."""
import os, shutil, hashlib, sys
S='/tmp/claude-1000/-home-claude/f6ff0b7a-0995-4b89-bbec-0d35533090db/scratchpad/arch'
CL='/mnt/c/Users/micahw/hairclip'; RP='/home/claude/s1spec/writeup/review_pack'
pins=set(l.split(None,1)[1].strip() for l in open('/tmp/claude-1000/pins39.txt'))
# One record (lean_wp/HOUSEKEEPING4/LOG.md) contained an author email address; it was replaced by '<email redacted>'.
# The pattern is read from a file kept outside the repository.
import json as _j
REDACT={k:[(a.encode(),b.encode()) for a,b in v] for k,v in _j.load(open(RP+'/redact.json')).items()} if os.path.exists(RP+'/redact.json') else {}
rows=[]
def sha(b): return hashlib.sha256(b).hexdigest()
for f in open(RP+'/tools/lean_filelist.txt').read().split():
    b=open(f'{S}/{f}','rb').read(); dst=f'{CL}/lean/{f}'
    os.makedirs(os.path.dirname(dst),exist_ok=True)
    if not (os.path.exists(dst) and open(dst,'rb').read()==b): open(dst,'wb').write(b)
    rows.append((sha(b),len(b),'lean/'+f,'CWFlow@ac2548530e1e:'+f if False else 'CWFlow@ac254853e1e3:'+f,'lean-closure'))
for f in open('/tmp/claude-1000/rec_list.txt').read().split('\n'):
    if not f: continue
    src='/home/claude/s1spec/'+f; b=open(src,'rb').read(); reason='pinned' if os.path.realpath(src) in pins else 'record'
    for a,c in REDACT.get(src,[]): b=b.replace(a,c); reason='record-redacted'
    dst=f'{CL}/s1spec/{f}'; os.makedirs(os.path.dirname(dst),exist_ok=True)
    open(dst,'wb').write(b); shutil.copystat(src,dst) if reason!='record-redacted' else None
    rows.append((sha(b),len(b),'s1spec/'+f,src,reason))
with open(RP+'/copied.tsv','w') as o:
    for r in rows: o.write('\t'.join(map(str,r))+'\n')
print(len(rows))
