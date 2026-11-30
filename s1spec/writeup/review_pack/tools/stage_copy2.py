#!/usr/bin/env python3
"""Second batch: writeup/lean_m1, lean_m1_review, lean_scope2 and the review_pack subset; appends to copied.tsv."""
import os,shutil,hashlib
CL='/mnt/c/Users/micahw/hairclip'; W='/home/claude/s1spec/writeup'; RP=W+'/review_pack'
rows=[]
def cp(src,rel,reason):
    b=open(src,'rb').read(); dst=CL+'/'+rel; os.makedirs(os.path.dirname(dst),exist_ok=True)
    open(dst,'wb').write(b); shutil.copystat(src,dst)
    rows.append((hashlib.sha256(b).hexdigest(),len(b),rel,src,reason))
for d in ['lean_m1','lean_m1_review','lean_scope2']:
    for r,ds,fs in os.walk(W+'/'+d):
        ds[:]=[x for x in ds if x!='__pycache__' and not x.startswith('scratch')]
        for f in fs:
            s=os.path.join(r,f)
            if f.endswith(('.pyc','.olean')) or os.path.getsize(s)>1<<20: print('skip',s); continue
            cp(s,'s1spec/writeup/'+os.path.relpath(s,W),'record')
for f in ['errata_pins.md','lean_catalogue.md','check_closed.out','check_sha.out','tools/closure_git.py','tools/closure.json',
          'tools/lean_filelist.txt','tools/check_closed.py','tools/check_sha.py','tools/grep_terms.py','tools/stage_copy.py','tools/stage_copy2.py']:
    cp(RP+'/'+f,'s1spec/writeup/review_pack/'+f,'new')
open(RP+'/copied.tsv','a').write(''.join('\t'.join(map(str,r))+'\n' for r in rows)); print(len(rows))
