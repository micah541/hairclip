#!/usr/bin/env python3
"""sha256 of every vendored lean file (in the clone) == sha256 of its blob at CWFlow@ac25485 (via git cat-file --batch)."""
import subprocess,hashlib,os,sys
REPO='/mnt/c/Users/micahw/agents/lean/CWFlow'; CL='/mnt/c/Users/micahw/hairclip/lean'; REV='ac254853e1e315591dcf60d519f283a6a6f16e83'
fl=[]
for r,_,fs in os.walk(CL+'/CWFlow'):
    for f in fs: fl.append(os.path.relpath(os.path.join(r,f),CL))
fl+= ['lean-toolchain']
p=subprocess.Popen(['git','-C',REPO,'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
bad=[];ok=0
for f in sorted(fl):
    p.stdin.write(f'{REV}:{f}\n'.encode()); p.stdin.flush()
    hdr=p.stdout.readline().split()
    if hdr[-1]==b'missing': bad.append((f,'missing at rev')); continue
    blob=p.stdout.read(int(hdr[2])); p.stdout.read(1)
    a=hashlib.sha256(blob).hexdigest(); b=hashlib.sha256(open(os.path.join(CL,f),'rb').read()).hexdigest()
    if a==b: ok+=1
    else: bad.append((f,'sha differs'))
for orig,name in [('lakefile.orig.toml','lakefile.toml'),('lake-manifest.orig.json','lake-manifest.json')]:
    p.stdin.write(f'{REV}:{name}\n'.encode()); p.stdin.flush(); hdr=p.stdout.readline().split(); blob=p.stdout.read(int(hdr[2])); p.stdout.read(1)
    if blob==open(os.path.join(CL,orig),'rb').read(): ok+=1
    else: bad.append((orig,'differs from '+name))
print('ok',ok,'bad',len(bad)); [print(*x) for x in bad]
sys.exit(1 if bad else 0)
