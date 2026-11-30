#!/usr/bin/env python3
"""Import closure of given CWFlow modules at a git commit (reads blobs via git show only)."""
import subprocess, sys, re, json
REPO='/mnt/c/Users/micahw/agents/lean/CWFlow'; REV=sys.argv[1]; roots=sys.argv[2:]
files=set(subprocess.run(['git','-C',REPO,'ls-tree','-r','--name-only',REV],capture_output=True,text=True,check=True).stdout.split('\n'))
def show(p): return subprocess.run(['git','-C',REPO,'show',f'{REV}:{p}'],capture_output=True,text=True,check=True).stdout
imp=re.compile(r'^\s*(?:public\s+)?import\s+(.+)$')
def imports(src):
    out=[]
    # strip block comments
    src=re.sub(r'/-.*?-/','',src,flags=re.S)
    for line in src.split('\n'):
        line=line.split('--')[0]
        m=imp.match(line)
        if m: out+=m.group(1).split()
    return out
seen={}; ext=set(); todo=list(roots)
while todo:
    m=todo.pop()
    if m in seen: continue
    p=m.replace('.','/')+'.lean'
    if p not in files: print('MISSING',m,file=sys.stderr); seen[m]=None; continue
    ims=imports(show(p)); seen[m]=ims
    for i in ims:
        if i.startswith('CWFlow.') or i.startswith('HairclipGlue.') or i=='CWFlow': todo.append(i)
        else: ext.add(i.split('.')[0])
json.dump({'rev':REV,'roots':roots,'modules':sorted(k for k,v in seen.items() if v is not None),'missing':sorted(k for k,v in seen.items() if v is None),'ext_roots':sorted(ext)},sys.stdout,indent=1)
