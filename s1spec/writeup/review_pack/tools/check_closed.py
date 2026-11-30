#!/usr/bin/env python3
"""Check a vendored lean/ copy is closed under imports.
usage: check_closed.py <lean_dir> <root modules...>
- every CWFlow.* import of every vendored file resolves to a vendored file;
- every external import resolves to a .lean file in Mathlib / DifferentialGeometry (packages of ../CWFlow) or ShortTime (../MM);
- the closure from the roots equals the vendored file set (no stray files)."""
import os,re,sys,json
L=sys.argv[1]; roots=sys.argv[2:]
PK='/mnt/c/Users/micahw/agents/lean/CWFlow/.lake/packages'
ext_dirs={'Mathlib':PK+'/mathlib','DifferentialGeometry':PK+'/DifferentialGeometry','ShortTime':'/mnt/c/Users/micahw/agents/lean/MM'}
imp=re.compile(r'^\s*(?:public\s+)?import\s+(.+)$')
def imports(p):
    s=re.sub(r'/-.*?-/','',open(p,encoding='utf-8').read(),flags=re.S); out=[]
    for line in s.split('\n'):
        m=imp.match(line.split('--')[0])
        if m: out+=m.group(1).split()
    return out
files=set()
for r,_,fs in os.walk(os.path.join(L,'CWFlow')):
    for f in fs:
        if f.endswith('.lean'): files.add(os.path.relpath(os.path.join(r,f),L)[:-5].replace('/','.'))
bad=[];ext=set();graph={}
for m in files:
    ims=imports(os.path.join(L,m.replace('.','/')+'.lean')); graph[m]=ims
    for i in ims:
        if i.startswith('CWFlow'):
            if i not in files: bad.append((m,i))
        else: ext.add(i)
extbad=[]
for i in sorted(ext):
    top=i.split('.')[0]; d=ext_dirs.get(top)
    if not d or not os.path.isfile(os.path.join(d,i.replace('.','/')+'.lean')): extbad.append(i)
seen=set();todo=list(roots)
while todo:
    m=todo.pop()
    if m in seen: continue
    seen.add(m); todo+= [i for i in graph.get(m,[]) if i.startswith('CWFlow')]
missing_roots=[r for r in roots if r not in files]
res={'files':len(files),'unresolved_internal':bad,'external_modules':len(ext),'unresolved_external':extbad,
     'missing_roots':missing_roots,'closure_size':len(seen),'stray_files_not_in_closure':sorted(files-seen)}
print(json.dumps(res,indent=1))
sys.exit(0 if not bad and not extbad and not missing_roots and not (files-seen) else 1)
