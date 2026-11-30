#!/usr/bin/env python3
"""Import closure of a module within the repo; usage: closure.py Module.Name [dir-glob ...] -> lists modules of the
given Hairclip dirs NOT in the closure."""
import sys,glob,os
R='/mnt/c/Users/micahw/agents/lean/CWFlow/'
def imps(m):
    p=R+m.replace('.','/')+'.lean'
    if not os.path.exists(p): return []
    return [l.split()[1] for l in open(p,encoding='utf-8') if l.startswith('import CWFlow.')]
def clos(m,seen=None):
    seen=set() if seen is None else seen
    st=[m]
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x); st+=imps(x)
    return seen
c=clos(sys.argv[1])
for d in sys.argv[2:]:
    for p in sorted(glob.glob(R+'CWFlow/Hairclip/'+d)):
        m=p[len(R):-5].replace('/','.')
        if m not in c: print('MISSING',m)
print('closure size',len(c))
