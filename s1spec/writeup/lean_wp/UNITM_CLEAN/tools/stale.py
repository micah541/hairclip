#!/usr/bin/env python3
"""List Hairclip modules (ModM, E02S, Cells) whose olean is older than its source or than any imported olean."""
import os,re,sys,glob
R='/mnt/c/Users/micahw/agents/lean/CWFlow/'
def src(m): return R+m.replace('.','/')+'.lean'
def ole(m): return R+'.lake/build/lib/lean/'+m.replace('.','/')+'.olean'
def imps(m):
    return [l.split()[1] for l in open(src(m),encoding='utf-8') if l.startswith('import CWFlow.')]
mods=[p[len(R):-5].replace('/','.') for d in sys.argv[1:] for p in sorted(glob.glob(R+'CWFlow/Hairclip/'+d))]
bad=0
for m in mods:
    if not os.path.exists(ole(m)): print('NO-OLEAN',m); bad+=1; continue
    t=os.path.getmtime(ole(m))
    if os.path.getmtime(src(m))>t: print('SRC-NEWER',m); bad+=1
    for i in imps(m):
        if os.path.exists(ole(i)) and os.path.getmtime(ole(i))>t: print('DEP-NEWER',m,'<-',i); bad+=1
print('modules',len(mods),'problems',bad)
