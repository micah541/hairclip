#!/usr/bin/env python3
"""Every #guard_msgs/#print axioms block in E02S + Cells/E02SLink shows only the std axioms; list guarded names;
check the ten target theorems are guarded."""
import re,os,sys
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
fs=[L+'/E02S/'+f for f in sorted(os.listdir(L+'/E02S')) if f.endswith('.lean')]+[L+'/Cells/E02SLink.lean']
names=set(); bad=0; n=0
for p in fs:
    t=open(p,encoding='utf-8').read().replace('\r\n','\n')
    for m in re.finditer(r"/--((?:(?!-/).)*?)-/\s*\n#guard_msgs(?:\s+in)?\s*(#\w+[^\n]*)",t,re.S):
        doc,cmd=m.group(1),m.group(2)
        if cmd.startswith('#print axioms'):
            n+=1; nm=cmd.split()[2]; names.add(nm.split('.')[-1])
            body=' '.join(doc.split())
            mm=re.search(r"depends on axioms: \[(.*?)\]",body)
            ax=set(a.strip() for a in mm.group(1).split(',')) if mm else None
            if ax is None or not ax<= {'propext','Classical.choice','Quot.sound'}:
                if 'does not depend on any axioms' not in body:
                    print('BAD GUARD',os.path.basename(p),nm,body[:100]); bad+=1
    # unguarded #print axioms
    for m in re.finditer(r"#print axioms (\S+)",t):
        pre=t[:m.start()].rstrip().splitlines()[-1] if t[:m.start()].strip() else ''
        line=t[t.rfind('\n',0,m.start())+1:m.start()]
        if not (pre.startswith('#guard_msgs') or line.startswith('#guard_msgs')): print('UNGUARDED',os.path.basename(p),m.group(1)); bad+=1
print('axiom guards',n,'bad',bad)
for T in ['E0_split','E2_split','E0_comm','E2_comm','garding2','E2_lin','E0_lin','E0_nl','E2_nl','E0_nl_hair']:
    print(T,'guarded' if T in names else 'NOT GUARDED')
