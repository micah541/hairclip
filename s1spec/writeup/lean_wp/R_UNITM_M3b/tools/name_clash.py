#!/usr/bin/env python3
"""RM6: (1) fully-qualified declaration names declared in more than one ModM file (namespace-aware, rough parser);
(2) is the ModM.FFc block of E0LeadFF.lean a verbatim copy of FFDerive.lean?  Usage: name_clash.py out.json"""
import re,sys,json,glob,os,difflib
L='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/ModM/'
def decls(path):
    ns=[]; out=[]
    for ln in open(path,encoding='utf-8'):
        m=re.match(r'\s*namespace\s+(\S+)',ln)
        if m: ns.append(m.group(1)); continue
        m=re.match(r'\s*end\s+(\S+)\s*$',ln)
        if m and ns and ns[-1]==m.group(1): ns.pop(); continue
        m=re.match(r'\s*(private\s+)?(?:protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|structure|abbrev|instance)\s+([^\s:({\[]+)',ln)
        if m and not m.group(1): out.append('.'.join(ns+[m.group(3)]))
    return out
seen={}
for p in sorted(glob.glob(L+'*.lean')):
    for d in decls(p): seen.setdefault(d,[]).append(os.path.basename(p))
dups={k:v for k,v in seen.items() if len(set(v))>1}
# verbatim copy check
src=open(L+'FFDerive.lean',encoding='utf-8').read().split('\n'); cp=open(L+'E0LeadFF.lean',encoding='utf-8').read().split('\n')
a=cp.index('namespace FFc')+1; b=cp.index('end FFc')
blk=[l for l in cp[a:b]]
i0=next(i for i,l in enumerate(src) if l.startswith('/-! ### Small facts')); i1=next(i for i,l in enumerate(src) if 'theorem deriv_uOf_eq' in l)
# extend to end of that theorem
j=i1
while j<len(src) and src[j].strip()!='': j+=1
ref=src[i0:j]
strip=lambda xs:[l.rstrip() for l in xs if l.strip()!='']
d=[l for l in difflib.unified_diff(strip(ref),strip(blk),lineterm='',n=0) if not l.startswith(('---','+++','@@'))]
res={'duplicates':dups,'ffc_vs_ffderive_difflines':d,'ffc_lines':len(strip(blk)),'ref_lines':len(strip(ref))}
json.dump(res,open(sys.argv[1],'w'),indent=1,ensure_ascii=False)
print('duplicates:'); [print(' ',k,v) for k,v in dups.items()]
print('FFc copy: %d lines vs %d ref lines; %d diff lines'%(len(strip(blk)),len(strip(ref)),len(d))); print('\n'.join(d[:40]))
