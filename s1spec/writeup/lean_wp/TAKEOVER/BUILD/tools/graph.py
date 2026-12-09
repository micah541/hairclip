# Import graph of hairclip/lean CWFlow modules: sinks, heavy/light classification.
import os,re,sys,json
root=sys.argv[1]  # .../hairclip/lean
mods={}
for dp,dn,fn in os.walk(os.path.join(root,'CWFlow')):
    for f in fn:
        if f.endswith('.lean'):
            p=os.path.join(dp,f); m=os.path.relpath(p,root)[:-5].replace(os.sep,'.')
            src=open(p,encoding='utf-8').read()
            imps=re.findall(r'^\s*import\s+([\w.]+)',src,re.M)
            mods[m]=dict(path=os.path.relpath(p,root),imports=imps,lines=src.count('\n')+(0 if src.endswith('\n') else 1),
                         notcompiled=bool(re.search(r'NOT\s+(YET\s+)?COMPILED|not\s+(yet\s+)?compiled|UNCOMPILED|uncompiled',src)))
cw={m:[i for i in d['imports'] if i in mods] for m,d in mods.items()}
missing={m:[i for i in d['imports'] if i.startswith('CWFlow') and i not in mods] for m,d in mods.items()}
missing={k:v for k,v in missing.items() if v}
imported=set(i for v in cw.values() for i in v)
memo={}
def clos(m):
    if m in memo: return memo[m]
    s=set();memo[m]=s
    for i in cw[m]: s.add(i); s|=clos(i)
    return s
heavyroots=('CWFlow.Weinstein','CWFlow.Extension','CWFlow.Flow','CWFlow.Moser','CWFlow.Bridge','CWFlow.Interp','CWFlow.Scalar')
def heavy(m):
    c=clos(m)|{m}
    return any(x.startswith(heavyroots) for x in c) or any('import Mathlib\n' in open(os.path.join(root,mods[x]['path']),encoding='utf-8').read()+'\n' and re.search(r'^import Mathlib\s*$',open(os.path.join(root,mods[x]['path']),encoding='utf-8').read(),re.M) for x in c)
tgt=[m for m in mods if m.startswith(('CWFlow.Hairclip','CWFlow.HairclipGlue','CWFlow.Curve'))]
sinks=sorted(m for m in tgt if m not in imported)
out=dict(nmods=len(mods),missing=missing,
 sinks=[dict(m=m,heavy=heavy(m),closure_cw=len(clos(m))) for m in sinks],
 targets=[dict(m=m,lines=mods[m]['lines'],heavy=heavy(m),notcompiled=mods[m]['notcompiled']) for m in sorted(tgt)])
json.dump(out,open(sys.argv[2],'w'),indent=1)
print('mods',len(mods),'targets',len(tgt),'sinks',len(sinks),'missing',missing)
for s in out['sinks']: print(('H ' if s['heavy'] else 'L '),s['m'],s['closure_cw'])
