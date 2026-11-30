#!/usr/bin/env python3
"""RC1 independent spot check of EIS constants (read-only). For every eiC literal: (1) exact-rational comparison with
constants_v4.json value and raw (direction); (2) raw re-read from the *v4c-tree* source file at the recorded key
(not the step3nl_v4 copy the tags cite) for plain keys; (3) the NumW/NumT field named X bounds by C.X."""
import re, json, sys
from fractions import Fraction as F
EIS='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/EIS/'
CJ=json.load(open('/home/claude/s1spec/step3nl_v4c/v4cert/out/constants_v4.json'))['constants']
lits={m.group(1):m.group(2) for m in re.finditer(r'^\s+(\w+) := ([0-9.eE+-]+)\s+--',open(EIS+'Const.lean').read(),re.M)}
def ckey(n):
    if n in CJ: return n
    m=re.match(r'(IR|ZA|ZB)_(.+)$',n)
    if m: return f'TQ[0.00025][{m.group(1)}][{m.group(2)}]'
    if n in('hA0','HA0','hB0','HB0','hEA1','HEA1'): return f'HD[0.00025][{n}]'
    if n=='QUF': return 'QUF[0.00025]'
    m=re.match(r'KREG(\d)(\d+)$',n)
    if m: return f'KREG[{m.group(1)},{m.group(2)}]'
    return None
bad=0; n_ok=0; nsrc=0; rows=[]; cnt={}
for n,l in lits.items():
    k=ckey(n)
    if k is None or k not in CJ:
        rows.append((n,l,'no constants_v4 entry (input)')); continue
    e=CJ[k]; L=F(l); V=F(e['value']); R=F(e['raw']); d=e['dir']
    okv=True; above_value=(L>V); below_value=(L<V); cnt[(d, "lit>value" if above_value else ("lit<value" if below_value else "lit==value"))]=cnt.get((d, "lit>value" if above_value else ("lit<value" if below_value else "lit==value")),0)+1
    okr=(L>=R) if d=='up' else (L<=R)
    strict=(L>R) if d=='up' else (L<R)
    # re-read raw in the v4c tree
    src=e['source'].replace('/step3nl_v4/','/step3nl_v4c/'); key=e['key']; rr=None
    try:
        o=json.load(open(src))
        if key.startswith('sup/*/-mu'):
            kk=key.split()[0].split('/')[-1]; rr=min(-v[kk] for v in o['sup'].values())
        elif key.startswith('sup/*/|e'):
            kk=key.split('/')[-1]; rr=max(v[kk] for v in o['sup'].values())
        elif key.startswith('1/('): rr=None
        else:
            for p in key.split('/'): o=o[int(p)] if isinstance(o,list) else o[p]
            rr=o
    except Exception as ex: rr='ERR %r'%ex
    oks = (rr is None) or (not isinstance(rr,str) and F(rr)==R)
    if rr is not None: nsrc+=1
    if not(okv and okr and oks): bad+=1; print('BAD',n,l,e,rr)
    else: n_ok+=1
    rows.append((n,l,d,repr(e['raw']),'strict' if strict else 'EQUAL',src.split('/s1spec/')[1],key))
print('literals',len(lits),'ok',n_ok,'bad',bad,'raw re-read from v4c source',nsrc)
print('not strict (lit == raw):',[r[0] for r in rows if len(r)>3 and r[4]=='EQUAL'])
print('inputs:',[r for r in rows if len(r)==3])
# field name -> uses C.name
txt=open(EIS+'NumW.lean').read()+open(EIS+'NumT.lean').read()
miss=[]
for m in re.finditer(r'^  (\w+) : (.*(?:\n      .*)*)',txt,re.M):
    nm,body=m.group(1),m.group(2)
    used=set(re.findall(r'C\.(\w+)',body))
    if nm.startswith('hd_'): exp={'h'+nm[3:],'H'+nm[3:]}
    elif nm in('FN',): exp={'FN0','FN1','C3'}
    elif nm=='FNW': exp={'FNW0','FNW1','FNW2'}
    elif nm=='FNWd': exp={'FNWd0','FNWd1','FNWd2'}
    else: exp={nm}
    if used!=exp: miss.append((nm,used))
print('fields whose bound is not exactly C.<own name>:',miss)
for r in rows:
    if r[0] in sys.argv[1:]: print(r)
print('lit vs verifier double value:',cnt)
