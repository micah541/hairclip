"""compare the values obtained from the exported Lean text (t3.py) with the rows of S1LINK (hand-written expressions)"""
import json,os,sys
from flint import arb
D=os.path.dirname(os.path.abspath(__file__)); a=json.load(open(D+'/../out/t3_NumModU_run1.json')); b=json.load(open(D+'/../out/t3_NumModU_run2.json')); print('run1 = run2',a==b)
J=json.load(open(D+'/../../S1LINK/out/f3_mod.json')); J=J if isinstance(J,list) else J['rows']; r={x['field'].split('.')[-1]:x for x in J if x['field'].startswith('NumMod.')}
w=0
for n,v in a['fields'].items():
    k=n.split('.')[-1]
    if 'facts' not in v: continue
    f=v['facts']; x=arb(f[0]['rhs']) if len(f)==2 else arb(f[0]['lhs']); y=arb(r[k]['own_lo']).union(arb(r[k]['own_hi'])); d=abs(x-y).upper(); w=max(w,float(d/abs(y).lower())) if k not in('c0','c1') else w
    print(k,x.str(18),y.str(18),'overlap',bool(x.overlaps(y)))
print('largest relative distance (without c0, c1)',w)
