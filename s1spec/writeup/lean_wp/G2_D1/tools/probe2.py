import json, sys
from fractions import Fraction as Fr
C='/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A'
w=json.load(open(C+'/out/weights_t2.json'))
def show(o,pre='',d=0):
    if isinstance(o,dict):
        for k,v in o.items():
            if isinstance(v,(dict,list)) and d<2: show(v,pre+'/'+str(k),d+1)
            else: print(pre+'/'+str(k), json.dumps(v)[:200])
L0=w['levels']['0']
print('Ytilde', json.dumps(L0['Ytilde'])[:600])
print('ramp0', json.dumps(w['ramp']['0'])[:900])
print('core', json.dumps(L0['core'])[:900])
o=json.load(open(C+'/out/outer_L2.json'))
for c in o['res']['0']['classes']: print('outer cls', json.dumps(c)[:700])
print('kappa', json.dumps(o['res']['0']['kappa'])[:400])
r=json.load(open(C+'/out/ramp_rep.json'))['res']['0']
print(list(r.keys()))
for c in r['classes_J']: print({k:(json.dumps(v)[:160]) for k,v in c.items()})
