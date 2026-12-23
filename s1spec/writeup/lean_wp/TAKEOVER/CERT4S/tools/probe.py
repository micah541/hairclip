import json,math,sys
from fractions import Fraction as F
import numpy as np
S4='/home/claude/s1spec/step4'
r=json.load(open(S4+'/t3/p1/ckpt/slab_00096.json'))
hs=[F(h['h']) for h in r['history']]
s=sum(hs); print('sum h',float(s),'tau',r['tau'],s.numerator, math.log2(s.denominator), 'attempts',{h['attempt'] for h in r['history']}, len(hs))
nz=[i+1 for i,(m,e) in enumerate(r['xbar']) if int(m)]; print('modes',len(nz),nz[-1])
print('digits',max(len(m) for m,e in r['xbar']))
z=np.load(S4+'/t3/p1/ckpt/slab_00096.npz')
print({k:z[k].shape for k in z}, r['T'])
col=np.abs(z['G'])@z['w'];M=len(col);box=z['box'];Nc=len(box)
n=np.arange(1,Nc+1,dtype=float);tot=box.copy();tot[:M]+=col
for j in range(5):
    sm=float(np.sum(n**j*tot)); t=r['T']*Nc**(j-5)/(5-j); print(j,repr(sm),repr(t),repr(sm+t))
for f in ('p2/out/switch_s2.json','p2/v43','p2/out_v42'):
    pass
d=json.load(open(S4+'/p2/out/switch_s2.json'))
for k in ('raw','modulated'): print(k,d[k].get('meta',{}))
