"""Size of the knot-rounding effect on slab 180 quantities: |theta|,|k^(j)|,|Gamma| differences between this machine's knots and the original ones; and amp files in the overlay."""
import sys; sys.dont_write_bytecode=True
exec(open('r6_resid.py').read().split("for sl in map")[0]); c=[]
for fit in (0,1):
    B=SlabBase(180,poldir=S+'t1/polished_v2')
    if fit: B.mesh.xtip=np.load('xtip_fit.npy'); B._mesh_tms(); B._scalars()
    c.append(Cur(B,arb('0.5')))
def q(C,x):
    e=C.loc(x); h=C.k[e+1]-C.k[e]; s=(x-C.k[e])*2/h-1; p=C.p[e]; o=[]
    for j in range(5): o.append((p(s)*(2/h)**j)); p=p.derivative()
    z=C.W(x); return o+[C.theta(e,x)[0],z.real,z.imag]
xs=[arb(v) for v in (.13,.4,1.,2.,5.,12.,30.,60.,150.,700.,5000.,2e5)]
for lab,sel in (('x<1',xs[:3]),('x>=1',xs[2:])): print(lab,'max |diff| k..k4, theta, Re, Im:',['%.1e'%max(float(abs(q(c[0],x)[i]-q(c[1],x)[i]).mid()) for x in sel) for i in range(8)])
import json
a=json.load(open(S+'p2/v43/out/amp43.json')); b=json.load(open(S+'p2/v43/down/final/res/step4/p2/t8se/constants/amp_A1_w180.json'))
def flat(o,p=''):
    if isinstance(o,dict):
        for k,v in o.items(): yield from flat(v,p+'.'+str(k))
    elif isinstance(o,list):
        for i,v in enumerate(o): yield from flat(v,p+'.%d'%i)
    else: yield p,o
A,B=dict(flat(a)),dict(flat(b)); print('overlay amp vs amp43 differing keys:',[(k,A.get(k),B.get(k)) for k in A if A.get(k)!=B.get(k)][:12])
