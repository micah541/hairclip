"""theta(ell)+3pi/2 of slab 40 at tc=.3 by T6's own engine on this machine, against r6's; and the per-element difference; knots."""
import sys; sys.dont_write_bytecode=True
src=open('r6_resid.py').read().split("for sl in map")[0]; exec(src)
from engine import element_a
import tp as T
B=SlabBase(40,poldir=S+'t1/polished_v2'); Z=T.tconst(arb(0)); q,rt,th=Z,Z,T.tconst(-arb.pi()/2); ONE=arb(1); tc=arb('0.3')
C=Cur(B,tc); C.th
for e in range(B.N):
    A=element_a(B,e,q,rt,th); q,rt,th=A['Q'].at(ONE),A['rt'].at(ONE),A['th'].at(ONE); d=float((th(tc)-C.th[e+1]).mid())
    if e in (0,1,2,5,10,38,39,40,41,60,100,B.N-1): print(e,'x',float(C.k[e+1].mid()),'T6-own %.3e'%d)
print('T6 engine here: turning defect',(th(tc)+3*arb.pi()/2).str(5),' own a1',(-C.a1).str(5),'rt end',float(rt(tc).mid()))
print('sum of xtip repr',[repr(float(v)) for v in B.mesh.xtip[:6]], 'cfg',B.d['cfg'],'ctx',ctx.prec)
