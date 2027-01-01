"""GabNum (Redux2/Forms.lean): the three Gram integrals of gA, gB; prints values for the literals and certifies them."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','..','S1FINE','scripts'))
from chk import *
IN=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16)
gA=lambda x:chi(x)*(psi3(x)-q(x)*D_(psi3)(x)); gB=lambda x:chi(x)*D_(psi3)(x)*cosTh(x)
Z=[arb(0)]*3
for a,b in IN: Z=[u+v for u,v in zip(Z,tint(lambda x:(lambda s,t,w:[w*s*s,w*t*t,w*s*t])(gA(x),gB(x),rho(x)),a,b))]
Z[2]=abs(Z[2]); print([z.str(20) for z in Z])
lits=[Fr(s) for s in (sys.argv[1:] or ('100','100','100'))]; neg=os.environ.get('NEG')
R=Rep('gab'+('_neg' if neg else ''))
for nm,z,l in zip(('aa','bb','ab'),Z,lits): R.row('GabNum.'+nm,z.lower(),z.upper(),l*Fr(999,1000) if neg else l)
C=Fr('8.02859849189')**2; a,b,c=lits; print('kernel inequality',a<=C,b<=C,c*c<=(C-a)*(C-b),float((C-a)*(C-b)-c*c))
