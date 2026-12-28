"""REDUX F-2: the premises of Redux.ra2_of_quot / rb2_of_quot (lean Hairclip/Redux/Quot.lean), alpha as an interval variable:
   nrm(chi(-h2 + q quE)) <= RA2,  nrm(chi cosTh quE) <= RB2 for |alpha| <= 2.5e-4,  quE = h2' + k(psi+al h2)(psi'+al h2')/(1-k(al psi+al^2 h2)).
usage: rdx_quot.py TAG [neg]   (neg: RA2, RB2 lowered by 2 per cent / factor 4)"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D+'/../../S1LINK/scripts')
TAG=sys.argv[1]; NEG='neg' in sys.argv; sys.argv=sys.argv[:1]
import json,e02; from e02 import *
from eit2 import djet
N=4; out={}; IN=grid(0,xChi0,1/16)+grid(xChi0,xChi1,1/16); Z=[arb(0),arb(0)]; ku=arb(0)
sub=[Q(Fr(-1,4000)+Fr(i,4000*N)).union(Q(Fr(-1,4000)+Fr(i+1,4000*N))) for i in range(2*N)]
for a,b in IN:
    best=[None,None]
    for al in sub:
        def fn(x):
            P=djet(psi3,x,2); H=djet(h2,x,2); K=k(x); al_=1-K*(P[0]*al+H[0]*al*al); e=H[1]+K*(P[0]+H[0]*al)*(P[1]+H[1]*al)/al_
            c=chi(x); r=rho(x); u=c*(q(x)*e-H[0]); v=c*cosTh(x)*e; return [r*u*u,r*v*v]
        t=tint(fn,a,b); best=[z.upper() if y is None else max(y,z.upper()) for y,z in zip(best,t)]
    Z=[u+v for u,v in zip(Z,best)]
for nm,z,l,f in (('RA2',Z[0],C.RA2,Fr(98,100)),('RB2',Z[1],C.RB2,Fr(1,4))):
    v=z.sqrt(); L=Q(l)*(Q(f) if NEG else 1); out[nm]=dict(own_hi=float(v.upper()),lit=float(L),ok=bool(v<=L)); print(nm,out[nm],flush=True)
out['cells']=len(IN); out['alpha_cells']=2*N
json.dump(out,open(D+'/../out/rdx_quot_%s.json'%TAG,'w'),indent=1); print('ALL',all(out[n]['ok'] for n in ('RA2','RB2')))
