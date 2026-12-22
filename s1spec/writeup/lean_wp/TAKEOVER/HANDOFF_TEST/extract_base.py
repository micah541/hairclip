"""Raw DATA extraction only: per-element curvature polynomial (in s in [-1,1]) of the stored base, knots, ell, ln lam, clock.
The step-4 loader is used only to decode the pickle; no step-4 definition of a chart/energy/constraint is used."""
import sys, os, numpy as np
sys.path.insert(0,'/home/claude/s1spec/step4/t6')
from base import SlabBase
from flint import arb, arb_poly
OUT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'out')
POL='/home/claude/s1spec/step4/t1/polished_v2'
for slab,tcs in ((180,(-1.0,0.0,1.0)),(2,(-1.0,1.0))):
    SB=SlabBase(slab,poldir=POL); n=SB.n
    for tc in tcs:
        t=arb(tc); C=[]; X=[]
        for e in range(SB.N):
            d,_=SB.local_coeffs(e); p=arb_poly([0])
            for q,dq in enumerate(d): p=p+SB.Ns[q]*dq(t)
            c=[float(v.mid()) for v in p.coeffs()]; C.append(c+[0.0]*(SB.P+1-len(c)))
            X.append(float(SB.x[e](t).mid()))
        X.append(float(SB.x[SB.N](t).mid()))
        np.savez(f'{OUT}/base_{slab}_{tc:+.0f}.npz',C=np.array(C),X=np.array(X),ell=float(SB.ell(t).mid()),lnlam=float(SB.Y[n+1](t).mid()),c=float(SB.Y[n+2](t).mid()),t=float(SB.Y[n+3](t).mid()),tau0=SB.tau0)
        print(slab,tc,'ell',float(SB.ell(t).mid()),'lnlam',float(SB.Y[n+1](t).mid()),'c',float(SB.Y[n+2](t).mid()),'t',float(SB.Y[n+3](t).mid()),'k0',np.polynomial.polynomial.polyval(-1,C[0]),'tau0',SB.tau0,flush=True)
