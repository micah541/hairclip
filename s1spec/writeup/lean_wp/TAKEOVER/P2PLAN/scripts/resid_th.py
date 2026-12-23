# [float, from the pinned T6 engine in read-only use; midpoints only] residual of the STORED base (no SE bump) in the theta equation:
# rho_th = th_tau + th'''' + c x th' + th'^2 th'' - th' Q ; norms in the weight w of k1b (x<=1.25 ell) and level-m weights.
import sys, os, time, numpy as np, pickle
S4='/home/claude/s1spec/step4'
for p in ('t1','t6','p2/t6c'): sys.path.insert(0,S4+'/'+p)
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import slabc as SC, tp as T, k1b
from flint import arb
from base import SlabBase
g,wg=np.polynomial.legendre.leggauss(10); ts=np.array([-.93,-.6,-.2,.2,.6,.93,1.])
p=np.array([.408,.426,.54,.706,.571,.644,.671,.443,3.534])
class O: pass
for i in [int(a) for a in sys.argv[1:]]:
  t0=time.time(); B=SlabBase(i,D=20,poldir=S4+'/t1/polished_v2'); Z=T.tconst(arb(0))
  st=dict(Qe=Z,rte=Z,the=T.tconst(-arb.pi()/2)); X=[];WQ=[];R=[[],[],[]]
  for e in range(B.N):
    A=SC.std_element(B,e,st)
    xe=[float(B.x[e](arb(t)).mid()) for t in ts]; h=[float(B.h[e](arb(t)).mid()) for t in ts]
    X.append([[a+hh*(1+s)/2 for s in g] for a,hh in zip(xe,h)]); WQ.append([[hh/2*w for w in wg] for hh in h])
    for q,n in enumerate(('rt','rk','rkx')):
      P=[A[n].at(arb(s)) for s in g]; R[q].append([[float(P[j](arb(t)).mid()) for j in range(len(g))] for t in ts])
    st=dict(Qe=A['Q'].at(arb(1)),rte=A['rt'].at(arb(1)),the=A['th'].at(arb(1)))
  X=np.array(X);WQ=np.array(WQ);R=[np.array(r) for r in R]   # (elem, t, gauss)
  leg=np.polynomial.legendre; V=np.linalg.inv(leg.legvander(g,9)); I=np.array([[leg.legval(a,leg.legint(np.eye(10)[j],lbnd=-1)) for j in range(10)] for a in g])@V
  def prim(F):
    H=WQ[:,:,:1]/wg[0]; loc=np.einsum('ij,etj->eti',I,F)*H; tot=(F*WQ).sum(2); c0=np.concatenate([np.zeros((1,len(ts))),np.cumsum(tot,0)[:-1]])
    return loc+c0[:,:,None]
  S1=prim(R[0]); S2=prim(S1)
  o=O(); o.x=X.ravel(); w=k1b.wt(o,p).reshape(X.shape); s2=1+(X/8)**2
  nm=lambda F,W:np.sqrt((W*WQ*F*F).sum((0,2)).max())
  tip=X<20
  print('slab',i,'|rho|_w %.2e |S1|_w %.2e |S2|_w %.2e | level3 |rho\'|_w3 %.2e | level4 |rho\'\'|_w4 %.2e (tip x<20 %.2e)'%(nm(R[0],w),nm(S1,w),nm(S2,w),nm(R[1],w*s2**3),nm(R[2],w*s2**4),nm(R[2]*tip,w*s2**4)),
    '| sup rho tip %.1e  total-turning defect S1(end) %.1e  cpu %.0f'%(abs(R[0][tip]).max(),abs(R[0][-1]).max(),time.time()-t0),flush=True)
