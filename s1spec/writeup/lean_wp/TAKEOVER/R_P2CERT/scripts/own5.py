"""own C5: I = sum int lam^4 dtau.  Gauss-free: composite interval Simpson replaced by acb.integral of exp(4 p(s)), p the degree 8 interpolant (exact Lagrange)."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from mybase import *
TA=arb(982986695892350)/arb(2)**50
LP=[]
for j,tj in enumerate(TN):
    p=arb_poly([1])
    for k,tk in enumerate(TN):
        if k!=j: p=p*arb_poly([-tk,1])*(1/(tj-tk))
    LP.append(p)
tot=arb(0); mn=None; prev=None; mj=[arb(0)]*2; ex=True; sup=arb(0); lr=0
for i in range(2,181):
    Y,C,d=slab(i); n=len(Y[0]); p=sum((LP[j]*Y[j][n-3] for j in range(9)),arb_poly([0])); a=TA if i==2 else arb(-1)
    tot+=integ(lambda s:(4*acb_eval(p,s)).exp(),a,arb(1),1e-20)*DT/2 if False else acb.integral(lambda s,_:(4*sum((c*s**m for m,c in enumerate(p.coeffs())),acb(0))).exp(),acb(a),acb(1),rel_tol=arb(1e-20)).real*DT/2
    v=p(arb(1)).exp(); mn=v if mn is None or v<mn else mn
    if i==2: print('lam(tau_a)',p(a).exp().str(15))
    if prev: 
        for m,q in enumerate((-4,-3)):
            e=Y[0][q]-prev[q]; ex=ex and (Y[0][-4]-prev[-4]).is_zero(); lr+=0 if (Y[0][q]-prev[q]).is_zero() else 1; mj[m]=mj[m].max(abs(e))
    prev=Y[8]
print('I',tot.str(15),'lam min',mn.str(12),'joint l,lnlam diff',[v.str(3) for v in mj],"l equal exactly at joints:",ex,"nonzero",lr)
