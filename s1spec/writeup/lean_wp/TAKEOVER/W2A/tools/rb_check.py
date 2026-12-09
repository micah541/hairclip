"""Exact (Fraction) check of the RB witnesses as typed into RampBoxFeed.lean."""
from fractions import Fraction as F
import json
D=F
P=D("5.3085e-8"); muL=F(2,25); epsI=F(3,100000)
KW=D("2323000.0000000005"); PSI1W=D("1.3050000000000002"); C1W=D("0.8477000000000001")
wR1=D("0.001160564936278624"); wR2=D("0.015459208322197328")
R2=P*P/muL
res={}
def chk(name,t,lam,T,row):
    a,b,d=row(t)
    c1=lam>a; c2=4*(lam-a)*(lam*epsI-d)>=b*b; c3=lam*R2<=T*T
    res[name]=dict(t=str(t),lam=str(lam),T=str(T),lam_gt_a=c1,disc=c2,peak=c3,
       disc_room=float(4*(lam-a)*(lam*epsI-d)/(b*b)-1),peak_room=float(1-lam*R2/(T*T)))
chk("sI1",D("0.0993"),D("38223000"),D("1.16045e-3"),lambda t:(KW*(PSI1W+1/t+t*C1W),KW*t,F(0)))
chk("sI2",D("17.53"),D("6782400000"),D("1.5458e-2"),lambda t:(KW*(PSI1W+t)*C1W,KW*(PSI1W+t),KW/t))
# final slack facts
res["T1_le_wR1"]=D("1.16045e-3")<wR1*(1-F(1,10**12))
res["T2_sliver"]=(D("1.5458e-2")+D("1e-9")*D("7.5e-4"))/(1-F(1,10**12))<=wR2
print(json.dumps(res,indent=1))
assert all(v if isinstance(v,bool) else (v["lam_gt_a"] and v["disc"] and v["peak"]) for v in res.values())
print("ALL OK")
