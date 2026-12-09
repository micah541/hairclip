"""Witnesses for the slack rows (sset0, sset1 with K <= 30300; eps = epsE; R^2 = P^2), exact check."""
from fractions import Fraction as F
import math, json
P=F("5.3085e-8"); epsE=F(1,100000); K=F(30300); PHX=F("1.0830000000000002"); c1=F("0.5804000000000001")
R2=P*P
def lamf(a,b,d,eps):
    a,b,d,eps=map(float,(a,b,d,eps)); A=eps; B=-(a*eps+d); C=a*d-b*b/4
    return (-B+math.sqrt(B*B-4*A*C))/(2*A)
rows={"sset0":lambda t:(K*(PHX+1/t+t*c1),K*t,F(0)),"sset1":lambda t:(K*(PHX+t)*c1,K*(PHX+t),K/t)}
T={"sset0":F("1e-4"),"sset1":F("1e-3")}
out={}
for n,row in rows.items():
    best=min((lamf(*row(F(math.exp(k/50)).limit_denominator(10**6)),epsE),k) for k in range(-500,500))
    t=F(round(math.exp(best[1]/50),4)).limit_denominator(10**5)
    a,b,d=row(t); lam=F(round(lamf(a,b,d,epsE)*1.001))
    ok=lam>a and 4*(lam-a)*(lam*epsE-d)>=b*b and lam*R2<=T[n]**2
    out[n]=dict(t=str(t),tdec=float(t),lam=str(lam),ok=ok,bound=math.sqrt(float(lam*R2)),T=float(T[n]))
V0b=F("1.8769e-7"); out["V0b"]=V0b*V0b*F(2,25)>=P*P
out["sqrtPHI34"]=F("3139.22")**2>=F("9854657.569177369")
out["S0s"]=F("1e-4")+F("3139.22")*V0b<=F("7.475057733935293e-4")
print(json.dumps(out,indent=1))
