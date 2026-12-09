from fractions import Fraction as F
import json,re,glob
# --- RB rows exactly as typed in RampSupNum.lean
P=F("5.3085e-8")
def row_u(K,Psi,c,eps,R2,t,lam,T):
    a=K*(Psi+1/t+t*c); return lam>a and (K*t)**2<=4*(lam-a)*(lam*eps) and lam*R2<=T*T, float(1-lam*R2/(T*T))
def row_v(K,Psi,c,eps,R2,t,lam,T):
    a=K*(Psi+t)*c; return lam>a and (K*(Psi+t))**2<=4*(lam-a)*(lam*eps-K/t) and lam*R2<=T*T, float(1-lam*R2/(T*T))
KW=F("2323000.0000000005");PS=F("1.3050000000000002");C1W=F("0.8477000000000001")
PHX=F("1.0830000000000002");c1=F("0.5804000000000001")
print("sI1",row_u(KW,PS,C1W,F(3,100000),P*P/F(2,25),F("0.0993"),F(38223000),F("1.16045e-3")))
print("sI2",row_v(KW,PS,C1W,F(3,100000),P*P/F(2,25),F("17.53"),F(6782400000),F("1.5458e-2")))
print("sset0",row_u(F(30300),PHX,c1,F(1,100000),P*P,F("0.0743"),F(700000),F("1e-4")))
print("sset1",row_v(F(30300),PHX,c1,F(1,100000),P*P,F("23.1"),F(200000000),F("1e-3")))
wR0=F("7.475057733935293e-4");wR1=F("0.001160564936278624");wR2=F("0.015459208322197328")
print("fin", F("1.5458e-2")+F("1e-9")*wR1<=wR2*(1-F("1e-12")), F("1.16045e-3")<=wR1, F("1e-4")+F("3139.22")*F("1.8769e-7")<=wR0, F("1e-3")<=wR1, F("1e-4")<=wR0)
print("V0", F(2,25)*F("1.8769e-7")**2>=P*P, "PHI", F("3139.22")**2>=F("9854657.569177369"))
print("zeta", F(1,6000)**4*36<=F("1e-12"), F(1,6000)**3*140/6<=F("1e-9"), (F("16.249")-F("10.25"))/6>=1-F(1,6000))
# --- ChartNum shell literals vs addendum JSON and pinned chart4_shell.json
d=json.load(open('/home/claude/s1spec/step3nl_v4c_chart_addendum/out/chart_addendum.json'))
L=d['b_shell']['literals']; print(json.dumps(L)[:1500])
print(json.dumps(d['b_shell']['boxes'])[:600])
print(json.dumps(d['a_core_two_zone']['corebox'])[:800])
print(json.dumps(d['a_core_two_zone']['results'])[:2500])
