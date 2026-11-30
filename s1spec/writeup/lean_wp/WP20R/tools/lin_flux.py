"""WP20R N5: the linear part. Q0(W) = sum_j W_j * ptc_j(c=0, d=W) (the alpha=0 quadratic form sum tco(0)_ij W_i W_j,
from the structured Lean definitions of NlJet/NlLine at c = 0) and the polynomial flux G with
  rho*(Q0(w) - X w Lcurv(w)) = d/dx (rho*G),   Lcurv w = -w4 - k^2 w2 - 5km w1 - (3m^2 + kp) w0,
total derivative with k'=m, m'=p/4, p'=-kq, q'=1+kp, phi'=f1 (rho'=-f1 rho), f1'=f2, X'=X1, X1'=X2, X2'=X3, w_j'=w_{j+1}.
Prints Lean text for Q0 and G and checks: residual 0 (exact); G at the tip (W1=W3=0, f1=0, m=0, X1=0, X3=0... ) and at
the right end (X=X1=X2=0)."""
import sympy as sp, sys
f1,f2,f3,k,m,p,q,X,X1,X2,X3=sp.symbols('f1 f2 f3 k m p q X X1 X2 X3')
W=sp.symbols('W0:6')
# structured definitions at c = 0 with direction d = (W0,W1,W2) (mirror NlJet/NlLine)
c0=c1=c2=0
d0,d1,d2=W[0],W[1],W[2]
al=1-k*c0; al1=-(m*c0+k*c1); al2=-(p/4*c0+2*m*c1+k*c2); EJ=al**2+c1**2; s=sp.sqrt(EJ)
J1=(al*al1+c1*c2)/s
Phi=X/al; Phi1=(-(f1*X)+X1)/al - X*al1/al**2
Phi2=((-(f2*X)-f1*X1+X2)/al - (-(f1*X)+X1)*al1/al**2 - (X1*al1+X*al2)/al**2 + 2*X*al1**2/al**3) - f1*Phi1
kap=(al*c2+k*EJ+c1*(m*c0+k*c1))/s**3
HdC0=(Phi2*s-Phi1*J1)/s**2; HdC1=(2*Phi1*s-Phi*J1)/s**2; HdC2=Phi*s/s**2
pal=-(k*d0); pal1=-(m*d0+k*d1); pal2=-(p/4*d0+2*m*d1+k*d2)
psJ=(al*pal+c1*d1)/s
pJ1=((pal*al1+al*pal1+d1*c2+c1*d2)*s-(al*al1+c1*c2)*psJ)/s**2
pPhi=-(X*pal)/al**2
pPhi1=-((-(f1*X)+X1)*pal)/al**2 - X*(pal1/al**2-2*al1*pal/al**3)
pPhi2=(-((-(f2*X)-f1*X1+X2)*pal)/al**2 - (-(f1*X)+X1)*(pal1/al**2-2*al1*pal/al**3)
       -((X1*pal1+X*pal2)/al**2-2*(X1*al1+X*al2)*pal/al**3) + 2*X*(2*al1*pal1/al**3-3*al1**2*pal/al**4)) - f1*pPhi1
pkapN=pal*c2+al*d2+k*(2*(al*pal+c1*d1))+d1*(m*c0+k*c1)+c1*(m*d0+k*d1)
pkap=pkapN/s**3-3*(al*c2+k*EJ+c1*(m*c0+k*c1))*psJ/s**4
pHdC0=(pPhi2*s+Phi2*psJ-pPhi1*J1-Phi1*pJ1)/s**2-(Phi2*s-Phi1*J1)*(2*psJ)/s**3
pHdC1=(2*pPhi1*s+2*Phi1*psJ-pPhi*J1-Phi*pJ1)/s**2-(2*Phi1*s-Phi*J1)*(2*psJ)/s**3
pHdC2=pPhi/s-Phi*psJ/s**2
ptc=[-(pHdC0*kap+HdC0*pkap),-(pHdC1*kap+HdC1*pkap),-(pHdC2*kap+HdC2*pkap)]
Q0=sp.expand(sum(W[j]*ptc[j] for j in range(3)))
Lc=-W[4]-k**2*W[2]-5*k*m*W[1]-(3*m**2+k*p)*W[0]
target=sp.expand(Q0 - X*W[0]*Lc)
rules={k:m,m:p/4,p:-k*q,q:1+k*p,f1:f2,f2:f3,X:X1,X1:X2,X2:X3,**{W[i]:W[i+1] for i in range(5)}}
def Dt(e): return sp.expand(sum(sp.diff(e,v)*r for v,r in rules.items()))
# hand-derived flux (WP20R LOG): with Y = rho X, rho*target = (rho*G)',
# G = X W0 W3 - X W1 W2 - (X1 - f1 X) W0 W2 - 3 k^2 X W0 W1 + 3 (k m X - k^2 (X1 - f1 X)) W0^2
Gs=sp.expand(X*W[0]*W[3]-X*W[1]*W[2]-(X1-f1*X)*W[0]*W[2]-3*k**2*X*W[0]*W[1]+3*(k*m*X-k**2*(X1-f1*X))*W[0]**2)
chk=sp.expand(Dt(Gs)-f1*Gs-target)
print('residual',chk)
tip=sp.expand(Gs.subs({W[1]:0,W[3]:0,f1:0,m:0,X1:0}))
right=sp.expand(Gs.subs({X:0,X1:0}))
print('G at tip (W1=W3=f1=m=X1=0):',tip)
print('G at right end (X=X1=0):',right)
print('Q0 =',Q0)
assert chk==0 and tip==0 and right==0
print('ALL PASS')
