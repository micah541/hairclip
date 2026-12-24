# [exact] independent test of PROOF_v2 Lemma 6.1 (level-4 identity) in rational arithmetic: polynomials on [0,1]; k even, u odd, w0=W even-ish (W'(0)=0), cut Z=(1-x)^2(1+2x) -> eta=Z^8 stands for zeta^8,
# rho a polynomial odd; every term separately computed. No code from P2NEW.
from sympy import *
x=symbols('x'); R=Rational
k=R(3,2)-2*x**2+R(5,3)*x**4-R(1,4)*x**6; u=R(1,3)*x-x**3+R(7,5)*x**5-R(2,3)*x**7+R(1,9)*x**9
W=1-R(1,2)*x**2+R(1,5)*x**3+R(1,7)*x**4; Z=(1-x)**2*(1+2*x); eta=Z**8; om=expand(W*eta)
c=R(1,4); g=R(3,100); KP=R(81,10); lt=R(1,7); l=R(1,2)    # lt = l~_tau; bracket uses l
c1=c+KP*g; rho=x-R(2,3)*x**3+R(4,5)*x**5+R(1,2)*x**7
d=lambda f,n=1:diff(f,x,n); I0=lambda f:integrate(expand(f),(x,0,x)); J=lambda f:integrate(expand(f),(x,0,1))
Q=I0(d(k)**2); Rr=2*I0(d(k)*d(u,2)); S=I0(d(u,2)**2); X=Rr+S; dc=c1-c
ut=-d(u,4)-d(k**2*d(u))+(Q-c*x)*d(u)+k*Rr-dc*x*(k+d(u))-d(k*d(u)**2)-d(d(u)**3)/3+d(u)*X+k*S-rho
v=d(u,4); lhs=J(om*v*d(ut,4))+J(W*(-lt/l*x*d(eta))*v**2)/2
P=-d(k**2*d(u),3)+d(k,2)*Rr+4*d(k)**2*d(u,2)+2*k*d(k,2)*d(u,2)+2*k*d(k)*d(u,3)-d(rho,2)
dd=-R(7,2)*c+R(7,2)*d(k)**2
Ql=Q.subs(x,l); D=lt-c*l+Ql
lin=-J(om*d(v,2)**2)+J(d(om,2)*d(v)**2)-J(d(om,2)*v*d(v,2))+J(d(om*v,2)*P)+J(om*dd*v**2)+J(expand((c*x-Q)*d(W)*eta*v**2))/2+J(om*v*(6*d(Q,2)*d(u,3)+4*d(Q,3)*d(u,2)+d(Q,4)*d(u)))
M4=J(W*d(eta)*v**2*(Ql*x/l-Q-x*D/l+dc*x-X))/2
C4=-KP*g*J(om*v*(x*d(k,4)+4*d(k,3)))-dc*J((4*W-d(x*W)/2)*eta*v**2)
NL=J(d(om*v,2)*(-d(k*d(u)**2,3)-d(d(u)**3,3)/3+d(k,2)*S+2*d(k)*d(u,2)**2+2*k*d(u,2)*d(u,3)))+J((-d(W*X)/2+4*d(X)*W)*eta*v**2)+J(om*v*(6*d(X,2)*d(u,3)+4*d(X,3)*d(u,2)+d(X,4)*d(u)))
r=lin+M4+C4+NL
print('lhs',N(lhs,20),'rhs',N(r,20),'exact difference',simplify(lhs-r)); print('parts',[N(a,6) for a in (lin,M4,C4,NL)])
