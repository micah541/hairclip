# WP-21b: sympy check of the T8..T12 decomposition (level 0, pointwise) and the closed forms of DdQ, DdC, DEA, DEB.
import sympy as sp
z,z1,k,m,p,q,c,s,u,a1,a2,w0,w1,w2,a,b,U,U1,us=sp.symbols('z z1 k m p q c s u a1 a2 w0 w1 w2 a b U U1 us')
A1d=lambda U,U1,U2: -U1+(U2*q+U1*(1+k*p))/(1-k*U)+U1*q*(m*U+k*U1)/(1-k*U)**2
B1d=lambda U,U1,U2: (U2*c-U1*(k*s))/(1-k*U)+U1*c*(m*U+k*U1)/(1-k*U)**2
# closed forms
DdQc=lambda U,U1: q*U*m/(1-k*U)**2+k*U*(1+k*p)/(1-k*U)+q*k*U1/(1-k*U)**2
DdCc=lambda U,U1: c*U*m/(1-k*U)**2+k*U*(-(k*s))/(1-k*U)+c*k*U1/(1-k*U)**2
def DEAc(a1,a2,U,U1,us):
    A=1-k*U;B=1-k*us
    return q*k*a2/(A*B)+a1*k*(1+k*p)/(A*B)+a1*q*(A*B+k*U*B+k*us*A)/(A**2*B**2)*m+a1*q*k**2*U1/(A**2*B)+a1*q*k**2*a1/(A*B**2)
def DEBc(a1,a2,U,U1,us):
    A=1-k*U;B=1-k*us
    return c*k*a2/(A*B)+a1*k*(-(k*s))/(A*B)+a1*c*(A*B+k*U*B+k*us*A)/(A**2*B**2)*m+a1*c*k**2*U1/(A**2*B)+a1*c*k**2*a1/(A*B**2)
dQf=lambda k_,q_,U: q_*k_*U/(1-k_*U)
dCf=lambda k_,c_,U: c_*k_*U/(1-k_*U)
EAf=lambda a1_,q_,k_,U,us_: a1_*q_*k_/((1-k_*U)*(1-k_*us_))
EBf=lambda a1_,c_,k_,U,us_: a1_*k_*c_/((1-k_*U)*(1-k_*us_))
t=sp.Symbol('t')
# definitions of EIS/Defs.lean
DdQ=sp.diff(dQf(t,q,U),t).subs(t,k)*m+sp.diff(dQf(k,t,U),t).subs(t,q)*(1+k*p)+sp.diff(dQf(k,q,t),t).subs(t,U)*U1
DdC=sp.diff(dCf(t,c,U),t).subs(t,k)*m+sp.diff(dCf(k,t,U),t).subs(t,c)*(-(k*s))+sp.diff(dCf(k,c,t),t).subs(t,U)*U1
DEA=(sp.diff(EAf(t,q,k,U,us),t).subs(t,a1)*a2+sp.diff(EAf(a1,t,k,U,us),t).subs(t,q)*(1+k*p)
     +sp.diff(EAf(a1,q,t,U,us),t).subs(t,k)*m+sp.diff(EAf(a1,q,k,t,us),t).subs(t,U)*U1+sp.diff(EAf(a1,q,k,U,t),t).subs(t,us)*a1)
DEB=(sp.diff(EBf(t,c,k,U,us),t).subs(t,a1)*a2+sp.diff(EBf(a1,t,k,U,us),t).subs(t,c)*(-(k*s))
     +sp.diff(EBf(a1,c,t,U,us),t).subs(t,k)*m+sp.diff(EBf(a1,c,k,t,us),t).subs(t,U)*U1+sp.diff(EBf(a1,c,k,U,t),t).subs(t,us)*a1)
print('DdQ', sp.simplify(DdQ-DdQc(U,U1)))
print('DdC', sp.simplify(DdC-DdCc(U,U1)))
print('DEA', sp.simplify(DEA-DEAc(a1,a2,U,U1,us)))
print('DEB', sp.simplify(DEB-DEBc(a1,a2,U,U1,us)))
Uw=u+w0; Uw1=a1+w1; Uw2=a2+w2
v=z*w1; v1=z1*w1+z*w2
lhs=z*(a*(A1d(Uw,Uw1,Uw2)-A1d(u,a1,a2))+b*(B1d(Uw,Uw1,Uw2)-B1d(u,a1,a2)))
T8=a*(q*v1+((1+k*p)-1)*v)+b*(c*v1-k*s*v)
T9=-z1*(a*(q/(1-k*Uw))+b*(c/(1-k*Uw)))*w1
T12=(a*(DdQc(Uw,Uw1)*v+dQf(k,q,Uw)*v1+z*DEAc(a1,a2,Uw,Uw1,u)*w0+EAf(a1,q,k,Uw,u)*v)
    +b*(DdCc(Uw,Uw1)*v+dCf(k,c,Uw)*v1+z*DEBc(a1,a2,Uw,Uw1,u)*w0+EBf(a1,c,k,Uw,u)*v))
print('identity', sp.simplify(sp.together(lhs-(T8+T9+T12))))
# A1(u)-A1(u0) = -w + Q_u w' + E_A w ; B1
A1=lambda U,U1: -U+U1*q/(1-k*U); B1=lambda U,U1: U1*c/(1-k*U)
print('A1diff', sp.simplify(A1(Uw,Uw1)-A1(u,a1)-(-w0+q/(1-k*Uw)*w1+EAf(a1,q,k,Uw,u)*w0)))
print('B1diff', sp.simplify(B1(Uw,Uw1)-B1(u,a1)-(c/(1-k*Uw)*w1+EBf(a1,c,k,Uw,u)*w0)))
