# D2: generic weighted energy identity with explicit flux, time dependent weight + moving end.
from sympy import *
x=symbols('x'); F=lambda n:Function(n)(x)
w,f,b2,b1,b0=map(F,('w','f','b2','b1','b0')); d=lambda g,n=1:diff(g,x,n)
P=w*f*(-d(f,4)+b2*d(f,2)+b1*d(f)+b0*f)
Flux=-w*f*d(f,3)+d(w*f)*d(f,2)-d(w)*d(f)**2*1-d(w,2)*f*d(f)+d(w,3)*f**2/2 \
  + w*b2*f*d(f)-d(w*b2)*f**2/2+w*b1*f**2/2
bulk=-w*d(f,2)**2+(2*d(w,2)-w*b2)*d(f)**2+(-d(w,4)/2+d(w*b2,2)/2-d(w*b1)/2+w*b0)*f**2
print('L2 identity', simplify(expand(P-bulk-d(Flux))))
# parity at symmetric end X: f even => f'=f'''=0 ; f odd => f=f''=0.
f0,f1,f2,f3,w0,w1,w2,w3,B2,B2p,B1=symbols('f0:4 w0:4 B2 B2p B1')
fl=Flux
for k,vv in ((3,f3),(2,f2),(1,f1)):
    pass
def at(expr,ev):
    e=expand(expr.doit())
    rep=[(d(w,3),w3),(d(w,2),w2),(d(w),w1),(w,w0),(d(f,3),f3),(d(f,2),f2),(d(f),f1),(f,f0),(d(b2),B2p),(b2,B2),(b1,B1)]
    for a_,b_ in rep: e=e.subs(a_,b_)
    return factor(e.subs({f1:0,f3:0} if ev else {f0:0,f2:0}))
print('flux at end, f even:',expand(at(Flux,True)))
print('flux at end, f odd :',at(Flux,False))
# commutator of cutoff: chi L e - L(chi e)
e,ch=F('e'),F('chi'); L=lambda g:-d(g,4)+b2*d(g,2)+b1*d(g)+b0*g
com=expand(ch*L(e)-L(ch*e))
print('comm',simplify(com-(4*d(ch)*d(e,3)+6*d(ch,2)*d(e,2)+4*d(ch,3)*d(e)+d(ch,4)*e-b2*(2*d(ch)*d(e)+d(ch,2)*e)-b1*d(ch)*e)))
# derivative levels: (L e)^(j) = L_j e^(j) + sum lower; L_j has b1+j b2', b0+ j b1' + C(j,2) b2''
for j in (1,2,3):
    g=d(e,j); Lj=-d(g,4)+b2*d(g,2)+(b1+j*d(b2))*d(g)+(b0+j*d(b1)+binomial(j,2)*d(b2,2))*g
    low=0
    for i in range(j):     # coefficient of e^(i), i<j
        co=binomial(j,i)*d(b0,j-i)
        if i>=1: co+=binomial(j,i-1)*d(b1,j-i+1)
        if i>=2: co+=binomial(j,i-2)*d(b2,j-i+2)
        low+=co*d(e,i)
    print('level',j,simplify(expand(d(L(e),j)-Lj-low)))
# adjoint for the modulation pairing
h=F('h')
adj=-d(h,4)+d(b2*h,2)-d(b1*h)+b0*h
Fl=-h*d(e,3)+d(h)*d(e,2)-d(h,2)*d(e)+d(h,3)*e+h*b2*d(e)-d(h*b2)*e+h*b1*e
print('adjoint',simplify(expand(h*L(e)-e*adj-d(Fl))))
