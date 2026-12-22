# sympy: remaining identities used in the comparison. All printed residuals must be 0.
from sympy import *
x=symbols('x'); F=lambda n: Function(n)(x)
def euler(L,f,nmax):
    fs=[f]+[diff(f,x,k) for k in range(1,nmax+1)]; ss=symbols('j0:%d'%(nmax+1))
    # replace highest first
    LL=L
    for k in range(nmax,-1,-1): LL=LL.subs(fs[k],ss[k]) if k==0 else LL.replace(lambda t:t==fs[k],lambda t:ss[k])
    out=0
    for k in range(nmax+1):
        d=diff(LL,ss[k])
        for m in range(nmax+1): d=d.subs(ss[m],fs[m])
        out+=(-1)**k*diff(d,x,k)
    return simplify(expand(out.doit()))
f,W,P,T=F('f'),F('W'),F('P'),F('T')
g1,g2,g3,g4,b1,b2=[F(n) for n in('g1','g2','g3','g4','b1','b2')]
# strip form: int f (g4 f + g3 f' + g2 f'' + g1 f''')  == int A f^2/2.. + B f'^2/2.. (generic IBP)
L=f*(g1*diff(f,x,3)+g2*diff(f,x,2)+g3*diff(f,x))
A=(-diff(g1,x,3)+diff(g2,x,2)-diff(g3,x))/2; B=Rational(3,2)*diff(g1,x)-g2
print('trilinear IBP', euler(L-(A*f**2+B*diff(f,x)**2),f,3))
# (S1)
print('S1', euler(P*diff(f,x)**2+P*f*diff(f,x,2)-diff(P,x,2)*f**2/2,f,2))
# level-2 lower couplings of the v-equation
k,e,c,b0,B1=F('k'),F('e'),symbols('c'),0,F('B1')
b2_=-k**2; b0_=c-3*diff(k,x)**2-4*k*diff(k,x,2)
db1=diff(k,x)**2-c-5*diff(k*diff(k,x),x)
c1pp=diff(db1,x)+diff(b2_,x,3); c0_=db1+b0_
print('c1pp+2c0p', expand(c1pp+2*diff(c0_,x)-(-65*diff(k,x)*diff(k,x,2)-25*k*diff(k,x,3))))
print('c0pp', expand(diff(c0_,x,2)-(-23*diff(k,x,2)**2-32*diff(k,x)*diff(k,x,3)-9*k*diff(k,x,4))))
print('b0p', expand(diff(b0_,x)+10*diff(k,x)*diff(k,x,2)+4*k*diff(k,x,3)))
# transport strong form: 2T w (g w'+(j+1)g' w) ~ [(2j+1)g'T-gT'] w^2
g,j=F('g'),symbols('j')
print('transport', euler(2*T*f*(g*diff(f,x)+(j+1)*diff(g,x)*f)-((2*j+1)*diff(g,x)*T-g*diff(T,x))*f**2,f,1))
# modulation split N+Q: theta(K-k'') with K-k''=Klin e - N + PP
th,N,PP,Kl=symbols('th N PP Kl'); print('NQ', expand(N+th*(Kl-N+PP)-((1-th)*N+th*Kl+th*PP)))
# flattening: Phi'(1)=0 with even reflection, T' = T''' = 0 at end
u,q=symbols('u q'); psi=u**5*(Rational(21,4)-Rational(49,8)*u+Rational(15,8)*u**2); Ph=Rational(1,2)+Rational(1,2)*(u-integrate(psi,(u,0,u)))
Tt=Ph**q
print('T1,T3 at end', simplify(diff(Tt,u).subs(u,1)), simplify(diff(Tt,u,3).subs(u,1)), 'Phi(1)',Ph.subs(u,1))
# Hardy with boundary term: int_a x^-? : for h>=0 decreasing test  (generic) d/dx(G e^2)=G' e^2+2 G e e'
