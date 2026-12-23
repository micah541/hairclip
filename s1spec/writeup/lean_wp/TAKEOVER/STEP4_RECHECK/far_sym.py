"""Euler-operator check of MY form of identity (I_j), j=0..3 (c0'''' removed at j=3 by one integration by parts)."""
import sympy as sp
x,c,X0=sp.symbols('x c X0'); T,be,b2,c0,e=[sp.Function(n)(x) for n in('T','be','b2','c0','e')]; y=x-X0; D=lambda f,n=1:sp.diff(f,x,n) if n else f; B=sp.binomial
def form(j):
    w=lambda m:D(e,m+1); P=4*D(T,2)-2*T*b2
    q=-D(T,4)+(c*y-be)*D(T)+(1-2*j)*c*T+(2*j+1)*D(be)*T+D(T*b2,2)-(j+1)*D(T*D(b2))+j*(j+1)*T*D(b2,2)+2*c0*T
    pr={}
    for i in range(-1,j):
        p=2*B(j+1,j-i)*T*D(c0,j-i)
        if i>=0 and j+1-i>=2: p+=2*B(j+1,j+1-i)*T*D(be,j+1-i)
        if 1<=i<=j-1: p+=2*B(j+1,j+2-i)*T*D(b2,j+2-i)
        pr[j,i]=p
    if j==3: pr[3,-1]=-2*D(T)*D(c0,3); pr[4,-1]=-2*T*D(c0,3); pr[3,0]-=2*T*D(c0,3)
    return P,q,pr
if __name__=='__main__':
    for j in range(4):
        w=lambda m:D(e,m+1); P,q,pr=form(j); v=w(0)
        lhs=2*T*w(j)*D(-D(v,4)-c*y*D(v)+D(be*v+b2*D(v)+c0*e),j); rhs=-2*T*w(j+2)**2+P*w(j+1)**2+q*w(j)**2+sum(p*w(a)*w(b) for (a,b),p in pr.items())
        F=sp.expand(sp.diff(lhs-rhs,x,0).doit()); E=0
        for m in range(0,j+6):
            dv=sp.Derivative(e,(x,m)) if m>1 else (D(e) if m else e); z=sp.Symbol('z'); E+=(-1)**m*D(sp.diff(F.xreplace({dv:z}),z).xreplace({z:dv}),m)
        print(j,sp.simplify(sp.expand(E.doit()))==0,flush=True)
