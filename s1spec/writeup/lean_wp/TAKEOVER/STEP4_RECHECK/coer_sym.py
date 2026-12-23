# exact check that the P,R form equals -<Lu,u>_rho - theta|u''|^2 up to a total derivative vanishing at 0 (parity) and XE (clamped)
import sympy as sp
x,th=sp.symbols('x theta'); w,f,b0,b1,b2=[sp.Function(n)(x) for n in('w','f','b0','b1','b2')]; D=lambda e,k=1:sp.diff(e,x,k)
u=sp.exp(f/2)*w; r=sp.exp(-f); L=-D(u,4)+b2*D(u,2)+b1*D(u)+b0*u
s=D(f)/2; g=D(s)+s**2
P=-6*s**2+b2-th*(4*s**2-2*D(s)-2*g); R=s**4+3*D(s)**2+4*s*D(s,2)-D(b2,2)/2+D(b2*s)-b2*g+D(b1)/2-b1*s-b0-th*(g**2+D(g,2)-2*D(s*g))
E=sp.expand(sp.simplify(r*(-L*u-th*D(u,2)**2)-((1-th)*D(w,2)**2+P*D(w)**2+R*w**2)).doit())
# Euler operator in w
e=sum((-1)**k*D(sp.diff(E,sp.Derivative(w,(x,k)) if k>1 else (D(w) if k else w)),k) for k in range(5)); print('Euler operator residue:',sp.simplify(sp.expand(e)))
F=sp.Function('F')(x)
lhs=-D(F,4)+D(b2*F,2)-D(b1*F)+b0*F; rhs=-D(F,4)+b2*D(F,2)+(2*D(b2)-b1)*D(F)+(D(b2,2)-D(b1)+b0)*F; print('adjoint:',sp.simplify(lhs-rhs))
