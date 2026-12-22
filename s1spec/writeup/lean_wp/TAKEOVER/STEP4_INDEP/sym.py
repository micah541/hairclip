"""Symbolic check of the evolution equation used (transport term, scaling of coordinates)."""
import sympy as sp
u,t,eps=sp.symbols('u t epsilon'); 
# general curve X(u), normal speed V=-k_ss: check k_t|_u = V_ss+k^2 V and (ds)_t=-kV ds to first order in eps
x=sp.Function('x')(u); y=sp.Function('y')(u)
def geo(X,Y):
    xu,yu=sp.diff(X,u),sp.diff(Y,u); g=sp.sqrt(xu**2+yu**2)
    return g,(xu*sp.diff(yu,u)-yu*sp.diff(xu,u))/g**3,xu,yu
X=u+u**2/3+u**4/7; Y=u**2+u**3/5-u**5/11
g,k,xu,yu=geo(X,Y); D=lambda f: sp.diff(f,u)/g
V=-D(D(k)); Nx,Ny=-yu/g,xu/g
g2,k2,_,_=geo(X+eps*V*Nx,Y+eps*V*Ny)
p={u:sp.Rational(3,10)}
f=lambda e: sp.N(e.subs(p),40)
# d/d eps by complex-free rational differentiation
kt=sp.diff(k2,eps).subs(eps,0); gt=sp.diff(g2,eps).subs(eps,0)
print('k_t - (V_ss+k^2V):',f(kt)-f(D(D(V))+k**2*V)); print('g_t/g + kV:',f(gt)/f(g)+f(k*V))
