# sympy: pointwise identities behind the Lean units (exact, polynomial in independent jets)
import sympy as sp
x,c,cb,K,g,ell,D,lp=sp.symbols('x c cb K g ell D lp')
w,k,u,z,Q,V,S,rho,S1,th,ph,r=[sp.Function(n)(x) for n in 'w k u z Q V S rho S1 th ph r'.split()]
d=sp.diff
sub={d(Q,x):d(k,x)**2,d(V,x):d(k,x,3)*u,d(S,x):d(u,x,2)**2,d(S1,x):rho}
def dd(f): return d(f,x).subs(sub)
def L(u,V): return -d(u,x,4)-k**2*d(u,x,2)+(Q-c*x)*d(u,x)-2*k*d(k,x,2)*u+2*k*V
def F(W,u,V):
    u1,u2=d(u,x),d(u,x,2);W1,W2=d(W,x),d(W,x,2);k1,k2=d(k,x),d(k,x,2)
    return -W*u2**2-2*W1*u1*u2-W2*u*u2+W*k**2*u1**2+(W1*k**2+2*W*k*k1)*u*u1+(W1*(c*x-Q)+W*(c-k1**2))/2*u**2-2*W*k*k2*u**2+2*W*k*u*V
flux=-w*u*d(u,x,3)+(d(w,x)*u+w*d(u,x))*d(u,x,2)-w*k**2*u*d(u,x)+w*(Q-c*x)*u**2/2
print('static',sp.simplify(sp.expand(w*u*L(u,V)-F(w,u,V)-dd(flux))))
# commutator
v=z*u; Vz=sp.Function('Vz')(x)
u1,u2=d(u,x),d(u,x,2);z1,z2=d(z,x),d(z,x,2);w1,w2=d(w,x),d(w,x,2)
com=sp.expand(F(w*z**2,u,V)-F(w,v,Vz))
com2=w*(2*z*z1*u1*u2*0)+0
print('commutator:',sp.collect(sp.expand(com),[u,u1,u2]))
