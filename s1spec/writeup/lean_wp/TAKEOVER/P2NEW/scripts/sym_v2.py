# [sym] identities added in version 2: difference of two densities = total derivative, checked by the Euler operator (variational derivative = 0),
# plus the pointwise formulas.  All outputs must be 0.
import sympy as sp
x,K,l,c,lt,D,r=sp.symbols('x K l c l_t D r')
u,w,z,k,Q,om,X=[sp.Function(n)(x) for n in ('u','w','z','k','Q','om','X')]
d=lambda f,n=1: sp.diff(f,x,n)
def euler(L,fs):                                         # variational derivative in each function of fs
  out=[]
  for f in fs:
    n=8; e=0
    for j in range(n,-1,-1):
      s=sp.Symbol('s_%d'%j); g=f if j==0 else sp.Derivative(f,(x,j))
      pass
    e=sum((-1)**j*sp.diff(sp.diff(L,(f if j==0 else sp.diff(f,x,j))),x,j) if j else sp.diff(L,f) for j in range(0,8)); out.append(sp.simplify(sp.expand(e)))
  return out
Y=z*u
# (A) commutator of the fourth-order part: -(w z^2 u) u'''' + (w z u)(z u)'''' == q1 u'^2 + q0 u^2  mod d/dx
q1=6*(z*d(z)*d(w)+w*d(z)**2)
q3=d(z,2)*(d(w,2)*z+2*d(w)*d(z)+w*d(z,2)); q2=2*z*d(z)*d(w,2)+4*d(w)*d(z)**2+4*w*d(z)*d(z,2)+2*d(w)*z*d(z,2)+d(2*z*d(z)*d(w)+2*w*d(z)**2)
q0=q3-d(q2)/2
A=-(w*z**2*u)*d(u,4)+(w*Y)*d(Y,4)-q1*d(u)**2-q0*u**2
print('A  4th-order commutator', euler(sp.expand(A),[u]))
# (B) -(k^2u')' part
B=-(w*z**2*u)*d(k**2*d(u))+(w*Y)*d(k**2*d(Y))+(d(w)*z*d(z)+w*d(z)**2)*k**2*u**2
print('B  k^2 commutator', euler(sp.expand(B),[u]))
# (C) transport
T=(Q-c*x); C=(w*z**2*u)*T*d(u)-(w*Y)*T*d(Y)+w*z*d(z)*T*u**2
print('C  transport commutator', sp.simplify(sp.expand(C)))
# (D) level 4: om v * d^4( X u' ) = [-(X om)'/2+4X' om] v^2 + om v (6X''u3+4X'''u2+X''''u1)  mod d/dx,  v=u4
v=d(u,4); Dd=om*v*d(X*d(u),4)-(-d(X*om)/2+4*d(X)*om)*v**2-om*v*(6*d(X,2)*d(u,3)+4*d(X,3)*d(u,2)+d(X,4)*d(u))
Dd=sp.expand(Dd-d(X*om*v**2/2)); print('D  level-4 transport', sp.simplify(Dd))
# (E) weight: d(x) for W=w s^4, s=1+x^2/64, tail w'/w=-5/(2x):  -7c/2 + c x W'/(2W) = -3c/4 - 4c/s
s=1+x**2/64; print('E  far damping', sp.simplify(-sp.Rational(7,2)*c+c*x/2*(-sp.Rational(5,2)/x+4*d(s)/s)-(-3*c/4-4*c/s)))
# (F) moving cut-off, chi(x/l), l_t=c l-Q(l)+D
Ql=sp.Symbol('Ql'); chi=sp.Function('chi'); zz=sp.Symbol('zz'); ch=sp.Symbol('chip')
print('F  moving cut-off', sp.simplify(-ch*x*(c*l-Ql+D)/l**2+(c*x-Q)*ch/l-ch/l*(Ql*x/l-Q-x*D/l)))
# (G) R difference:  z R[u] - R[z u] , R[u]=2(k'u'-k''u+V[u]);  check derivative form with V' = k'''u
V=sp.Function('V')(x); Vz=sp.Function('Vz')(x)
R=2*(d(k)*d(u)-d(k,2)*u+V); Rz=2*(d(k)*d(Y)-d(k,2)*Y+Vz)
print('G  R commutator', sp.simplify(z*R-Rz-2*(-d(k)*d(z)*u+z*V-Vz)))
# (H) S1 pairing with d/dx: - rho W u = S1 (W u)' mod d/dx is one integration by parts. (I) second derivative formulas for P
kk=k; N2=d(k*sp.Function('R')(x),2); print('I  (kR)\'\'', sp.simplify(N2-(d(k,2)*sp.Function('R')(x)+2*d(k)*d(sp.Function('R')(x))+k*d(sp.Function('R')(x),2))))
