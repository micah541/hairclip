"""symbolic check (sympy) of the two identities behind the lemma; u, k generic functions, w=om^2.
 (1) -(Lu) u w - th w u''^2 - r w u^2 = ell + d/dx(boundary flux) ;  (2) ell + d/dx(s^T Wt s) = Rc (c + sg.s/Rc)^2 + s^T N s  with N as in cert.py."""
import sympy as sp
x,th,r,c0=sp.symbols('x th r c'); f=lambda n:sp.Function(n)(x); D=lambda e,n=1:sp.diff(e,x,n)
u,k,om,V,Q,G=map(f,('u','k','om','V','Q','G')); w=om**2; ph=D(w)/w; Rc=1-th
sub={D(V):None}
Lu=-D(u,4)-k**2*D(u,2)+(Q-c0*x)*D(u)-2*k*D(k,2)*u+2*k*V            # V = int k''' u, Q = int k'^2 (derivatives substituted below)
a,b,c=om*u,om*D(u),om*D(u,2); Vt=om*V
Sa=(ph**2+D(ph)+k**2)/2; al0=2*k*D(k,2)
ell0=Rc*c**2+2*ph*b*c+2*Sa*a*c-(Q-c0*x)*a*b+(al0-r)*a**2-2*k*a*Vt
flux=w*u*D(u,3)-D(w*u)*D(u,2)
rep=lambda e:sp.simplify(sp.expand(e.doit().subs({D(V,2):D(D(k,3)*u),D(Q,2):D(D(k)**2)}).doit().subs({D(V):D(k,3)*u,D(Q):D(k)**2,D(G):w*x*k*u}).doit()))
print('(1)',rep(-Lu*u*w-th*w*D(u,2)**2-r*w*u**2-ell0-D(flux)))
W=sp.Matrix(4,4,lambda i,j:f('W%d%d'%(max(i,j),min(i,j)))); s=sp.Matrix([a,b,Vt,G]); g=om*x*k; h=ph/2; al=-(c0-D(k)**2)/2-ph*(c0*x-Q)/2+al0-r
Wt=W.copy(); Wt[0,0]=W[0,0]-(c0*x-Q)/2
A=sp.zeros(4,4); A[0,0]=A[1,1]=A[2,2]=h; A[0,1]=1; A[2,0]=D(k,3); A[3,0]=g
Q0=sp.zeros(4,4); Q0[0,0]=al; Q0[0,2]=Q0[2,0]=-k; sg=sp.Matrix([W[1,0]+Sa,W[1,1]+ph,W[1,2],W[1,3]]); N=D(W)+W*A+A.T*W+Q0-sg*sg.T/Rc
lhs=ell0+D((s.T*Wt*s)[0]); rhs=Rc*(c+(sg.T*s)[0]/Rc)**2+(s.T*N*s)[0]
print('(2)',rep(lhs-rhs))
