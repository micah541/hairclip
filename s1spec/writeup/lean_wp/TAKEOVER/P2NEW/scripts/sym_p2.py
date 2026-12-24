# sympy checks of every algebraic identity used in PROOF (functions of x; integrals represented by functions with prescribed derivative)
import sympy as sp
x,t,c,ct,K,e=sp.symbols('x t c ct K e'); f=lambda n,*a: sp.Function(n)(*a)
ok=lambda n,z: print(n, 'OK' if sp.simplify(sp.expand(z.doit() if hasattr(z,'doit') else z))==0 else 'FAIL '+str(sp.simplify(sp.expand(z.doit()))))
D=sp.diff
# (1) error equation. k base curvature, Qt'=k'^2, V'=k'''u, S'=u''^2
k,u,w=f('k',x),f('u',x),f('w',x); Qt=f('Qt',x); V=f('V',x); Sg=f('S',x); r0=[(D(Qt,x),D(k,x)**2),(D(V,x),D(k,x,3)*u),(D(Sg,x),D(u,x,2)**2)]
def red(z):
  z=sp.expand(z)
  for _ in range(6):
    for F,g in ((Qt,D(k,x)**2),(V,D(k,x,3)*u),(Sg,D(u,x,2)**2)):
      for n in range(6,0,-1): z=z.subs(D(F,(x,n)),D(g,x,n-1) if n>1 else g)
    z=sp.expand(z.doit())
  return z
R=2*(D(k,x)*D(u,x)-D(k,x,2)*u+V)
print('R = int 2k\'u\'\':', red(D(R,x)-2*D(k,x)*D(u,x,2)))
th1=k+D(u,x); th2=D(th1,x); Q=Qt+R+Sg
print('Q_true:',red(D(Q,x)-th2**2))
L=-D(u,x,4)-k**2*D(u,x,2)+(Qt-ct*x)*D(u,x)-2*k*D(k,x,2)*u+2*k*V
N=-D(k*D(u,x)**2,x)-D(D(u,x)**3,x)/3+D(u,x)*(R+Sg)+k*Sg
true=-D(th1,x,3)-c*x*th1-th1**2*th2+th1*Q; base=-D(k,x,3)-ct*x*k-k**2*D(k,x)+k*Qt
print('true - base = L u - (c-ct)x(k+u\') + N :',red(true-base-(L-(c-ct)*x*(k+D(u,x))+N)))
# (2) level-0 density: w u L u = density + d/dx flux
dens=-w*D(u,x,2)**2-2*D(w,x)*D(u,x)*D(u,x,2)-D(w,x,2)*u*D(u,x,2)+w*k**2*D(u,x)**2+D(w*k**2,x)*u*D(u,x)+D(w*(ct*x-Qt),x)*u**2/2-2*w*k*D(k,x,2)*u**2+2*w*k*u*V
flux=-w*u*D(u,x,3)+D(w*u,x)*D(u,x,2)-w*k**2*u*D(u,x)-w*(ct*x-Qt)*u**2/2
print('level-0 identity:',red(w*u*L-dens-D(flux,x)))
# (3) nonlinear density
N0=(k*D(u,x)**2+D(u,x)**3/3); print('N identity:',red(w*u*N-(D(w*u,x)*N0+w*u*(D(u,x)*(R+Sg)+k*Sg))-D(-w*u*N0,x)))
# (4) feedback density
print('feedback:',red(-w*x*u*D(u,x)-(D(x*w,x)*u**2/2-D(x*w*u**2/2,x))))
# (5) outer-zone rewriting of the fourth-order part and interpolation null form
print('outer:',red(-2*D(w,x)*D(u,x)*D(u,x,2)-(D(w,x,2)*D(u,x)**2-D(D(w,x)*D(u,x)**2,x))))
print('interp:',red(w*D(u,x)**2-(D(w*u*D(u,x),x)-D(D(w,x)*u**2,x)/2+D(w,x,2)*u**2/2-w*u*D(u,x,2))))
# (6) reflection of the base at the far end: theta~(tau,x)=2 te(tau) - vt(tau,2 l(tau)-x)
y=sp.symbols('y'); l=f('l',t); te=f('te',t); vt=sp.Function('vt'); q=sp.Function('q'); Ql=f('Ql',t)
TH=2*te-vt(t,2*l-x); kk=D(TH,x); Qx=2*Ql-q(t,2*l-x)
rho=D(TH,t)+D(TH,x,4)+ct*x*kk+kk**2*D(TH,x,2)-kk*Qx
rhoy=(D(vt(t,y),t)+D(vt(t,y),y,4)+ct*y*D(vt(t,y),y)+D(vt(t,y),y)**2*D(vt(t,y),y,2)-D(vt(t,y),y)*q(t,y)).subs(y,2*l-x).doit()
kr=D(vt(t,y),y).subs(y,2*l-x).doit()
VT=lambda a,b: sp.sin(a*b)+b**3*a**2+sp.exp(a)*b      # concrete test function for the t-derivative notation; q=int vt_yy^2 is generic
sub=lambda E: E.replace(vt,VT).doit()
print('reflected residual:',sp.simplify(sub((rho+rhoy-2*D(te,t)-2*kr*(ct*l-Ql-D(l,t))))))
# (7) CDF -> angle equation: s-derivatives; theta_t|p=-th''''; s_t=int k k_ss = k k_s - int k_s^2
s=sp.symbols('s'); T=f('T',s); J=f('J',s); k_=D(T,s)
print('arclength speed:',sp.simplify(D(k_*D(k_,s)-J,s).subs(D(J,s),D(k_,s)**2)-k_*D(k_,s,2)))
print('eq:',sp.expand(-D(T,s,4)-k_*(k_*D(k_,s)-J)-(-D(T,s,4)-k_**2*D(T,s,2)+k_*J)))
# (8) level-m linear identity (m=3,4): d^m L u = -u_{m+4} - (k^2 u')^{(m+1)} + ((Qt-ct x)u')^{(m)} + (k R)^{(m)};  damping count; saturated weight
for m in (3,4):
  L2=-D(u,x,4)-D(k**2*D(u,x),x)+(Qt-ct*x)*D(u,x)+k*R
  print('m',m,'L form:',red(L-L2),' transport:',red(D(ct*x*D(u,x),x,m)-ct*x*D(u,x,m+1)-m*ct*D(u,x,m)))
z,l0,C=sp.symbols('z l0 C',positive=True); h=sp.Function('h'); ll=sp.Function('l')(t)
sg=1+ll**2/64*h(x/ll); E=(D(sg,t)+ct*x*D(sg,x)).subs(D(ll,t),ct*ll).doit(); print('sigma_tau + c x sigma_x = 2c(sigma-1):',sp.simplify(E-2*ct*(sg-1)))
# (9) moving cut-off
ze=sp.Function('Z'); Ql_=sp.Symbol('Ql'); Qx_=sp.Symbol('Qx')
e=(D(ze(x/ll),t)).subs(D(ll,t),ct*ll-Ql_).doit()/2+sp.Rational(1,2)*D(ze(x/ll),x)*(ct*x-Qx_); print('cut-off sign term:',sp.simplify(e-D(ze(x/ll),x).doit()/2*(Ql_*x/ll-Qx_)))
