# Independent derivation, step D1: graph equation over a moving base.  All residuals must print 0.
from sympy import *
x,s=symbols('x s'); c,b,dc,db,th,r0=symbols('c b dc db vartheta r0')
ka=Function('k')(x); e=Function('e')(x); r=Function('r')(x)
p,q,n,t1,W,V=[Function(z)(x) for z in ('p','q','n','t1','W','V')]
# frame: T'=k nu, nu'=-k T ; Gamma = q T + p nu ; e1 = t1 T + n nu
rules={diff(q,x):1+ka*p, diff(p,x):-ka*q, diff(t1,x):ka*n, diff(n,x):-ka*t1, diff(W,x):ka*V}
def D(f):
    return diff(f,x).subs(rules)
a=1-ka*e; J=sqrt(a**2+D(e)**2)
# (i) d_x d_tau = d_tau d_x on Gamma_tau = V nu + W T: T-part W'-kV=0 ; nu-part = theta_tau
print('T-part', simplify(D(W)-ka*V))
thtau=diff(V,x)+ka*W
# (ii) J<Gamma_tau,N> with N=(a nu - e' T)/J, Gamma=Gt+e nu
et=symbols('e_tau'); ep=D(e)
JGt = a*(V+et)-ep*(W-e*thtau)
# curvature of the graph, Jk_ss=(k_x/J)_x
num=(a*diff(e,x,2)-ep*diff(a,x)+ka*(a**2+ep**2)); 
kap=num/J**3
# check curvature from tangent: tangent vector (a,e') in frame -> angle th+atan(e'/a); k=(theta_x)/J
print('curv', simplify((ka+diff(atan(ep/a),x))/J-kap))
JKss=diff(diff(kap,x)/J,x)
C=c+dc; Bb=b+db
rhs=-(1-th)*JKss + C*(a*(p+e)-ep*q)+Bb*(a*n-ep*t1)
esol=simplify(0)+ (rhs - a*V + ep*(W-e*thtau))/a      # e_tau
# base law: V=-k''+c p+b n+r
Vb=-diff(ka,x,2)+c*p+b*n+r
K=JKss/a
eps=symbols('eps')
Klin=diff(ka,x)*0+ diff(e,x,4)+ka**2*diff(e,x,2)+5*ka*diff(ka,x)*ep+(3*diff(ka,x)**2+4*ka*diff(ka,x,2))*e
Ks=K.subs(e,eps*e).doit()
print('Klin', simplify(diff(Ks,eps).subs(eps,0).doit()-Klin), simplify(Ks.subs(eps,0).doit()-diff(ka,x,2)))
L=-Klin+(W-c*q-b*t1)*ep+c*e
Kx=symbols('Kx')   # opaque full K
N=-(Kx-diff(ka,x,2)-Klin)+(e*ep/a)*(diff(ka,x,3)-diff(r,x))
x1=dc+th*c; x2=db+th*b
M=x1*p+x2*n-th*V+th*r + dc*(e-ep*q/a)-db*ep*t1/a+th*(Kx-diff(ka,x,2))
tot=L+N-r+M
es=(-(1-th)*Kx + C*(p+e-ep*q/a)+Bb*(n-ep*t1/a) - V + ep*(W-e*(symbols('Vp')+ka*W))/a)
Vp=D(Vb)
res=(tot-es.subs(symbols('Vp'),Vp)).subs(V,Vb)
print('full eq residual', simplify(expand(simplify(res))))
# b1 in closed form: derivative of W-cq-b t1 is k(-k''+r)-c ; k k''=(k k')'-k'^2
Q,A=symbols('Q A')
lhs=D(W-c*q-b*t1).subs(V,Vb)
rhs1=diff(-c*x-ka*diff(ka,x),x)+diff(ka,x)**2+ka*r
print('b1 residual', simplify(lhs-rhs1))
