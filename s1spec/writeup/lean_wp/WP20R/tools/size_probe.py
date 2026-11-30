"""WP20R probe: size of the N4 pointwise identity (structured -H' kappa / rho vs printed TcC_j)."""
import pickle, time, sympy as sp
t0=time.time()
Q=pickle.load(open('/home/claude/s1spec/step3nl_v4c/v4bcert/out/tc_weighted.pkl','rb'))
C=Q['C']
f1,f2,k,m,p,q=sp.symbols('phi1 phi2 k m p q'); X,X1,X2=sp.symbols('X X1 X2')
U0,U1,U2=sp.symbols('U0 U1 U2'); W0,W1,W2=sp.symbols('W0 W1 W2'); S=sp.symbols('S',positive=True)
al=1-k*U0; E=al**2+U1**2
al1=-(m*U0+k*U1); al2=-(p/4*U0+2*m*U1+k*U2)
# rho=1 normalised, rho'=-phi1, rho''=phi1^2-phi2
r0,r1,r2=1,-f1,f1**2-f2
J=S; J1=(al*al1+U1*U2)/S
Phi=r0*X/al
Phi1=(r1*X+r0*X1)/al - r0*X*al1/al**2
Phi2=sp.diff(Phi1,X)*X1+sp.diff(Phi1,X1)*X2+sp.diff(Phi1,f1)*f2+sp.diff(Phi1,U0)*U1+sp.diff(Phi1,U1)*U2+sp.diff(Phi1,k)*m+sp.diff(Phi1,m)*p/4 - f1*Phi1
F1=Phi1*W0+Phi*W1
F2=Phi2*W0+2*Phi1*W1+Phi*W2
Hd=(F2*J-F1*J1)/J**2
kap=(al*U2+k*E+U1*(m*U0+k*U1))/S**3
lhs=-Hd*kap
def rep(e):
    r={}
    base=sp.expand(E)
    for a in e.atoms(sp.Pow):
        if a.exp.is_Rational and a.exp.q==2 and sp.expand(a.base-base)==0: r[a]=S**int(2*a.exp)
    return e.xreplace(r)
for j,Wj in enumerate((W0,W1,W2)):
    lj=sp.diff(lhs,Wj); cj=rep(C[j])
    d=sp.together(lj-cj); n,_=sp.fraction(d); n=sp.expand(n)
    P=sp.Poly(n,S)
    # reduce S^2 -> base
    rr=0
    for (ee,),cf in P.terms(): rr+=cf*sp.expand(E)**(ee//2)*S**(ee%2)
    rr=sp.expand(rr)
    print(j,'num terms',len(sp.Add.make_args(n)),'deg S',P.degree(),'residual',rr==0, f'{time.time()-t0:.0f}s',flush=True)
