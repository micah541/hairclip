#!/usr/bin/env python3
"""Independent sympy rechecks for review R_WP20 (item 3 and the garding flux of item 2).
 (A) E0_comm: commutator coefficients from L, the 12-term flux identity, DG = D(G), G=0 when c1=c2=c3=0,
     A,B = the verifier formula (re-implemented, not imported).
 (B) E0_nl: Lean GraphOp.Fcore (parsed) = -(1/al) d/dx( kappa_x / J ), kappa derived here from the frame equations.
 (C) Garding: W*QT1 flux identity of EI2 (parsed QT1) and its value at 0 under the four point facts.
Lean text is parsed read-only."""
import re, sys, sympy as sp
H='/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip'
def lean_def(path,name):
    t=open(path,encoding='utf-8').read().replace('\r\n','\n')
    m=re.search(r'^def %s \(([^:]*?): ℝ\) : ℝ :=\n(.*?)(?=\n\n|\n/--|\nend )'%re.escape(name),t,re.S|re.M)
    args=m.group(1).replace("'",'_pr').split(); body=m.group(2).replace("'",'_pr')
    body=re.sub(r'\(\s*(-?\d+(?:\s*/\s*\d+)?)\s*:\s*ℝ\)',r'(\1)',body)
    body=body.replace('^','**')
    body=re.sub(r'(?<![\w.])(\d+)(?![\w.])',r'Integer(\1)',body)
    return args, ' '.join(body.split())
def lean_fun(path,name,env=None):
    args,body=lean_def(path,name)
    def f(*vals):
        loc=dict(zip(args,vals)); loc['Integer']=sp.Integer
        if env: loc.update(env)
        return eval(body,{'__builtins__':{}},loc)
    return f,args
ok=True
def chk(name,cond):
    global ok; ok&=bool(cond); print(('PASS ' if cond else 'FAIL ')+name)

# ---------------------------------------------------------------- (A)
c=sp.symbols('c0:6'); P=sp.symbols('P1:7'); f=sp.symbols('f0:6'); k,m,p,q=sp.symbols('k m p q')
rules={}
for i in range(5): rules[c[i]]=c[i+1]; rules[P[i]]=P[i+1]; rules[f[i]]=f[i+1]
rules.update({k:m,m:p/4,p:-k*q,q:1+k*p})
def D(e): return sp.expand(sum(sp.diff(e,v)*r for v,r in rules.items()))
def Dw(e): return sp.expand(D(e)-P[0]*e)
a2=-k**2; a1=-(5*k*m+q/4); a0=sp.Rational(1,4)-3*m**2-k*p
def Lop(g):
    g1=D(g); g2=D(g1); g3=D(g2); g4=D(g3)
    return -g4+a2*g2+a1*g1+a0*g
comm=sp.expand(Lop(c[0]*f[0])-c[0]*Lop(f[0]))
E0T=H+'/E02S/E0TDefs.lean'
argsC=[c[0],c[1],c[2],c[3],c[4],P[0],P[1],P[2],P[3],k,m,p,q]
coef=[lean_fun(E0T,'comCoef%d'%j)[0](*argsC) for j in range(4)]
chk('A1 [L,chi]f = -sum comCoef_j f_j (Lean comCoef vs own Leibniz)', sp.expand(comm+sum(coef[j]*f[j] for j in range(4)))==0)
A=lean_fun(E0T,'comA')[0](*argsC); B=lean_fun(E0T,'comB')[0](*argsC)
ED=H+'/E02S/E0CommDefs.lean'
G=lean_fun(ED,'e0G')[0](c[0],c[1],c[2],c[3],P[0],P[1],k,f[0],f[1],f[2])
DG=lean_fun(ED,'e0DG')[0](c[0],c[1],c[2],c[3],c[4],P[0],P[1],P[2],k,m,f[0],f[1],f[2],f[3])
chk('A2 number of monomials of G = 12', len(sp.Add.make_args(sp.expand(G)))==12)
chk('A3 e0DG = D(e0G)', sp.expand(D(G)-DG)==0)
lhs=sp.expand(sum(coef[j]*f[j] for j in range(4))*c[0]*f[0])
chk('A4 (sum coef f) c0 f0 = A f0^2 + B f1^2 + Dw(G)', sp.expand(lhs-(A*f[0]**2+B*f[1]**2+Dw(G)))==0)
chk('A5 G = 0 when c1=c2=c3=0', sp.expand(G.subs({c[1]:0,c[2]:0,c[3]:0}))==0)
g1,g2,g3,g4=c[0]*c[1],c[0]*c[2],c[0]*c[3],c[0]*c[4]
Av=sp.expand(-2*Dw(Dw(Dw(g1)))+3*Dw(Dw(g2))-2*Dw(g3)+g4-Dw(k**2*g1)+c[0]*(k**2*c[2]+(5*k*m+q/4)*c[1]))
Bv=sp.expand(6*Dw(g1)-6*g2)
chk('A6 Lean comA = verifier AB_poly(5) A formula', sp.expand(A-Av)==0)
chk('A7 Lean comB = verifier AB_poly(5) B formula', sp.expand(B-Bv)==0)
chk('A8 A,B free of f; G free of c4,P3,f3', not (A.has(*f) or B.has(*f)) and not G.has(c[4],P[2],f[3]))

# ---------------------------------------------------------------- (B)
u=sp.symbols('u0:6'); J=sp.symbols('J',positive=True)
al=1-k*u[0]
rB={k:m,m:p/4,p:-k*q,q:1+k*p}
for i in range(5): rB[u[i]]=u[i+1]
EJ=al**2+u[1]**2
def DB(e):
    r=sum(sp.diff(e,v)*rr for v,rr in rB.items())
    r+=sp.diff(e,J)*(al*DB(al)+u[1]*u[2])/J if e.has(J) else 0
    return r
def redJ(num):
    """reduce a polynomial numerator modulo J^2 = al^2 + u1^2"""
    num=sp.Poly(sp.expand(num),J); out=0
    for (d,),cf in num.terms(): out+=cf*EJ**(d//2)*J**(d%2)
    return sp.expand(out)
GD=H+'/GraphOpDefs.lean'
ks='c000 c001 c010 c100 c110 c200 c300'.split()
Ji,alS=sp.symbols('Ji alS')
cf={n:lean_fun(GD,n)[0](Ji,alS,k,m,p,q,u[0],u[1]) for n in ks}
Fcore=(cf['c000']+cf['c100']*u[2]+cf['c010']*u[3]+cf['c001']*u[4]+cf['c110']*u[2]*u[3]+cf['c200']*u[2]**2+cf['c300']*u[2]**3)
Fcore=Fcore.subs({Ji:1/J,alS:al})
res={}
for sN in (+1,-1):                     # frame: T' = k N, N' = sN*(-k) T  (sN=+1 standard)
    # Gamma = gamma + u N: Gamma' = (1 - sN*k*u) T + u' N.   Lean al = 1 - k u  -> need sN=+1; test both
    Tc,Nc=sp.symbols('Tc Nc')
    def Dv(vec):                        # vec = (a,b) = a T + b N
        a_,b_=vec; return (DB(a_)-sN*k*b_, DB(b_)+k*a_)
    G1=(1-sN*k*u[0],u[1]); G2=Dv(G1)
    det=G1[0]*G2[1]-G1[1]*G2[0]
    for sK in (+1,-1):
        kap=sK*det/J**3
        Fc=-(1/al)*DB(DB(kap)/J)
        num=sp.numer(sp.together(Fc-Fcore))
        res[(sN,sK)]=(redJ(num)==0)
print('   (frame sign, curvature sign) -> identity holds:',res)
chk('B1 Lean Fcore = -(1/al)(kappa_x/J)_x for the standard frame T\'=kN, N\'=-kT, kappa=det(G\',G\'\')/J^3', res[(1,1)])
kapL=(al*u[2]+k*EJ+u[1]*(m*u[0]+k*u[1]))/J**3      # NlJ.kap as printed in NlJet.lean
G1=(al,u[1]); G2=(DB(al)-k*u[1], u[2]+k*al)
chk('B2 NlJ.kap = det(Gamma\',Gamma\'\')/J^3', redJ(sp.numer(sp.together(kapL-(G1[0]*G2[1]-G1[1]*G2[0])/J**3)))==0)
# tip facts: for even data (odd jets of u, m, q vanish at 0): kappa_x = 0
tip={u[1]:0,u[3]:0,m:0,q:0}
chk('B3 kappa_x = 0 at the tip (u1=u3=m=q=0)', sp.simplify(DB(kapL).subs(tip))==0)
# independent re-derivation of the weak form: -(1/al)(kap_x/J)_x paired with rho X w: two IBPs give -(H') kap with F=Phi w, Phi=rho X/al, H=F'/J
# (structural identity:  Phi w * (kap_x/J)_x  =  d/dx[ F kap_x/J - H kap ] + H' kap ; checked symbolically with generic functions)
x=sp.symbols('x'); Ff,Kf,Jf=[sp.Function(n)(x) for n in ('F','K','Jf')]
Hh=sp.diff(Ff,x)/Jf
chk('B4 F (K\'/J)\' = (F K\'/J - H K)\' + H\' K, H = F\'/J', sp.simplify(Ff*sp.diff(sp.diff(Kf,x)/Jf,x)-sp.diff(Ff*sp.diff(Kf,x)/Jf-Hh*Kf,x)-sp.diff(Hh,x)*Kf)==0)

# ---------------------------------------------------------------- (C)
T1=H+'/EI2/T1.lean'
QT1=lean_fun(T1,'QT1')[0]
xs=sp.symbols('x')
W,a2f,a1f,a0f,v=[sp.Function(n)(xs) for n in ('W','a2','a1','a0','v')]
P1f=-sp.diff(W,xs)/W
d=lambda e,n=1: sp.diff(e,xs,n)
R=W*QT1(P1f,d(P1f),d(P1f,2),a2f,a1f,d(a1f),a0f,d(a0f),v,d(v),d(v,2),d(v,3))
D2f=d(v,4)-2*P1f*d(v,3)+(P1f**2-d(P1f))*d(v,2)         # (rho v'')''/rho
Lv=-d(v,4)+a2f*d(v,2)+a1f*d(v)+a0f*v
# D2f, mu1Form transcribed by hand from EI2/Statement.lean:39 and K6/EIStatement.lean:85-96
def mu1Form(P1,P2,P3,P4,a2,a2_,a2__,a1,a1_,a0):
    h=P1**2-P2; h_=2*P1*P2-P3; h__=2*P2**2+2*P1*P3-P4
    A=2*h-a2; A_=2*h_-a2_; A__=2*h__-a2__
    rrA=A__-2*P1*A_+h*A; rra2=a2__-2*P1*a2_+h*a2; rrh=h__-2*P1*h_+h*h
    V=a0-(a1_-P1*a1)/2+rra2/2-rrh/2
    return -A**2/2-rrA/2-V
a2p,a2pp=d(a2f),d(a2f,2)
mu1=mu1Form(P1f,d(P1f),d(P1f,2),d(P1f,3),a2f,a2p,a2pp,2*a2p+a1f,2*a2pp+d(a1f),a2pp+2*d(a1f)+a0f)
rhs=(-sp.Rational(1,2)*W*d(v,4)**2-W*mu1*d(v,2)**2+W*d(v,2)*((d(a1f,2)+2*d(a0f))*d(v)+d(a0f,2)*v)
     -sp.Rational(1,2)*W*(d(v,4)+(2*(P1f**2-d(P1f))-a2f)*d(v,2))**2)
chk('C1 W*D2f*Lv - RHS integrand = (W*QT1)\'  (the EI2 flux)', sp.simplify(sp.expand(W*D2f*Lv-rhs-d(R)))==0)
s=sp.symbols('P1 P2 P3 a2 a1 a1p a0 a0p v0 v1 v2 v3')
Q=QT1(*s)
chk('C2 QT1 = 0 at x=0 given P1=P3=a1=a0\'=v1=v3=0', sp.expand(Q.subs({s[0]:0,s[2]:0,s[4]:0,s[7]:0,s[9]:0,s[11]:0}))==0)
chk('C3 QT1 = 0 at x_chi1 given v2=v3=0', sp.expand(Q.subs({s[10]:0,s[11]:0}))==0)
need=[z for z in (s[0],s[2],s[4],s[7]) if sp.expand(Q.subs({y:0 for y in (s[0],s[2],s[4],s[7],s[9],s[11]) if y!=z}))!=0]
print('   point facts individually needed at 0 (given v1=v3=0):',need)
# coefficient facts used at 0
a1R=-(5*k*m+q/4); a0R=sp.Rational(1,4)-3*m**2-k*p
def Dk(e): return sp.expand(sum(sp.diff(e,vv)*r for vv,r in {k:m,m:p/4,p:-k*q,q:1+k*p}.items()))
chk('C4 a1R\' , a1R\'\', a0R\', a0R\'\' as in Gard2.lean', sp.expand(Dk(a1R)-(-(5*m**2)-sp.Rational(3,2)*k*p-sp.Rational(1,4)))==0 and sp.expand(Dk(Dk(a1R))-(-(4*m*p)+sp.Rational(3,2)*k**2*q))==0 and sp.expand(Dk(a0R)-(-sp.Rational(5,2)*m*p+k**2*q))==0)
chk('C5 a1R(0)=0, a0R\'(0)=0 when m(0)=q(0)=0', a1R.subs({m:0,q:0})==0 and Dk(a0R).subs({m:0,q:0})==0)
print('ALL PASS' if ok else 'SOME FAIL'); sys.exit(not ok)
