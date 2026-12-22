"""Random-point identity tests of the generated forms (n3forms, n3qforms, nlforms_gen) against an own Taylor-series evaluation of the graph operator
F(e) = (J/a)(-kappa_ss) - V + e'(w - e theta_tau)/a  (hand-derived: e_tau for X = Gamma + e nu, nu' = -k T), 700-bit arithmetic, finite differences 1e-40."""
import sys; sys.dont_write_bytecode=True
S='/home/claude/s1spec/step4/'; sys.path[:0]=[S+'p2/t8se',S+'t7/nlsym']
from flint import arb,ctx
import random,math,itertools
import n3forms,n3qforms,nlforms_gen as G
ctx.prec=900; h=arb(10)**-40; NT=4; random.seed(7)
def mul(a,b): return [sum((a[i]*b[k-i] for i in range(k+1)),arb(0)) for k in range(min(len(a),len(b)))]
def inv(a):
    o=[1/a[0]]
    for k in range(1,len(a)): o.append(-sum((a[i]*o[k-i] for i in range(1,k+1)),arb(0))/a[0])
    return o
def sqrt(a):
    o=[a[0].sqrt()]
    for k in range(1,len(a)): o.append((a[k]-sum((o[i]*o[k-i] for i in range(1,k)),arb(0)))/(2*o[0]))
    return o
der=lambda a:[a[k]*k for k in range(1,len(a))]
def Fser(e,k,r1,n,top=False,K=None):
    """Taylor coefficients (n+1 of them) of F at a point; e: jets e0.., k: jets, r1: jets of r'"""
    f=math.factorial; E=[arb(v)/f(i) for i,v in enumerate(e)]; k_=[arb(v)/f(i) for i,v in enumerate(k)]; m=n+5; E=(E+[arb(0)]*m)[:m]; k_=(k_+[arb(0)]*(m))[:m]; r_=([arb(v)/f(i) for i,v in enumerate(r1)]+[arb(0)]*m)[:m]
    al=[(1 if i==0 else 0)-v for i,v in enumerate(mul(k_,E))]; e1=der(E); e2=der(e1); a1=der(al); cut=lambda a,L:a[:L]
    J2=[x+y for x,y in zip(mul(al,al),mul(e1,e1))]; J=sqrt(J2); iJ=inv(J); L=m-2
    num=[x-y+z for x,y,z in zip(mul(al,e2),mul(e1,a1),mul(k_,J2))]; kap=mul(num,mul(iJ,mul(iJ,iJ))); ks=mul(der(kap),iJ); kss=mul(der(ks),iJ); ial=inv(al); Kt=[-v for v in mul(mul(J,ial),kss)]
    if top: return Kt[:n+1]
    k1=der(k_);k2=der(k1);k3=der(k2); w=[-v for v in mul(k_,k1)]; th=[-x-y+z for x,y,z in zip(k3,mul(mul(k_,k_),k1),r_)]
    dr=mul(mul(e1,ial),[x-y for x,y in zip(w,mul(E,th))]); return [x+y+z for x,y,z in zip(Kt,k2,dr)][:n+1]
R=lambda s=1:arb(random.uniform(-s,s))
def rel(a,b): return float((abs(a-b)/(abs(a)+abs(b)+arb(10)**-20)).mid())
wst={}
def note(n,a,b): wst[n]=max(wst.get(n,0),rel(arb(a),arb(b)))
for t in range(6):
    e=[R(.1),R(.1),R(),R(),R(),R()]; k=[R(1.5) for _ in range(8)]; r=[R() for _ in range(4)]
    F=lambda e,k=k,r=r,n=0:Fser(e,k,r,n)
    Z=[arb(0)]*6; F0=F(Z,n=1); lin=[(x-y)/(2*h) for x,y in zip(F([h*v for v in e],n=1),F([-h*v for v in e],n=1))]; N=[a-b-c for a,b,c in zip(F(e,n=1),F0,lin)]
    V={**{f'e{i}':e[i] for i in range(6)},**{f'k{i}':k[i] for i in range(6)},'r1':r[0],'r2':r[1],'r3':r[2],'A':arb(0)}
    c=G.dn(V); s=sum((ci*e[2]**m[0]*e[3]**m[1]*e[4]**m[2]*e[5]**m[3] for ci,m in zip(c,G.DN_MONOS)),arb(0)); note('dn = D(N)',s,N[1])
    D=n3forms.evaluate(V)
    def bs(d,kk=0): # base shifted along x by d with z fixed
        f=math.factorial; return [sum((k[i+j]*d**j/f(j) for j in range(8-i)),arb(0)) for i in range(8)],[sum((r[i+j]*d**j/f(j) for j in range(4-i)),arb(0)) for i in range(4)]
    def A3(z,kr=(k,r)): return F([z[0],z[1],z[2],arb(1)],*kr)[0]-F([z[0],z[1],z[2],arb(0)],*kr)[0]
    def A2(z,kr=(k,r)): return F([z[0],z[1],z[2]],*kr)[0]
    def dd(f,z,I,kr):
        if not I: return f(z,kr)
        i=I[0]; a=list(z);b=list(z);a[i]=a[i]+h;b[i]=b[i]-h; return (dd(f,a,I[1:],kr)-dd(f,b,I[1:],kr))/(2*h)
    def X(f,I,o):
        g=lambda d:dd(f,e[:3],I,bs(d) if o else (k,r))
        return g(arb(0)) if o==0 else (g(h)-g(-h))/(2*h) if o==1 else (g(h)-2*g(arb(0))+g(-h))/h**2
    At=lambda d:1+(Fser([sum((e[i+j]*d**j/math.factorial(j) for j in range(6-i)),arb(0)) for i in range(4)]+[arb(1)],*bs(d),0)[0]-Fser([sum((e[i+j]*d**j/math.factorial(j) for j in range(6-i)),arb(0)) for i in range(4)]+[arb(0)],*bs(d),0)[0])
    note('At',D['At'][0] if isinstance(D['At'],list) else D['At'],At(arb(0))); note('DAt',D['DAt'][0] if isinstance(D['DAt'],list) else D['DAt'],(At(h)-At(-h))/(2*h)); note('DDAt',D['DDAt'][0] if isinstance(D['DDAt'],list) else D['DDAt'],(At(h)-2*At(arb(0))+At(-h))/h**2)
    for i in range(3):
        for o,nm in enumerate(('g3','Xg3','XXg3')): note(nm,D[nm][i],X(A3,[i],o))
    for q,(i,j) in enumerate(n3forms.PAIRS):
        note('h3',D['h3'][q],X(A3,[i,j],0))
        for o,nm in enumerate(('h2','Xh2','XXh2')): note(nm,D[nm][q],X(A2,[i,j],o))
    # Q part
    al=lambda d:1/(1-bs(d)[0][0]*sum((e[j]*d**j/math.factorial(j) for j in range(6)),arb(0)))
    iv=n3qforms.invalpha(V); f=math.factorial; ser=inv([(1 if i==0 else 0)-v for i,v in enumerate(mul([k[i]/f(i) for i in range(5)],[e[i]/f(i) for i in range(5)]))])
    for m in range(5): note('invalpha',iv[m],ser[m]*f(m))
    HP=n3qforms.hessP(V); P=lambda z,kr:(kr[0][3]-kr[1][0])*z[0]*z[1]/(1-kr[0][0]*z[0])
    for q,(i,j) in enumerate(n3forms.PAIRS):
        for o,nm in enumerate(('h2P','Xh2P','XXh2P')): note(nm,HP[nm][q],X(P,[i,j],o))
    # weak (M) form: s0 Ftop + Psi = D(B)
    s=[R() for _ in range(4)]; p=G.psi(V); Psi=sum((s[m]*(p[3*m]+p[3*m+1]*e[2]+p[3*m+2]*e[2]**2) for m in range(3)),arb(0)); top=Fser(e,k,r,0,top=True)[0]
    def Bd(d):
        E=[sum((e[i+j]*d**j/f(j) for j in range(6-i)),arb(0)) for i in range(6)]; K=bs(d)[0]; s_=[sum((s[i+j]*d**j/f(j) for j in range(4-i)),arb(0)) for i in range(2)]
        a=1-K[0]*E[0]; a1=-K[1]*E[0]-K[0]*E[1]; a2=-K[2]*E[0]-2*K[1]*E[1]-K[0]*E[2]; J=(a*a+E[1]**2).sqrt(); J1=(a*a1+E[1]*E[2])/J; nu=a*E[2]-E[1]*a1+K[0]*J*J; n1=a*E[3]-E[1]*a2+K[1]*J*J+2*K[0]*J*J1
        kp=nu/J**3; kp1=n1/J**3-3*nu*J1/J**4; return -s_[0]/a*kp1/J+(s_[1]/a-s_[0]*a1/a**2)*kp/J
    note('psi weak form',s[0]*top+Psi,(Bd(h)-Bd(-h))/(2*h))
    DK=(Fser([h*v for v in e],k,r,0,top=True)[0]-Fser([-h*v for v in e],k,r,0,top=True)[0])/(2*h); note('DK(0)e (Q split)',DK,-e[4]-k[0]**2*e[2]-5*k[0]*k[1]*e[1]+(-3*k[1]**2-4*k[0]*k[2])*e[0])
    NK=Fser(e,k,r,0,top=True)[0]-Fser(Z,k,r,0,top=True)[0]-DK; note('N = N_K + P',N[0],NK+P(e,(k,r)))
print('max relative differences over 6 random points:'); [print('  %-18s %.1e'%x) for x in wst.items()]
