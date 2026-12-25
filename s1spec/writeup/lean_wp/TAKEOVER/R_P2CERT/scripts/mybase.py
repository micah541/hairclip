"""Reviewer's own reader/evaluator of the base (from BASE.md only; no import of rep/base/tp).  Midpoints of the stored balls.
At an exact time s: every element is a polynomial in u=(x-x_e)/h_e; tau-derivatives by exact product rule."""
import sys,json,pickle,io
from fractions import Fraction as Q
from math import comb,factorial
from flint import arb,arb_poly,fmpq,fmpq_poly,ctx,acb
ctx.prec=224
S4='/home/claude/s1spec/step4'
class U(pickle.Unpickler):
    def find_class(s,m,n):
        import numpy
        if m.split('.')[0] in('numpy','_codecs','collections'): return super().find_class(m,n)
        raise Exception((m,n))
def fq(x): x=Q(x); return arb(fmpq(x.numerator,x.denominator))
# Radau IIA nodes: roots of P_8(t)-P_7(t), t=2nu-1 ; own Newton in arb
def leg(n):
    a,b=fmpq_poly([1]),fmpq_poly([0,1])
    for k in range(1,n): a,b=b,(fmpq_poly([0,1])*b*(2*k+1)-a*k)/(k+1)
    return b if n else a
def nodes():
    p=leg(8)-leg(7); p,r=divmod(p,fmpq_poly([-1,1])); assert r==0
    P=arb_poly([arb(c) for c in p.coeffs()]); rt=[]
    for z in P.complex_roots() if hasattr(P,'complex_roots') else []: rt.append(z)
    if not rt:
        from flint import acb_poly; rt=[z for z in acb_poly([acb(arb(c)) for c in p.coeffs()]).roots()]
    r=sorted([z.real for z in rt],key=lambda v:float(v.mid())); assert len(r)==7
    dP=P.derivative(); o=[]
    for v in r:
        for _ in range(8):                      # interval Newton: root unique in v, N(v) inside v
            m=arb(v.mid()); v=m-P(m)/dP(v)
        o.append(v)
    return [arb(-1)]+o+[arb(1)]
TN=nodes()
def H():
    X=fmpq_poly([0,1]); o=1-X; c=[]
    for m in range(5):
        c.append(X**m*o**5*fmpq_poly([comb(4+k,k) for k in range(5-m)])/factorial(m))
    for m in range(5): c.append(c[m](o)*(-1)**m)
    b=X**5*o**5; c+= [b, b*(2*X-1)]
    return c
def nrm(p):
    import math
    v=max(abs(float(p(fmpq(i,2000)))) for i in range(2001)); return fmpq(2)**round(math.log2(v)) if True else 1
BS=H(); NR=[nrm(p) for p in BS]; NR[5:10]=NR[:5]
BP=[arb_poly([arb(c/n) for c in p.coeffs()]) for p,n in zip(BS,NR)]
XT=[arb(float.fromhex(v)) for v in json.load(open(S4+'/p2/out_v42/tip_knots.json'))['xtip']]
K0=arb(1.5398206378719341); DT=arb(5404319552844595)/arb(2)**55
def dq(t): return arb(int(t[0]))*arb(2)**int(t[1])
_c={}
def slab(i):
    if i not in _c:
        d=U(open(f'{S4}/t1/polished_v2/slab_{i:03d}.pkl','rb')).load()
        _c.clear(); _c[i]=([[dq(t) for t in r] for r in d['Yn']],[arb(float(v)) for v in d['C']],d)
    return _c[i]
def lag(s):
    """L_j(s), L_j'(s)"""
    s=arb(s); L,D=[],[]
    for j,tj in enumerate(TN):
        o=[tk for k,tk in enumerate(TN) if k!=j]; den=arb(1)
        for t in o: den*=tj-t
        v=arb(1); dv=arb(0)
        for t in o: dv=dv*(s-t)+v; v=v*(s-t)
        L.append(v/den); D.append(dv/den)
    return L,D
class Base:
    """e -> x[e],h[e],xT,hT ; k[e](u), kT[e](u): d/dtau at FIXED x"""
    def __init__(S,i,s,scale=None):
        Y,C,d=slab(i); L,D=lag(s); n=len(Y[0]); f=2/DT
        y=[sum((L[j]*Y[j][k] for j in range(9)),arb(0)) for k in range(n)]; yT=[sum((D[j]*Y[j][k] for j in range(9)),arb(0))*f for k in range(n)]
        S.t,S.cs,S.lnlam,S.l=y[-1],y[-2],y[-3],y[-4]; S.lT,S.lnlT=yT[-4],yT[-3]; l,lT=S.l,S.lT
        x=list(XT); xT=[arb(0)]*41
        for c in C:
            g=1+c*l**3; r=g.root(3); x.append(40*r); xT.append(40*c*l*l*lT/(r*r))
        x.append(l); xT.append(lT); N=S.N=len(x)-1; S.x,S.xT=x,xT
        h=S.h=[x[e+1]-x[e] for e in range(N)]; hT=S.hT=[xT[e+1]-xT[e] for e in range(N)]
        Hj=[h[0]]+[(h[j-1]*h[j]).sqrt() for j in range(1,N)]+[h[-1]]
        HT=[hT[0]]+[(hT[j-1]*h[j]+h[j-1]*hT[j])/(2*Hj[j]) for j in range(1,N)]+[hT[-1]]
        # unknown order
        p=0; nd=[]; bub=[]
        for j in range(N+1):
            row=[]
            for m in range(5):
                if (j,m)==(0,0): row.append((K0*arb(NR[0]),arb(0)))
                elif (j,m) in((0,1),(0,3),(N,1),(N,3)): row.append((arb(0),arb(0)))
                else: row.append((y[p],yT[p])); p+=1
            nd.append(row)
            if j<N: bub.append([(y[p],yT[p]),(y[p+1],yT[p+1])]); p+=2
        assert p==n-4,(p,n)
        S.k=[];S.kT=[]
        for e in range(N):
            P=arb_poly([0]);PT=arb_poly([0])
            for sd in(0,1):
                j=e+sd; q=h[e]/Hj[j]; qT=(hT[e]-q*HT[j])/Hj[j]
                for m in range(5):
                    v,vT=nd[j][m]; g=q**m; gT=m*q**(m-1)*qT if m else arb(0); b=BP[5*sd+m]
                    P+=b*(v*g); PT+=b*(vT*g+v*gT)
            for a in(0,1): P+=BP[10+a]*bub[e][a][0]; PT+=BP[10+a]*bub[e][a][1]
            PT=PT-P.derivative()*arb_poly([xT[e]/h[e],hT[e]/h[e]])
            S.k.append(P);S.kT.append(PT)
        D0=lambda e,m,u:S.kd(e,m)(arb(u))
        S.k2,S.k4=D0(0,2,0),D0(0,4,0); S.c=-(S.k4+K0**2*S.k2)/K0
    def kd(S,e,m):
        p=S.k[e]
        for _ in range(m): p=p.derivative()
        return p*(1/S.h[e]**m)
def cum(polys,h,v0=0):
    """x-integral of an element-wise polynomial: list of polys in u"""
    o=[];v=arb(v0)
    for p,hh in zip(polys,h):
        q=p.integral()*hh+v; o.append(q); v=q(arb(1))
    return o,v
# weight
ND=[0,2,4,6,8,10,13,16]; PH=[Q(0),Q(9,20),Q(1,2),Q(7,10),Q(3,5),Q(13,20),Q(3,5),Q(5,32)]
PV=[Q(0)]
for a in range(7): PV.append(PV[-1]+(PH[a]+PH[a+1])/2*(ND[a+1]-ND[a]))
def phi(X,j):
    if j==7: return (X/16).log()*5/2+fq(PV[7])
    t=X-ND[j]; return fq(PV[j])+t*fq(PH[j])+t*t*fq((PH[j+1]-PH[j])/(ND[j+1]-ND[j])/2)
def dphi(X,j): return 5/(2*X) if j==7 else fq(PH[j])+(X-ND[j])*fq((PH[j+1]-PH[j])/(ND[j+1]-ND[j]))
def sg(X): return 1+X*X/64
def cells(B,zone=False):
    """(e, u0,u1, j) smooth cells of [0,l]"""
    for e in range(B.N):
        a,b=B.x[e],B.x[e+1]; cut=[arb(0)]
        for v in ND[1:]:
            if a<v and b>v: cut.append((v-a)/B.h[e])
        cut.append(arb(1))
        for u0,u1 in zip(cut,cut[1:]):
            xm=float((a+B.h[e]*(u0+u1)/2).mid()); yield e,u0,u1,max(q for q in range(8) if ND[q]<=xm)
def integ(f,a,b,tol=1e-25):
    r=acb.integral(lambda z,_:f(z),acb(a),acb(b),rel_tol=arb(tol),abs_tol=arb(2)**-400); return r.real
def Zc(z): return 1-z**3*(10-15*z+6*z*z)
