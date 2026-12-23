"""Own reader of the stored base (tip part and scalars). Shares only the stored data (polished_v2 pickles, phi_store.json, the 41 recovered knots,
c4fun's Chebyshev/extension data for psi3) and the definitions: C^4 Hermite + bubbles, nodal scaling (h_e/H_j)^m, degree-8 polynomial in tc
through the Radau rows.  c and b are recomputed from my own tip conditions V(0)=0, V''(0)=0."""
import sys,pickle,json
from fractions import Fraction as Fr
from math import comb,factorial
from flint import arb,arb_poly,fmpq,fmpq_poly,ctx
ctx.prec=128
S4='/home/claude/s1spec/step4/'
K0=arb(1.5398206378719341); DS1=arb(2.500806276619802); STIP=arb(-2.249077651121112); XE=arb(32)-STIP; X1=arb(29)-STIP
XT=[arb(float.fromhex(v)) for v in json.load(open(S4+'p2/out_v42/tip_knots.json'))['xtip']]
assert [float.fromhex(v) for v in json.load(open('/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P2V43/xtip_fit.json'))['xtip']]==[float(x.mid()) for x in XT]
q=lambda a:arb(fmpq(a.numerator,a.denominator))
def mul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def refl(c):   # c(1-u)
    r=[Fr(0)]*len(c)
    for k,ck in enumerate(c):
        for i in range(k+1): r[i]+=ck*comb(k,i)*(-1)**i
    return r
def leg(n):
    p0,p1=[Fr(1)],[Fr(-1),Fr(2)]
    if n==0: return p0
    for k in range(1,n):
        a=mul([Fr(-1),Fr(2)],p1); r=[Fr(2*k+1,k+1)*x for x in a]
        for i,x in enumerate(p0): r[i]-=Fr(k,k+1)*x
        p0,p1=p1,r
    return p1
OM5=[Fr(comb(5,k)*(-1)**k) for k in range(6)]
HL=[mul([Fr(0)]*m+[Fr(1,factorial(m))],mul(OM5,[Fr(comb(4+k,k)) for k in range(5-m)])) for m in range(5)]
HR=[[(-1)**m*c for c in refl(HL[m])] for m in range(5)]
def bub(i): return mul([Fr(0)]*5+OM5,leg(i))
def nrm(c):
    import math
    v=max(abs(sum(float(x)*(k/2000)**i for i,x in enumerate(c))) for k in range(2001)); return 2**round(math.log2(v)) if round(math.log2(v))>=0 else Fr(1,2**-round(math.log2(v)))
AP=lambda c:arb_poly([q(Fr(x)) for x in c])
NL=[nrm(c) for c in HL]; PHL=[AP(c) for c in HL]; PHR=[AP(c) for c in HR]
def dec(t):
    m,e,r,re=t; return arb((m,e))+(arb(0) if r==0 else arb(0,arb((r,re))))
_L=None
def lagr():
    global _L
    if _L: return _L
    p8=fmpq_poly.legendre_p(8) if hasattr(fmpq_poly,'legendre_p') else None
    def L(n):
        a,b=fmpq_poly([1]),fmpq_poly([0,1])
        for k in range(1,n): a,b=b,(b*fmpq_poly([0,2*k+1])-a*k)*fmpq(1,k+1)
        return b
    d=L(8)-L(7); d=d//fmpq_poly([-1,1]); rt=sorted([z.real for z in arb_poly([arb(c) for c in d.coeffs()]).complex_roots()],key=lambda v:float(v.mid()))
    da=arb_poly([arb(c) for c in d.coeffs()]); dp=da.derivative()
    def ref(z):
        for _ in range(5): z=(z.mid()-da(z.mid())/dp(z.mid())).mid()
        X=z+arb(0,arb(2)**-60); N=z-da(z)/dp(X); assert X.contains(N); return N
    rt=[ref(z) for z in rt]
    nd=[arb(-1)]+rt+[arb(1)]; _L=[]
    for j in range(9):
        p=arb_poly([1])
        for k in range(9):
            if k!=j: p=p*arb_poly([-nd[k],1])*(1/(nd[j]-nd[k]))
        _L.append(p)
    return _L
class Tip:
    """kappa on tip element e as K[e][m] = arb_poly in x-local u of the coefficient of tc^m; scalars c,b,ell,lnlam as arb_poly in tc"""
    def __init__(s,sl,ne=38):
        d=pickle.load(open(S4+'t1/polished_v2/slab_%03d.pkl'%sl,'rb')); Y=d['Yn']; s.P=d['cfg']['P']; s.dt=arb(float(d['dt'])); s.tau0=d['tau0']; s.n=d['n']; L=lagr()
        s._mk(lambda k:sum((L[j]*dec(Y[j][k]) for j in range(9)),arb_poly([0])),ne)
        s.ell=sum((L[j]*dec(Y[j][s.n]) for j in range(9)),arb_poly([0])); s.lnlam=sum((L[j]*dec(Y[j][s.n+1]) for j in range(9)),arb_poly([0]))
    def _mk(s,Yk,ne):
        P=s.P; nb=P-9; B=[bub(i) for i in range(nb)]; NB=[nrm(c) for c in B]; PB=[AP(c) for c in B]
        h=[XT[i+1]-XT[i] for i in range(40)]; H=[h[0]]+[(h[j-1]*h[j]).sqrt() for j in range(1,40)]; s.h=h; s.K=[]
        idx={}; k=0
        for j in range(ne+1):
            for m in range(5):
                if not(j==0 and m in(0,1,3)): idx[j,m]=k;k+=1
            for i in range(nb): idx[j,'b',i]=k;k+=1
        s.nod={}
        for j in range(ne+1):
            for m in range(5):
                if (j,m) in idx: s.nod[j,m]=Yk(idx[j,m])*(1/(q(Fr(NL[m]))*H[j]**m))       # kappa^(m)(x_j) as poly in tc
                else: s.nod[j,m]=arb_poly([K0 if m==0 else 0])
        for e in range(ne):
            T=[arb_poly([0])]*9
            def add(cf,pu):
                c=cf.coeffs()
                for i,v in enumerate(c): T[i]=T[i]+pu*v
            for m in range(5): add(s.nod[e,m]*h[e]**m,PHL[m]); add(s.nod[e+1,m]*h[e]**m,PHR[m])
            for i in range(nb): add(Yk(idx[e,'b',i])*(1/q(Fr(NB[i]))),PB[i])
            s.K.append(T)
        k2,k4=s.nod[0,2],s.nod[0,4]
        s.c=-(k4+k2*K0**2)*(1/K0); s.b=k2+s.c*DS1
class Late(Tip):
    def __init__(s,ne=38):
        d=json.load(open(S4+'t7/phi_store.json')); s.P=d['mesh']['P']; s._mk(lambda k:arb_poly([dec(tuple(d['Y'][k]))]),ne)
if __name__=='__main__':
    # comparison with the original loader (values only)
    sys.path[:0]=[S4+'t6',S4+'t1']
    from base import SlabBase
    import numpy as np
    for sl in (2,100,180):
        t=Tip(sl); B=SlabBase(sl,poldir=S4+'t1/polished_v2'); B.mesh.xtip=np.array([float(x.mid()) for x in XT]); B._mesh_tms(); B._scalars(); tc=arb('0.3'); w=0
        for e in range(38):
            d,_=B.local_coeffs(e); p=sum((B.Ns[k]*dq(tc) for k,dq in enumerate(d)),arb_poly([0])); r=sum((t.K[e][m]*tc**m for m in range(9)),arb_poly([0]))
            for u in ('0.13','0.77'): w=max(w,float(abs(p(2*arb(u)-1)-r(arb(u))).upper()))
        print(sl,'max|dkappa|',w,'c',t.c(tc)-B.c(tc),'b',t.b(tc)-B.b(tc),'c=',t.c(tc))
