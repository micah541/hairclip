"""Own arb evaluation of base-only quantities, written from P2K/{Base,Spline,Weight}.lean, P2/{Slab0,Slab4,FourPt,BootAt,Cutoff}.lean.
Only the stored numbers are read through P2CERT/scripts/common.py + lean_link.lean_data.  Rigorous at the single slab times s listed (NOT a sup over s).
usage: r2_norms.py slab s [s ...]"""
import sys, json, time
H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.path.insert(0,H+'P2CERT/scripts')
import common, lean_link
from flint import arb, acb, arb_poly, arb_series, ctx, fmpq
ctx.prec=160
Q=lambda a,b=1: arb(fmpq(a,b))
def ser(c,s):            # pol a at s + t, order 2
    v=sum((c[r]*s**r for r in range(9)),arb(0)); d=sum((c[r]*r*s**(r-1) for r in range(1,9)),arb(0)); return (v,d)
add=lambda a,b:(a[0]+b[0],a[1]+b[1]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1]); mul=lambda a,b:(a[0]*b[0],a[0]*b[1]+a[1]*b[0]); sc=lambda a,q:(a[0]*q,a[1]*q)
def inv(a): return (1/a[0],-a[1]/a[0]**2)
def powr(a,p): v=a[0]**p; return (v,v*p*a[1]/a[0])
def pw(a,n):
    r=(arb(1),arb(0))
    for _ in range(n): r=mul(r,a)
    return r
EC5=lambda a,b,p,q:[a[0],a[1],a[2]/2,a[3]/6,a[4]/24,
 -126*a[0]-70*a[1]-35*a[2]/2-5*a[3]/2-5*a[4]/24+126*b[0]-56*b[1]+21*b[2]/2-b[3]+b[4]/24+p,
 420*a[0]+224*a[1]+105*a[2]/2+20*a[3]/3+5*a[4]/12-420*b[0]+196*b[1]-77*b[2]/2+23*b[3]/6-b[4]/6-5*p+q,
 -540*a[0]-280*a[1]-63*a[2]-15*a[3]/2-5*a[4]/12+540*b[0]-260*b[1]+53*b[2]-11*b[3]/2+b[4]/4+10*p-5*q,
 315*a[0]+160*a[1]+35*a[2]+4*a[3]+5*a[4]/24-315*b[0]+155*b[1]-65*b[2]/2+7*b[3]/2-b[4]/6-10*p+10*q,
 -70*a[0]-35*a[1]-15*a[2]/2-5*a[3]/6-a[4]/24+70*b[0]-35*b[1]+15*b[2]/2-5*b[3]/6+b[4]/24+5*p-10*q,
 -p+5*q,-q]                                   # linear: may be applied to values and to s-derivatives separately
BASE={}
def data(i):
    if i not in BASE: BASE.clear(); BASE[i]=lean_link.lean_data(common.base(i))
    ctx.prec=160
    return BASE[i]
class S:
    def __init__(o,i,s):
        D=data(i); s=arb(s); o.dt=Q(5404319552844595,2**55); n=40+D.nC; o.n=n; l=ser([D.lc(r) for r in range(9)],s); o.l=l
        x=[]
        for j in range(n+2):
            if j<=40: x.append((D.tk(j),arb(0)))
            elif j<=n: x.append(sc(powr(add((arb(1),arb(0)),sc(pw(l,3),D.C(j-41))),Q(1,3)),40))
            else: x.append(l)
        h=[sub(x[e+1],x[e]) for e in range(n+1)]; assert all(v[0]>0 for v in h)
        HH=[h[0]]+[powr(mul(h[j-1],h[j]),Q(1,2)) for j in range(1,n+1)]+[h[n]]
        def v(j,m):
            if j in (0,n+1) and m in (1,3): return (arb(0),arb(0))
            if j==0 and m==0: return (D.K0,arb(0))
            return mul(ser([D.nd(j)(m)(r) for r in range(9)],s),inv(pw(HH[j],m)))
        o.x=x; o.h=h; o.k=[]; o.kt=[]      # polynomials in u of k^(j), j=0..5 (value) and of d/ds k^(j) at fixed y
        o.K0=D.K0
        for e in range(n+1):
            a=[mul(pw(h[e],m),v(e,m)) for m in range(5)]; b=[mul(pw(h[e],m),v(e+1,m)) for m in range(5)]
            p,q=[ser([D.bb(e)(c)(r) for r in range(9)],s) for c in (0,1)]
            c0=arb_poly(EC5([t[0] for t in a],[t[0] for t in b],p[0],q[0])); c1=arb_poly(EC5([t[1] for t in a],[t[1] for t in b],p[1],q[1]))
            hv,hd=h[e]; ks=[]; kt=[]; P=c0; P1=c1; ud=arb_poly([-x[e][1]/hv,-hd/hv])      # d u/ds at fixed y, u=(y-x_e)/h
            for j in range(6):
                ks.append(P*(1/hv**j)); kt.append((P1+P.derivative()*ud)*(1/hv**j)-P*(j*hd/hv**(j+1))); P=P.derivative(); P1=P1.derivative()
            o.k.append(ks); o.kt.append(kt)
        o.c=-(o.k[0][4](arb(0))+o.K0**2*o.k[0][2](arb(0)))/o.K0
        o.q0=[]; acc=arb(0); o.th=[]; ta=arb(0)
        for e in range(n+1):
            P=(o.k[e][1]*o.k[e][1]).integral()*h[e][0]+acc; o.q0.append(P); acc=P(arb(1)); T=o.k[e][0].integral()*h[e][0]+ta; o.th.append(T); ta=T(arb(1))
        o.Ql=acc; o.the=ta
ND=[0,2,4,6,8,10,13,16]
def Hw(x): 
    g=lambda a: max(x-a,0)
    return Q(9,40)*x-Q(1,5)*g(2)+Q(3,40)*g(4)-Q(3,20)*g(6)+Q(3,40)*g(8)-Q(1,24)*g(10)-Q(21,160)*g(13)
from fractions import Fraction as Fr
def Hf(x):
    x=Fr(x); g=lambda a: max(x-a,Fr(0)); return Fr(9,40)*x-Fr(1,5)*g(2)+Fr(3,40)*g(4)-Fr(3,20)*g(6)+Fr(3,40)*g(8)-Fr(1,24)*g(10)-Fr(21,160)*g(13)
f2a=lambda q:Q(q.numerator,q.denominator)
CI=[Fr(0)]
for a_,b_ in zip(ND,ND[1:]): CI.append(CI[-1]+(Hf(a_)+Hf(b_))*(b_-a_)/2)
def w(x,pc):             # analytic branch pc of w = exp(-int H); pc = 7: x >= 16
    if pc==7: return (x/16)**acb(Q(-5,2))*acb((-f2a(CI[7])).exp())
    a=ND[pc]; ha,hb=Hf(a),Hf(ND[pc+1]); d=x-a; sl=(hb-ha)/(ND[pc+1]-a); return (-(f2a(CI[pc])+f2a(ha)*d+f2a(sl/2)*d*d)).exp()
def zeta(x,l,on):
    if not on: return acb(1)
    t=(x/l-Q(51,50))/Q(22,25); return 1-t**3*(10-15*t+6*t*t)
sg=lambda x:1+x*x/64
def segs(o,lo,hi):
    """pieces of [lo,hi] (arb ends) cut at knots, weight nodes, l, 1.02 l and reflected knots -> (a,b,elem,refl,pc,zon)"""
    l=o.l[0]; X=[v[0] for v in o.x]; cut=X+[2*l-v for v in X[:-1]]+[arb(v) for v in ND]+[l*Q(51,50),lo,hi]
    cut=sorted(cut,key=lambda v:float(v.mid())); out=[]; pts=[cut[0]]
    for v in cut[1:]:
        if v>pts[-1]: pts.append(v)
        else: assert abs(float((v-pts[-1]).mid()))<1e-20 
    for a,b in zip(pts,pts[1:]):
        m=(a+b)/2
        if m<lo or m>hi: continue
        rf=bool(m>l); y=2*l-m if rf else m; e=next(e for e in range(o.n+1) if y>X[e] and y<X[e+1]); pc=7 if m>16 else next(p for p in range(7) if m>ND[p] and m<ND[p+1]); out.append((a,b,e,rf,pc,bool(m>l*Q(51,50))))
    return out
def ev(o,e,rf,x,js):
    y=2*acb(o.l[0])-x if rf else x; u=(y-o.x[e][0])/o.h[e][0]; r={}
    for j in js: v=o.k[e][j](u); r[j]=-v if rf and j%2 else v
    return r,u
def integ(o,f,lo,hi):
    t=arb(0)
    for sgm in segs(o,lo,hi):
        a,b=sgm[:2]; v=acb.integral(lambda x,_:f(x,*sgm[2:]),a,b,rel_tol=arb(2)**-50,abs_tol=arb(10)**-60); assert v.is_finite(); t+=v.real
    return t
def run(i,s):
    o=S(i,s); l=o.l[0]; X=l*Q(19,10); r={'slab':i,'s':str(s)}; f2=2/o.dt; up=lambda v:v.str(8)
    r['l']=up(l); r['the+pi']=up(o.the+arb.pi()); r['c']=up(o.c)
    r['gk']=up(integ(o,lambda x,e,rf,pc,z:w(x,pc)*(x*ev(o,e,rf,x,[0])[0][0])**2,arb(0),X).sqrt())
    def kk2(x,e,rf,pc,z): k=ev(o,e,rf,x,[2])[0]; return w(x,pc)*(sg(x)**2*zeta(x,l,z)**4*k[2])**2
    r['kk2']=up(integ(o,kk2,arb(0),X).sqrt())
    def gx(x,e,rf,pc,z): k=ev(o,e,rf,x,[3,4])[0]; return w(x,pc)*(sg(x)**2*zeta(x,l,z)**4*(x*k[4]+4*k[3]))**2
    r['gx']=up(integ(o,gx,arb(0),X).sqrt())
    def gxo(x,e,rf,pc,z): k=ev(o,e,rf,x,[2,3])[0]; return w(x,pc)*(sg(x)**2*zeta(x,l,z)**4*(x*k[3]+3*k[2]))**2
    r['q1']=up(integ(o,lambda x,e,rf,pc,z:4*ev(o,e,rf,x,[1])[0][1]**2/w(x,pc),arb(0),X).sqrt())
    def rho2(x,e,rf,pc,z):
        k,u=ev(o,e,rf,x,range(6)); q=o.q0[e](u); q=2*o.Ql-q if rf else q
        kt=o.kt[e][1](u)*f2
        if rf: # th T j on the reflected side: d/ds of (-1)^1 k1(2l-x): = -(kt1 + k2(y)*2 l')
            kt=-(kt+o.k[e][2](u)*2*o.l[1]*f2)
        A=q-o.c*x; rhs=-k[5]+A*k[2]+2*(k[1]**2-o.c)*k[1]+2*k[1]*k[2]*k[0]-(k[0]**2*k[3]+6*k[0]*k[1]*k[2]+2*k[1]**3)
        return w(x,pc)*(sg(x)**2*zeta(x,l,z)**4*(kt-rhs))**2
    r['R2']=up(integ(o,rho2,arb(0),X).sqrt())
    # H1, H2 with ks_m = |k_m(2l-x)| exactly (lower comparison for the program's window sup), hh = 2|k_m|/km/sqrt(w(l)); km from mub is not needed: hh := 2 ks/(kappa_m)
    wl=w(acb(l),7).real; r['wl']=up(wl)
    for m in (0,1,2):
        r[f'Ik{m}']=up(integ(o,lambda x,e,rf,pc,z:w(x,pc)*ev(o,e,rf,x,[m])[0][m]**2/wl,l*Q(51,50),X))
    return r
if __name__=='__main__':
    i=int(sys.argv[1])
    for s in sys.argv[2:]:
        t=time.time(); r=run(i,arb(s) if s!='sA' else Q(982986695892350,2**50)); r['sec']=round(time.time()-t,1); print(json.dumps(r),flush=True)
