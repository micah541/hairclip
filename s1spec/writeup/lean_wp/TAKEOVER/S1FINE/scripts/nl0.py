"""NumNl0 (18 fields): Lam, gam_kl, RemBox, RemL1 for Psi_i = PsiI S D i, at own f3 (admissible F of adj.py), own derivation from the definitions in ModM/NlPairDefs.lean:
F(U) = sum c_ijk(u0,u1) u2^i u3^j u4^k (coefficients read from GraphOpDefs.lean), F affine in u3,u4, hence
 Q0 = Psi F(a+z)|_{z2=0}, P1 = Psi(c010+c110 a2) - Psi' c001 - Psi(d_x c001 + z1 d_z0 c001), P2 = Psi(c110 - d_z1 c001)/2,
 Q1 = Psi(c100+2c200 a2+3c300 a2^2+c110 a3) - d_x P1 - z1 d_z0 P1,  Q2 = Psi(c200+3c300 a2) - d_x P2 - z1 d_z0 P2 - d_z1 P1,
all modulo terms affine in z (Q0) / constant in z (Q1, P1), which the derivatives in the statements remove.  `selftest`: literal QR by high-precision differences.
usage: nl0.py lin gam rem strip"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from chk import *
import f3 as F3m; from f3 import S
from f3 import AD,SC,G,FS,tint,absint,CORE,STR
from flint import arb_series
ctx.prec=160
Lg=leanx.Lean().load('GraphOpDefs.lean'); 
class M:
    """polynomial in small variables with arb_series(x) coefficients; caps: set of admissible exponents"""
    __slots__=('c','K')
    def __init__(s,c,K): s.c=c;s.K=K
    def __add__(a,b):
        if not isinstance(b,M):
            c=dict(a.c); z=a.K[0]; c[z]=(c[z]+b) if z in c else b; return M(c,a.K)
        c=dict(a.c)
        for e,v in b.c.items(): c[e]=c[e]+v if e in c else v
        return M(c,a.K)
    __radd__=__add__
    def __neg__(a): return M({e:-v for e,v in a.c.items()},a.K)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,M):
            if isinstance(b,Fr): b=Q(b)
            return M({e:v*b for e,v in a.c.items()},a.K)
        c={}; S_=a.K[1]
        for e,v in a.c.items():
            for f,w in b.c.items():
                g=tuple(x+y for x,y in zip(e,f))
                if g in S_: c[g]=c[g]+v*w if g in c else v*w
        return M(c,a.K)
    __rmul__=__mul__
    def comp(a,f):      # f: constant term -> list of Taylor coefficients f^(j)/j!
        z=a.K[0]; t=f(a.c[z]); w=M({e:v for e,v in a.c.items() if e!=z},a.K); r=M({z:t[-1]},a.K)
        for j in range(len(t)-2,-1,-1): r=r*w+t[j]
        return r
    def inv(a):
        def f(c):
            i=1/c; r=[i]
            for _ in range(a.K[2]): r.append(-r[-1]*i)
            return r
        return a.comp(f)
    def __truediv__(a,b): return a*b.inv() if isinstance(b,M) else a*(1/Q(b) if isinstance(b,(int,Fr)) else 1/b)
    def __rtruediv__(a,b): return a.inv()*b
    def rsq(a):
        def f(c):
            i=1/c; r=[i.sqrt()]
            for j in range(1,a.K[2]+1): r.append(r[-1]*i*Q(Fr(1-2*j,2*j)))
            return r
        return a.comp(f)
def caps(n,test):
    import itertools
    S_=set(e for e in itertools.product(range(5),repeat=n) if test(e)); return ((0,)*n,S_,max(sum(e) for e in S_))
CF={}
def _load():
    E=leanx.Ev(Lg,Q,{},None,None,None,None)
    for n in ('c000','c100','c010','c001','c110','c200','c300'): CF[n]=E.get('CWFlow.Hairclip.GraphOp.'+n)
_load()
def dx(s,j=1):
    for _ in range(j): s=arb_series([s[i+1]*(i+1) for i in range(s.prec-1)],s.prec-1)
    return s
def cut(s,n): return arb_series([s[i] for i in range(min(n,s.prec))],min(n,s.prec))
def base(x0,n,J=5):
    """k,m,p,q and jets psi3^(j), h2^(j), j<J, as series of precision n"""
    X=ser(x0,n); Y=ser(x0,n+J-1); a=psi3(Y); b=h2(Y); P=[];H=[]
    for j in range(J): P.append(cut(dx(a,j),n)); H.append(cut(dx(b,j),n))
    return (k(X),m(X),p(X),q(X)),P,H
def coef(B,u0,u1,names):
    kk,mm,pp,qq=B; al=1-u0*kk; Ji=(al*al+u1*u1).rsq(); return {n:CF[n](Ji,al,kk,mm,pp,qq,u0,u1) for n in names}
# ---- Psi_i
def mkH():
    F3m.gram(); m00,m01,m11,c0,c1,r0,r1,g33=[G[a] for a in (('f1','f1'),('f1','f2'),('f2','f2'),('f1','f3'),('f2','f3'),('g0','f1'),('g0','f2'),('g0','f3'))]
    from flint import arb_mat
    # own: H is the inverse of the matrix E = [[<f1,f1>,<f2,f1>,<g0,f1>],...]; the block formula of HDefs.lean is evaluated and compared
    i=1/(m00*m11-m01*m01); a,b,d=m11*i,-m01*i,m00*i; M0=a*c0+b*c1; M1=b*c0+d*c1; q0=r0*a+r1*b; q1=r0*b+r1*d; s=1/(g33-r0*M0-r1*M1)
    H=[[a+M0*s*q0,b+M1*s*q0,-q0*s],[b+M0*s*q1,d+M1*s*q1,-q1*s],[-M0*s,-M1*s,s]]
    A=arb_mat([[m00,m01,r0],[m01,m11,r1],[c0,c1,g33]]).inv(); T=arb_mat(H)
    print('H (block formula) =',[[z.str(8) for z in r] for r in H],'max diff to inverse',max(float(abs(A[i,j]-T[i,j]).upper()) for i in range(3) for j in range(3)),float(max(z.rad() for r in H for z in r)),flush=True); return H
HM=mkH()
def Psi(x):          # three series
    c=chi(x); w=rho(x); a=w*c*c*p(x); b=-w*c*c*sinTh(x); d=c*c*AD(x)*SC; return [h[0]*a+h[1]*b+h[2]*d for h in HM]
AMX=Q(Fr(1,2000))
# ---- Lambda
KL=caps(3,lambda e:e[0]<=2 and e[1]+e[2]<=1)
def dCser(x0,n,A):
    B,P,H=base(x0,n); one=(0,0,0); u=[M({one:P[j]*A+H[j]*A*A,(1,0,0):P[j]+H[j]*A*2,(2,0,0):H[j]},KL) for j in range(5)]
    e0=M(dict(u[0].c),KL); e0.c[0,1,0]=arb_series([arb(1)],n); e1=M(dict(u[1].c),KL); e1.c[0,0,1]=arb_series([arb(1)],n)
    c=coef(B,e0,e1,CF); q_=B[3]; Fq=(e0-e1*q_/(1-e0*B[0]))*Fr(1,4)
    F=c['c000']+c['c100']*u[2]+c['c010']*u[3]+c['c001']*u[4]+c['c110']*u[2]*u[3]+c['c200']*u[2]*u[2]+c['c300']*u[2]*u[2]*u[2]+Fq
    g=lambda e,X:arb_series([arb(0)],n)+X.c.get(e,arb(0)); d2=c['c100']+c['c200']*u[2]*2+c['c300']*u[2]*u[2]*3+c['c110']*u[3]; d3=c['c010']+c['c110']*u[2]; d4=c['c001']
    return [[g((j,1,0),F),g((j,0,1),F),g((j,0,0),d2),g((j,0,0),d3),g((j,0,0),d4)] for j in (0,1,2)]
def LAM(x,part):
    """part 1: d/dalpha Lam at alpha=0; part 2: Taylor remainder coefficient of alpha^2, |alpha|<=5e-4.  three series"""
    n=x.prec if isinstance(x,arb_series) else 1; x0=const(x); C=dCser(x0,n+4,arb(0) if part==1 else arb(0,AMX.upper()))[part]; Ps=Psi(ser(x0,n+4)); o=[]
    for ps in Ps:
        s=arb_series([arb(0)],n)
        for i in range(5): t=cut(dx(C[i]*ps,i),n); s=s+(t if i%2==0 else -t)
        o.append(s)
    return o
def lin(only=False):
    global R; R=Rep('nl0_sl' if only else 'nl0_lin'); I=[arb(0)]*3; off=arb(0); I2=[arb(0)]*3; offr=arb(0)
    for n,(a,b) in enumerate([] if only else CORE):
        def F(x): l=LAM(x,1); w=1/rho(x); return [l[0]*l[0]*w,l[1]*l[1]*w,l[2]*l[2]*w,l[0]*l[1]*w]
        v=tint(F,a,b,8); r=LAM(ser(hull(a,b),1),2); w=1/rho(hull(a,b))
        for i in range(3): I[i]+=v[i]; I2[i]+=abs(r[i][0])**2*w*(b-a)
        off+=v[3]
        if n%100==0: print('lin',n,[float(z) for z in I],float(off),round(time.time()-R.t),flush=True)
    N=[z.sqrt() for z in I] if not only else I; N2=[arb(z.upper()).sqrt() for z in I2]
    for i in range(0 if only else 3): R.row('NumNl0.lin%d'%i,(N[i]-AMX*N2[i]).lower(),(N[i]+AMX*N2[i]).upper(),getattr(C_,'mI%d'%i),note='||Lam/alpha||: alpha=0 value %s, remainder norm*5e-4 %.2e'%(N[i].str(12),float(AMX*N2[i])))
    e=AMX*(N[0]*N2[1]+N[1]*N2[0])+AMX*AMX*N2[0]*N2[1]
    if not only: R.row('NumNl0.off',(abs(off)-e).lower(),(abs(off)+e).upper(),C_.offab)
    s=[arb(0)]*3; s2=[arb(0)]*3
    for a,b in STRF:
        r=LAM(ser(hull(a,b),1),2)
        for i in range(3): s[i]+=absint(lambda x:LAM(x,1)[i],a,b,6)
    for a,b in grid(xChi0,xChi1,1/1024):
        r=LAM(ser(hull(a,b),1),2)
        for i in range(3): s2[i]+=abs(r[i][0])*(b-a)
    for i in range(3): R.row('NumNl0.sl%d'%i,(s[i]-AMX*s2[i]).lower(),(s[i]+AMX*s2[i]).upper(),getattr(C_,'sl%d'%i))
def sl(): lin(True)
C_=mkE(leanx.Lean().load('ModM/Const.lean'))['CWFlow.Hairclip.ModM.modC']
STRF=grid(xChi0,xChi1,1/32)
# ---- gamma and remainders
KZ={d:caps(2,lambda e,d=d:sum(e)<=d) for d in (2,4,5)}
def Dz(X,i): return M({(e[0]-(i==0),e[1]-(i==1)):v*e[i] for e,v in X.c.items() if e[i]>0},X.K)
def Dxm(X): return M({e:dx(v) if v.prec>1 else v for e,v in X.c.items()},X.K)
def Tz(X,n): return M({e:cut(v,n) for e,v in X.c.items()},X.K)
def Qs(x0,al,z0,z1,d,s=0):
    n=3+s; K=KZ[d]; B,P,H=base(x0,n); a=[P[j]*al+H[j]*al*al for j in range(5)]; o=arb_series([arb(1)],n)
    u0=M({(0,0):a[0]+z0,(1,0):o},K); u1=M({(0,0):a[1]+z1,(0,1):o},K); c=coef(B,u0,u1,CF); Z=M({(0,0):arb_series([z1],n),(0,1):o},K)
    F=c['c000']+c['c100']*a[2]+c['c010']*a[3]+c['c001']*a[4]+c['c110']*(a[2]*a[3])+c['c200']*(a[2]*a[2])+c['c300']*(a[2]*a[2]*a[2])+u1*(B[3]*Q(Fr(-1,4)))/(1-u0*B[0])
    Ps=Psi(ser(x0,n)); out=[]; R2=c['c100']+c['c200']*(a[2]*2)+c['c300']*(a[2]*a[2]*3)+c['c110']*a[3]; R3=c['c200']+c['c300']*(a[2]*3)
    e4=c['c001']; X1=c['c010']+c['c110']*a[2]-Dxm(e4)-Z*Dz(e4,0); X2=(c['c110']-Dz(e4,1))*Fr(1,2)
    # X1 has x-precision 2 (Dxm); Psi', Psi''
    for ps in Ps:
        d1=dx(ps); P1=Tz(X1*cut(ps,2+s)-e4*cut(d1,2+s),2+s); P2=X2*ps
        q0=F*ps; q1=R2*ps-Dxm(P1)-Z*Dz(P1,0); q2=R3*ps-Dxm(P2)-Z*Dz(P2,0)-Dz(P1,1); out.append((q0,q1,q2))
    return out
g0_=lambda X,e:(X.c[e][0] if e in X.c else arb(0))
def gamv(o): q0,q1,q2=o; return [g0_(q0,(2,0)),g0_(q0,(1,1)),g0_(q0,(0,2)),g0_(q1,(1,0)),g0_(q1,(0,1)),g0_(q2,(0,0))]
def remv(o):
    q0,q1,q2=o; f=[1,1,2,6]
    t3=[g0_(q0,(3-s,s))*f[3-s]*f[s] for s in range(4)]; t2=[g0_(q1,(2-s,s))*f[2-s]*f[s] for s in range(3)]; t1=[g0_(q2,(1-s,s)) for s in range(2)]
    mx=lambda l:max((arb(abs(z).upper()) for z in l),key=lambda z:float(z)); return [mx(t1),mx(t2),mx(t3)],[max(float(abs(z).lower()) for z in l) for l in (t1,t2,t3)]
GN=['00','01','11','02','12','22']; DC=lambda n:getattr(C_,n)
def selftest():
    # S1FINE: the self-test (a check of the code, not of a row) uses third differences and needs exact numbers: run it on the midpoints of the profile and of H
    global HM; keep=(S.c,S.cache,HM); S.cache={}; S.c=[[[arb(z.mid()) for z in v] for v in w] for w in S.c]; HM=[[arb(z.mid()) for z in r] for r in HM]
    try: selftest0()
    finally: S.c,S.cache,HM=keep
def selftest0():
    """literal QR (nested derivatives of Fgr replaced by central differences with step 1e-6 at 700 bits)"""
    op=ctx.prec; ctx.prec=700; E=leanx.Ev(leanx.Lean().load('GraphOpDefs.lean'),Q,{},lambda x:x.sqrt(),None,None,None); Fg=E.get('CWFlow.Hairclip.GraphOp.Fgr'); h=arb(10)**-6
    x=arb('3.3'); al=arb('4e-4'); z0,z1=arb('0.013'),arb('-0.017')
    def prof_(y): return [f(y) for f in (k,m,p,q)]
    def aV(y): B,P,H=base(y,1); return [(P[j]*al+H[j]*al*al)[0] for j in range(5)]
    FX=lambda y,U:Fg(*(prof_(y)+list(U)))
    def dF(i,y,U): a=list(U);b=list(U);a[i]=a[i]+h;b[i]=b[i]-h; return (FX(y,a)-FX(y,b))/(2*h)
    sh=lambda y,s,t,r:(lambda a:[a[0]+s,a[1]+t,a[2]+r,a[3],a[4]])(aV(y))
    ps=lambda y:Psi(ser(y,1))[0][0]
    D4=lambda y,s,t:dF(4,y,sh(y,s,t,0))-dF(4,y,aV(y)); D3=lambda y,s,t,r:dF(3,y,sh(y,s,t,r))-dF(3,y,aV(y)); Y4=lambda y,s,t:ps(y)*D4(y,s,t); d=lambda f,v:(f(v+h)-f(v-h))/(2*h)
    Th=lambda y,s,t,r:ps(y)*D3(y,s,t,r)-(d(lambda w:Y4(w,s,t),y)+d(lambda w:Y4(y,w,t),s)*t+d(lambda w:Y4(y,s,w),t)*r)
    Pq=lambda y,s,t,r:Th(y,s,t,0)*r+(Th(y,s,t,1)-Th(y,s,t,0))*r*r/2
    def QR(s,t,r):
        a=aV(x); Rr=FX(x,sh(x,s,t,r))-FX(x,a)-(s*dF(0,x,a)+t*dF(1,x,a)+r*dF(2,x,a))
        return ps(x)*Rr-(d(lambda w:Pq(w,s,t,r),x)+d(lambda w:Pq(x,w,t,r),s)*t+d(lambda w:Pq(x,s,w,r),t)*r)
    hb=arb(10)**-3; f=lambda a,b,c:QR(z0+a*hb,z1+b*hb,c*hb*1)
    lit=dict(t30=(f(2,0,0)-2*f(1,0,0)+2*f(-1,0,0)-f(-2,0,0))/(2*hb**3),t2_1=((f(1,1,1)-f(1,-1,1)-f(-1,1,1)+f(-1,-1,1))-(f(1,1,-1)-f(1,-1,-1)-f(-1,1,-1)+f(-1,-1,-1)))/(8*hb**3),t1_1=((f(0,1,1)-2*f(0,1,0)+f(0,1,-1))-(f(0,-1,1)-2*f(0,-1,0)+f(0,-1,-1)))/(4*hb**3))
    q0,q1,q2=Qs(x,al,z0,z1,4)[0]; own=dict(t30=g0_(q0,(3,0))*6,t2_1=g0_(q1,(1,1)),t1_1=g0_(q2,(0,1)))
    for n in lit: print('selftest',n,float(lit[n]),lit[n].str(5),float(f(0,0,1)),f(0,0,1).str(5),float(own[n]),flush=True); assert abs(float(lit[n])-float(own[n]))<1e-4*(1+abs(float(own[n])))
    # Lam: literal by differences of dCf*Psi
    def dcp(i,y): return (dF(i,y,aV(y))-dF(i,y,[arb(0)]*5))*ps(y)
    H=arb(10)**-3; D=lambda f,j:sum((-1)**(j-i)*math.comb(j,i)*f(x+(2*i-j)*H) for i in range(j+1))/(2*H)**j
    L=sum((-1)**i*D(lambda y:dcp(i,y),i) for i in range(5)); C1=dCser(x,5,al); s=arb(0)
    a=LAM(ser(x,1),1)[0][0]*al+LAM(ser(x,1),2)[0][0]*al*al; print('selftest Lam',float(L),a.str(10)); assert float(abs(L-a).lower())<1e-4*abs(float(L)); ctx.prec=op; print('selftest ok',flush=True)
def bb(names,lits,val,cells,al0,zb,maxn,tag,w):
    """sup over x-cells x |alpha|<=5e-4 x |z0|,|z1|<=zb of val/w against lits, adaptive natural enclosures with x-centred splitting"""
    hi=[arb(0)]*len(lits); lo=[0.0]*len(lits); bad=set(); st=[((a,b),(-al0,al0),(-zb,zb),(-zb,zb),0) for a,b in cells]; n=0; N=len(st)
    while st:
        B=st.pop(); n+=1; H=[hull(a,b) if not bool(a==b) else a for a,b in B[:4]]; W=w(H[0]); u,l=val(H[0],H[1],H[2],H[3]); need=0
        for i,z in enumerate(u):
            if i in bad: continue
            z=arb((z/W).upper()) if z.is_finite() else arb('inf'); lo[i]=max(lo[i],l[i]/float(W.upper()))
            if bool(z<=lits[i]): hi[i]=hi[i].max(z)
            elif B[4]<40 and n<maxn: r=float((z/lits[i]).upper()); need=max(need,r if r==r else 1e9)
            else: bad.add(i)
        if n%5000==0: print(tag,n,'stack',len(st),'x',float(H[0]),[float(z) for z in hi],round(time.time()-R.t),flush=True)
        if need:
            # split the variable with the largest scaled width: weights from typical sensitivities
            ws=[float((B[0][1]-B[0][0]).upper())*2,float((B[1][1]-B[1][0]).upper())*400,float((B[2][1]-B[2][0]).upper())*6,float((B[3][1]-B[3][0]).upper())*12]
            i=max(range(4),key=lambda j:ws[j]); a,b=B[i]; m_=arb(((a+b)/2).mid())
            for c in ((a,m_),(m_,b)): L=list(B); L[i]=c; L[4]=B[4]+1; st.append(tuple(L))
    for i,nm in enumerate(names): R.row(nm,lo[i],None if i in bad else hi[i],lits[i],status='UNDECIDED' if i in bad else None,note='%d boxes'%n)
def gam():
    global R; R=Rep('nl0_gam'); cl=grid(0,xChi0,1/16)
    nm=['NumNl0.gq%d.%s'%(i,g) for i in range(3) for g in GN]; L=[Q(DC('gq%d_%s'%(i,g))) for i in range(3) for g in GN]
    def val(x,a,z0,z1):
        v=[abs(z) for o in Qs(x,a,arb(0),arb(0),2) for z in gamv(o)]; return [arb(z.upper()) for z in v],[float(z.lower()) for z in v]
    bb(nm,L,val,cl,AMX,arb(0),150000,'gam',rho)
def fM1(A_,z0c,z1c,ZB):
    """x-series of the two M1 functions: second order Taylor form in (z0,z1) on (z0c,z1c)+[-ZB,ZB]^2"""
    def f(x):
        s=x.prec-1 if isinstance(x,arb_series) else 0; Z0=arb_series([arb(0)],s+1); g=lambda X,e:Z0+cut(X.c[e],s+1) if e in X.c else Z0; r=[]; w=1/rho(x)
        for o,u in zip(Qs(const(x),A_,z0c,z1c,5,s),Qs(const(x),A_,z0c+ZB,z1c+ZB,5,s)):
            c,v=o[2],u[2]
            r.append((g(c,(1,0))+(g(c,(2,0))*2+g(c,(1,1)))*ZB+(g(v,(3,0))*3+g(v,(2,1))*2+g(v,(1,2)))*ZB*ZB)*w)
            r.append((g(c,(0,1))+(g(c,(0,2))*2+g(c,(1,1)))*ZB+(g(v,(0,3))*3+g(v,(1,2))*2+g(v,(2,1)))*ZB*ZB)*w)
        return r
    return f
def rem():
    """[0,28]: adaptive boxes; [28,xChi0] (rho tiny, strong cancellation): x-Taylor forms on 1/64 cells"""
    global R; R=Rep('nl0_rem'); L=[Q(DC('Mc%d_%d'%(i,j))) for i in range(3) for j in (1,2,3)]; far=[arb(0)]*9; zz=Q(Fr(1,50)); GR=((0,1),(2,3,4),(5,6,7,8)); NA=8; hz=zz/2
    for n,(a,b) in enumerate(grid(28,xChi0,1/64)):
        for q_ in range(-NA//2,NA//2):
            v=tm(fM1(hull(AMX*q_*2/NA,AMX*(q_+1)*2/NA),arb(0),arb(0),arb(0,zz.upper())),a,b,3)
            for i in range(3): far[3*i]=far[3*i].max(arb(abs(v[2*i]).upper())).max(arb(abs(v[2*i+1]).upper()))
        for A_ in (hull(0,AMX),hull(-AMX,0)):
            for z0 in (hull(0,zz),hull(-zz,0)):
                for z1 in (hull(0,zz),hull(-zz,0)):
                    def f(x):
                        s=x.prec-1 if isinstance(x,arb_series) else 0; w=1/rho(x); return [v*w for o in Qs(const(x),A_,z0,z1,4,s) for v in remser(o,s)]
                    v=[abs(u).upper() for u in tm(f,a,b,3)]
                    for i in range(3):
                        for j in (1,2):
                            for c in GR[j]: far[3*i+j]=far[3*i+j].max(arb(v[9*i+c]))
        if n%16==0: print('rem far',float(a),[round(float(u/l),4) for u,l in zip(far,L)],round(time.time()-R.t),flush=True)
    cl=grid(0,28,1/16); nm=['NumNl0.mc%d.M%d'%(i,j) for i in range(3) for j in (1,2,3)]
    def val(x,a,z0,z1):
        u=[];l=[]
        for o in Qs(x,a,z0,z1,4): a_,b_=remv(o); u+=a_; l+=b_
        return u,l
    R0=R; R=Rep('nl0_rem_near'); bb(nm,L,val,cl,AMX,zz,150000,'rem',rho); rows=R.rows; R=R0
    for r,u,l in zip(rows,far,L):
        ok=r['status']=='PASS' and bool(u<=l); h=arb(r['own_hi']) if r['own_hi'] else arb('inf'); R.row(r['field'],None,h.max(u),l,status='PASS' if ok else 'UNDECIDED',note='[0,28] adaptive boxes, [28,xChi0] x-Taylor form (ratio %.4f)'%float(u/l))
def strip():
    global R; R=Rep('nl0_strip'); T=[arb(0)]*18; t=[arb(0)]*9; Tl=[0.0]*18; zb=arb(0,Q(Fr(1,50)).upper()); ab_=arb(0,AMX.upper()); cl=grid(xChi0,xChi1,1/1024)
    for a,b in cl:
        h=hull(a,b); w=b-a; o=Qs(h,ab_,arb(0),arb(0),2)
        for i,z in enumerate(z for y in o for z in gamv(y)): T[i]+=abs(z).upper()*w; Tl[i]+=float(abs(z).lower())*float(w)
        for i,z in enumerate(z for y in Qs(h,ab_,zb,zb,4) for z in remv(y)[0]): t[i]+=z*w
    for j,(i,g) in enumerate((i,g) for i in range(3) for g in GN): R.row('NumNl0.sg%d.%s'%(i,g),Tl[j],T[j].upper(),DC('sg%d_%s'%(i,g)),note='step function 1/1024')
    for j,(i,g) in enumerate((i,g) for i in range(3) for g in (1,2,3)): R.row('NumNl0.sm%d.M%d'%(i,g),None,t[j].upper(),DC('sM%d_%d'%(i,g)),status='PASS' if bool(t[j]<=Q(DC('sM%d_%d'%(i,g)))) else 'UNDECIDED',note='own step majorant 1/1024')
# ---- strip, second version: gamma(alpha)=g0+alpha g1+alpha^2 g2 (third small variable a in the polynomials), g0,g1 integrated with sign, g2 as a ball for |alpha|<=5e-4
K3=caps(3,lambda e:e[0]+e[1]<=2 and e[2]<=2)
def Dz3(X,i): return M({tuple(y-(j==i) for j,y in enumerate(e)):v*e[i] for e,v in X.c.items() if e[i]>0},X.K)
def Qs3(x0,al,s):
    n=3+s; K=K3; B,P,H=base(x0,n); o=arb_series([arb(1)],n); a=[M({(0,0,0):P[j]*al+H[j]*al*al,(0,0,1):P[j]+H[j]*al*2,(0,0,2):H[j]},K) for j in range(5)]
    u0=a[0]+M({(1,0,0):o},K); u1=a[1]+M({(0,1,0):o},K); c=coef(B,u0,u1,CF); Z=M({(0,1,0):o},K)      # base point z0=z1=0
    F=c['c000']+c['c100']*a[2]+c['c010']*a[3]+c['c001']*a[4]+c['c110']*(a[2]*a[3])+c['c200']*(a[2]*a[2])+c['c300']*(a[2]*a[2]*a[2])+u1*(B[3]*Q(Fr(-1,4)))/(1-u0*B[0])
    Ps=Psi(ser(x0,n)); out=[]; R2=c['c100']+c['c200']*(a[2]*2)+c['c300']*(a[2]*a[2]*3)+c['c110']*a[3]; R3=c['c200']+c['c300']*(a[2]*3)
    e4=c['c001']; X1=c['c010']+c['c110']*a[2]-Dxm(e4)-Z*Dz3(e4,0); X2=(c['c110']-Dz3(e4,1))*Fr(1,2)
    for ps in Ps:
        d1=dx(ps); P1=Tz(X1*cut(ps,2+s)-e4*cut(d1,2+s),2+s); P2=X2*ps
        q0=F*ps; q1=R2*ps-Dxm(P1)-Z*Dz3(P1,0); q2=R3*ps-Dxm(P2)-Z*Dz3(P2,0)-Dz3(P1,1); out.append((q0,q1,q2))
    return out
def gam3(o,l,s):
    q0,q1,q2=o; z=arb_series([arb(0)],s+1); g=lambda X,e:z+cut(X.c[e+(l,)],s+1) if e+(l,) in X.c else z
    return [g(q0,(2,0)),g(q0,(1,1)),g(q0,(0,2)),g(q1,(1,0)),g(q1,(0,1)),g(q2,(0,0))]
def strip2():
    global R; R=Rep('nl0_strip2'); A=[arb(0)]*18; Bb=[arb(0)]*18; Cc=[arb(0)]*18; x=arb('31.6'); al=arb('3e-7')
    v=[z for o in Qs3(x,arb(0),0) for z in gam3(o,0,0)]; v1=[z for o in Qs3(x,arb(0),0) for z in gam3(o,1,0)]; v2=[z for o in Qs3(x,arb(0),0) for z in gam3(o,2,0)]; w=[z for o in Qs(x,al,arb(0),arb(0),2) for z in gamv(o)]
    for a,b,c,d in zip(v,v1,v2,w): e=a[0]+b[0]*al+c[0]*al*al; print('selftest3',float(e),float(d)); assert abs(float(e-d))<1e-4*abs(float(d))+1e-60
    for a,b in grid(xChi0,xChi1,1/64):
        for l,T in ((0,A),(1,Bb)):
            def f(x):
                s=x.prec-1 if isinstance(x,arb_series) else 0; return [z for o in Qs3(const(x),arb(0),s) for z in gam3(o,l,s)]
            V=tm(f,a,b,4); I=tint(f,a,b,6)
            for i in range(18): T[i]+=abs(I[i]) if bool(V[i]>0) or bool(V[i]<0) else abs(V[i]).upper()*(b-a)
    NA=8
    for a,b in grid(xChi0,xChi1,1/64):
        m_=[arb(0)]*18
        for q_ in range(-NA//2,NA//2):
            A_=hull(AMX*q_*2/NA,AMX*(q_+1)*2/NA)
            def f(x):
                s=x.prec-1 if isinstance(x,arb_series) else 0; return [z for o in Qs3(const(x),A_,s) for z in gam3(o,2,s)]
            m_=[u.max(abs(v).upper()) for u,v in zip(m_,tm(f,a,b,3))]
        for i in range(18): Cc[i]+=m_[i]*(b-a)
    for j,(i,g) in enumerate((i,g) for i in range(3) for g in GN): t=A[j]+AMX*Bb[j]+AMX*AMX*Cc[j]; R.row('NumNl0.sg%d.%s'%(i,g),None,t.upper(),DC('sg%d_%s'%(i,g)),status='PASS' if bool(t<=Q(DC('sg%d_%s'%(i,g)))) else 'UNDECIDED',note='Taylor in alpha: %.2e + %.2e + %.2e (upper bound)'%(float(A[j]),float(AMX*Bb[j]),float(AMX*AMX*Cc[j])))
def remser(o,s):
    """the 9 Taylor coefficient functions (x-series, s+1 terms) whose maxima give M1 (2), M2 (3), M3 (4)"""
    q0,q1,q2=o; f=[1,1,2,6]; z=arb_series([arb(0)],s+1); g=lambda X,e:z+cut(X.c[e],s+1) if e in X.c else z
    return [g(q2,(1-j,j)) for j in range(2)]+[g(q1,(2-j,j))*(f[2-j]*f[j]) for j in range(3)]+[g(q0,(3-j,j))*(f[3-j]*f[j]) for j in range(4)]
def strip3():
    """sm: x-Taylor form (order 3) on 1/64 cells, 8 boxes in (alpha,z0,z1)"""
    global R; R=Rep('nl0_strip3'); t=[arb(0)]*9; zz=Q(Fr(1,50)); GR=((0,1),(2,3,4),(5,6,7,8))
    for n,(a,b) in enumerate(grid(xChi0,xChi1,1/64)):
        m_=[arb(0)]*9
        for A_ in (hull(0,AMX),hull(-AMX,0)):
            for z0 in (hull(0,zz),hull(-zz,0)):
                for z1 in (hull(0,zz),hull(-zz,0)):
                    def f(x):
                        s=x.prec-1 if isinstance(x,arb_series) else 0; return [v for o in Qs(const(x),A_,z0,z1,4,s) for v in remser(o,s)]
                    v=[abs(u).upper() for u in tm(f,a,b,3)]
                    for i in range(3):
                        for j,g in enumerate(GR):
                            for c in g: m_[3*i+j]=m_[3*i+j].max(arb(v[9*i+c]))
        t=[u+v*(b-a) for u,v in zip(t,m_)]
        if n%50==0: print('strip3',n,round(time.time()-R.t),flush=True)
    for j,(i,g) in enumerate((i,g) for i in range(3) for g in (1,2,3)): R.row('NumNl0.sm%d.M%d'%(i,g),None,t[j].upper(),DC('sM%d_%d'%(i,g)),status='PASS' if bool(t[j]<=Q(DC('sM%d_%d'%(i,g)))) else 'UNDECIDED',note='own majorant, x-Taylor form on 1/64 cells, 8 sub-boxes')
def strip4():
    """sm M1 only: second order Taylor form in (z0,z1) (Lagrange coefficients on the ball), x-Taylor form, 8 cells in alpha"""
    global R; R=Rep('nl0_strip4'); t=[arb(0)]*3; zz=Q(Fr(1,50)); ZB=arb(0,zz.upper()); z=arb(0); NA=8
    for n,(a,b) in enumerate(grid(xChi0,xChi1,1/64)):
        m_=[arb(0)]*3
        for q_ in range(-NA//2,NA//2):
            A_=hull(AMX*q_*2/NA,AMX*(q_+1)*2/NA)
            def f(x):
                s=x.prec-1 if isinstance(x,arb_series) else 0; Z0=arb_series([z],s+1); g=lambda X,e:Z0+cut(X.c[e],s+1) if e in X.c else Z0; r=[]
                for o,u in zip(Qs(const(x),A_,z,z,5,s),Qs(const(x),A_,ZB,ZB,5,s)):
                    c,w=o[2],u[2]
                    r.append(g(c,(1,0))+(g(c,(2,0))*2+g(c,(1,1)))*ZB+(g(w,(3,0))*3+g(w,(2,1))*2+g(w,(1,2)))*ZB*ZB)
                    r.append(g(c,(0,1))+(g(c,(0,2))*2+g(c,(1,1)))*ZB+(g(w,(0,3))*3+g(w,(1,2))*2+g(w,(2,1)))*ZB*ZB)
                return r
            v=[abs(u).upper() for u in tm(f,a,b,3)]; m_=[m_[i].max(arb(v[2*i])).max(arb(v[2*i+1])) for i in range(3)]
        t=[u+v*(b-a) for u,v in zip(t,m_)]
        if n%25==0: print('strip4',n,round(time.time()-R.t),flush=True)
    for i in range(3): R.row('NumNl0.sm%d.M1'%i,None,t[i].upper(),DC('sM%d_1'%i),status='PASS' if bool(t[i]<=Q(DC('sM%d_1'%i))) else 'UNDECIDED',note='own majorant, Taylor form in x and (z0,z1), 8 alpha cells')
def strip5():
    """sg only: third order in alpha: |g| <= |a g1|+|a^2 g2|+|a^3 g3(xi)|, integrals of |g_l|, l<=2, with sign"""
    global R,K3; R=Rep('nl0_strip5'); K3=caps(3,lambda e:e[0]+e[1]<=2 and e[2]<=3); T=[[arb(0)]*18 for _ in range(4)]; NA=4
    for a,b in grid(xChi0,xChi1,1/64):
        def f(x):
            s=x.prec-1 if isinstance(x,arb_series) else 0; o3=Qs3(const(x),arb(0),s); return [z for l in range(3) for o in o3 for z in gam3(o,l,s)]
        V=tm(f,a,b,4); I=tint(f,a,b,6)
        for l in range(3):
            for i in range(18): j=18*l+i; T[l][i]+=abs(I[j]) if bool(V[j]>0) or bool(V[j]<0) else abs(V[j]).upper()*(b-a)
        m_=[arb(0)]*18
        for q_ in range(-NA//2,NA//2):
            A_=hull(AMX*q_*2/NA,AMX*(q_+1)*2/NA)
            def f3(x):
                s=x.prec-1 if isinstance(x,arb_series) else 0; return [z for o in Qs3(const(x),A_,s) for z in gam3(o,3,s)]
            m_=[u.max(abs(v).upper()) for u,v in zip(m_,tm(f3,a,b,3))]
        for i in range(18): T[3][i]+=m_[i]*(b-a)
    for j,(i,g) in enumerate((i,g) for i in range(3) for g in GN):
        c=[T[l][j]*AMX**l if l else T[l][j] for l in range(4)]; t=sum(c,arb(0)); R.row('NumNl0.sg%d.%s'%(i,g),None,t.upper(),DC('sg%d_%s'%(i,g)),status='PASS' if bool(t<=Q(DC('sg%d_%s'%(i,g)))) else 'UNDECIDED',note='Taylor in alpha, orders 0..3: '+' + '.join('%.2e'%float(u) for u in c))
if __name__=='__main__':
    selftest()
    for t_ in sys.argv[1:] or ['lin','gam','strip','rem']: globals()[t_]()
