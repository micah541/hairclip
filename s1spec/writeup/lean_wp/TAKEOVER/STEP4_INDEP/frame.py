"""Hand-off frame (lambda, xi, alpha) and hand-off quantities of one snapshot, from the Lean definitions
 (DefsEnergy, DefsCutoff, SDDef, F3Def, Defs2Far, Defs2Families). [float]   usage: frame.py snap.npz [...]"""
import sys,re,json,math,numpy as np
from fractions import Fraction
from numpy.polynomial import chebyshev as Ch, polynomial as Po, legendre as Le
import scipy.linalg as sl
import cdf
SCR=cdf.SCR; LEAN='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'
z=np.load(SCR+'s1own.npz'); A=z['A']; STIP=float(z['stip']); THI=float(z['thinf']); D0=float(z['D']); K0=float(z['k0']); H=0.25; NC=len(A)
def S1(x):
    """p,q,k,m,th at x>=0; beyond the table: straight ray q=x+stip (k=0)"""
    x=np.asarray(x,float); j=np.minimum((x/H).astype(int),NC-1); y=x-j*H; o=x>NC*H; y=np.where(o,0,y); r=[]
    for i in range(5):
        C=A[j,i]; v=np.zeros(x.shape)
        for n in range(C.shape[-1]-1,-1,-1): v=v*y+C[...,n]
        r.append(v)
    r[0]=np.where(o,0,r[0]); r[1]=np.where(o,x+STIP,r[1]); r[2]=np.where(o,0,r[2]); r[3]=np.where(o,0,r[3]); r[4]=np.where(o,THI,r[4]); return r
sm7=lambda t: (lambda u:u**4*(35-84*u+70*u**2-20*u**3))(np.clip(t,0,1))
chi=lambda x: sm7((32-(x+STIP))/3); zeta=lambda x: sm7((x-10.25)/6)*sm7((60-x)/3)
phi=lambda x:(1+x*x)**(2/3)/4; rho=lambda x:np.exp(-phi(x))
dphi=lambda x:x/3*(1+x*x)**(-1/3)
def psiW(x):
    x=np.asarray(x); out=np.where(x<=30.25,2*np.log1p(x*x),0.); g,w=Le.leggauss(40)
    f=lambda t:(1-sm7((t-30.25)/8))*4*t/(1+t*t)+sm7((t-30.25)/8)*dphi(t)
    b=2*math.log1p(30.25**2); a=30.25; I=lambda lo,hi: ((hi-lo)[...,None]/2*w*f(lo[...,None]+(hi-lo)[...,None]*(g+1)/2)).sum(-1)
    m=np.minimum(x,38.25); v=b+I(np.full(x.shape,30.25),np.maximum(m,30.25)); v=v+np.where(x>38.25,phi(x)-phi(38.25),0); return np.where(x<=30.25,out,v)
class Slow:
    """psi3C / h2C from the Lean data; C4 Hermite corrections included"""
    BR=[0,.5,1,1.5,2,2.5,3,3.5,4,5,6,7,8,10,12,14,17,20,23,26,28]
    def __init__(Q,nm,mult):
        s=open(LEAN+'SDDef/Data.lean').read(); fr=lambda t: float(Fraction(t.replace(' ','')))
        g=lambda n: fr(re.search(r'def %s : ℝ := \((-?\d+(?: / \d+)?) : ℝ\)'%n,s).group(1))
        b=s[s.index('def %sCoefL'%nm):]; b=b[:b.index('\n\n')]
        rows=[re.findall(r'\((-?\d+(?: / \d+)?) : ℝ\)',r) for r in b.split('\n')[1:]]; C=[[fr(t) for t in r] for r in rows if r]; assert len(C)==20 and all(len(c)==15 for c in C)
        L=g('slowLAMT')*mult; Q.st=g(nm+'STIP'); Q.X=g(nm+'XC'); Q.c1=g(nm+'C1'); Q.c2=g(nm+'C2'); Q.LAM=L; Aa=1-4*L; Q.A=Aa
        aj=[1.]
        for j in range(3): J=j+1; aj.append(aj[-1]*(Aa-4*J+4)*(Aa-4*J+3)*(Aa-4*J+2)*(Aa-4*J+1)/J)
        Q.aj=aj; Q.C=C; Q.P=[]
        fac=[1,1,2,6,24]; bas=s4=open(LEAN+'SDDef/Basis.lean').read()
        def tab(n):
            T=np.zeros((5,10)); bl=s4[s4.index('def %s '%n):]; bl=bl[:bl.index('| _, _')]
            for d,i,v in re.findall(r'\| (\d), (\d) => (\(?-?\d+(?: / \d+)?\)?)',bl): T[int(d),int(i)]=float(Fraction(v.strip('()').replace(' ','')))
            return T
        TL,TR=tab('phiL'),tab('phiR'); br=Q.BR
        J=lambda e,x:np.array([Q.raw(e,np.array([x]),d)[0] for d in range(5)])
        for e in range(20):
            Hl=np.zeros(5); Hr=np.zeros(5); h=br[e+1]-br[e]
            if e==0: j0=J(0,0.); Hl[1]=-j0[1]; Hl[3]=-j0[3]
            else: Hl=J(e-1,br[e])-J(e,br[e])
            if e==19: Hr=np.array([Q.ext(np.array([28.]),d)[0] for d in range(5)])-J(e,28.)
            hp=h**np.arange(5); Q.P.append((Hl*hp)@TL+(Hr*hp)@TR)
    def raw(Q,e,x,d):
        a,b=Q.BR[e],Q.BR[e+1]; sc=-2/(b-a); c=Q.C[e]; return Ch.chebval(1+sc*(x-a),Ch.chebder(c,d) if d else c)*sc**d
    def ext(Q,x,d):
        s=x+Q.st; v=0
        for j in range(4):
            ex=Q.A-4*j; co=np.prod([ex-i for i in range(d)]) if d else 1.; v=v+Q.aj[j]*co*s**(ex-d)
        # exponential part derivs by complex-step-free polynomial recursion (it is negligible beyond 28 but kept at x=28)
        X=(Q.X+Q.st)/4; f=lambda u:np.exp(-3*(u/4)**(4/3)+3*X**(4/3))
        import mpmath as mp
        e2=np.array([float(mp.diff(lambda u:mp.exp(-3*(u/4)**(mp.mpf(4)/3)+3*mp.mpf(X)**(mp.mpf(4)/3)),float(u),d)) if u<60 else 0. for u in np.atleast_1d(s)]) if d or 1 else f(s)
        return Q.c1*v+Q.c2*e2
    def __call__(Q,x,d=0):
        x=np.asarray(x,float); sh=x.shape; x=x.ravel(); r=np.zeros(x.shape); e=np.searchsorted(Q.BR,x,side='right')-1
        for i in range(20):
            m=e==i if i<19 else (e==19)
            if m.any():
                h=Q.BR[i+1]-Q.BR[i]; y=(x[m]-Q.BR[i])/h; pc=Q.P[i]; r[m]=Q.raw(i,x[m],d)+Po.polyval(y,Po.polyder(pc,d) if d else pc)/h**d
        m=e>=20
        if m.any(): r[m]=Q.ext(x[m],d)
        return r.reshape(sh)
def linop(X=44.,he=0.2,p=9):
    """own spectrum of L u = -((u''+k^2u)''+(k k'u)'+k k''u)+(u-q u')/4 on even functions; returns (space, lam, psi, wstar) near -0.256"""
    S=cdf.Space(np.linspace(0,X,int(X/he)+1),p)
    # keep only evenness at 0 : right end free -> rebuild dof map
    S.map=np.arange(S.nb); S.map[1:]-=1; S.N=S.nb-1; S.dof=S.map[np.arange(S.ne)[:,None]+np.arange(p+1)]
    _,q,k,m,_=S1(S.x); pp=S1(S.x)[0]; k2=pp/4; B=S.B; W=S.wB
    e=lambda a,b,c: np.einsum('eqi,eqj,eq->eij',a,b,c,optimize=True); o=np.ones_like(q)
    # weak: -int v''(u''+k^2u) + int v'(k k' u) - int v k k'' u + int v(u-q u')/4
    loc=-e(W[2],B[2],o)-e(W[2],B[0],k*k)+e(W[1],B[0],k*m)-e(W[0],B[0],k*k2)+e(W[0],B[0],o/4)-e(W[0],B[1],q/4)
    M=np.zeros((S.N,S.N)); G=M.copy()
    for a in range(S.ne): ix=np.ix_(S.dof[a],S.dof[a]); np.add.at(G,ix,loc[a]); np.add.at(M,ix,S.Mloc[a])
    res={}
    ev=[]
    for s0 in (1.02,0.26,-0.2561,-0.70):
        lu=sl.lu_factor(G-s0*M); u=np.ones(S.N); v=np.ones(S.N)
        for _ in range(40):
            u=sl.lu_solve(lu,M@u); u/=abs(u).max(); v=sl.lu_solve(lu,M@v,trans=1); v/=abs(v).max()
        lam=(v@G@u)/(v@M@u); ev.append(lam)
        if s0==-0.2561: res=dict(S=S,u=u,v=v,lam=lam)
    res['ev']=ev; return res
PSI=Slow('psi',1.); HH2=Slow('h2',2.)
_L=None
def f3fun():
    global _L
    if _L is None: _L=linop()
    S=_L['S']; sp=S.full(_L['v']); from scipy.interpolate import BSpline; w=BSpline(S.kn,sp,S.p)
    d1=0. # own F is exactly even => a=b=0 (bump corrections vanish)
    return lambda x: chi(x)*np.exp(phi(x))*w(x)
class Curve:
    """snapshot in tip-local units; sc = scale used (1/k0*K0)"""
    def __init__(C,fn):
        d=np.load(fn); cdf.l0=float(d['l0']); C.S=cdf.Space(d['br'],int(d['p'])); C.c=d['c']; C.l,C.xt,C.xf=d['y']; C.t=d['t']; C.mu=C.l/cdf.l0
        k=C.S.ev(C.c,0)[0]; C.s0=K0/C.S.end(C.c,0)[0]; mu,S=C.mu,C.S
        from scipy.interpolate import BSpline
        C.k=BSpline(S.kn,S.full(C.c),S.p); C.ds=[C.k.derivative(j) for j in range(1,6)]
        # cumulative angle and position at breakpoints (Gauss), relative to tip, units of s0
        h=S.h*mu; loc=(k@S.PI.T)*h[:,None]; C.thb=np.r_[0,np.cumsum((k*S.w).sum(1)*mu)]; th=C.thb[:-1,None]+loc-np.pi/2
        W=S.w*mu/C.s0; C.zb=np.r_[0,np.cumsum((np.exp(1j*th)*W).sum(1))]; C.sb=S.br*mu/C.s0
        C.g,C.gw=Le.leggauss(14)
    def at(C,s):
        """s in units s0 -> z (rel tip), theta, k (in units 1/s0)"""
        S=C.S; f=C.s0/C.mu; e=np.clip(np.searchsorted(C.sb,s,side='right')-1,0,S.ne-1); d=s-C.sb[e]
        u=(C.g+1)/2; pts=C.sb[e][...,None]+d[...,None]*u; 
        # theta at inner points by nested quadrature
        k=lambda x:C.k(x*f)*C.s0
        in_=C.sb[e][...,None,None]+(pts-C.sb[e][...,None])[...,None]*u; ths=C.thb[e][...,None]+((k(in_)*C.gw/2).sum(-1))*(pts-C.sb[e][...,None])-np.pi/2
        zz=C.zb[e]+(np.exp(1j*ths)*C.gw/2).sum(-1)*d; th=C.thb[e]+(k(pts)*C.gw/2).sum(-1)*d-np.pi/2
        return zz,th,k(s)
    def kd(C,s,j): f=C.s0/C.mu; return C.ds[j-1](s*f)*f**j*C.s0
def gl(brk,n):
    x,w=Le.leggauss(n); b=np.asarray(brk,float); h=np.diff(b); return (b[:-1,None]+h[:,None]*(x+1)/2).ravel(),(h[:,None]*w/2).ravel()
def chart(C,la,de,x,s=None):
    """u(x), s(x): z(s)-de = la*(S1(x)+u nu) (units s0, tip at 0)"""
    p,q,k,m,th=S1(x); T=np.exp(1j*th); G=(q+1j*p)*T
    if s is None: s=x*la
    for _ in range(30):
        zc,tc,_k=C.at(s); r=((zc-de)/la-G)*np.conj(T); ds=-r.real*la/np.cos(tc-th); s=s+ds
        if abs(ds).max()<1e-14*max(1,abs(s).max()): break
    zc,tc,kc=C.at(s); r=((zc-de)/la-G)*np.conj(T); u=r.imag; g=tc-th; up=(1-k*u)*np.tan(g)
    kcl=kc*la; kcs=C.kd(s,1)*la**2; J=1-k*u
    # u'' from curvature: d(gamma)/dx = kc*ds/dx - k ; ds/dx=J/cos g (units la)
    sx=J/np.cos(g); gx=kcl*sx-k; Jx=-m*u-k*up; upp=Jx*np.tan(g)+J*gx/np.cos(g)**2
    Jxx=-(p/4)*u-2*m*up-k*upp; sxx=Jx/np.cos(g)+J*np.sin(g)/np.cos(g)**2*gx; gxx=kcs*sx**2+kcl*sxx-m
    u3=Jxx*np.tan(g)+2*Jx*gx/np.cos(g)**2+J*(gxx/np.cos(g)**2+2*gx**2*np.tan(g)/np.cos(g)**2)
    return s,u,up,upp,u3
def solve_frame(C,F3):
    x,w=gl(np.r_[np.arange(0,34,0.5),32-STIP],10); R=rho(x)*w; p,q,k,m,th=S1(x); f1=chi(x)*p; f2=chi(x)*np.sin(-th)  # <1,nu>=Re(iT)=-sin th
    f3=F3(x); ps,h2=PSI(x),HH2(x); c=chi(x); fs=[f1,f2,f3]; fs=[f/np.sqrt((R*f*f).sum()) for f in fs]
    def G(v):
        la,de,al=v; u=chart(C,la,de,x)[1]; wt=c*(u-al*ps-al**2*h2); return np.array([(R*wt*f).sum() for f in fs])
    v=np.array([1.,D0*-1*-1 if False else -D0*-1,0.]); v=np.array([1.,-D0,0.])  # S1 tip at (D0 signed), so de=-la*D0
    v[1]=-D0
    for it in range(12):
        g=G(v); J=np.array([(G(v+e)-G(v-e))/(2e-5) for e in np.eye(3)*1e-5]).T; d=np.linalg.solve(J,-g); v=v+d
        if abs(d).max()<1e-14: break
    return v,abs(G(v)).max(),abs(d).max()
def analyse(fn,F3,verbose=True):
    C=Curve(fn); v,res,dl=solve_frame(C,F3); la,de,al=v; out=dict(file=fn.split('/')[-1],t=[float(a) for a in C.t],k_tip=K0/C.s0,lam=la*C.s0,xi=C.xt+de*C.s0,xi_minus_tip_over_lam=de/la,alpha=al,res=res,lam_ktip=la*K0,length_half=float(C.l),x_tip=float(C.xt),x_far=float(C.xf),k_far=float(C.S.end(C.c,1)[0]))
    # Lambda
    x,w=gl(np.r_[np.arange(0,29,0.5),29,29.5,30,30.5,31,29-STIP,31.5,32,32.5,33,33.5,34,32-STIP],12) if False else gl(np.unique(np.r_[np.arange(0,34.1,0.5),29-STIP,32-STIP]),12)
    x,w=x[x<32-STIP],w[x<32-STIP]
    s,u,u1,u2,u3=chart(C,la,de,x); w0=u-al*PSI(x)-al**2*HH2(x); w1=u1-al*PSI(x,1)-al**2*HH2(x,1); w2=u2-al*PSI(x,2)-al**2*HH2(x,2)
    t=np.clip((32-(x+STIP))/3,0,1); c0=sm7(t); c1=-140*t**3*(1-t)**3/3; c2=420*t**2*(1-t)**2*(1-2*t)/9; R=rho(x)*w
    A2=(R*(c0*w0)**2).sum(); B2=(R*(c0*w2+2*c1*w1+c2*w0)**2).sum(); E=A2+1e-5*B2
    x,w=gl(np.unique(np.r_[np.arange(10.25,60.01,0.5),16.25,57,60,30.25,38.25]),12); s,u,u1,u2,u3=chart(C,la,de,x); W=np.exp(-psiW(x))*w
    g=[ [u1,u2,u3][j]-al*PSI(x,j+1)-al**2*HH2(x,j+1) for j in range(3)]
    ta=np.clip((x-10.25)/6,0,1); tb=np.clip((60-x)/3,0,1); d0=lambda t:140*t**3*(1-t)**3; d1=lambda t:420*t**2*(1-t)**2*(1-2*t)
    z0=sm7(ta)*sm7(tb); z1=d0(ta)/6*sm7(tb)-sm7(ta)*d0(tb)/3; z2=d1(ta)/36*sm7(tb)-2*d0(ta)*d0(tb)/18+sm7(ta)*d1(tb)/9
    V0=(W*(z0*g[0])**2).sum(); V2=(W*(z0*g[2]+2*z1*g[1]+z2*g[0])**2).sum(); EI=V0+3e-5*V2; Lam=E+0.08*EI
    out.update(A=math.sqrt(A2),B=math.sqrt(B2),V0=math.sqrt(V0),V2=math.sqrt(V2),sqrtLambda=math.sqrt(Lam))
    x=np.linspace(0,60,1201); s,u,u1,_,_=chart(C,la,de,x); out['GS_ku']=float(abs(S1(x)[2]*u).max()); out['GS_du']=float(abs(u1).max())
    if out['k_tip']<9000: return out   # ray range 700 lambda not inside the arm graph
    # ray slope f(y)
    def ray(y):
        s=(y-0.)*la+2.25*la
        for _ in range(50):
            zc,th,kc=C.at(s); yy=((zc-de)/la*np.exp(-1j*THI)).real; ds=(y-yy)*la/np.cos(th-THI); s=s+ds
            if abs(ds).max()<1e-13*abs(s).max(): break
        zc,th,kc=C.at(s); g=th-THI; f=np.tan(g); sec=1/np.cos(g); K=[kc*la]+[C.kd(s,j)*la**(j+1) for j in (1,2)]
        # y-derivs: dg/dy=K sec ; f'=sec^2 g' = K sec^3
        gy=K[0]*sec; Ky=K[1]*sec; f1=K[0]*sec**3; f2=Ky*sec**3+3*K[0]*sec**3*f*gy
        Kyy=K[2]*sec**2+K[1]*sec*f*gy; gyy=Ky*sec+K[0]*sec*f*gy
        f3=Kyy*sec**3+6*Ky*sec**3*f*gy+9*K[0]*sec**3*f**2*gy**2+3*K[0]*sec**5*gy**2+3*K[0]*sec**3*f*gyy
        return s,f,y*f1,y*f1+y*y*f2,y*f1+3*y*y*f2+y**3*f3
    pw=1.0246; U=lambda y,j:1.3056*al*y**pw*pw**j
    def shell(a,b,js):
        n=max(4,int(math.log(b/a)/0.05)); L,w=gl(np.linspace(math.log(a),math.log(b),n+1),10); y=np.exp(L); r=ray(y)
        return [float((w*28/y*(r[1+j]-U(y,j))**2).sum()) for j in js]
    out['H2']=shell(14,60,range(3)); out['H2f']=shell(60,700,range(3))
    yw=np.exp(np.linspace(math.log(50),math.log(253.125),25)); T=np.array([shell(a,1.5*a,range(4)) for a in yw]); out['H3max']=T.max(0).tolist(); out['H3arg']=yw[T.argmax(0)].tolist()
    ys=np.array([14.,20,30,40,60,100,200,300,380,490,700]); r=ray(ys); out['slope']={('%g'%y):float(f) for y,f in zip(ys,r[1])}; out['slope_minus_U']={('%g'%y):float(f-U(y,0)) for y,f in zip(ys,r[1])}
    yy=np.linspace(14,700,3000); r=ray(yy); out['max_abs_slope_14_700']=float(abs(r[1]).max()); out['max_angle_dev']=float(abs(np.arctan(r[1])).max())
    # Lemma O members (tangent frame at centre), graph jets by arclength formulas
    def member(sc,Lr,X):
        zc,thc,_=C.at(np.array([sc])); L=Lr*la; hh=[]; 
        xs=np.linspace(-X,X,401); s=sc+xs*L
        for _ in range(60):
            zz,th,kc=C.at(np.clip(s,0,C.sb[-1])); xx=((zz-zc)*np.exp(-1j*thc)).real/L; ds=(xs-xx)*L/np.maximum(np.cos(th-thc),.3); s=s+ds
            if abs(ds).max()<1e-13*abs(s).max(): break
        if s.min()<0 or s.max()>C.sb[-1]: return None
        zz,th,kc=C.at(s); g=th-thc; sec=1/np.cos(g); f=np.tan(g); K=[kc*L,C.kd(s,1)*L**2,C.kd(s,2)*L**3]
        h2=K[0]*sec**3; h3=K[1]*sec**4+3*K[0]**2*sec**4*f*1.
        h3=K[1]*sec**4+3*K[0]*sec**3*f*(K[0]*sec)
        Kx=K[1]*sec; gx=K[0]*sec; Kxx=K[2]*sec**2+K[1]*sec*f*gx; gxx=Kx*sec+K[0]*sec*f*gx
        h4=Kxx*sec**3+6*Kx*sec**3*f*gx+9*K[0]*sec**3*f**2*gx**2+3*K[0]*sec**5*gx**2+3*K[0]*sec**3*f*gxx
        dx=xs[1]-xs[0]; I3=(h3**2).sum()*dx
        h5=np.gradient(h4,xs); return [abs(f).max(),abs(h2).max(),abs(h3).max(),abs(h4).max(),math.sqrt(I3),(h5**2).sum()*dx]
    cs=ray(np.linspace(300,380,17))[0]; M=np.array([member(a,50,3.) for a in cs]); out['O_cone[slope,h2,h3,h4,L2h3,Inth5sq]']=M.max(0).tolist()
    s490=ray(np.array([490.]))[0][0]; sf=np.geomspace(s490,C.sb[-1]-240*la,120); M=[member(a,113,2.) for a in sf]; ok=[m is not None for m in M]; out['O_far']=np.array([m for m in M if m]).max(0).tolist(); out['O_far_ok']=[sum(ok),len(ok)]
    # total |k| max location etc
    return out
if __name__=='__main__':
    F3=f3fun(); print('own spectrum',_L['ev'])
    S=_L['S']; from scipy.interpolate import BSpline
    b=BSpline(S.kn,S.full(_L['u']),S.p); x=np.linspace(0,30,61); r=b(x)/PSI(x); print('own psi3 / Lean psi3: ratio spread over [0,30]',r.max()/r.min()-1 if r.min()>0 else (r.min(),r.max()))
    y=np.array([0.,1,2,3,5,10,20,28]); c=(b(y)@PSI(y))/(PSI(y)@PSI(y)); c=b(28.)/PSI(np.array([28.]))[0]; print('abs diff own-Lean psi3',abs(b(x)/c-PSI(x)).max())
    R=[]
    for fn in sys.argv[1:]:
        o=analyse(SCR+fn,F3); R.append(o); print(json.dumps(o,indent=1),flush=True)
    json.dump(R,open('out/frame_%s.json'%sys.argv[1].split('_')[0],'w'),indent=1)
