"""Own float evaluation of Redux2.E0TNum / E0NNum / GabNum from the Lean text (TcC0..2, cdrF, com* parsed from E02S/E0TDefs.lean)."""
from lib import *
import sys
sqrtc=lambda z:np.sqrt(z+0j) if np.iscomplexobj(z) else np.sqrt(z)
t=rd('E02S/E0TDefs.lean'); FN={}
for m in re.finditer(r'def (TcC\d|cdrF|com\w+) \(([^:]*?) : ℝ\) : ℝ :=\n  (.*)\n',t):
    FN[m[1]]=eval('lambda %s: %s'%(','.join(m[2].split()),re.sub(r'\((-?[\d./ ]+) : ℝ\)',r'(\1)',m[3]).replace('^','**').replace('Real.sqrt','sqrtc').replace('Real.','np.')))
print(sorted(FN)); lc={m[1]:float(m[2]) for m in re.finditer(r'^  (\w+) := (-?[\d.e+-]+)',rd('E02S/Const.lean').split('def e02C')[1],re.M)}
def rep(n,v,l): print('%-16s val %.9g lit %.9g ratio-1 %+.2e %s'%(n,v,l,v/l-1,'***' if v>l else ''))
def dphi_d(x,d):  # derivatives of dphi
    w=np.exp(2j*np.pi*(np.arange(24)+.5)/24); r=.3; z=x[:,None]+r*w; return ((z/3*(1+z*z)**(-1/3))*w**-d).mean(1).real*fa(d)/r**d
class Ctx:
    def __init__(s,x,strip=False):
        s.x=x; s.k,s.m,s.p,s.q=km(x); s.P=[psi3(x,d) for d in range(3)]; s.H=[h2(x,d) for d in range(3)]; s.f1=dphi(x); s.f2=dphi_d(x,1)
        c=[chi(x,d) for d in range(3)]; s.X=(c[0]**2,2*c[0]*c[1],2*c[1]**2+2*c[0]*c[2]) if strip else (1.,0.,0.)
    def u(s,a,j): return a*s.P[j]+a*a*s.H[j]
    def Tc(s,U,W): a=(s.f1,s.f2,s.k,s.m,s.p,*s.X,*U); return FN['TcC0'](*a)*W[0]+FN['TcC1'](*a)*W[1]+FN['TcC2'](*a)*W[2]
    def tco(s,U,i,j):
        W=[float(j==z) for z in range(3)]; return tay(lambda e:s.Tc([U[z]+(e if z==i else 0) for z in range(3)],W),1,.02,12)[1]
    def ac(s,b,i,j):
        # complex-step-safe: derivative in U_i at complex b -> use complex Taylor
        N=12; w=[np.exp(2j*np.pi*(z+.5)/N) for z in range(N)]; r=.02; U=[s.u(b,z) for z in range(3)]; W=[float(j==z) for z in range(3)]
        D=lambda U:sum(s.Tc([U[z]+(r*v if z==i else 0) for z in range(3)],W)/v for v in w)/N/r
        return D(U)-D([0*s.x,0*s.x,0*s.x])
    def cdr(s,b): return FN['cdrF'](s.f1,s.k,s.m,s.p,s.q,s.X[0],s.X[1],s.u(b,0),s.u(b,1))
def dd(f,n,c,N=8,r=5e-3): w=[np.exp(2j*np.pi*(z+.5)/N) for z in range(N)]; return (sum(f(c+r*v)*v**-n for v in w)/N).real*fa(n)/r**n
what=sys.argv[1]
if what=='alin':
    x=np.linspace(0,xC0,3001); C=Ctx(x); M=lc['ALIN_sq']; bs=np.linspace(-1e-3,1e-3,5); w=0
    for b in bs:
        d={(i,j):dd(lambda z:C.ac(z,i,j),1,b) for i in(0,1) for j in(0,1)}; rep('ALIN diag00',abs(d[0,0]).max(),M); rep('ALIN diag11',abs(d[1,1]).max(),M)
        e=(d[0,1]+d[1,0])/2; ev=np.maximum(abs((d[0,0]+d[1,1])/2+np.sqrt((d[0,0]-d[1,1])**2/4+e*e)),abs((d[0,0]+d[1,1])/2-np.sqrt((d[0,0]-d[1,1])**2/4+e*e))); rep('ALIN det (specrad)',ev.max(),M)
    for n,f in(('ALIN_AB',lambda z:C.ac(z,0,2)+C.ac(z,2,0)),('ALIN_W1B',lambda z:C.ac(z,1,2)+C.ac(z,2,1)),('ALIN_BB',lambda z:C.ac(z,2,2))):
        d1=dd(f,1,0.); v=max(abs(d1+a/2*dd(f,2,b)).max() for a in(-1e-3,1e-3) for b in bs); rep(n,v,lc[n])
    rep('C_DR_CORE',max(abs(dd(C.cdr,1,b)).max() for b in np.linspace(-2.5e-4,2.5e-4,3)),lc['C_DR_CORE'])
    C=Ctx(np.linspace(xC0,xC1,2001),True); a=C.ac; bs=np.linspace(-2.5e-4,2.5e-4,3); mx=lambda f:max(abs(dd(f,1,b)).max() for b in bs)
    rep('M00+',mx(lambda z:a(z,0,0)+C.cdr(z)),lc['M_STRIP_00']); rep('M00-',mx(lambda z:a(z,0,0)-C.cdr(z)),lc['M_STRIP_00'])
    for i,j in((0,1),(0,2),(1,1),(1,2),(2,2)): rep('M%d%d'%(i,j),mx(lambda z:a(z,i,j)+(a(z,j,i) if i!=j else 0)),lc['M_STRIP_%d%d'%(i,j)])
if what=='drift':
    x=np.linspace(0,xC1,40001); k,m,p,q=km(x); U=[2.5e-4*abs(psi3(x,d))+2.5e-4**2*abs(h2(x,d)) for d in(0,1)]; al=1-abs(k)*(U[0]+.02); print('AG_MIN min %.9g lit %.9g diff %.3g'%(al.min(),lc['AG_MIN'],al.min()-lc['AG_MIN'])); q=abs(q);k=abs(k)
    for n,f in(('CD1',q*k/4/al**2),('CD0',q*U[1]*k*k/4/al**3),('CA1',q/al),('CA0',q*U[1]*k/al**2),('CB0',U[1]*k/al**2)): rep(n,f.max(),lc[n])
    x,w=gl(xC0,xC1,200); r=rho(x);W=wW(x); rep('IR',(w*r).sum(),lc['IR']); rep('IRW^2',(w*r*r/W).sum(),lc['IRW']**2)
    g=np.linspace(xC0,xC1,4001); R=rho(g)/wW(g); rep('RW',R.max(),lc['RW']); rep('SRW',np.sqrt(R).max(),lc['SRW'])
    com=lambda n,x:FN[n](*[chi(x,d) for d in range(5)],*[dphi_d(x,d) for d in range(4)],*km(x))
    rep('SB',(np.maximum(com('comB',g),0)*R).max(),lc['SB']); A=np.maximum(com('comA',x),0)*r; rep('IA',(w*A).sum(),lc['IA'])
    y=np.linspace(16.25,xC1,200001); iW=1/wW(y); Ph=np.concatenate([[0],np.cumsum((iW[1:]+iW[:-1])/2*np.diff(y))]); rep('SA',2*(w*A*np.interp(x,y,Ph)).sum(),lc['SA'])
    for n,c in(('DS0','comCoef3'),('DS1','comCoef2'),('DS2','comCoef1'),('DS3','comCoef0')): rep(n,(abs(com(c,g))*np.sqrt(R)).max(),lc[n])
    x,w=gl(0,xC1,600,BR+[xC0]); r=rho(x)*w; c=chi(x); k,m,p,q=km(x); ct=np.cos(theta(x)); P0,P1,H0,H1=psi3(x,0),psi3(x,1),h2(x,0),h2(x,1); gA=c*(P0-q*P1); gB=c*P1*ct
    rep('GAB aa',(r*gA*gA).sum(),63.769); rep('GAB bb',(r*gB*gB).sum(),1.275); rep('GAB ab',abs((r*gA*gB).sum()),6.59); rep('NH2R',((r*(c*H0)**2).sum())**.5,lc['NH2R'])
    for a in(-2.5e-4,0,2.5e-4):
        Q=H1+k*(P0+a*H0)*(P1+a*H1)/(1-k*(a*P0+a*a*H0)); rep('RA2 a=%g'%a,(r*(c*(-H0+q*Q))**2).sum()**.5,lc['RA2']); rep('RB2',(r*(c*ct*Q)**2).sum()**.5,lc['RB2'])
if what=='cf':
    LIT={}
    for a in re.findall(r'\| (\d), (\d), (\d), (\d) => (\S+)',rd('Redux2/CfTable.lean')): LIT[tuple(map(int,a[:4]))]=float(a[4])
    lo=[0,1,2,4,8,12,16.25]; hi=[1,2,4,8,12,16.25,xC0]; worst={}; N=10; r=.03; z=[np.exp(2j*np.pi*(s+.5)/N) for s in range(N)]; miss=set()
    for Q in range(7):
        C=Ctx(np.linspace(lo[Q],hi[Q],81))
        for al in(-1e-3,0,1e-3):
            U=[C.u(al,j) for j in range(3)]
            for y in((0,0),(.01,.01),(.01,-.01),(-.01,.01),(-.01,-.01),(0,.01),(.01,0),(0,-.01),(-.01,0)):
                T=np.zeros((3,5,5,len(C.x)))  # Taylor coefs in h2 (l), h0,h1 at y
                for a in z:
                    for b in z:
                        h0,h1_=y[0]+r*a,y[1]+r*b; f=lambda h:C.Tc([U[0]+h0,U[1]+h1_,U[2]+h],[h0,h1_,h]); f0,f1,fm=f(0.),f(1.),f(-1.); g=(f0,(f1-fm)/2,(f1+fm)/2-f0)
                        for l in range(3):
                            for i in range(5):
                                for j in range(5-i): T[l,i,j]+=(g[l]*a**-i*b**-j).real/N**2/r**(i+j)
                if y==(0,0): T0_=T
                for l in range(3):
                    for i in range(4):
                        for j in range(4-i):
                            if i+j+l<3: continue
                            v=abs(T0_[l,i,j])
                            if i+j==3: v=v+((i+1)*abs(T[l,i+1,j])+(j+1)*abs(T[l,i,j+1]))/400
                            elif y!=(0,0): continue
                            key=(Q,i,j,l); L_=LIT.get(key,0.); v=float(v.max())
                            if key not in LIT: miss.add((key,v)) if v>1e-9 else None
                            else: worst[key]=max(worst.get(key,0),v/L_)
    print('literals',len(LIT),'evaluated',len(worst),'nonzero coefficients without literal',sorted(miss)[:5]); s=sorted(worst.items(),key=lambda t:-t[1]); print('largest ratios',s[:8]); print('smallest',s[-3:])
if what=='c3s':
    C=Ctx(np.linspace(xC0,xC1,61),True); N=8; r=.05; z=[np.exp(2j*np.pi*(s+.5)/N) for s in range(N)]; best={}
    for al in(-2.5e-4,0,2.5e-4):
        U=[C.u(al,j) for j in range(3)]
        for y in np.array(np.meshgrid(*[[-.02,0,.02]]*3)).reshape(3,-1).T:
            T=np.zeros((4,4,4,len(C.x)))
            for a in z:
                for b in z:
                    h0,h1_=y[0]+r*a,y[1]+r*b; f=lambda h:C.Tc([U[0]+h0,U[1]+h1_,U[2]+h],[h0,h1_,h]); d=[f(y[2]+e) for e in(0.,1.,-1.)]; g=(d[0],(d[1]-d[2])/2,(d[1]+d[2])/2-d[0])
                    for l in range(3):
                        for i in range(4-l):
                            T[i,3-l-i,l]+=(g[l]*a**-i*b**-(3-l-i)).real/N**2/r**(3-l)
            for i in range(4):
                for j in range(4-i): best[i,j,3-i-j]=max(best.get((i,j,3-i-j),0),abs(T[i,j,3-i-j]).max())
    for k_,v in best.items():
        n='C3S_%d%d%d'%k_; (rep(n,v,lc[n]) if n in lc else print(n,'no literal, val',v))
