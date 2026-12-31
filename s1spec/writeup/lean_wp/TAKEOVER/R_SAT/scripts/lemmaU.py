"""Literal float evaluation of QLinkLR / QLinkOuter / NumUHair sweeps on dense grids INCLUDING the ends and huge values of the unbounded parameters. [sampled, own code]"""
import re,numpy as np,math
from math import log,exp,factorial,comb
np.seterr(all='ignore')
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/LemmaU/'
rd=lambda f:open(L+f,encoding='utf8').read()
lit={m[1]:float(m[2]) for m in re.finditer(r'^  (\w+) := (\d\S*)$',rd('QHLink.lean')[rd('QHLink.lean').index('def QHair :'):],re.M)}
q=rd('QLinkOuter.lean'); q=q[q.index('def QoHair'):]; lito={m[1]:float(m[2]) for m in re.finditer(r'^  (\w+) := (\d\S+)$',q,re.M)}
comps={}
for f in('NumUHairComps.lean','NumUOuter.lean'):
    for m in re.finditer(r'def comps_(\w+) : UComps := \[(.*?)\]',rd(f)): comps[m[1]]=[(int(a),float(b)) for a,b in re.findall(r'\((\d+), ([^)]+)\)',m[2])]
Yn=[4.57092e2,3.5694e2,1.32022e3]
N=4 # jets 0..3 (Taylor coefs)
def mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(N)]
def ex(a):
    r=[np.exp(a[0])]
    for k in range(1,N): r.append(sum(i*a[i]*r[k-i] for i in range(1,k+1))/k)
    return r
def inv(a):
    r=[1/a[0]]
    for k in range(1,N): r.append(-sum(a[i]*r[k-i] for i in range(1,k+1))/a[0])
    return r
def lin(v,c=1.0): v=np.asarray(v,float); return [v,np.full_like(v,c),0*v,0*v]
def sc(a,c): return [c*x for x in a]
def ad(a,b): return [x+y for x,y in zip(a,b)]
def cst(c,v): return [np.full_like(v,c)]+[0*v]*3
ell1=log(1.5)
# WU scaled to avoid overflow: WU=e^{4(s+.3)}/(1+e^{4(s+.3)}+e^{4(2s-l1)}) for s<0 ; other for s>=0
def WU(sig):  # jets
    a=sc(sig,-4.0); a=[a[0]-1.2]+a[1:]; b=sc(sig,4.0); b=[b[0]-4*ell1-1.2]+b[1:]
    m=np.maximum(np.maximum(a[0],b[0]),0); A=ex([a[0]-m]+a[1:]); B=ex([b[0]-m]+b[1:])
    den=[A[0]+B[0]+np.exp(-m)]+[A[k]+B[k] for k in range(1,N)]
    return inv(den),-m   # value = inv * e^{-m}
def DU(s,g=361147.):
    e=sc(ex(sc(s,-4.0)),g); return [1+e[0]]+e[1:]
def phi(s): return ex(sc(ex(sc(s,-1.0)),1e-3))
D=lambda a,k: a[k]*factorial(k)
def Th(sig,s,g=361147.,ph=True):
    w,m=WU(sig); r=mul(w,DU(s,g)); return mul(r,phi(s)) if ph else r
res=[]
def rep(n,v,l,loc=''): v=float(np.nanmax(v)); res.append((v/l if l else 0,n,v,l,loc))
big=np.concatenate([np.linspace(0,30,3001),[50,100,300,1e3,1e5]])
# WtDom
s0=log(28)+np.concatenate([np.linspace(0,12,2401),[20,50,100,1e3]]); r0=log(56)+np.concatenate([np.linspace(0,12,1201),[20,50,100,1e3]])
S,R=np.meshgrid(s0,r0); S=S.ravel();R=R.ravel(); s=lin(S); sig=lin(S-R)
a=Th(sig,s,ph=False); rep('Gamma1_Theta',abs(a[1]/a[0]),lit['Gamma1_Theta'])
t=Th(sig,s)
for k in(1,2,3): rep('G%d_Theta_phi'%k,abs(D(t,k)/t[0]),lit['G%d_Theta_phi'%k])
xi=mul(ex([0*S]+[-4+0*S,0*S,0*S]),t); rep('kap',abs(xi[1]/xi[0]),lit['kap_Theta_phi']); rep('kap2',np.maximum(0,2*xi[2]/xi[0]),lit['kap2_Theta_phi'])
del S,R,s,sig,a,t,xi
def uSj(t):  # jets of uS(t)
    t2=mul(t,t);t3=mul(t2,t);t4=mul(t3,t);t5=mul(t4,t); return [10*a-15*b+6*c for a,b,c in zip(t3,t4,t5)]
def kern(cut,W,xi,cs,Y,mult=1):
    c2=mul(cut,cut); RP=[D(W,k)/W[0] for k in range(4)]; LL=xi[1]/xi[0]
    v=0
    for m,c in cs: v=v+c*abs(sum(comb(m,l)*D(c2,l)*RP[m-l] for l in range(1,m+1)))
    return mult*(v+Y*abs((2*c2[2]+2*LL*c2[1])/2))
def ceta(cut,xi): LL=xi[1]/xi[0]; return abs(LL*cut[0]*cut[1]+cut[1]**2+cut[0]*2*cut[2])
def loop(side):
    ss=np.linspace(0,1,1601); ws=np.concatenate([np.linspace(0,4,161),[5,8,15,40,200,1e4]])
    if side=='in': gs=[3e5,361147.,4e5,5e5,6.4e5]; vs=[0.]
    else: gs=[3e5,361147.,4.5e5,6e5]; vs=[0,1e-3,.01,.05,.1,.3,1,3,10,100]
    best={}
    for g in gs:
        for v in vs:
            Sg,Wg=np.meshgrid(ss,ws); Sg=Sg.ravel();Wg=Wg.ravel()
            if side=='in':
                S=log(28)+Sg*log(2); s=lin(S); t=[Sg,np.full_like(S,1/log(2)),0*S,0*S]; cut=uSj(t); sig=lin(S-log(56)-Wg); mu=1; pre=''
            else:
                S=log(253)+v+Sg*ell1; s=lin(S); t=[Sg,np.full_like(S,1/ell1),0*S,0*S]; u=uSj(t); cut=[1-u[0]]+[-x for x in u[1:]]; sig=lin(S-log(253)-v+Wg); mu=np.exp(-4*Sg*ell1)
            W=Th(sig,s,g); xi=mul(ex([0*S,-4+0*S,0*S,0*S]),W)
            def up(n,val,l):
                i=int(np.nanargmax(val)); 
                if n not in best or val[i]>best[n][0]: best[n]=(float(val[i]),l,(float(Sg[i]),float(Wg[i]),g,v))
                if np.isnan(val).any(): print('nan',n)
            for n,cs in comps.items():
                o=n.startswith(('Ko','Kzo'))
                if o!=(side=='out'): continue
                j=int(n.split('_')[1][0]) if '_' in n else 0
                Y=Yn[int(n[-1])] if (n in('Kraw_00','Kraw_11','Kraw_22','Ko_00','Ko_11','Ko_22')) else 0
                up(n,kern(cut,W,xi,cs,Y,mu),(lito if o else lit)[n])
            if side=='in':
                up('C_eta',ceta(cut,xi),lit['C_eta'])
                if g==361147.: up('L_max',abs(xi[1]/xi[0]),lit['L_max'])
            else: up('CXI',mu*ceta(cut,xi),lito['CXI'])
    for n,(v,l,loc) in best.items(): res.append((v/l,n,v,l,loc))
loop('in');loop('out')
# scalar functions
wu=lambda x:1/(np.exp(-4*(x+.3))+1+np.exp(4*(x-ell1-.3))); du=lambda s:1+361147*np.exp(-4*s); ph=lambda s:np.exp(1e-3*np.exp(-s))
c2=lambda yc,y:wu(np.log(y/yc))*du(np.log(y))*ph(np.log(y))*y/28
y=np.linspace(28,350,400001); rep('CA_D',c2(56,y),lit['CA_D'])
for n in lit:
    m=re.fullmatch(r'c2_c(\d+)_(\S+)',n)
    if m:
        a=float(m[1]) if m[1]!='16867o100' else 168.67; 
        m2=re.fullmatch(r'c2_c(\d+)(o100)?_(\d+)(o100)?',n); a=float(m2[1])/(100 if m2[2] else 1); b=float(m2[3])/(100 if m2[4] else 1)
        A,Yy=np.meshgrid(np.linspace(a,b,201),np.linspace(28,60,3201)); rep(n,c2(A,Yy),lit[n])
        tot=0
        for k in range(5):
            y0=50*1.5**k; P,Q=np.meshgrid(np.linspace(a,b,201),np.linspace(y0,1.5*y0,1001)); tot+=wu(np.log(Q/P)).max()*(1.5*y0/28)*du(log(y0))*ph(log(y0))
        rep(n.replace('c2','c3',1),tot,lit[n.replace('c2','c3',1)])
from scipy.integrate import quad
rep('int_W_em2s',sum(quad(lambda x:wu(x)*exp(-2*x),a,a+1,epsabs=1e-13)[0] for a in range(-20,20)),lit['int_W_em2s'])
p=1.0246; abar=2.140390000000001e-7
src=open(L+'../SA/Consts.lean',encoding='utf8').read(); bb=float(re.search(r'def betabar : ℝ := (\S+)',src)[1]); DL=re.search(r'def DL : ℝ := (.*)',src)
print('DL',DL and DL[1]); 
try: dl=float(eval(DL[1]))
except Exception: dl=None
if dl is not None:
    Md=bb+dl*1.5e-4+p*abar*1.5e-4; cd=816/625*Md/(p*(.25-abar))
    I=quad(lambda s:wu(s-log(56))*du(s)*ph(s)*exp(2*p*s),log(28),log(350),epsabs=0,epsrel=1e-12,limit=500)[0]
    for j in range(3): rep('Delta_in_%d'%j,p**(2*j)*cd**2*I,lit['Delta_in_%d'%j])
    rep('qD',du(log(350))*ph(log(350))*sum(wu(log(350/56)+i*ell1) for i in range(200))/.73492,lit['qD'])
# coefA,coefB derivs via Cauchy (complex FFT) ; cprime
B=re.search(r'def coefB .*',open(L+'../LemmaO/Defs.lean',encoding='utf8').read())[0]; print(B)
cA=lambda z:1/(1+z*z)**2; cB=lambda z:-3*z/(1+z*z)**3
print('check coefB formula used: -3p/(1+p^2)^3')
th=np.exp(2j*np.pi*np.arange(64)/64); r=.5
for nm,f in(('Fa',cA),('Fb',cB)):
    for M,tag in((.15,'base'),(.11,'ramp')):
        x=np.linspace(-M,M,2001); F=np.array([f(xx+r*th) for xx in x]); 
        for k in range(9):
            if f'{nm}_{k}_{tag}' in lit: rep(f'{nm}_{k}_{tag}',abs((F*th**(-k)).mean(1)/r**k*factorial(k)),lit[f'{nm}_{k}_{tag}'])
# cpF: Taylor series in U around 0 (radius 1), exact algebra on coefs
M=60; a=[0]*M; b=[0]*M
for k in range(0,M,2): a[k]=(-1)**(k//2)*(k//2+1)
for k in range(1,M,2): j=(k-1)//2; b[k]=-3*(-1)**j*comb(j+2,2)
P=[0]*M
for k in range(M):
    if k>=1: P[k]+=a[k-1]*(p*p-p)
    if k>=2: P[k]+=b[k-2]*p*p
def dop(c,P): return [(p*k-c)*P[k] for k in range(M)]
P=dop(2,dop(3,P))
U=np.concatenate([[1e-300,1e-9],np.linspace(1e-4,.1,2000)])
for j in range(3):
    v=abs(sum(P[k]*U**(k-1) for k in range(1,M))); rep('cprime_%d'%j,v,lit['cprime_%d'%j]); P=dop(4,P)
# sweeps
sw=rd('NumUHairSweeps.lean')
def lst(n): t=sw[sw.index('def %s : List'%n):]; t=t[t.index('[')+1:]; return [float(x) for x in t[:t.index(']')].replace('\n',' ').split(',')]
grid=np.array(lst('uGrid')); yy=np.linspace(28,56,2801); ly=np.log(yy)
tU=np.log(yy/28)/log(2); us=lambda t:10*t**3-15*t**4+6*t**5; us1=lambda t:30*t**2-60*t**3+30*t**4
F={'inn':abs(2*us(tU)*us1(tU))/log(2)*du(ly)*ph(ly)*yy/28,'E':(28/yy)**3*du(ly)*ph(ly),'X':du(ly)*ph(ly)*yy/28}
G=3.4276835e5; F['rs']=yy**-4.*np.maximum(0,G*du(ly)-(1-4*abar)*361147)*us(tU)**2*ph(ly)*yy/28
tails={'inn':5.731717e-12,'E':2.983111e-13,'X':4.760586e-12,'rs':3.302128e-15}
print('grid len',len(grid),'monotone',bool((np.diff(grid)>0).all()),'last',grid[-1])
for n,f in F.items():
    G_=np.array(lst('SWlist_'+n)); w=0; assert len(G_)+1==len(grid),n
    for i in range(len(G_)):
        for Y in np.linspace(grid[i],grid[i+1],5): w=max(w,(f*wu(np.log(yy/Y))).max()/G_[i])
    rep('SW_'+n,w,1.0)
    w=max((f*wu(np.log(yy/Y))).max()*(Y/61411.5)**4/tails[n] for Y in list(61411.5*np.exp(np.linspace(0,8,60)))+[1e9,1e15]); rep('ST_'+n,w,1.0)
res.sort(reverse=True); print('n',len(res))
for r in res: print('%.10f %s %.10g %.10g %s'%r)
