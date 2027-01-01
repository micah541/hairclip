"""Own float model of S1 (from the polynomials in S1Ex/Data*.lean), psi3C/h2C (SDDef/*.lean), cutoffs/weights (DefsCutoff.lean), Fgr (GraphOpDefs.lean)."""
import re,ast,numpy as np
from math import factorial as fa
from fractions import Fraction as Fr
L='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/'; rd=lambda f:open(L+f,encoding='utf8').read()
Sx=3375/128; B=2**150
T0=int(re.search(r'def T0 : Int := (-?\d+)',rd('S1Fine/Data.lean'))[1]); stip=Sx-(229+T0/2**80)/8
xC0,xC1=29-stip,32-stip
def pieces(tag):
    P=[]
    for i in range(4):
        t=rd('S1Ex/Data%s%d.lean'%(tag,i))
        for m in re.finditer(r'def p%s(\d+) : Piece :=\s*\(⟨(.*?)⟩'%tag,t,re.S):
            a=ast.literal_eval('['+m[2]+']'); assert int(m[1])==len(P); P.append(a)
    return P
PM,PP=pieces('M'),pieces('P')
POL=[[np.array([float(Fr((A[j][i] if i<len(A[j]) else 0)+(C[j][i] if i<len(C[j]) else 0),2*B)) for i in range(max(len(A[j]),len(C[j])))]) for j in range(4)] for A,C in zip(PM,PP)]
def km(x):
    """k,m,p,q at x>=0 (array)."""
    x=np.atleast_1d(np.asarray(x,float)); s=x+stip; out=np.zeros((4,len(x))); n=np.clip(np.floor((Sx-s)*4).astype(int),0,len(POL)-1); ta=8*(Sx-s)-(2*n+1)
    for i in np.unique(n):
        I=(n==i)&(s<=Sx)
        for j in range(4): out[j,I]=np.polyval(POL[i][j][::-1],ta[I])
    T=s>Sx
    if T.any():   # decaying tail (WKB factor; only the size matters)
        k0,m0,p0=[np.polyval(POL[0][j][::-1],-1.) for j in range(3)]; f=np.exp(-3*(s[T]/4)**(4/3)+3*(Sx/4)**(4/3)); out[0,T]=k0*f; out[1,T]=m0*f; out[2,T]=p0*f; out[3,T]=s[T]
    return out
def th():  # tangent angle by exact integration of k polynomials, from the tip: theta(0)=-pi/2
    K=[np.polyint(P[0][::-1])/8 for P in POL]; tot=[np.polyval(K[i],1.)-np.polyval(K[i],-1.) for i in range(len(K))]
    nl=int(np.floor((Sx-stip)*4)); 
    def f(x):
        x=np.atleast_1d(np.asarray(x,float)); s=x+stip; n=np.clip(np.floor((Sx-s)*4).astype(int),0,nl); r=np.zeros(len(x)); tt=8*(Sx-stip)-(2*nl+1)
        for i in np.unique(n):
            I=n==i; ta=np.maximum(8*(Sx-s[I])-(2*i+1),-1.); v=-np.polyval(K[i],ta)  # int_{sigma}^{right end reversed}
            if i==nl: r[I]=np.polyval(K[i],tt)+v
            else: r[I]=np.polyval(K[nl],tt)-np.polyval(K[nl],-1.)+sum(tot[i+1:nl])+np.polyval(K[i],1.)+v
        return -np.pi/2+r
    return f
theta=th()
# ---- slow functions
sd=rd('SDDef/Data.lean')
def num(t): a=re.findall(r'(-?\d+)(?: / (\d+))? : ℝ',t); return [int(p)/int(q or 1) for p,q in a]
def block(n): t=sd[sd.index('def '+n):]; t=t[t.index('['):]; t=t[:t.index('\n\n')]; return [num(l) for l in t.split('\n') if ':' in l]
def sc(n): return num(re.search(r'def '+n+r' : ℝ := (.*)',sd)[1])[0]
LAMT=sc('slowLAMT'); BR=[float(Fr(z.strip())) if not '.' in z else float(z) for z in re.search(r'def slowBreaksPos : List ℝ :=\s*\[(.*?)\]',rd(__import__('subprocess').check_output(['grep','-rl','def slowBreaksPos',L+'U1']).decode().split()[0][len(L):]),re.S)[1].split(',')]
bas=rd('SDDef/Basis.lean'); iL=bas.index('def phiL'); iR=bas.index('def phiR')
def hb(t): M=np.zeros((5,10)); [M.__setitem__((int(a),int(b)),float(Fr(c.strip('()').replace(' ','')))) for a,b,c in re.findall(r'\| (\d), (\d) => (\(?-?[\d/ ]+\)?)',t)]; return M
HL=hb(bas[iL:iR]); HR=hb(bas[iR:iR+1500] if bas.find('theorem',iR)<0 else bas[iR:bas.index('theorem',iR)])
def AJ(A):
    a=[1.]; 
    for j in range(3): u=A-4*(j+1.); a.append(a[-1]*(u+4)*(u+3)*(u+2)*(u+1)/(j+1))
    return a
class Slow:
    def __init__(s,n,lam): 
        s.c=block(n+'CoefL'); s.S,s.X,s.C1,s.C2=[sc(n+z) for z in('STIP','XC','C1','C2')]; s.A=1-4*lam; s.a=AJ(s.A); N=20; assert len(s.c)==20 and len(BR)==21
        s.raw=[]
        for e in range(N):
            a,b=BR[e],BR[e+1]; p=np.polynomial.chebyshev.Chebyshev(s.c[e][:15]); h=np.poly1d([1.])
            s.raw.append([p.deriv(d) if d else p for d in range(7)])
        J=lambda e,x,d:s.raw[e][d](1-2/(BR[e+1]-BR[e])*(x-BR[e]))*(-2/(BR[e+1]-BR[e]))**d
        s.J=J; s.cc=[]
        E=[s.ext(np.array([BR[N]]),d)[0] for d in range(5)]
        for e in range(N):
            l=BR[e+1]-BR[e]
            H=[(-J(0,0.,d) if d in(1,3) else 0.) if e==0 else J(e-1,BR[e],d)-J(e,BR[e],d) for d in range(5)]; G=[E[d]-J(e,BR[N],d) if e==N-1 else 0. for d in range(5)]
            s.cc.append(sum(H[d]*l**d*HL[d]+G[d]*l**d*HR[d] for d in range(5)))
    def g(s,z):
        y=z+s.S; return s.C1*sum(s.a[j]*y**(s.A-4*j) for j in range(4))+s.C2*np.exp(-3*(y/4)**(4/3)+3*((s.X+s.S)/4)**(4/3))
    def ext(s,x,d,r=3.,n=48):
        w=np.exp(2j*np.pi*(np.arange(n)+.5)/n); v=s.g(x[:,None]+r*w); return (v*w**-d).mean(1).real*fa(d)/r**d
    def __call__(s,x,d):   # d-th derivative, x>=0 (right value at break points)
        x=np.atleast_1d(np.asarray(x,float)); r=np.empty(len(x)); e=np.clip(np.searchsorted(BR,x,side='right')-1,0,20)
        for i in np.unique(e):
            I=e==i
            if i==20: r[I]=s.ext(x[I],d); continue
            l=BR[i+1]-BR[i]; h=(x[I]-BR[i])/l; c=s.cc[i]; r[I]=s.J(i,x[I],d)+sum(c[m]*fa(m)/fa(m-d)*h**(m-d) for m in range(d,10))/l**d
        return r
psi3=Slow('psi',LAMT); h2=Slow('h2',2*LAMT)
# ---- weights
S7=np.poly1d([-20,70,-84,35,0,0,0,0.])
def s7(t,d=0): t=np.asarray(t,float); return np.where(t<0,0.,np.where(t>1,1. if d==0 else 0.,np.polyval(S7.deriv(d) if d else S7,np.clip(t,0,1))))
def zeta(x): return s7((x-10.25)/6)*s7((60-x)/3)
def chi(x,d=0): return s7((32-(x+stip))/3,d)*(-1/3)**d
phi=lambda x:(1+x*x)**(2/3)/4; rho=lambda x:np.exp(-phi(x)); dphi=lambda x:x/3*(1+x*x)**(-1/3)
def _psi():
    g=np.linspace(30.25,38.25,4001); bl=s7((g-30.25)/8); f=(1-bl)*(4*g/(1+g*g))+bl*dphi(g); from_=np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2*np.diff(g))]); b=2*np.log(1+30.25**2)
    return lambda x:np.where(x<=30.25,2*np.log(1+x*x),np.where(x>=38.25,b+from_[-1]+phi(x)-phi(38.25),b+np.interp(x,g,from_)))
psiW=_psi(); wW=lambda x:np.exp(-psiW(np.asarray(x,float)))
# ---- graph operator, generated from the Lean text
go=rd('GraphOpDefs.lean'); C={}
for m in re.finditer(r'def (c\d\d\d) \(Ji al k m p q u0 u1 : ℝ\) : ℝ :=\n  (.*)\n',go): C[m[1]]=compile(m[2].replace('^','**'),m[1],'eval')
assert len(C)==7
def cof(n,k,m,p,q,u0,u1):
    al=1-k*u0; Ji=(al*al+u1*u1)**-.5; return eval(C[n],dict(Ji=Ji,al=al,k=k,m=m,p=p,q=q,u0=u0,u1=u1))
def Fgr(k,m,p,q,u0,u1,u2,u3,u4):
    c=lambda n:cof(n,k,m,p,q,u0,u1); return c('c000')+c('c100')*u2+c('c010')*u3+c('c001')*u4+c('c110')*u2*u3+c('c200')*u2**2+c('c300')*u2**3+(p+u0-u1*q/(1-k*u0))/4
def tay(f,n,r,N=16,c=0.):
    """Taylor coefficients 0..n of f about c (f takes complex scalar)"""
    w=[np.exp(2j*np.pi*(j+.5)/N) for j in range(N)]; v=[f(c+r*z) for z in w]; return [sum(v[j]*w[j]**-i for j in range(N)).real/N/r**i for i in range(n+1)]
def gl(a,b,n,brk=()):
    """Gauss-Legendre composite nodes/weights, split at break points"""
    E=sorted({a,b,*[z for z in brk if a<z<b]}); X=[];W=[]; t,w=np.polynomial.legendre.leggauss(8)
    for u,v in zip(E[:-1],E[1:]):
        m=max(1,int(np.ceil((v-u)/(b-a)*n))); g=np.linspace(u,v,m+1); h=np.diff(g)/2; X.append((g[:-1,None]+h[:,None]*(t+1)).ravel()); W.append((h[:,None]*w).ravel())
    return np.concatenate(X),np.concatenate(W)
