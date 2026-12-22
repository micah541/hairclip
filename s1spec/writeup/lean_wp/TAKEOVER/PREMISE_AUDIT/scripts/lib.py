"""Hand transcription of the Lean definitions (Shrinker, DefsCutoff, DefsEnergy, GraphOpDefs, K6/*, EIS/Defs) for independent sampling.
S1 = own shooting (s1prof.pkl).  psi3C/h2C = c4fun PSI/H2 (R_SDDEF: Lean SDDef data = these).  Numbers are arb midpoints at 240 bits (sampling, no enclosure claim)."""
import sys, pickle, os
sys.dont_write_bytecode=True
from flint import arb, arb_series, ctx, fmpq
sys.path.insert(0,'/home/claude/s1spec/step3nl_v4c/agent_int/v3')
import c4fun
ctx.prec=240
HERE=os.path.dirname(os.path.abspath(__file__))
P=pickle.load(open(HERE+'/../s1prof.pkl','rb')); SEG=[[[arb(a) for a in c] for c in s] for s in P['segs']]
A=lambda s: arb(fmpq(*fr(s))) if isinstance(s,str) else arb(s)
from fractions import Fraction
def fr(s):
    f=Fraction(s); return f.numerator,f.denominator
def S_(l,n): 
    ctx.cap=n; return arb_series([arb(a).mid() if isinstance(a,arb) else arb(a) for a in l],n)
def cf(s,i):
    return s[i] if isinstance(s,arb_series) else (arb(s) if i==0 else arb(0))
FACT=[1]
for i in range(1,120): FACT.append(FACT[-1]*i)
def prof(x,n=7):
    """Taylor series (order n) at x of k,m,p,q,th"""
    x=arb(x); i=min(int(float(x)*4),len(SEG)-1); h=x-arb(fmpq(i,4)); out=[]
    # exact re-expansion through the ODE recursions from the point value
    st=[]
    for c in SEG[i]:
        r=arb(0)
        for a in reversed(c): r=r*h+a
        st.append(r.mid())
    k,m,p,q,th=[st[0]],[st[1]],[st[2]],[st[3]],[st[4]]
    for i in range(n-1):
        kq=sum((k[j]*q[i-j] for j in range(i+1)),arb(0)); kp=sum((k[j]*p[i-j] for j in range(i+1)),arb(0)); d=i+1
        k.append(m[i]/d); m.append(p[i]/(4*d)); p.append(-kq/d); q.append((kp+(1 if i==0 else 0))/d); th.append(k[i]/d)
    return [S_(c,n) for c in (k,m,p,q,th)]
STIP=(prof(60,1)[3][0]-60).mid(); XC0=29-STIP; XC1=32-STIP
def X(x,n=7): return S_([arb(x),arb(1)],n)
def rpow(s,a,n):
    return (s.log()*a).exp()
def phi(x,n=7):
    t=X(x,n); return rpow(1+t*t,arb(2)/3,n)/4
def dphi(x,n=7):
    t=X(x,n); return t/3*rpow(1+t*t,-arb(1)/3,n)
def rho(x,n=7): return (-phi(x,n)).exp()
def s7(t): return t**4*(35-84*t+70*t**2-20*t**3)
def sm(t,n):   # clipped smoothstep of a series
    c=float(cf(t,0))
    return S_([0],n) if c<=0 else (S_([1],n) if c>=1 else s7(t))
def zeta(x,n=7): return sm((X(x,n)-arb(41)/4)/6,n)*sm((60-X(x,n))/3,n)
def chi(x,n=7): return sm((32-(X(x,n)+STIP))/3,n)
def dpsi(x,n=7):
    t=X(x,n); b=sm((t-arb(121)/4)/8,n); return (1-b)*(4*t/(1+t*t))+b*dphi(x,n)
GL={}
def gl(n=24):
    if n not in GL: GL[n]=[tuple(z.mid() for z in arb.legendre_p_root(n,i,weight=True)) for i in range(n)]
    return GL[n]
def quad(f,brk,n=24):
    s=arb(0)
    for a,b in zip(brk,brk[1:]):
        a=arb(a);b=arb(b);h=(b-a)/2;c=(a+b)/2
        for z,w in gl(n): s+=w*h*f((c+h*z).mid())
    return s.mid()
_p38=None
def psi0(x):
    global _p38
    x=arb(x); f=float(x)
    if f<=30.25: return 2*(1+x*x).log()
    a=2*(1+(arb(121)/4)**2).log()
    if f<=38.25: return a+quad(lambda t:dpsi(t,1)[0],[arb(121)/4,x],30)
    if _p38 is None: _p38=a+quad(lambda t:dpsi(t,1)[0],[arb(121)/4,arb(153)/4],40)-phi(arb(153)/4,1)[0]
    return _p38+phi(x,1)[0]
def W0(x): return (-psi0(x)).exp().mid()
def W(x,n=7):
    d=dpsi(x,n); l=[-psi0(x)]+[-cf(d,i)/(i+1) for i in range(n-1)]; return S_(l,n).exp()
_c={}
def slow(which,x,n=6):
    key=(which,str(x),n)
    if key in _c: return _c[key]
    F=c4fun.PSI if which=='psi3' else c4fun.H2; x=arb(x)
    if x>=F.M.XC: j=c4fun.ext_jets(F.M,x,n)
    else:
        e=max(i for i,Pq in enumerate(F.pieces) if Pq.a<=x or i==0); j=F.piece_jets(e,x,n)
    j=[v.mid()/FACT[i] for i,v in enumerate(j)]
    if len(_c)>200000:_c.clear()
    _c[key]=j; return j
def psi3(x,n=6): return S_(slow('psi3',x,n),n)
def h2(x,n=6): return S_(slow('h2',x,n),n)
BRK=sorted({float(p.a.mid()) for F in (c4fun.PSI,c4fun.H2) for p in F.pieces}|{28.0,10.25,16.25,26.,30.25,34.25,38.25,57.,60.})
def u0(al,x,n=6): return al*psi3(x,n)+al*al*h2(x,n)
def dj(s,j): return cf(s,j)*FACT[j]
def D(s,n=None):  # derivative series
    l=[cf(s,i)*i for i in range(1,s.prec)]; return S_(l,len(l))
# ---- GraphOpDefs
def sq(z): return z.sqrt() if isinstance(z,(arb,arb_series)) else arb(z).sqrt()
def Fall(k,m,p,q,u0,u1):
    al=1-k*u0; J=1/sq(al**2+u1**2); Ji=J
    c000=-Ji**4*(72*Ji**4*al**4*k**3*u1**2+144*Ji**4*al**4*k**2*m*u0*u1+72*Ji**4*al**4*k*m**2*u0**2+144*Ji**4*al**2*k**3*u1**4+360*Ji**4*al**2*k**2*m*u0*u1**3+288*Ji**4*al**2*k*m**2*u0**2*u1**2+72*Ji**4*al**2*m**3*u0**3*u1+52*Ji**2*al**3*k*m*u1+3*Ji**2*al**3*k*p*u0+28*Ji**2*al**3*m**2*u0-68*Ji**2*al**2*k**3*u1**2-136*Ji**2*al**2*k**2*m*u0*u1-68*Ji**2*al**2*k*m**2*u0**2+132*Ji**2*al*k*m*u1**3+13*Ji**2*al*k*p*u0*u1**2+108*Ji**2*al*m**2*u0*u1**2+10*Ji**2*al*m*p*u0**2*u1-24*Ji**2*k**3*u1**4-60*Ji**2*k**2*m*u0*u1**3-48*Ji**2*k*m**2*u0**2*u1**2-12*Ji**2*m**3*u0**3*u1+al**2*p-32*al*k*m*u1-2*al*k*p*u0-16*al*m**2*u0+8*k**3*u1**2+16*k**2*m*u0*u1+8*k*m**2*u0**2-k*q*u0*u1+4*p*u1**2)/(4*al)
    c001=-Ji**4
    c010=Ji**4*(-4*Ji**2*al**2*k*u1-7*Ji**2*al**2*m*u0+6*Ji**2*k*u1**3+3*Ji**2*m*u0*u1**2-2*k*u1+m*u0)/al
    c100=Ji**4*(72*Ji**4*al**3*k**2*u1**2-72*Ji**4*al**3*m**2*u0**2+288*Ji**4*al*k**2*u1**4+432*Ji**4*al*k*m*u0*u1**3+144*Ji**4*al*m**2*u0**2*u1**2-12*Ji**2*al**3*k**2+4*Ji**2*al**2*m*u1-3*Ji**2*al**2*p*u0-152*Ji**2*al*k**2*u1**2-128*Ji**2*al*k*m*u0*u1+12*Ji**2*al*m**2*u0**2+84*Ji**2*m*u1**3+7*Ji**2*p*u0*u1**2+8*al*k**2-36*m*u1-p*u0)/(4*al)
    c110=10*Ji**6*u1
    c200=-3*Ji**4*(-6*Ji**4*al**2*k*u1**2-12*Ji**4*al**2*m*u0*u1+12*Ji**4*k*u1**4+6*Ji**4*m*u0*u1**3-9*Ji**2*k*u1**2-Ji**2*m*u0*u1+k)/al
    c300=-3*Ji**6*(6*Ji**2*u1**2-1)
    return c000,c100,c010,c001,c110,c200,c300,al
def Fgr(k,m,p,q,u0,u1,u2,u3,u4):
    c0,c1,c2,c3,c4,c5,c6,al=Fall(k,m,p,q,u0,u1)
    return c0+c1*u2+c2*u3+c3*u4+c4*u2*u3+c5*u2**2+c6*u2**3+(p+u0-u1*q/al)/4
def coef9(name):
    def f(k,m,p,q,U0,U1,a2,a3,a4):
        if name=='c':
            Q=(1-k*U0)**2+U1**2; return 1-1/Q**2
        if name=='F': return Fgr(k,m,p,q,U0,U1,a2,a3,a4)
        c=Fall(k,m,p,q,U0,U1)
        return {'d010':lambda:c[2]+c[4]*a2,'d100':lambda:c[1]+2*c[5]*a2+c[4]*a3+3*c[6]*a2**2+k**2,'d200':lambda:c[5]+3*c[6]*a2,'d110':lambda:c[4],'d300':lambda:c[6]}[name]()
    return f
def dirser(F,v,r,n):   # F(v+s r) to order n
    return F(*[S_([a,b],n) for a,b in zip(v,r)])
def cf1(s,i): return cf(s,i)
def vec(x,al,w0,w1):
    k,m,p,q,th=[z[0] for z in prof(x,1)]; j=u0(al,x,6); a=[dj(j,i) for i in range(6)]
    return [k,m,p,q,a[0]+w0,a[1]+w1,a[2],a[3],a[4]],a,th
def rdir(v,a5):
    k,m,p,q,U0,U1,a2,a3,a4=v; return [m,p/4,-k*q,1+k*p,U1,a2,a3,a4,a5]
def e(i): return [arb(1) if j==i else arb(0) for j in range(9)]
def atB(F,v,a): return F(*v)
def atBa(F,v,a): return cf(dirser(F,v,rdir(v,a[5]),2),1)
def atBb(F,v,a): return cf(dirser(F,v,e(5),2),1)
def mixed(F,v,r,i):
    s=lambda d: cf(dirser(F,v,d,3),2)
    E_=e(i); return s([a+b for a,b in zip(r,E_)])-s(r)-s(E_)
def c0f(k,m,p): return arb(1)/4-3*m**2-k*p
def l1f(k,m,q): return 5*k*m+q/4
FL=coef9('F')
def A0(v,a): return cf(dirser(FL,v,e(4),2),1)-c0f(v[0],v[1],v[2])
def A1(v,a): return cf(dirser(FL,v,e(5),2),1)+l1f(v[0],v[1],v[3])
def B0(v,a):
    k,m,p,q=v[:4]; return mixed(FL,v,rdir(v,a[5]),4)-(-arb(5)/2*m*p+k**2*q)
def B1(v,a):
    k,m,p,q=v[:4]; return mixed(FL,v,rdir(v,a[5]),5)+cf(dirser(FL,v,e(4),2),1)-c0f(k,m,p)+5*(m**2+k*p/4)+(1+k*p)/4
def dQC(v,a,th):
    k,m,p,q,U0,U1=v[:6]; ct,st=th.cos(),th.sin()
    K=S_([k,m],2);Q=S_([q,1+k*p],2);C=S_([ct,-k*st],2);U=S_([U0,U1],2);us=S_([a[0],a[1]],2);a1=S_([a[1],a[2]],2)
    f=K*U/(1-K*U); g=a1*K/((1-K*U)*(1-K*us))
    q1,q2,g1,g2=Q*f,C*f,Q*g,C*g; nm=lambda s,t,i:(cf(s,i)**2+cf(t,i)**2).sqrt()
    return nm(q1,q2,0),nm(q1,q2,1),nm(g1,g2,0),nm(g1,g2,1)
