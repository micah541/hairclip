"""lamt_check.py [float/mp, independent of lambda_factor.py]: Lemma lem:lamt.
(1) sympy: u'', u''' of a graph over S1.  (2) own recomputation of the four parts from the printed c_ji.
(3) direct test: S1 by Taylor ODE (50 digits), a model base u_b of the hand-off size, e(x) test functions; true graph u_t by Newton;
    pointwise |q^(j)| <= sum c_ji |e^(i)| and the ratio Lam^{S3}[q]^(1/2)/Lam_e^(1/2)."""
import sympy as sp, math, random
from mpmath import mp, mpf
x=sp.symbols('x'); k,u,d,K=[sp.Function(n)(x) for n in 'kudK']; a=1-k*u; T=sp.tan(d); sc=1/sp.cos(d)
dp=a*K*sc-k
def D(f): return sp.diff(f,x).subs(sp.Derivative(d,x),dp).subs(sp.Derivative(u,x),a*T)
u2=D(a*T); u3=D(u2); kp=sp.diff(k,x); Ks=sp.diff(K,x)/(a*sc)
p2=a**2*K*sc**3-a*k*sc**2-a*k*T**2-kp*u*T
top=a**3*sc**4*(Ks+3*T*K**2)-3*a*sc**3*(3*a*k*T+kp*u)*K
print('u2 identity',sp.simplify(u2-p2)); r=sp.expand(sp.simplify(u3-top)); print('R3 free of K:', sp.simplify(sp.diff(r.subs(sp.diff(K,x),sp.Symbol('Kx')).subs(K,sp.Symbol('KK')),sp.Symbol('KK')))==0, sp.simplify(sp.diff(r.subs(sp.diff(K,x),sp.Symbol('Kx')),sp.Symbol('Kx')))==0)
# (2)
eps,eI,mu,me=1e-5,3e-5,.08,.036; W=lambda x:(1+x*x)**-2; rho=lambda x: math.exp(-(1+x*x)**(2/3)/4)
W1=math.sqrt(eps**-.5+1.0822**2);B=eps**-.5;V0=me**-.5;V2=V0/eI**.5;V1=.8072*V0+V2/2
r=max(W(10.25+i*.006)/rho(10.25+i*.006) for i in range(1001)); s=math.sqrt(r); S1,S2=35/16,84*5**.5/25
c={'20':9.7847,'21':.59167,'22':1.03952}
e1,e2=s*W1,s*B; z1,z2=S1/6,S2/36; y1,y2=S1/3,S2/9; e3=V2+2*z1*e2+z2*e1
Bq=1.0037*(c['22']*B+c['21']*W1+c['20'])
rs=math.sqrt(rho(31.2)/W(31.2)); Bs=1.02*rs*(1.0213*V1+2*y1*1.0022*V0)+1.02*17000*(y2+1e-3)*math.sqrt(rho(31.2)*3.1)
v0=1.0006*(1.00203*e1+1.00214*V0); v2=1.0006*(1.04151*e3+1.04171*V2+2*z1*1.02107*e2+z2*1.00203*e1+2*y1*1.02122*V1+y2*1.00214*V0)
P=[1.0049,math.sqrt(eps)*(Bq+Bs),math.sqrt(mu)*v0,math.sqrt(mu*eI)*v2]; C=math.sqrt(sum(t*t for t in P))
print('W/rho',r,'parts',P,'C',C,'C_Lam',C+22.8843,'sqrtLam',2.281279e-8+(C+22.8843)*1e-12)
# (3)
mp.dps=40; H=mpf(1)/16; N=30
st=[(mpf('-2.500806276619835'),mpf(0),mpf('1.539820637872'),mpf(0),-mp.pi/2)]; tab=[]
def ser(s0):
    p,q,kk,m,th=[[v] for v in s0]
    for n in range(N):
        kq=sum(kk[i]*q[n-i] for i in range(n+1)); kp_=sum(kk[i]*p[n-i] for i in range(n+1))
        p.append(-kq/(n+1)); q.append(((1 if n==0 else 0)+kp_)/(n+1)); m_=m[n]; kk.append(m_/(n+1)); m.append(p[n]/4/(n+1)); th.append(kk[n]/(n+1))
    return p,q,kk,m,th
ev=lambda c,h: mp.polyval(c[::-1],h)
"""the ODE k''=p/4 is unstable outward: beyond x=9 the profile is taken as a straight ray (|k|<1e-3 there), smooth enough for the test"""
s0=st[0]; XM=9
for i in range(int(XM/H)):
    t=ser(s0); tab.append(t); s0=tuple(ev(c_,H) for c_ in t)
print('S1 at 9: p,q,k,m',[mp.nstr(v,8) for v in s0])
thf=s0[4]
zf=None
def frame(x_):
    """S1 point in the moving frame data: use complex position by q,p: z = (q + i p) e^{i th} (p = <z,nu>, q = <z,T>)"""
    if x_<0: z,t,kk=frame(-x_); return mp.conj(z), mp.expj(-mp.pi)*mp.conj(t)*1, kk
    if x_<XM:
        i=int(mp.floor(x_/H)); c_=tab[i]; h=x_-i*H; th=ev(c_[4],h); t=mp.expj(th); return (ev(c_[1],h)+1j*ev(c_[0],h))*t,t,ev(c_[2],h)
    t=mp.expj(thf); return (s0[1]+(x_-XM)+1j*s0[0])*t,t,mpf(0)
ub=lambda x_: mpf('7.6e-5')*(1+x_*x_)**mpf('1.0123')+mpf('1e-4')*mp.cos(x_)
def base(x_): z,t,kk=frame(x_); return z+1j*t*ub(x_)
def btan(x_):
    z,t,kk=frame(x_); du=mp.diff(ub,x_); w=t*((1-kk*ub(x_))+1j*du); return w
def ut(sig,e,arc):
    """height of B + e nu~ over the foot sig: solve for parameter s"""
    z,t,kk=frame(sig); s=sig
    f=lambda s_: ((base(s_)+1j*btan(s_)/abs(btan(s_))*e(arc(s_))-z)*mp.conj(t))
    a0,a1=sig-mpf('1e-7'),sig+mpf('1e-7'); f0,f1=f(a0).real,f(a1).real
    for _ in range(12):
        if f1==f0 or abs(f1)<mpf(10)**-34: break
        a0,a1,f0=a1,a1-f1*(a1-a0)/(f1-f0),f1; f1=f(a1).real
    return f(a1).imag,a1
# base arclength ~ sig to 1e-2 relative: use local arc = s (reparametrised e; e^(i) in arclength from mp.diff with speed)
random.seed(4); worst={}
CC=[[1.00395],[.16837,1.01177],[9.7847,.59167,1.03952],None]
CI=[[1.00101],[2.26e-6,1.00203],[5.04e-6,3.02e-5,1.02107],[1.44e-5,5.22e-5,8.89e-5,1.04151]]
A=mpf('1e-7')
for n in range(60):
    far=n%3==2; xs=mpf(random.uniform(10.3,16) if far else random.uniform(0,8.5)); w=mpf(random.choice([.1,.4,1,3,8])); ph=mpf(random.uniform(0,6.28))
    e=lambda s_: A*mp.cos(w*s_+ph)
    arc=lambda s_: s_
    h=mpf('1e-7'); q=[ut(xs+j*h,e,arc)[0]-ub(xs+j*h) for j in (-2,-1,0,1,2)]; se=ut(xs,e,arc)[1]
    dq=[q[2],(q[3]-q[1])/(2*h),(q[3]-2*q[2]+q[1])/h**2,(q[4]-2*q[3]+2*q[1]-q[0])/(2*h**3)]
    g=lambda s_: abs(btan(s_)); g0=g(se); ed=[e(se)]; f1=lambda s_: mp.diff(e,s_)/g(s_); f2=lambda s_: mp.diff(f1,s_,h=mpf('1e-10'))/g(s_)
    ed+= [f1(se),f2(se)]; ed.append(mp.diff(f2,se,h=mpf('1e-6'))/g0)
    for j in range(4 if far else 3):
        cc=(CI if far else CC)[j]; b=sum(mpf(c_)*abs(v) for c_,v in zip(cc,ed)); key=('ramp' if far else 'tip',j); rr=float(abs(dq[j])/b); worst[key]=max(worst.get(key,0),rr)
print('(3) worst |q^(j)|/bound:',worst)
