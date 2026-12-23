"""[float] Integrate the P1 gauge equation exactly as written in Lean (P1RHS, L' = -L*meanPer(w^2)) from the Lean data
(Gamma0Data.lean modes, b2 = midpoint, L0_q) over sigma in [0, sigma96] and compare with the centre/ball of slab_00096.
ETDRK4, pseudo-spectral, sine class not imposed on the transform (odd to rounding).  usage: ode_check.py C  (step = C/thmax^4)"""
import re,json,sys,time
from fractions import Fraction as F
import numpy as np
R='/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/C1/Gamma0Data.lean'
C=float(sys.argv[1]); N=16384; K=5000
txt=open(R).read()
modes=[(int(a),int(b),int(c)) for a,b,c in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)',txt)]
assert len(modes)==3761
L0=1823474361025053/17592186044416
b=np.zeros(N//2+1)
for n,m,e in modes: b[n]=m*2.0**e
b[2]=-1.002456557732679018180462
rec=json.load(open('/home/claude/s1spec/step4/t3/p1/ckpt/slab_00096.json'))
SIG=float(sum(F(h['h']) for h in rec['history']))
n=np.arange(N//2+1,dtype=float); lam=n**4-n**2; lam[0]=0
mask=(n<=K)&(n>0)
def fields(u):   # th = sum u sin -> v = sum n u cos, w = -sum n^2 u sin
    v=np.fft.irfft(n*u*N/2+0j,N); w=np.fft.irfft(1j*n*n*u*N/2,N)  # sin coefficient a -> rfft = -i a N/2
    return v,w
def rhs(u):
    v,w=fields(u); g=v*v+v**3/3; G=np.fft.rfft(g)                 # -(g)' : derivative = i n G
    q=w*w; Q=np.fft.rfft(q); mw=Q[0].real/N; Q[0]=0
    P=np.zeros_like(Q); P[1:]=Q[1:]/(1j*n[1:]); Pq=np.fft.irfft(P,N)
    H=-1j*n*G+np.fft.rfft((1+v)*Pq)
    a=-H.imag*2/N                                                  # sine coefficients
    return np.where(mask,a,0.0),mw,np.abs(1+v).max()
def coef(h):
    z=-lam*h; r=np.exp(1j*np.pi*(np.arange(32)+.5)/32); LR=z[:,None]+r[None]
    E=np.exp(z);E2=np.exp(z/2)
    Q=h*np.real(np.mean((np.exp(LR/2)-1)/LR,1))
    f1=h*np.real(np.mean((-4-LR+np.exp(LR)*(4-3*LR+LR**2))/LR**3,1))
    f2=h*np.real(np.mean((2+LR+np.exp(LR)*(-2+LR))/LR**3,1))
    f3=h*np.real(np.mean((-4-3*LR-LR**2+np.exp(LR)*(4-LR))/LR**3,1))
    return E,E2,Q,f1,f2,f3
u=b.copy();s=0.0;lnL=np.log(L0);t0=time.time();k=0;cache={}; thm=0
while s<SIG:
    Nu,m1,th=rhs(u); thm=max(thm,th)
    h=2.0**(np.floor(2*np.log2(C/th**4))/2)
    last=s+h>=SIG
    if last: h=SIG-s
    if h not in cache:
        cache={h:coef(h)} if len(cache)>3 else {**cache,h:coef(h)}
    E,E2,Q,f1,f2,f3=cache[h]
    a=E2*u+Q*Nu; Na,m2,_=rhs(a); bb=E2*u+Q*Na; Nb,m3,_=rhs(bb); c=E2*a+Q*(2*Nb-Nu); Nc,m4,_=rhs(c)
    u=E*u+f1*Nu+2*f2*(Na+Nb)+f3*Nc; lnL-=h*(m1+2*m2+2*m3+m4)/6
    s+=h;k+=1
    if k%500==0: print(k,s,th,time.time()-t0,flush=True)
    if last: break
x=np.zeros(N//2+1)
for i,(m,e) in enumerate(rec['xbar']): x[i+1]=float(F(int(m))*F(2)**int(e))
d=u-x; al=np.arange(4096)*2*np.pi/4096
print('steps',k,'thmax end',np.abs(1+fields(u)[0]).max(),'max over run',thm)
for j in range(5): print('sum n^%d |du|'%j, np.sum(n**j*abs(d)), ' vs sum n^j|xbar|',np.sum(n**j*abs(x)))
mid=float(F(int(rec['L'][0]))*F(2)**int(rec['L'][1])); print('L',np.exp(lnL),mid,np.exp(lnL)-mid)
