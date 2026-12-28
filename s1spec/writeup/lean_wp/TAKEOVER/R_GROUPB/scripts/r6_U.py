"""[est, points] the U-dependent fields g1..g4, a2, q2, rm, m, damp with the pointwise minimal U of SupCert (Lean formulas), at s = 1 (and own zone form)."""
import sys,json; H='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'; sys.argv=['x','2']; sys.path.insert(0,H+'R_GROUPB/scripts')
import r2_norms as N, math
from flint import arb
from fractions import Fraction as F
C4=json.load(open(H+'P2CERT/out/c4l.json')); A=[float(F(C4['box'][f'A{j}'])) for j in range(5)]; kp=[0,1.95,2.63,2.92]; CU=[0]+[kp[j]*A[j]**2+2*A[j]*A[j+1] for j in (1,2,3)]
f=lambda v:float(v.mid()) if hasattr(v,'mid') else float(v)
phi_=[f(N.f2a(c)) for c in N.CI]
def w(x):
    if x>=16: return math.exp(-phi_[7])*(x/16)**-2.5
    p=max(q for q in range(7) if N.ND[q]<=x); a=N.ND[p]; ha,hb=float(N.Hf(a)),float(N.Hf(N.ND[p+1])); d=x-a; return math.exp(-(phi_[p]+ha*d+(hb-ha)/(N.ND[p+1]-a)/2*d*d))
def ph(x): return -2.5/x if x>16 else -float(N.Hf(F(x)))
sg=lambda x:1+x*x/64
for i in (2,18,42,100,180):
    o=N.S(i,1); l=f(o.l[0]); r=next(q for q in C4['rows'] if q['slab']==i); km=18.9/l; c=f(o.c); W=5e-5; de=3.5e-14
    pts=[]
    for e in range(o.n+1):
        xe,h=f(o.x[e][0]),f(o.h[e][0])
        for m in range(24):
            u=arb((m+.5)/24); pts.append((xe+h*(m+.5)/24,h/24,[f(o.k[e][j](u)) for j in range(4)],f(o.q0[e](u))))
    Uc=lambda j,x: math.sqrt(CU[j]/(w(x)*sg(x)**(j+.5)))
    mub=math.sqrt((2/l*A[0]**2+2*A[0]*A[1])/w(l)); Lb=mub+1000*de; ql=f(o.Ql); G=dict.fromkeys(('g4','g3','g2','g1','a2','m'),0.); q2=rm=0.; dmp=-9e9; cut=-9e9; rmv=float(r['rm']); Gm=10*float(r['G']['gk'])*A[0]
    for y,dy,k,q in pts:
        for refl in (0,1):
            x=2*l-y if refl else y
            if x>1.9*l or (refl and x<1.02*l): 
                if x>1.9*l: continue
            if x<=1.02*l: U=[0]+[Uc(j,x) for j in (1,2,3)]
            else:
                ks=[0,abs(k[1])+Uc(2,y),abs(k[2])+Uc(3,y)]; U=[0]+[Uc(a,y)+2*ks[a]/km*Lb for a in (1,2)]+[Uc(3,x)]
            K=[abs(v) for v in k]; s=sg(x); k0k2=k[0]*k[2]; k1k2=k[1]*k[2]; k0k3=k[0]*k[3]
            v=dict(g4=s*(K[0]+U[1])**2,g3=s**1.5*(4*K[0]+6*U[1])*(K[1]+U[2]),g2=s*s*(abs(2*k[1]**2+4*k0k2)+4*K[1]*U[2]+2*U[2]**2+6*U[1]*K[2]),g1=s*s*(abs(4*k1k2+2*k0k3)+2*K[1]*U[3]+2*U[2]*K[2]+2*U[2]*U[3]+U[1]*K[3]),a2=s**2.5*2*(K[1]+U[2])*(K[2]+U[3]),m=U[1])
            for a,b in v.items(): G[a]=max(G[a],b)
            q2+=U[2]**2/w(x)*dy; rm+=(2*K[1]*U[2]+U[2]**2)*dy; Q=2*ql-q if refl else q; z=ph(x)*s+x/8
            dmp=max(dmp,(3.5*(k[1]**2+2*K[1]*U[2]+U[2]**2-c+Gm)*s*s-.5*(Q-c*x)*z*s+.5*(rmv+Gm*x)*abs(z)*s+.17*s*s-.45)/(s*s))
            if refl and x>1.02*l: lT=f(o.l[1]*2/o.dt); cut=max(cut,Q-c*x+rmv+Gm*x+x*lT/l)
    P=r['G']; print(i,' '.join('%s %.5g<=%s(%.4f)'%(a,G[a],P[a],float(P[a])/G[a]) for a in ('g4','g3','g2','g1','a2')),'q2 %.4g<=%s'%(math.sqrt(q2),r['q2']),'rm %.4g<=%s'%(rm,r['rm']),'m %.3g<=%s'%(G['m'],r['m']),'damp max (<=0) %.4g'%dmp,'cut max (<=0) %.4g'%cut,flush=True)
