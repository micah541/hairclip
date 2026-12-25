"""[cert] E2: structure Rate (Level0.lean) on slab i, time piece q of Q, own code: own float Riccati, own arb check of the 5x5 inequality on every cell
of [0,pi] (last node = exact pi).  e2.py i q Q mu/K4 N"""
import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/R_P1X/scripts')
from own import *; import numpy as np,time,resource
i,q,Q=map(int,sys.argv[1:4]); mf=float(sys.argv[4]); N=int(sys.argv[5]); step=float(sys.argv[6]); t0=time.time()
ctx.prec=300; h,C=loadC(i); K=len(C)-1; M=len(C[0]); sm=arb(2*q+1)/Q-1; dl=arb(1)/Q
T,dT=tcheb(K,sm); c=[sum((T[k]*C[k][n] for k in range(K+1)),arb(0)) for n in range(M)]; dc=[sum((dT[k]*C[k][n] for k in range(1,K+1)),arb(0)) for n in range(M)]
c=[arb(y.mid(),y.rad()) for y in c]
S2=[sum((abs(C[k][n])*(k*k*(k*k-1))/3 for k in range(2,K+1)),arb(0)) for n in range(M)]      # sup |T_k''| <= k^2(k^2-1)/3
S0=[sum((abs(C[k][n]) for k in range(K+1)),arb(0)) for n in range(M)]
w1=lambda v,p:arb(up(sum((v[n]*arb(n+1)**p for n in range(M)),arb(0))))
ctx.prec=100; F={p:vals(c,p,N)[:N//2+1] for p in range(1,7)}; G={p:vals(dc,p,N)[:N//2+1] for p in range(1,5)}
R2={p:w1(S2,p)*dl**2/2 for p in range(1,5)}; B={p:w1(S0,p) for p in (7,)}; SG={p:sum((abs(dc[n])*arb(n+1)**p for n in range(M)),arb(0)).upper() for p in (2,3,4,5)}
# mean of w^2 for all s in the piece: mm = sum n^4 c_n(s)^2/2, second order in time through the l1 numbers
aw=sum((arb(n+1)**4*c[n]**2 for n in range(M)),arb(0))/2; bw=abs(sum((arb(n+1)**4*c[n]*dc[n] for n in range(M)),arb(0)))
w2c=w1([abs(y) for y in c],2); dw=SG[2]; s2=w1(S2,2)
mI=aw+arb(0,up(bw*dl+(dw*dl+s2*dl**2/2)**2/2+w2c*s2*dl**2/2)); print('mean w^2',mI.str(8),'t',round(time.time()-t0),flush=True)
# float Riccati backwards from pi, slack relative to K
xg=np.pi*np.arange(N//2+1)/(N//2); fl=lambda v:np.array([float(y.mid()) for y in v]); k=1+fl(F[1]); w=fl(F[2]); k2=fl(F[3]); Kx=abs(k).max(); m0=float(aw.mid())
from scipy.interpolate import CubicSpline
cs=[CubicSpline(xg,f) for f in (k,w,k2)]; mu=mf*Kx**4; eps=2.**-10; E=1.01/(1-eps)
dens=np.maximum(abs(k),np.sqrt(abs(w)))+Kx/30; cum=np.concatenate([[0],np.cumsum((dens[1:]+dens[:-1])/2*xg[1])]); nn=int(cum[-1]/step)+1; g=np.interp(np.linspace(0,cum[-1],nn+1),cum,xg); g[0]=0; g[-1]=np.pi
D=np.diag([.015*Kx**4,.015*Kx**2,.04*Kx**3,.03*Kx**3]); P=np.zeros((4,4)); P[0,0]=-3*Kx**3; P[3,3]=-Kx**3; Ps=np.empty((nn+1,4,4)); Ps[nn]=P
xm=(g[1:]+g[:-1])/2; fn=[f(g) for f in cs]; fm=[f(xm) for f in cs]
def rhs(P,k,w,k2):
    A=np.zeros((4,4)); A[0,1]=1; A[2,0]=k; A[3,2]=1; b=P[1]-np.array([k*k/2,0,w,0]); R=-(P@A+A.T@P)-E*np.outer(b,b)-D; R[0,0]-=w*w/2+k*k2+m0/2-mu; return R
for j in range(nn,0,-1):
    d=g[j]-g[j-1]; a=[f[j] for f in fn]; bb=[f[j-1] for f in fm]; e=[f[j-1] for f in fn]
    r1=rhs(P,*a); r2=rhs(P-d/2*r1,*bb); r3=rhs(P-d/2*r2,*bb); r4=rhs(P-d*r3,*e); P=P-d/6*(r1+2*r2+2*r3+r4); P=(P+P.T)/2; Ps[j-1]=P
    assert abs(P).max()<1e9*Kx**3,('blow up',g[j-1])
print('float P ok K=%.4f mu=%.6e cells %d t %d'%(Kx,mu,nn,time.time()-t0),'P0 block',Ps[0][1:3,1:3].tolist(),flush=True)
# interval check
ctx.prec=64; pi=arb.pi(); half=arb(1)/2; EE=1/(1-arb(eps)); A_=lambda y:arb(float(y)); worst=None; FA=[math.factorial(e) for e in range(8)]; mua=A_(mu); dt=arb(0,up(dl)); bad=0
F={p:[+y for y in v] for p,v in F.items()}; G={p:[+y for y in v] for p,v in G.items()}
for j in range(nn):
    a=A_(g[j]); b=pi if j==nn-1 else A_(g[j+1]); mid=(a+b)/2; r=int(round(float(mid.mid())/xg[1])); r=min(max(r,0),N//2)
    X=a.union(b)-pi*r/(N//2); f=[]
    for p in (1,2,3):
        z=arb(0,1)*abs(X)**(7-p)/FA[7-p]*B[7]                       # Taylor in x, remainder with sup |theta^(7)|
        for e in range(6-p,-1,-1): z=z+F[p+e][r]*X**e/FA[e]
        gt=G[p][r]+X*(G[p+1][r]+arb(0,1)*abs(X)/2*SG[p+2])
        f.append(z+dt*gt+arb(0,1)*R2[p])
    k_=1+f[0]; w_,q_=f[1],f[2]; dx=b-a; PL=[[A_(Ps[j][u][v]) for v in range(4)] for u in range(4)]; PR=[[A_(Ps[j+1][u][v]) for v in range(4)] for u in range(4)]
    # quadratic form in (y0,y1,y2,y3,v): Z = -(form), must be positive definite. y' = (y1, v, k y0, y2)
    Pm=[[PL[u][v].union(PR[u][v]) for v in range(4)] for u in range(4)]; Z=[[arb(0)]*5 for _ in range(5)]
    L=[{1:arb(1)},{4:arb(1)},{0:k_},{2:arb(1)}]                                   # y'_u as linear form
    def add(u,v,t): Z[u][v]=Z[u][v]-t/2; Z[v][u]=Z[v][u]-t/2
    for u in range(4):
        for v in range(4):
            add(u,v,(PR[u][v]-PL[u][v])/dx)
            for s_,co in L[u].items(): add(s_,v,Pm[u][v]*co)
            for s_,co in L[v].items(): add(u,s_,Pm[u][v]*co)
    add(4,4,-(1-A_(eps))); add(0,4,-k_**2); add(2,4,-2*w_); add(0,0,w_**2/2+k_*q_+mI/2-mua)
    piv=[]
    for e in (4,1,0,2,3):
        p=Z[e][e]; piv.append(p)
        if not p>0: bad+=1; print('FAIL cell',j,float(g[j]),'pivot',e,p); break
        o=[u for u in range(5) if u not in (4,1,0,2,3)[:len(piv)]]
        for u in o:
            for v in o: Z[u][v]=Z[u][v]-(Z[u][e]*Z[e][v] if u!=v else Z[u][e]**2)/p
    if bad: break
    s=min(float(y.lower()/z) for y,z in zip(piv,(1,Kx,Kx**4,Kx**3,Kx**3)))
    if worst is None or s<worst[0]: worst=(s,float(g[j]),[float(y.mid()) for y in piv])
Pa=lambda M,sg:[sg*A_(M[1][1]),sg*A_(M[1][2]),sg*A_(M[2][2])]; a,b,c_=Pa(Ps[0],-1); left=bool(a>0 and a*c_-b*b>0); right=bool((Ps[-1][1:3,1:3]==0).all())
print('slab',i,'piece',q,'/',Q,'VERIFIED' if not bad and left and right else 'NOT VERIFIED','mu/K4',mf,'mu*h',mu*h,'worst (scaled pivot, x, pivots)',worst,'left',left,'right',right,'t',round(time.time()-t0),'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024)
