"""float (uncertified) backward Riccati solution; result = CANDIDATE W, stored as integers/2^P in out/table.json.
usage: python3 -I solve_float.py  (reads INDEP_CHECK scripts read-only)"""
import sys,os,json,hashlib
I='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/INDEP_CHECK/scripts'; sys.dont_write_bytecode=True; sys.path.insert(0,I)
import theta as th, numpy as np
HERE=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P=30; DEG=int(sys.argv[1]) if len(sys.argv)>1 else 6; H=.5; SL=(6e-3,6e-3,1e-3)
W0=np.diag([1.,1.,10,10,10]); W0[0,0]=-2.27; W0[0,1]=W0[1,0]=.78; W0[1,1]=1.45        # terminal block (any value allowed: s(X)=0)
class NP:
    def __getattr__(s,n): return (lambda *_:W0.copy()) if n=='diag' else getattr(np,n)
th.np=NP(); nod,der=th.solve(0,0,SL); th.np=np
x=np.array([float(a) for a,b in th.cl]+[float(th.cl[-1][1])]); E=np.eye(5); E[2:,2:]=th.T
W=np.array([E.T@w@E for w in nod]); D1=np.array([E.T@d[0]@E for d in der]); D0=np.array([E.T@d[1]@E for d in der])
ij=[(i,j) for i in range(5) for j in range(i+1)]; il=tuple(np.array(z) for z in zip(*ij)); N=int(np.ceil(x[-1]/H)); f=lambda z:int(round(float(z)*2**P))
wt=np.array([1/max(1,(51. if i==4 else 1)*(51. if j==4 else 1)) for i,j in ij])
Y=[];C=[]; node=lambda n:W[int(np.argmin(abs(x-n*H)))][il]
last=None
for n in range(N):
    i=np.where((x>=n*H-1e-9)&(x<=(n+1)*H+1e-9))[0]; t=(x[i]-n*H)/H; full=(n+1)*H<=x[-1]+1e-9; y0=np.array([f(z) for z in node(n)])/2.**P
    pw=np.arange(DEG+1); V=t[:,None]**pw; dV=np.where(pw>0,pw*t[:,None]**np.maximum(pw-1,0),0)/H
    # unknown p(t)=y0(1-t)+y1 t+t(1-t)sum c_j t^j
    B=[t]+[t**(j+1)*(1-t) for j in range(DEG-1)]; dB=[np.ones_like(t)/H]+[((j+1)*t**j-(j+2)*t**(j+1))/H for j in range(DEG-1)]
    B=np.array(B).T; dB=np.array(dB).T; y1=np.array([f(z) for z in node(n+1)])/2.**P if full else None
    base=np.outer(1-t,y0); db=np.outer(-np.ones_like(t)/H,y0)
    if full: base=base+np.outer(t,y1); db=db+np.outer(np.ones_like(t)/H,y1); B=B[:,1:]; dB=dB[:,1:]
    A=np.vstack([5*B,dB[:-1],dB[1:]]); R=np.vstack([5*(W[i][:,il[0],il[1]]-base),D0[i[:-1]][:,il[0],il[1]]-db[:-1],D1[i[:-1]][:,il[0],il[1]]-db[1:]])
    co=np.linalg.lstsq(A,R,rcond=None)[0]
    if not full: y1=np.array([f(z) for z in co[0]])/2.**P; last=[f(z) for z in co[0]]; co=co[1:]
    Y.append([f(z) for z in node(n)]); C.append([[f(z) for z in co[:,e]] for e in range(15)])
Y.append(last if last else [f(z) for z in node(N)])
json.dump(dict(P=P,Hinv=2,N=N,deg=DEG,order='lower triangle (0,0),(1,0),(1,1),(2,0)...; state (a,b,z1,z2,z3)',Y=Y,C=C,T=[[repr(float(z)) for z in r] for r in th.T],slack=SL),open(HERE+'/out/table.json','w'))
print('N',N,'deg',DEG,'max|int|',max(abs(z) for r in Y for z in r),max(abs(z) for r in C for q in r for z in q),'W_aa(0)',Y[0][0]/2**P)
