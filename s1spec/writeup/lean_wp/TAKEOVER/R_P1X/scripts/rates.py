"""[float] own rate estimate: top of the spectrum of the level-0 form with the epsilon (what the best Riccati certificate can reach), by a sine-Galerkin
matrix built from grid values; at every stored checkpoint i. Also T_1..T_5 (l1) and L (level 5). Output out/rates.json"""
import json,math,sys,numpy as np
from scipy.linalg import eigh
CK='/home/claude/s1spec/step4/t3/p1/ckpt/'; R=[]
for i in range(97):
    if i not in (0,1,2,3,4,5,6,8,10,13,16,20,24,28,32,36,40,44,47,48,52,56,60,64,68,72,76,80,84,88,89,90,91,92,93,94,95,96): continue
    j=json.load(open(CK+f'slab_{i:05d}.json')); u=np.array([math.ldexp(int(m),int(e)) for m,e in j['xbar']]); n=np.arange(1,len(u)+1.)
    T=[(1 if p==1 else 0)+(abs(u)*n**p).sum() for p in range(1,6)]
    nz=np.nonzero(abs(u)*n**3>1e-9)[0][-1]+1; u=u[:nz]; n=n[:nz]; N=max(2048,int(2**math.ceil(math.log2(3*nz)))); x=np.pi*np.arange(N+1)/N
    def ev(co,kind): 
        X=np.zeros(2*N,complex); X[1:nz+1]=co; v=np.fft.fft(X)[:N+1]; return v.real if kind=='c' else -v.imag
    k=1+ev(u*n,'c'); w=ev(-u*n**2,'s'); k2=ev(-u*n**3,'c'); K=abs(k).max()
    W=np.full(N+1,np.pi/N); W[0]=W[-1]=np.pi/N/2; m=(w*w*W).sum()/np.pi; loc=w*w/2+k*k2+m/2; B=int(min(5*K+60,900)); nb=np.arange(1,B+1.)
    Sx=np.sin(np.outer(x,nb)); S2=-Sx*nb**2; g=k[:,None]*Sx; Z=np.vstack([np.zeros(B),np.cumsum((g[1:]+g[:-1])/2*np.pi/N,axis=0)]); Z-=(Z*W[:,None]).sum(0)/np.pi
    A=-(S2*W[:,None]).T@((k*k)[:,None]*Sx+2*w[:,None]*Z)+(Sx*(W*loc)[:,None]).T@Sx-(1-2.**-10)*np.diag(nb**4*np.pi/2); A=(A+A.T)/2/(np.pi/2)
    mu=eigh(A,eigvals_only=True,subset_by_index=[B-1,B-1])[0]
    c=[0,2*T[0]*T[4]+6*T[1]*T[3]+4*T[2]**2,6*T[0]*T[3]+12*T[1]*T[2]+4*np.pi*T[1]*T[3],8*T[0]*T[2]+6*T[1]**2,6*T[0]*T[1]+np.pi*T[1]**2,T[0]**2]
    L=1.
    while sum(c[q]*L**q for q in range(1,6))>L**7/4: L*=1.01
    r=dict(i=i,tau=j['tau'],K=K,mu=mu,mu_K4=mu/K**4,T=T,L=L); R.append(r); print(i,'tau %.4e K %.2f mu/K4 %.4f L/K %.2f T'%(j['tau'],K,mu/K**4,L/K),['%.2e'%t for t in T],flush=True)
json.dump(R,open('../out/rates.json','w'))
G=0
for a,b in zip(R,R[1:]): G+=(b['tau']-a['tau'])*(b['mu']-a['mu'])/math.log(b['mu']/a['mu'])
print('exponent, optimum',G)
