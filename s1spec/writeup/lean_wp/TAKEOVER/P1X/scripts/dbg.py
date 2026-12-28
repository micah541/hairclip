import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
import ricc
from ricc import *
import pickle
setprec(200); i=48; h,Ci=pickle.load(open(f'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/C_{i}.pkl','rb')); C=[[arb(a)*arb(2)**b for a,b in r] for r in Ci]
orig=ricc.ricverify
def dbg(k,w,k2,m,mu,eps,g,P):
    r=orig(k,w,k2,m,mu,eps,g,P); print(r); j=r[1][1] if not r[0] else 0; K=27
    
    c=lambda a:(a.l[j]+a.h[j])/2; kk,ww,q2=c(k),c(w),c(k2); Pm=(P[j]+P[j+1])/2; dP=(P[j+1]-P[j])/(g[j+1]-g[j]); PA=np.zeros((4,4)); PA[:,0]=Pm[:,2]*kk; PA[:,1]=Pm[:,0]; PA[:,2]=Pm[:,3]
    b=Pm[:,1].copy(); b[0]-=kk*kk/2; b[2]-=ww; H=dP+PA+PA.T+np.outer(b,b)/(1-eps); H[0,0]+=ww*ww/2+kk*q2+float(np.mean(m.l+m.h))/2/2-mu; s_=np.array([K**2,K,K**1.5,K**1.5]); print('mid H scaled'); print(H/np.outer(s_,s_)); print('eb',b)
    print('g',g[j],g[j+1]-g[j],'k',k.l[j],k.h[j],'w',w.l[j],w.h[j],'k2',k2.l[j],k2.h[j],'m',m.l,m.h); print(P[j]); print(P[j+1]-P[j]); return r
ricc.ricverify=dbg
for kw in eval(sys.argv[1]): print(kw,rate(C,h,Nb=8192,**kw)[0])
