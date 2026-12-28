import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from chain import *
import pickle,functools; print=functools.partial(print,flush=True)
i=int(sys.argv[1]); K,M=int(sys.argv[2]),int(sys.argv[3]); fac=float(sys.argv[4]); npol,Mf,P,Ng,pr=map(int,sys.argv[5:10]); setprec(pr)
x,tau,_=load(i); t2=load(i+1)[1]; h=(t2-tau)*fac; print('slab',i,'h',h,'K',K,'M',M)
C,pol,Ms=solve2(x,h,K,M,Mf,npol,log=print); t=time.time(); r,tail=residual2(C,h); print('res',r,tail,'r0*h',r[0]*h,time.time()-t,rss())
pickle.dump((h,[[ (int(a.mid().man_exp()[0]),int(a.mid().man_exp()[1])) for a in row] for row in C]),open(f'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/C_{i}.pkl','wb'))
a,T=sups(C); print('T',['%.3g'%v for v in T]); t=time.time(); R=rates(C,h,P,Ng); muh=sum((arb(m) for m,_,_ in R),arb(0))*arb(h)/P
print('rates',[('%.4g'%m,d,round(m/k**4,3)) for m,d,k in R],'mu h',ub(muh),time.time()-t,rss())
A0=float(sys.argv[10]); Y0=float(sys.argv[11]); print('close from',A0,Y0,close(A0,Y0,T,muh,h,r[0],r[3]))
if fac==1:
    e=ends(C)[1]; y=load(i+1)[0]; n=max(len(y),M); d=[(e[k] if k<M else 0)-(y[k] if k<len(y) else 0) for k in range(n)]
    print('dist to checkpoint',[ub(sum((abs(v)*arb(k+1)**j for k,v in enumerate(d)),arb(0))) for j in range(5)])
