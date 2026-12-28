import sys; sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/scripts')
from core2 import *
import pickle
O='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P1X/out/'
setprec(128); h,C0=pickle.load(open(O+'C_48.pkl','rb')); K=len(C0)-1;M=len(C0[0]); C0=np.array([[a*2.**b if abs(b)<900 else 0. for a,b in r] for r in C0]); U=S.teval_f(K,S.cheb(K)[0])@C0
fm=FM2(M); Ms=int(np.sum(fm.lam*h<=8.*K*K)); print('Ms',Ms); c=Col3(fm,h,K,U,60,Ms); rng=np.random.default_rng(1)
F=rng.normal(size=(K+1,M))*np.exp(-.02*np.arange(M)); F[K,:Ms]=0
for tol in (1e-10,1e-13):
    c.its=0; d=c.solve(F,tol); r=c.apply(d)-F; print(tol,c.its,'max|F|',abs(F).max(),'max|r|',abs(r).max(),'max|d|',abs(d).max(),'x',abs(d*c.wt).max(),'by mode',[ '%.0e'%abs(r[:K,a:a+150]).max() for a in range(0,M,150)],'by node',['%.0e'%abs(r[i]).max() for i in range(0,K+1,6)])
d2=c.solve(r,1e-10); r2=c.apply(d-d2)-F; print('refined',abs(r2).max())
