# [float] K3: replace the constraint by the FEEDBACK a - a~ = K <x kappa~, u>_w  (contributes exactly -K <x kappa~,u>^2): rate against K
import numpy as np, sys
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2PLAN/scripts')
from k1b import *
from scipy.linalg import eigh
p=np.array([.408,.426,.54,.706,.571,.644,.671,.443,3.534]); m=m0; w=wt(m,p)
for i in (0,2,20,80,180):
  setbase(m,out[i]); G,A=m.forms(w); D=m.B[2].T@((w*m.wq)[:,None]*m.B[2]); C=m.con(w,m.x*m.k); n2=float((w*m.wq*(m.x*m.k)**2).sum())
  r=[round(eigh(A+.1*D-K/n2*np.outer(C,C),G,eigvals_only=True,subset_by_index=[len(G)-1]*2)[0],4) for K in (0,2,4,8,16,32,1e3)]
  print(i,'|x kappa|_w^2=%.3f'%n2,'rate for K|g|^2=0,2,4,8,16,32,1000:',r, 'sup |u|/|u|_w scale: w(0)=1 w(34)=%.1e w(400)=%.1e'%(np.interp(34,m.x,w),np.interp(299,m.x,w)))
# Robustness: how much may the weight/coefs be off? perturb kappa jets by relative 1e-2
rng=np.random.default_rng(1); setbase(m,out[180]); 
for amp in (1e-3,1e-2):
  b={k:v for k,v in out[180].items()}; b['k']=[(1+amp*np.cos(xs))*kk for kk in out[180]['k']]; setbase(m,b); print('kappa jets perturbed',amp,run(m,w,.1)[0])
