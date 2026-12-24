# [float arithmetic] C4 of PROOF_v2 from the ROUNDED bounds of certificate C1 (so that C4 <= 2e10 is a finite rational inequality)
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import closure2 as C, numpy as np
C.K[:]=[5.6,10.4,31.6,384,2740]; C.KK[:]=[31.4,71.3,261,4230]; C.sa[:]=[.94,1.5,2.2]
R=dict(o1=2.9,o2p=7.3,o2=7.3,Dd=.45,qR=3.5,dk=62); mx0=C.mx; C.mx=lambda k:R.get(k,mx0(k))
b=C.best(); v,T,M5,M4=C.lvl4(b[1:]); L=np.array([1,0])+2*2.9*M5+7.3*M4
for r in ((12,17,37),(b[1:])): 
  v,T,M5,M4=C.lvl4(r); L=np.array([1,0])+2*2.9*M5+7.3*M4; print('rho',r,'C4(g^2) %.4e x3 = %.4e, residual term L1 %.4e -> total %.4e, L0 %.4f, D^2 coefficient used %.4f'%(v,3*v,L[1],3*v+1.5*L[1]**2,L[0],T[0,0]))
