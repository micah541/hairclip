"""[float] cross-check of cert.py's matrix against an independent numpy evaluation (ric.Nmat with the ORIGINAL loader's jets), and negative tests."""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
import numpy as np
from ric import *
import cert as CT
from cert import *
xs,out=pickle.load(open(S+'ka_jets.pkl','rb')); w=0
for i in (2,20,80,180):
  x,(fp,fm),Q=coef(out[i,8],1/100,xs); Sl=Slab(i); tb=arb(1); cc=Sl.T.c(tb); Q0=arb(0); t=arb(fmpq(20,64)); worst=0
  for c in BR:
    ce=cell(c); N,Q0=Sl.matrix(ce,tb,t,cc,Q0,arb('0.04')); 
    for n in range(int(np.ceil(c[0]*200+1e-9)),int(np.floor(c[1]*200-1e-9))+1):
      xx=n/200; y=arb(xx)-ce.m; A,B=ce.tab(Sl.k),ce.tab(Sl.k+1); W=np.zeros((4,4));dW=np.zeros((4,4)); NN=np.zeros((4,4))
      for q_,(a,b) in enumerate(IJ):
        W[a,b]=W[b,a]=float((A[q_][0](y)*(1-t)+B[q_][0](y)*t).mid()); dW[a,b]=dW[b,a]=float((A[q_][1](y)*(1-t)+B[q_][1](y)*t).mid()); NN[a,b]=NN[b,a]=float(N[a,b](y).mid())
      worst=max(worst,abs(Nmat(W,dW,{k:v[n] for k,v in fp.items()},.04)-NN).max())
  print('slab',i,'max |N_cert - N_float| over the grid x=n/200:',worst,flush=True)
for i,rho in ((180,'0.05'),(80,'0.05'),(20,'0.065'),(2,'0.065'),(180,'0.04')):
  for t in (0,32,64): Sl=Slab(i); Sl.cnt=0; Sl.maxd=4; print('negative test slab',i,'rho',rho,'t',t,Sl.piece(.99,1.,arb(rho),t))
