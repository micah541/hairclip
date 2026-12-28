# [float] fields of P2/ZoneBound (Lean) at row 0 of some slabs, and the closing arithmetic etaP, etaB of Slab0.
import sys,os,numpy as np
sys.dont_write_bytecode=True
B=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
sys.path[:0]=[B+'/P2NEW/scripts',B+'/R_P2NEW/scripts']
from chk1 import slab,quad,cum,w3
from v2num import st
from scipy.optimize import minimize
def fields(i):
  f,l,sc,d=slab(i,0)
  br0=np.unique(np.r_[np.arange(0,16,.2),np.geomspace(16,l-20,160),np.linspace(l-20,l,60)]); yz=2*l-br0[br0>=.1*l]
  br=np.unique(np.r_[br0,yz,1.02*l]); br=br[br<=1.9*l+1e-9]; x,q=quad(br); inn=x<l; y=np.where(inn,x,2*l-x); zo=x>1.02*l
  k=[f(y,m)*np.where(inn,1,(-1)**m) for m in range(5)]
  w,w1,w2=w3(x); wy=w3(y)[0]; ph=w1/w; pp=w2/w; z,z1,z2=st(x/l); z1=z1/l; z2=z2/l**2
  I=lambda F:float(np.sum(q*F)); km=abs(f(np.array([l]),0)[0]); wl=float(w3(np.array([l]))[0][0])
  h=[1.05*2*np.maximum(np.abs(f(y,m)),0)/km/np.sqrt(wl) for m in range(3)]
  S=lambda F:float(np.abs(F[zo]).max())
  return dict(l=l,A1=S(4*z1*(z1+ph*z)),A3=S(4*z1*z2+2*ph*(z*z2+2*z1**2)+2*pp*z*z1),A4=S(z2**2+pp*z*z2+2*ph*z1*z2-k[0]**2*z1**2-z*z1*(ph*k[0]**2+2*k[0]*k[1])),
   H=[np.sqrt(I(zo*w*a*a)) for a in h],kz=np.sqrt(I(zo*w*k[0]**2)),K3=np.sqrt(I((~zo)*k[3]**2/w)),K3z=np.sqrt(I(zo*k[3]**2/w)),
   e1=np.sqrt(I(zo*(w*z*(1-z)*x*k[0])**2/wy)),e2=I(zo*w*z*(1-z)*x*np.abs(k[0])*h[0]),gk=np.sqrt(I(w*(z*x*k[0])**2)),
   Cx=float(np.abs((1+x*ph)*z**2+2*x*z*z1).max()),kap=float((pp/2).max()),qw=float(np.abs(ph*z+2*z1).max()),km=float(np.abs(k[0]).max()),d1=S(z1))
def eta(F,p,m=1e-10,rm=3e-5,Nb=2e-12,Ke=648,Kp=8.1):
  s,s5,t,q=np.exp(p); H0,H1,H2=[a*a for a in F['H']]
  cP=cn=cb=cL=0.
  cn+=2*F['A1']; cL+=2*F['A1']*H1
  a=F['A1']/4; cP+=a*s*2; cL+=a*s*2*H0; cb+=a/s*2; cL+=a/s*2*H2
  a=F['A3']/2; cP+=2*a; cn+=2*a; cL+=2*a*(H0+H1)
  a=F['A4']; cP+=2*a; cL+=2*a*H0
  cP+=2*F['kz']*F['K3']; a=F['kz']*F['K3z']; cP+=a*s5+2*a/s5; cL+=2*a/s5*H0
  cP+=2*Ke*F['e1']**2; cL+=2*Ke*F['e2']**2
  a=Kp*F['gk']*Nb*F['Cx']/2; cP+=3*a; cL+=2*a*H0
  c3=F['km']*m+m*m/3; a=c3*(F['qw']/2+1)+rm/2; cP+=c3*F['qw']/2+rm/2; cn+=3*a; cL+=2*a*H1
  cP+=cL*(2.02/F['l']+1.01*t); cn+=cL*1.01/t
  cP+=cn*(F['kap']+q/2); cb+=cn/(2*q)
  return cP,cb,cL
if __name__=='__main__':
 for i in [2,3,5,10,20,40,80,120,150,180]:
  F=fields(i)
  best=min((minimize(lambda p:max(eta(F,p)[0]/1,eta(F,p)[1]),p0,method='Nelder-Mead',options=dict(maxiter=4000)) for p0 in ([0,0,0,0],[-3,3,0,0],[-3,3,1,-1])),key=lambda r:r.fun)
  print(i,{k:(np.round(v,3) if False else ['%.3g'%a for a in v] if k=='H' else float('%.3g'%v)) for k,v in F.items()}); print('   s,s5,t,q',np.exp(best.x).round(3),'etaP,etaB,cL',eta(F,best.x))
