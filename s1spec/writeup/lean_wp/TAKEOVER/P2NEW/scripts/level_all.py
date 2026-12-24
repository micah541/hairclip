# [float] level-m inequality: provable constants (weighted chain interpolation) :  1/2 d|u_m|^2 <= -th|u_{m+2}|^2 - r|u_m|^2 + C(|u|^2+|u''|^2) + residual
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *
from math import comb
wt=Wt([0,2,4,6,8,10,13,16],[0,.45,.5,.7,.6,.65,.6,5/32])
g=xs; w,w1,_=wt(g); sg=1+(g/8)**2; dw=w1/w; ds=2*g/64/sg
def tab(i,j,m):
  k=K[i,j]; c=cc(i,j); kd=lambda n:k[n]
  Q=np.r_[0,np.cumsum((k[1][1:]**2+k[1][:-1]**2)/2*np.diff(g))]
  k2=[sum(comb(n,p)*kd(p)*kd(n-p) for p in range(n+1)) for n in range(m+1)]
  Qd=[Q]+[sum(comb(n,p)*kd(1+p)*kd(1+n-p) for p in range(n+1)) for n in range(m)]
  om=sg**m; o1=dw+m*ds; o2=np.gradient(o1,g)+o1**2            # omega/w, omega'/omega, omega''/omega
  o2=np.where(np.abs(o2)>2,2,o2)
  T={}                                                            # (a,b)-> list of |f| ; density omega f u_a u_b ; keep signed diagonal T for (m,m)
  def add(a,b,f): a,b=min(a,b),max(a,b); T[a,b]=T.get((a,b),0)+f
  add(m+1,m+1,np.maximum(o2,0)); add(m,m+2,np.abs(o2))
  diag=.5*o1*(c*g-Q)+(.5-m)*(c-k[1]**2)
  for i_ in range(m+1):
    f=comb(m,i_)*k2[i_]; add(m+1,m+1-i_,np.abs(f)); add(m,m+1-i_,np.abs(o1*f)) if m+1-i_!=m else None
    if m+1-i_==m: diag=diag+o1*f
  for i_ in range(2,m+1): add(m,m+1-i_,np.abs(comb(m,i_)*Qd[i_]))
  sup=None
  for i_ in range(m):                                             # k^(i) R^(m-i)
    l=m-i_
    for p in range(l): 
      f=2*comb(m,i_)*comb(l-1,p)*kd(i_)*kd(1+p); b=2+l-1-p
      if b==m: diag=diag+f
      else: add(m,b,np.abs(f))
  I=lambda F:np.sum((F[1:]+F[:-1])/2*np.diff(g))
  rR=2*np.sqrt(I(k[1]**2/w)); km=np.sqrt(I(w*om*kd(m)**2)); xk=g*kd(m)+m*kd(m-1); fk=np.sqrt(I(w*om*xk**2)); nx=np.sqrt(I(w*(g*k[0])**2))
  return T,diag,rR*km,fk,nx
s2=(w1/w)
def const(m,sl=[(i,j) for i in range(2,181,2) for j in (0,2)],X1=14.):
  near=g<=X1; far=~near; Tn={};Tf={}; dn=-9;df=-9; Rk=0;Fk=0
  for i,j in sl:
    T,diag,a,fk,nx=tab(i,j,m); Rk=max(Rk,a); Fk=max(Fk,8*nx*fk)
    P=lambda a: sg**(a-2.) if a>=2 else np.ones_like(g)
    W=lambda a: sg**min(a,m)
    for key,f in T.items():
      a_,b_=key; F=f*sg**m
      Tn[key]=max(Tn.get(key,0),(F/np.sqrt(P(a_)*P(b_)))[near].max()); Tf[key]=max(Tf.get(key,0),(F/np.sqrt(W(a_)*W(b_)))[far].max())
    df=max(df,diag[far].max()); dn=max(dn,((np.maximum(diag+.1875,0))*sg**m/P(m))[near].max())
  # chain slopes
  sP=[np.max(np.abs(dw+(a-2)*ds)*sg**.5) for a in range(2,m+3)]; sW=[np.max(np.abs(dw+a*ds)*sg**.5) for a in range(0,m+1)]; so=np.max(np.abs(dw+m*ds))
  def chain(p,d,s):                                               # N_0=p,N_n=d, N_a^2<=N_{a-1}N_{a+1}+s_a N_{a-1}N_a  -> maximal interior
    n=len(s)-1; N=np.maximum(p,d)*np.ones(n+1)*1e3; N[0]=p;N[n]=d
    for _ in range(150):
      for a in range(1,n): b=s[a]*N[a-1]; N[a]=min(N[a],(b+np.sqrt(b*b+4*N[a-1]*N[a+1]))/2)
    return N
  s11=np.max(np.abs(dw))
  def bound(A,B,N,Dd,noth=False):
    P=chain(B,Dd,sP); PP={a:P[a-2] for a in range(2,m+3)}; PP[1]=(s11*A+np.sqrt(s11**2*A*A+4*A*B))/2
    Wn=chain(A,N,sW); WW={a:Wn[a] for a in range(0,m+1)}; WW[m+2]=Dd; WW[m+1]=(so*N+np.sqrt(so*so*N*N+4*N*Dd))/2
    z=sum(c*PP[a]*PP[b] for (a,b),c in Tn.items())+sum(c*WW[a]*WW[b] for (a,b),c in Tf.items())
    return -Dd*Dd+z+df*N*N+dn*PP[m]**2+Rk*B*N+Fk*A*N
  return bound,dict(df=df,dn=dn,Rk=Rk,Fk=Fk,Tn=Tn,Tf=Tf,sP=sP,sW=sW,so=so)
if __name__=='__main__':
  for m in [int(v) for v in sys.argv[1:]]:
    bd,info=const(m); print('m',m,'far damping',info['df'],'near diag',info['dn'],'Rk',info['Rk'],'Fk',info['Fk'])
    print(' near',{k_:round(v,2) for k_,v in info['Tn'].items()}); print(' far ',{k_:float('%.2g'%v) for k_,v in info['Tf'].items()})
    print(' chain slopes',np.round(info['sP'],2),np.round(info['sW'],2),round(info['so'],2))
    for r,th in ((.06,.3),):
      best=0
      for A,B in ((1,.1),(1,.3),(1,1),(1,3),(.3,1),(.1,1),(1e-3,1)):
        for N in np.geomspace(1e-1,1e6,26):
          for Dd in np.geomspace(1e-1,1e7,26):
            v=(bd(A,max(B,1e-6),N,Dd)+r*N*N+th*Dd*Dd)/(A*A+B*B)
            if v>best: best=v;arg=(A,B,N,Dd)
      print('  r',r,'th',th,'C=%.3g'%best,arg,flush=True)
