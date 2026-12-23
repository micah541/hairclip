# [float] R_P2NEW: own code. Base read from the store (loader only); everything else written here from the formulas re-derived in REVIEW.
# (A) level-0 form WITH the cut-off, on u in [0,l] extended past the far tip by the true reflection law; (B) sizes of the dropped cross terms.
import sys, json, numpy as np
from scipy.interpolate import BSpline
from scipy.linalg import eigh
S4='/home/claude/s1spec/step4'; sys.path.insert(0,S4+'/t1')
from polstore import load_slab
XT=np.array([float.fromhex(v) for v in json.load(open(S4+'/p2/out_v42/tip_knots.json'))['xtip']])
ND=np.array([0,2,4,6,8,10,13,16.]); PH=np.array([0,.45,.5,.7,.6,.65,.6,5/32])
def phi1(x): return np.where(x<=16,np.interp(x,ND,PH),2.5/np.maximum(x,16))
def phi2(x):
  s=np.diff(PH)/np.diff(ND); i=np.clip(np.searchsorted(ND,x,side='right')-1,0,6); return np.where(x<=16,s[i],-2.5/np.maximum(x,16)**2)
def phi(x):
  s=np.diff(PH)/np.diff(ND); I=np.r_[0,np.cumsum((PH[1:]+PH[:-1])/2*np.diff(ND))]; i=np.clip(np.searchsorted(ND,x,side='right')-1,0,6); t=np.minimum(x,16)-ND[i]
  return np.where(x<=16,I[i]+PH[i]*t+s[i]*t*t/2,I[-1]+2.5*np.log(np.maximum(x,16)/16))
def w3(x): w=np.exp(-phi(x)); p=phi1(x); return w,-p*w,(p*p-phi2(x))*w
def step(z,a,b):
  t=np.clip((z-a)/(b-a),0,1); return 1-t**3*(10-15*t+6*t*t), -30*t*t*(1-t)**2/(b-a), -(60*t-180*t*t+120*t**3)/(b-a)**2
def slab(i,row):
  SP,d=load_slab(S4+'/t1/polished_v2/slab_%03d.pkl'%i); SP.R.mesh.xtip=XT; n=SP.R.n
  r=np.array([float(v.mid()) for v in SP.Yn[row]]); y,l=r[:n],r[n]
  f=lambda x,m: SP.R.eval_at(y,l,x,m); return f,l,r[n+1:],d
gg,gw=np.polynomial.legendre.leggauss(8)
def quad(br):
  a,b=br[:-1,None],br[1:,None]; return ((a+b)/2+(b-a)/2*gg).ravel(),((b-a)/2*gw).ravel()
P=np.polynomial.legendre; IM=np.array([[P.legval(a,P.legint(np.eye(8)[j],lbnd=-1)) for j in range(8)] for a in gg])@np.linalg.inv(P.legvander(gg,7))
def cum(F,br):
  F=F.reshape(len(br)-1,8,-1); H=(np.diff(br)/2)[:,None,None]; loc=np.einsum('ij,ejk->eik',IM,F)*H; tot=np.einsum('j,ejk->ek',gw,F)*H[:,0]
  return (loc+np.vstack([np.zeros((1,F.shape[2])),np.cumsum(tot,0)[:-1]])[:,None]).reshape(-1,F.shape[2])
def run(i,row,K=8.,th=.05,cut=True,verbose=True):
  f,l,sc,d=slab(i,row)
  # breakpoints on [0,l], symmetric partner of the zone, to 1.9 l
  br0=np.unique(np.r_[np.arange(0,16,.5),np.geomspace(16,.1*l,14 if l<1e3 else 60),np.linspace(.1*l,l,60)]); dg=5
  t=np.r_[[0]*dg,br0,[l]*dg]; nb=len(t)-dg-1; B=[BSpline(t,np.eye(nb),dg)]
  B+=[B[0].derivative(j) for j in (1,2)]
  yz=np.sort(2*l-br0[(br0>=.1*l*(1-1e-12))]); br=np.r_[br0,yz[1:]]; x,q=quad(br); inn=x<l; yy=np.where(inn,x,2*l-x)
  k=[f(yy,m)*np.where(inn,1,(-1)**m) for m in range(5)]
  c=-(f(np.array([0.]),4)[0]+f(np.array([0.]),0)[0]**2*f(np.array([0.]),2)[0])/f(np.array([0.]),0)[0]
  kl=f(np.array([l]),0)[0]; ul=B[0](l)
  U=[]
  for m in range(3):
    b=B[m](yy); ex=-(-1.)**m*b+2*np.outer((-1.)**m*f(yy,m)/kl,ul); U.append(np.where(inn[:,None],b,ex))
  fr=np.array([B[0](0.),B[2](0.)]); from scipy.linalg import null_space
  Z=null_space(fr/np.linalg.norm(fr,axis=1)[:,None]); U=[u@Z for u in U]
  Q=cum(k[1][:,None]**2,br)[:,0]; Ql=np.interp(l,x,Q); V=cum(k[3][:,None]*U[0],br)
  w,w1,w2=w3(x); z,z1,z2=step(x/l,1.02,1.9) if cut else (np.ones_like(x),0*x,0*x); z1=z1/l; z2=z2/l/l
  W=w*z*z; W1=w1*z*z+2*w*z*z1; W2=w2*z*z+4*w1*z*z1+2*w*(z1*z1+z*z2)
  g=lambda a,A,C:(A*(a*q)[:,None]).T@C
  F=-g(W,U[2],U[2])-2*g(W1,U[1],U[2])-g(W2,U[0],U[2])+g(W*k[0]**2,U[1],U[1])+g(W1*k[0]**2+2*W*k[0]*k[1],U[0],U[1])
  F+=.5*g(W1*(c*x-Q)+W*(c-k[1]**2),U[0],U[0])-2*g(W*k[0]*k[2],U[0],U[0])+2*g(W*k[0],U[0],V)
  # moving cut-off: only d/dtau of zeta^2 : 1/2 (zeta^2)'(-x l_tau/l), l_tau=c l-Q(l)
  F+=.5*g(w*2*z*z1*(-x)*(c*l-Ql)/l,U[0],U[0]); F=(F+F.T)/2
  G=g(W,U[0],U[0]); G=G+1e-13*np.trace(G)/len(G)*0*np.eye(len(G)); D=g(W,U[2],U[2])
  C2=U[0].T@(W*q*x*k[0]); C1=U[0].T@(w*z*q*x*k[0])
  sc_=1/np.sqrt(np.diag(G)); N=lambda M:M*sc_[:,None]*sc_[None,:]
  top=lambda M:-eigh(N(M),N(G),eigvals_only=True,subset_by_index=[len(G)-1]*2)[0]
  zone=(x>1.02*l)
  r=dict(slab=i,l=l,c=c,lam=float(np.exp(sc[0])),t=sc[2],rate_true=top(F+th*D-K*np.outer(C2,C2)),rate_g1=top(F+th*D-K*np.outer(C1,C1)))
  nm=lambda a,s=1.:float(np.sqrt(np.sum((q*a*a*s))))
  r.update(xk=nm(x*k[0],w),xk_zone=nm(x*k[0]*(zone&(x<1.9*l)),w), xk_e=nm(x*k[0]*z*(1-z),w), dkw=nm(k[1],1/w), dk_tip=nm(k[1]*(x<60),1/w), k3w=nm(k[3]*(x<1.02*l),1/w), k_zone=nm(k[0]*zone,w), Ql=Ql,kl=kl)
  x_=np.linspace(1.02*l,1.9*l,2000); br_=(x_/l)*Ql-np.interp(x_,x,Q); r['minbracket']=br_.min(); r['argmin/l']=x_[br_.argmin()]/l
  return r
if __name__=='__main__':
  for i,row in ((2,0),(2,4),(3,0),(6,0),(20,4),(60,4),(120,4),(180,8)):
    a=run(i,row); print({k:(v if isinstance(v,int) else float('%.4g'%v)) for k,v in a.items()},flush=True)
