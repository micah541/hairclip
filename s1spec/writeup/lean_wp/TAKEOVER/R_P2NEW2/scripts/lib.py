# [float] own code (only the base loader of the project is used)
import sys, json, numpy as np
sys.dont_write_bytecode=True
S4='/home/claude/s1spec/step4'; sys.path.insert(0,S4+'/t1')
from polstore import load_slab
XT=np.array([float.fromhex(v) for v in json.load(open(S4+'/p2/out_v42/tip_knots.json'))['xtip']])
ND=np.array([0,2,4,6,8,10,13,16.]); PH=np.array([0,.45,.5,.7,.6,.65,.6,5/32]); SL=np.diff(PH)/np.diff(ND); IN=np.r_[0,np.cumsum((PH[1:]+PH[:-1])/2*np.diff(ND))]
def lw(x):   # w, w'/w, w''/w
  i=np.clip(np.searchsorted(ND,x,side='right')-1,0,6); t=np.minimum(x,16)-ND[i]; p=np.where(x<=16,PH[i]+SL[i]*t,2.5/np.maximum(x,16)); q=np.where(x<=16,SL[i],-2.5/np.maximum(x,16)**2)
  L=np.where(x<=16,IN[i]+PH[i]*t+SL[i]*t*t/2,IN[-1]+2.5*np.log(np.maximum(x,16)/16)); return np.exp(-L),-p,p*p-q
def cutf(x,l):
  z=np.clip((x/l-1.02)/.88,0,1); return 1-10*z**3+15*z**4-6*z**5,-30*z*z*(1-z)**2/.88/l,-(60*z-180*z*z+120*z**3)/(.88*l)**2
def slab(i,row):
  SP,d=load_slab(S4+'/t1/polished_v2/slab_%03d.pkl'%i); SP.R.mesh.xtip=XT; n=SP.R.n
  r=np.array([float(v.mid()) for v in SP.Yn[row]]); y,l=r[:n],r[n]; return (lambda x,m:SP.R.eval_at(y,l,x,m)),l,r[n+1:]
def kref(f,l,x,M=5): inn=x<l; y=np.where(inn,x,2*l-x); return [f(y,m)*np.where(inn,1,(-1)**m) for m in range(M)]
gg,gw=np.polynomial.legendre.leggauss(8)
def quad(br): a,b=br[:-1,None],br[1:,None]; return ((a+b)/2+(b-a)/2*gg).ravel(),((b-a)/2*gw).ravel()
P=np.polynomial.legendre; IM=np.array([[P.legval(a,P.legint(np.eye(8)[j],lbnd=-1)) for j in range(8)] for a in gg])@np.linalg.inv(P.legvander(gg,7))
def cum(F,br):
  F=F.reshape(len(br)-1,8,-1); H=(np.diff(br)/2)[:,None,None]; loc=np.einsum('ij,ejk->eik',IM,F)*H; tot=np.einsum('j,ejk->ek',gw,F)*H[:,0]
  return (loc+np.vstack([np.zeros((1,F.shape[2])),np.cumsum(tot,0)[:-1]])[:,None]).reshape(-1,F.shape[2])
def tipc(f): z=np.array([0.]); a,b,c=f(z,0)[0],f(z,2)[0],f(z,4)[0]; return -(c+a*a*b)/a
