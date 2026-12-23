# [float] K2: two-level energy E = |u|^2_w + eps |u_m|^2_{w_m}, w_m = w (1+(x/x0)^2)^m : largest eps for which the LINEAR form stays coercive
import numpy as np, pickle, sys
sys.path.insert(0,'/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2PLAN/scripts')
import k1, k1b
from numpy.polynomial import legendre as P
from scipy.interpolate import BSpline, make_interp_spline
from scipy.linalg import eigh, null_space
from math import comb
xs,out=pickle.load(open(k1.S+'base.pkl','rb'))
deg=9;X=200.
br=np.concatenate([np.arange(0,18,.55),np.geomspace(18,X,28)]); t=np.r_[[0]*deg,br,[X]*deg]; n=len(t)-deg-1
g,wg=P.leggauss(12); a=br[:-1,None];b=br[1:,None]; x=((a+b)/2+(b-a)/2*g).ravel(); wq=((b-a)/2*wg).ravel()
B=[BSpline(t,np.eye(n),deg,extrapolate=False)]
for i in range(7): B.append(B[-1].derivative())
C=np.array([np.nan_to_num(B[i](0.)) for i in (0,2,4,6)]+[np.eye(n)[-1-j] for j in range(6)])
Z=null_space(C/np.linalg.norm(C,axis=1)[:,None]); U=[np.nan_to_num(b_(x))@Z for b_ in B]
cum=lambda F: k1.M.cum(None,F,br,g,wg)
class O: pass
p=np.array([.408,.426,.54,.706,.571,.644,.671,.443,3.534]); o=O(); o.x=x; w=k1b.wt(o,p)
fw=make_interp_spline(np.linspace(0,X,20001),(lambda q:(setattr(q,'x',np.linspace(0,X,20001)),k1b.wt(q,p))[1])(O()),k=5)
def d(f,h=0): return f(x,h)
def forms(i,m,x0):
  b=out[i]; c=b['c']; ks=[make_interp_spline(xs,b['k'][j],k=5) for j in range(5)]; k=[f(x) for f in ks]
  k+= [ks[4](x,1)]
  Q=cum(k[1][:,None]**2)[:,0]; V=cum(k[3][:,None]*U[0]) # 2k'u''-integral = 2(k'u'-k''u+V)
  R=2*(k[1][:,None]*U[1]-k[2][:,None]*U[0]+V)            # int_0^x 2k'u''
  # G(u)= -k^2u''-2kk'u'+Qu'+kR = -(k^2 u')' + Q u' + k R ; dR = 2k'u''
  Dv=[Q,k[1]**2,2*k[1]*k[2]]
  def der(j): # d^j of G, j<=2
    s=0
    k2=[k[0]**2,2*k[0]*k[1],2*(k[1]**2+k[0]*k[2]),2*(3*k[1]*k[2]+k[0]*k[3])]
    for q in range(j+2): s=s-comb(j+1,q)*k2[q][:,None]*U[j+2-q]
    for q in range(j+1): s=s+comb(j,q)*Dv[q][:,None]*U[1+j-q]
    dR=[R,2*k[1][:,None]*U[2],2*k[2][:,None]*U[2]+2*k[1][:,None]*U[3]]
    for q in range(j+1): s=s+comb(j,q)*k[q][:,None]*dR[j-q]
    return s
  G=lambda A_,B_,ww:(A_.T@((ww*wq)[:,None]*B_))
  W0=w; 
  Lu=-U[4]-c*x[:,None]*U[1]+der(0); A0=G(U[0],Lu,W0); G0=G(U[0],U[0],W0)
  s2=1+(x/x0)**2; Wf=make_interp_spline(np.linspace(0,X,20001),fw(np.linspace(0,X,20001))*(1+(np.linspace(0,X,20001)/x0)**2)**m,k=5)
  W,W1,W2=Wf(x),Wf(x,1),Wf(x,2)
  # <d^m Lu,u_m>_W = -int (W u_m)'' u_{m+2} - c int W u_m (x u_{m+1} + m u_m) + int (W u_m)'' d^{m-2}G
  Pm=W[:,None]*U[m+2]+2*W1[:,None]*U[m+1]+W2[:,None]*U[m]; one=np.ones_like(x)
  Am=G(Pm,der(m-2)-U[m+2],one)-c*G(U[m],x[:,None]*U[m+1]+m*U[m],W); Gm=G(U[m],U[m],W)
  Dd=G(U[m+2],U[m+2],W); D0=G(U[2],U[2],W0); con=U[0].T@(w*wq*x*k[0])
  return A0,G0,Am,Gm,Dd,D0,con
for m in (3,4):
 for x0 in (8.,):
  for i in (2,20,180):
    A0,G0,Am,Gm,Dd,D0,con=forms(i,m,x0); Zc=null_space(con[None]/np.linalg.norm(con))
    r=[]
    for e in (1e-3,1e-4,1e-5,1e-6,1e-7,1e-8):
      A=A0+.05*D0+e*(Am+.5*Dd); A=(A+A.T)/2; Gt=G0+e*Gm
      sc=1/np.sqrt(np.diag(Gt)); 
      r.append(round(eigh(Zc.T@A@Zc,Zc.T@Gt@Zc,eigvals_only=True,subset_by_index=[Zc.shape[1]-1]*2)[0],4))
    print('m',m,'x0',x0,'slab',i,'max eig for eps=1e-3..1e-8',r,flush=True)
