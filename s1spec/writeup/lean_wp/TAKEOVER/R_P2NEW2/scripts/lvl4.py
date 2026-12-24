# [float] (a) own evaluation of Lemma 6.3 through the ratio lemma, per slab, with constants from my const.py/kwhere; (b) sharp constant: generalized eigenproblem on a degree-8 spline space (u odd):
#   sup [ all linear terms of (6.1) but rho'', C4F + .25 D^2 + .18 N4^2 ] / (M2^2 + |u'|_w^2)
from lib import *
from scipy.interpolate import BSpline
from scipy.linalg import eigh, null_space
from math import comb
def ratio(K,KK,o1,o2,dk,qR,s=(.9319,1.4942,2.1788),rs=(12,17,37)):
  a,b,c=rs; s3,s4,s5=s; D=np.array([1.,0]); m=np.array([0,1.])
  def up(r,which): 
    M5=D/r+m*(r+s3+s4+s5)*(r+s4+s5)*(r+s5); return M5
  M5=up(a,5); M4=M5/b+m*(b+s3+s4)*(b+s4); M3=M4/c+m*(c+s3); E=D+2*o1*M5+o2*M4; sy=lambda p,q:(np.outer(p,q)+np.outer(q,p))/2
  A=-np.outer(D,D)+o2*np.outer(M5,M5)+o2*sy(M4,D)+sy(E,KK[0]*M4+(3*KK[1]+2*K[0]*K[1])*M3+(3*KK[2]+4*K[1]**2+2*K[0]*K[2]+4*qR*dk+KK[3])*m)
  A+=12*K[1]*K[2]*sy(M4,M3)+(8*(K[2]**2+K[1]*K[3])+6*K[2]*K[3]+2*K[1]*K[4])*sy(M4,m)+.45*np.outer(M4,M4)
  return A[1,1]+A[0,1]**2/(-.25-A[0,0]), -A[0,0]
pr=dict(o1=2.9,o2=7.3,dk=62,qR=3.5,s=(.94,1.5,2.2))
print('stated constants     C4=%.4g  D^2 coeff %.3f'%ratio([5.6,10.4,31.6,384,2740],[31.4,71.3,261,4230],**pr)); print('corrected constants  C4=%.4g  D^2 coeff %.3f'%ratio([5.61,10.4,31.6,392,2770],[31.5,71.3,262,4340],**pr))
def sharp(i,row,p=7,N=(73,60,60)):
  f,l,s=slab(i,row); X=1.9*l; br=np.unique(np.r_[np.linspace(0,24,N[0]),np.geomspace(24,.9*l,N[1]),np.linspace(.9*l,X,N[2]),[13.]]); x,q=quad(br); t=np.r_[[0]*p,br,[X]*p]; n=len(t)-p-1
  B=[BSpline(t,np.eye(n),p)(x,nu=a) for a in range(7)]; Z=np.array([BSpline(t,np.eye(n),p)(0.,nu=a) for a in (0,2,4,6)]); Z/=np.abs(Z).max(1)[:,None]; Nn=null_space(Z); B=[b@Nn for b in B]
  k=kref(f,l,x); S2=1+x*x/64; z,z1,z2=cutf(x,l); w,a,b=lw(x); L1=a+4*x/32/S2; L2=b+2*a*4*x/32/S2+12*(x/32/S2)**2+4/32/S2; om=w*S2**4*z**8
  om1=w*S2**4*(L1*z**8+8*z**7*z1); om2=w*S2**4*(L2*z**8+16*L1*z**7*z1+56*z**6*z1**2+8*z**7*z2)
  Q=cum(k[1][:,None]**2,br)[:,0]; c=tipc(f); R=cum(2*k[1][:,None]*B[2],br); Q2=2*k[1]*k[2]; Q3=2*(k[2]**2+k[1]*k[3]); Q4=6*k[2]*k[3]+2*k[1]*k[4]
  kk=[sum(comb(j,m)*k[m]*k[j-m] for m in range(j+1)) for j in range(4)]; d_=lambda v,M:v[:,None]*M
  P=-(d_(kk[0],B[4])+3*d_(kk[1],B[3])+3*d_(kk[2],B[2])+d_(kk[3],B[1]))+d_(k[2],R)+d_(4*k[1]**2+2*k[0]*k[2],B[2])+d_(2*k[0]*k[1],B[3])
  g=lambda v,A,C:(lambda M:(M+M.T)/2)(A.T@d_(q*v,C)); one=np.ones_like(x); dd=-3.5*c+3.5*k[1]**2+.5*(c*x-Q)*L1
  D2=g(om,B[6],B[6]); N4=g(om,B[4],B[4]); m2=g(w,B[2],B[2]); G=m2+g(w,B[1],B[1])
  A=-D2+g(om2,B[5],B[5])-g(om2,B[4],B[6])+g(om,B[6],P)+g(2*om1,B[5],P)+g(om2,B[4],P)+g(om*dd,B[4],B[4])+g(om,B[4],d_(6*Q2,B[3])+d_(4*Q3,B[2])+d_(Q4,B[1]))
  s=1/np.sqrt(np.diag(G)); sc=lambda M:M*s[:,None]*s
  def gen(A_,G_):   # discard directions where the Gram matrix is numerically singular
    gv,gV=np.linalg.eigh(sc(G_)); keep=gv>1e-12*gv[-1]; T=gV[:,keep]/np.sqrt(gv[keep]); return np.linalg.eigvalsh(T.T@sc(A_)@T)
  e=gen(A+.25*D2+.18*N4,G)
  # check of N4 <= M4
  M4=g(w*S2**2*z**4,B[4],B[4]); r=gen(N4,M4+1e-14*G)[-1]
  return e[-1],e[-3:],r,n
for i in (2,90,180):
  for N in ((49,45,45),(73,70,70)): v=sharp(i,0,N=N); print('slab',i,'n',v[3],'sharp constant %.4g'%v[0],'top3',v[1],'sup N4^2/M4^2 = %.4g'%v[2],flush=True)
