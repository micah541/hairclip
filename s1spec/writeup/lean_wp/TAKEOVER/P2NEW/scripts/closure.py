# [float] first-touch closure: explicit inequalities of PROOF section 6 (monotone in every input)
import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fe import *
from math import comb
wt=Wt([0,2,4,6,8,10,13,16],[0,.45,.5,.7,.6,.65,.6,5/32])
g=np.unique(np.r_[xs,np.geomspace(500,4.6e5,1500)]); w,w1,w2=wt(g); sg=1+(g/8)**2
I=lambda F,x=g: np.sum((F[1:]+F[:-1])/2*np.diff(x))
R=np.array([[float(v) for v in l.split()[:6]] for l in open('out/resid.txt') if l[0]!='#'])
print('slabs with residual',int(R[0,0]),int(R[-1,0]),len(R))
s1,s2,s3,s4=[R[:,k].max() for k in (1,2,3,4)]
r0,th0,KK=.06,.05,8.; DT=27.15-.44048
dw=np.max(np.abs(w1/w)); nw=np.max(np.maximum(w2/w,0))/2
# base constants over sampled slabs
xs_=xs; ws,_,_=wt(xs); ss=1+(xs/8)**2
Kj=[np.max([np.max(np.abs(K[i,0,j])*ss**(j/2+.5)) for i in range(2,181,6)]) for j in range(6)]
nx=max(np.sqrt(I(ws*(xs*K[i,0,0])**2,xs)) for i in range(2,181,3)); dk=max(np.sqrt(I(K[i,0,1]**2/ws,xs)) for i in range(2,181,3)); kn=max(np.sqrt(I(ws*K[i,0,0]**2,xs)) for i in range(2,181,3))
c2=np.max(1/(w*sg**2))
print('|w\'/w|',dw,'sup w\'\'+/2w',nw,'|xk|_w',nx,'|k\'/sqrt w|',dk,'|k|_w',kn,'sup 1/(w sg^2)',c2,'Kj',np.round(Kj,2))
A0,N30,N40=7.9e-15*1.01,2.1e-12,1.6e-10       # initial (switch0)
def sup_(j,N,x,far=False):                    # |u_j|(x) from N_j,N_{j+1} on a cell [x,x+h] or [x-h,x], weights w sg^j
  W=lambda t,j: wt(np.array([t]))[0][0]*(1+(t/8)**2)**j
  best=9e9
  for h in (.125,.25,.5,1,2,4,x/8,x/4,x/2):
    if h<=0 or h>max(x,1.5): continue
    lo=lambda j:min(W(t,j) for t in np.linspace(max(x-h,0),max(x,h),9))/1.02
    v=N[j]**2/h/lo(j)+2*N[j]*N[j+1]/np.sqrt(lo(j)*lo(j+1)); best=min(best,v)
  return np.sqrt(best)
def N1of(A,B): return np.sqrt(A*B+nw*A*A)
def close(resfac=1.,eps0=0.,eps3=0.,eps4=0.):
  s=[resfac*v for v in (s1,s2,s3,s4)]
  # level 0: y'<= -2r y -2 th B^2 +2[s1 N1+s2 A]+2 eps0(A^2+B^2);  half of th kept for the integral
  B=np.geomspace(1e-16,1e-9,4000)
  A=A0
  def rhs(A): return np.max(-(r0-eps0)*A*A-(th0/2-eps0)*B*B+s[0]*N1of(A,B)+s[1]*A)
  lo,hi=1e-15,1e-8                              # max over A,B of the forcing part Phi=(s1 N1+s2 A - th/2 B^2 - a A^2) with rate r'=.04
  AA=np.geomspace(1e-16,1e-9,1500); F=max(np.max(-(.02-2*eps0)*a*a-(th0/2-eps0)*B*B+s[0]*N1of(a,B)+s[1]*a) for a in AA)
  rp=.04; Y0=A0**2+2*F/(2*rp)*(1-np.exp(-2*rp*DT)); IB=Y0/th0     # sup y0 and sup int e^{-2rp(t-s)} B^2 <= Y0/th0
  # level m : y' <= -2 r y -2 th D^2 +2C(A^2+B^2)+2 res ; res=s(D+2o1 P+o2 N) <= spend th/2
  out=[Y0**.5]
  for m,C,th,sr,N0,epsm in ((3,1.1e4,.3,s[2],N30,eps3),(4,9.05e4,.3,s[3],N40,eps4)):
    o1,o2,ii=.34 if m==3 else .24,1.3,.2       # |omega'/omega|, |omega''/omega| (level.py)
    Nn=np.geomspace(1e-14,1e-4,900); Dd=np.geomspace(1e-14,1e-4,900)[:,None]
    P=np.sqrt(Nn*Dd+o2/2*Nn*Nn); f=np.max(-(.02-epsm)*Nn**2-(th/2-epsm)*Dd**2+sr*(Dd+2*o1*P+o2*Nn))
    y=N0**2+2*C*(Y0/(2*rp)+IB)+2*f/(2*rp); out.append(y**.5)
  return out,F
def chain(Y,N3,N4):
  # N0=A; N3 known: interior N1,N2 from N_a^2<=N_{a-1}N_{a+1}+s_a N_{a-1}N_a
  s=[1.14,.93,.72,.51]; N1,N2=N3,N3
  for _ in range(300): 
    b=s[1]*Y; N1=min(N1,(b+np.sqrt(b*b+4*Y*N2))/2); b=s[2]*N1; N2=min(N2,(b+np.sqrt(b*b+4*N1*N3))/2)
  return [Y,N1,N2,N3,N4]
def report(resfac):
  (Y,N3,N4),F=close(resfac); N=chain(Y,N3,N4); print('--- residual x%g: |u|_w<=%.3e N1 %.2e N2 %.2e N3 %.2e N4 %.2e'%(resfac,*N))
  print('  sup|u_j| at x=0+,5,20,60,200,700,3000,3.5e5'); T={}
  for j in range(4): T[j]=[sup_(j,N,x) for x in (.5,5,20,60,200,700,3000,3.5e5)]; print('   j',j,['%.1e'%v for v in T[j]])
  g_=nx*Y; drift=KK*g_*DT; print('  |g|<=%.2e  |ln lam/lam~|<=%.2e  clock rel %.2e (room vs 1.21e-5: %.0f)'%(g_,drift,4*drift,1.21e-5/4/drift))
  # nonlinear: P_j=sup |u_j| sg^{(j-1)/2}
  xx=np.r_[.5,1,2,3,4,6,8,10,13,16,20,30,60,120,300,1e3,1e4,1e5,4.4e5]
  P=[max(sup_(j,N,x)*(1+(x/8)**2)**((j-1)/2) for x in xx) for j in range(4)]
  Rm=2*dk; S=c2*N[2]**2
  # level 0: |(wu)'|(k u'^2+u'^3/3)+w|u|(|u'|(R+S)+k S)  <= p1*k0*(|u'|+dw|u|)|u'| ... ; N1^2<= .5(A^2+B^2)+nw A^2 ; R<=Rm*B, w-norm of u: |u'|_w sup|u| -> p0 local sup*..
  k0=Kj[0]; p1=P[1]; q=(.5+nw)
  e0=(k0*p1+p1**2/3)*(q+dw*(.5+q/2))+ (Rm*0.5)*max(sup_(1,N,x) for x in xx)+S*(1+q)/2*1 
  e0+= 0
  eS=kn*c2*N[2]*1.0                               # |int w u k S|<=A|k|_w S(inf)<=A kn c2 N2^2 : absolute term
  e0b=KK*g_/2*np.max(np.abs(w+g*w1)/w)           # feedback cubic
  print('  level-0 nonlinear/reserve: eps0=%.2e feedback %.2e reserve 0.01 ; absolute kS term %.2e against s1=%.2e'%(e0,e0b,kn*c2*N[2]**2,s1))
  # level m Leibniz bound of |d^{m-2}N|_{omega}: products (binomial count) of sup P_j and L2 N_j with base Kj
  for m in (3,4):
    n=m-1; Pk=[Kj[a] for a in range(6)]; tot=0
    from itertools import product
    for a in range(n+1):
      for b in range(n+1-a):
        c=n-a-b; co=comb(n,a)*comb(n-a,b); i_,j_=sorted((b+1,c+1)); tot+=co*Pk[a]*P[i_]*N[j_]     # (k u'^2)^{(n)}
        i=[a+1,b+1,c+1]; i.sort(); tot+=co/3*P[i[0]]*P[i[1]]*N[i[2]]
    tot2=sum(comb(m-2,a)*(Rm*N[2])*N[a+1] for a in range(m-1))*3+S*sum(N[a+1] for a in range(m-1))+S*Kj[m-2]*kn*50+20*max(Kj)*P[2]*N[2]
    print('  level %d nonlinear source |d^%d N| <= %.2e vs residual %.2e'%(m,m-2,tot+tot2,(s3,s4)[m-3]))
  fb=KK*g_*max(np.sqrt(I(ws*ss**4*(xs*K[i,0,4]+4*K[i,0,3])**2,xs)) for i in range(2,181,12)); print('  (feedback x k at level 4 is inside C4)',fb)
  return N
if __name__=='__main__':
  print('sup s1 %.3e |phi S1| %.3e rho_x %.3e rho_xx %.3e'%(s1,s2,s3,s4))
  for rf in (1,3,10,100): report(rf)
