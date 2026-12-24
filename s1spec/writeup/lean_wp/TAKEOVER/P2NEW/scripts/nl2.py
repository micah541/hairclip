# [float] nonlinear terms of PROOF_v2 with N_0<=1e-12, N_4<=1.5e-6 only (no level 3): chain n_a, sup bounds, eps_0, level-4 sources, l-l~, X_inf, bracket, drift
import json,os,numpy as np,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from closure2 import J,K,KK,sn,mx,KP
from fe import Wt
wt=Wt([0,2,4,6,8,10,13,16],[0,.45,.5,.7,.6,.65,.6,5/32])
Y,N4=[float(v) for v in (sys.argv[1:3] or (1e-12,1.5e-6))]
sn=[max(s,(2*a+2)*.52) for a,s in zip((1,2,3),sn)]         # zone part with zeta^{2a+2}: (2a+2) sup|zeta'| sigma^{1/2} (<=.52) + smaller
def chain(Y,N4):
  n=[Y,N4,N4,N4,N4]
  for _ in range(400):
    for a in (1,2,3): b=sn[a-1]*n[a-1]; n[a]=min(n[a],(b+np.sqrt(b*b+4*n[a-1]*n[a+1]))/2)
  return n
n=chain(Y,N4)
W=lambda t,j: wt(np.array([t]))[0][0]*(1+(t/8)**2)**j
def sup_(j,x,h=None):                                        # |u_j|(x), x<=1.02 l~, cell to the left (or [0,h])
  best=9e9
  for h in (.125,.25,.5,1,2,4,x/8,x/4,x/2):
    if h<=0 or h>max(x,1.5): continue
    lo=lambda j:min(W(t,j) for t in np.linspace(max(x-h,0),max(x,h),17))/1.02
    best=min(best,n[j]**2/h/lo(j)+2*n[j]*n[j+1]/np.sqrt(lo(j)*lo(j+1)))
  return best**.5
xx=np.r_[.25,.5,1,1.5,2,3,4,5,6,8,10,13,16,20,30,45,60,120,300,454]; far=np.r_[xx,1e3,1e4,1e5,3.77e5]
sg=lambda x:1+(x/8)**2
out=[]
print('chain n0..n4',['%.2e'%v for v in n],'slopes',np.round(sn,2))
for j in (J[0],[q for q in J if q['slab']==60][0],[q for q in J if q['slab']==120][0],[q for q in J if q['slab']==180][-1]):
  l=j['l']; X=np.unique(np.r_[xx[xx<l],np.geomspace(20,1.02*l,25)]); s={b:np.array([sup_(b,x) for x in X]) for b in (0,1,2,3)}
  km=j['km_l']/l; h=sup_(0,l); dl=(h+3.3e-14)/km
  P=[None]+[max((s[b]*sg(X)**((b-1)/2)).max(),0) for b in (1,2,3)]      # on [0,1.02 l]
  # zone: u_b(x)= +-u_b(y)+2k_b^* dl ; sigma^{(b-1)/2}(x)<=(sigma(1.9l)/sigma(y))^{..}
  yy=np.geomspace(.1*l,.98*l,12); Pz=[None]+[max(sup_(b,y)*sg(2*l-y)**((b-1)/2) for y in yy)+2*j['K%d'%b]*sg(.1*l)**(-(b+1)/2)*dl*sg(1.9*l)**((b-1)/2)*1 for b in (1,2,3)]
  Pm=[None]+[max(a,b) for a,b in zip(P[1:],Pz[1:])]
  S=j['c2']*n[2]**2*3; U2=1.8*n[2]                            # |u''|_{w,[0,1.9l]} <= sqrt3 n2 +...
  Xi=2*j['dk']*U2+S; X1=2*K[1]*P[2]+P[2]**2; g=j['xk']*Y; dc=KP*g
  kN=max(sup_(1,x)*K[0]/sg(x)**.5 for x in X)+Pm[1]**2/3
  e0=kN*(2+.7+.1)+(.35*Xi+.5*X1)+dc*4.5; f0=j['kw']*S
  # level 4 sources
  from math import factorial as F
  src=0
  for i in range(4):
    for a in range(4-i):
      b=3-i-a; lo,hi=sorted((a+1,b+1)); src+=F(3)//F(i)//F(a)//F(b)*K[i]*Pm[lo]*n[hi]
  src+=Pm[1]**2*n[4]+6*Pm[1]*Pm[2]*n[3]+2*Pm[2]**2*n[2] + j['qR']*S+2*K[1]*Pm[2]*n[2]+2*K[0]*Pm[2]*n[3]
  diag=.4*Xi+4*X1+Xi*0
  s3=6*(2*K[2]*Pm[2]*n[3]+2*K[1]*Pm[3]*n[3]+2*Pm[2]*Pm[3]*n[3])+4*(2*K[3]*Pm[2]*n[2]+4*K[2]*Pm[2]*n[3]+2*K[1]*Pm[2]*n[4]+2*Pm[2]*Pm[3]*n[3]+2*Pm[2]**2*n[4])+(2*K[4]*Pm[1]*n[2]+6*K[3]*Pm[1]*n[3]+6*K[2]*Pm[1]*n[4]+6*Pm[1]*Pm[3]*n[4])
  e5=2*K[1]*Pm[1]+2*Pm[1]*Pm[2]
  print('slab',j['slab'],'l %.4g'%l,'|u(l)| %.1e |l-l~| %.1e rel %.1e'%(h,dl,dl/l),'sup|u_b|s^{(b-1)/2} in',['%.1e'%v for v in P[1:]],'zone',['%.1e'%v for v in Pz[1:]],'X_inf %.1e S %.1e'%(Xi,S),
   '\n    bracket need %.1e | eps0 %.1e  forcing kS %.1e (s2 1.2e-14) | level4 src %.1e + %.1e (residual 2.6e-8) diag %.1e u5-coef %.1e'%(dc*1.9*l+Xi+3e-15,e0,f0,src,s3,diag,e5), 'min|k| slack: sup|u1| at l %.1e vs km %.1e'%(sup_(1,l),km))
print('drift |ln lam/lam~| <=',KP*mx('xk')*Y*26.8,' 4x:',4*KP*mx('xk')*Y*26.8)
