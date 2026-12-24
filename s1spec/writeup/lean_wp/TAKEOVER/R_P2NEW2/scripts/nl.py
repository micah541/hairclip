# [float] third NL group of sec. 6, own evaluation: pointwise products of |k_j(x)|, sup bounds of u_1..u_3 (cell Sobolev; zone by reflection of the exact solution) and the weights; every slab, rows 0 and 8
from lib import *
Y,N4=1.1e-12,1.5e-6
def chain(s): 
  n=[Y]+[N4]*4
  for _ in range(500):
    for a in (1,2,3): b=s[a-1]*n[a-1]; n[a]=min(n[a],(b+np.sqrt(b*b+4*n[a-1]*n[a+1]))/2)
  return n
nold=chain((1.6,2.4,3.2)); n=chain((1.81,2.47,3.14)); print('chain stated slopes',['%.3g'%v for v in nold],' correct slopes',['%.3g'%v for v in n])
def cell(a,x):
  best=np.full(x.shape,9e99)
  for h in (.25,.5,1,1.5,2,3,5,x/8,x/4,x/2):
    lo=np.maximum(x-h,0); hi=np.maximum(x,h); t=lo[:,None]+(hi-lo)[:,None]*np.linspace(0,1,17); w=lw(t)[0]; S2=1+t*t/64; m0=(w*S2**a).min(1); m1=(w*S2**(a+1)).min(1)
    best=np.minimum(best,n[a]**2/((hi-lo)*m0)+2*n[a]*n[a+1]/np.sqrt(m0*m1))
  return np.sqrt(best)
def one(i,row):
  f,l,s=slab(i,row); xc=np.unique(np.r_[np.linspace(0,30,121),np.geomspace(30,1.02*l,120)]); xz=np.linspace(1.0*l,1.899*l,300); dl=(cell(0,np.array([l]))[0]+3.3e-14)/abs(f(np.array([l]),0)[0])
  o=[]
  for x,zone in ((xc,0),(xz,1)):
    k=kref(f,l,x); S=np.sqrt(1+x*x/64); z=cutf(x,l)[0]
    if zone: y=2*l-x; u=[None]+[cell(b,y)+2*np.array([abs(f(np.linspace(max(v-1e-3*l,0),min(v+1e-3*l,l),9),b)).max() for v in y])*dl for b in (1,2,3)]
    else: u=[None]+[cell(b,x) for b in (1,2,3)]
    K=[abs(v) for v in k]; e=[S**4*z**4/(S**a*z**(1+.75*a)) for a in range(5)]; e[1]=S**3*z**4/z**1.75
    # u^(b) in L2 with weight n_b: ratio om^(1/2)/(w sigma^b zeta^(2+3b/2))^(1/2)
    A=6*(2*K[2]*u[2]*e[3]*n[3]+2*K[1]*u[3]*e[3]*n[3]+2*u[2]*u[3]*e[3]*n[3])
    B=4*(2*K[3]*u[2]*e[2]*n[2]+4*K[2]*u[2]*e[3]*n[3]+2*K[1]*u[2]*n[4]+2*u[3]*u[2]*e[3]*n[3]+2*u[2]**2*n[4])
    C=2*K[4]*u[1]*e[2]*n[2]+6*K[3]*u[1]*e[3]*n[3]+6*K[2]*u[1]*n[4]+6*u[1]*u[3]*n[4]
    T=np.c_[A,B,C]; o.append((T.max(0).sum(),[float('%.2g'%v) for v in T.max(0)]))
  return max(o[0][0],o[1][0]),o,dl
w=[]
for i in list(range(2,20))+list(range(20,181,8)):
  for row in (0,8):
    r=one(i,row); w.append((r[0],i,row,r[1])); 
    if i in (2,90,180) and row==0: print(i,row,'core',r[1][0],'zone',r[1][1],'dl %.2g'%r[2],flush=True)
w.sort(key=lambda t:-t[0]); print('worst',w[:3])
