# [float midpoints; pinned T6 engine, read-only use; stored tip knots of v42] residual of the STORED base (no SE bump) in the
# theta equation, norms in the weights of FORMS.md: |S1|_w (reflected beyond l, up to 1.25 l), |phi' S1|_w, level 3 and 4 (no w loss), D defect.
import sys, os, time, json, numpy as np
S4='/home/claude/s1spec/step4'
for p in ('t1','t6','p2/t6c'): sys.path.insert(0,S4+'/'+p)
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import rep
XT=[float.fromhex(v) for v in json.load(open(S4+'/p2/out_v42/tip_knots.json'))['xtip']]
_i=rep.Mesh.__init__
def ini(s,*a,**k): _i(s,*a,**k); s.xtip=np.array(XT)
rep.Mesh.__init__=ini
import slabc as SC, tp as T
from flint import arb
from base import SlabBase
from fe import Wt
wt=Wt([0,2,4,6,8,10,13,16],[0,.45,.5,.7,.6,.65,.6,5/32])
g,wg=np.polynomial.legendre.leggauss(10); ts=np.array([-1.,-.93,-.6,-.2,.2,.6,.93,1.])
leg=np.polynomial.legendre; Vi=np.linalg.inv(leg.legvander(g,9)); I=np.array([[leg.legval(a,leg.legint(np.eye(10)[j],lbnd=-1)) for j in range(10)] for a in g])@Vi
OUT='out/resid_zone.txt'; done=set()
if os.path.exists(OUT): done={int(l.split()[1]) for l in open(OUT) if l[0]!='#'}
else: open(OUT,'w').write('# slab |S1|_w |phi S1|_w |rho_x|_w3 |rho_xx|_w4 (tip x<20) S1(l) supD sup|te_t| sup|rho|outer(x>40)*?\n')
for i in (2,3,20,60,120,150,173,174,180):
  if i in done: continue
  B=SlabBase(i,D=20,poldir=S4+'/t1/polished_v2'); Z=T.tconst(arb(0))
  st=dict(Qe=Z,rte=Z,the=T.tconst(-arb.pi()/2)); X=[];WQ=[];R=[[],[],[]]
  for e in range(B.N):
    A=SC.std_element(B,e,st); xe=[float(B.x[e](arb(t)).mid()) for t in ts]; h=[float(B.h[e](arb(t)).mid()) for t in ts]
    X.append([[a+hh*(1+s)/2 for s in g] for a,hh in zip(xe,h)]); WQ.append([[hh/2*w for w in wg] for hh in h])
    for q,n in enumerate(('rt','rk','rkx')):
      P=[A[n].at(arb(s)) for s in g]; R[q].append([[float(P[j](arb(t)).mid()) for j in range(len(g))] for t in ts])
    st=dict(Qe=A['Q'].at(arb(1)),rte=A['rt'].at(arb(1)),the=A['th'].at(arb(1)))
  X=np.array(X);WQ=np.array(WQ);R=[np.array(r) for r in R]
  Dd=np.array([float((B.elld(arb(t))-B.c(arb(t))*B.ell(arb(t))+st['Qe'](arb(t))).mid()) for t in ts]); tet=np.array([float((st['the'].derivative()*(2/B.dt))(arb(t)).mid()) for t in ts])
  el=np.array([float(B.ell(arb(t)).mid()) for t in ts])
  H=WQ[:,:,:1]/wg[0]; F=R[0]; loc=np.einsum('ij,etj->eti',I,F)*H; tot=(F*WQ).sum(2); c0=np.concatenate([np.zeros((1,len(ts))),np.cumsum(tot,0)]); S1=loc+c0[:-1][:,:,None]; Sl=c0[-1]
  # version 2: contribution of the reflected zone x in (l,1.9l~] with the UNSATURATED weight w sigma^4 zeta^8, rho''(x)=-rho''(y)+2k''(y)D
  # and of S1 with w on the whole zone. |k''(y)|<=.05*(y/8)^-3 is generous for y>=40.
  E=el[None,:,None]; y=X; xr=2*E-y; m=(y>=.1*E); z=np.clip((xr/E-1.02)/.88,0,1); ze=1-z**3*(10-15*z+6*z*z)
  wr=wt(xr)[0]; W4=wr*(1+(xr/8)**2)**4*ze**8; r2=np.abs(R[2])+2*.05*(np.maximum(y,8)/8)**-3*np.abs(Dd)[None,:,None]
  b4=np.sqrt(((m*W4*WQ)*r2**2).sum((0,2))).max(); f=((m*W4*WQ)*r2**2).sum(2).max(1); 
  S1r=np.abs(Sl)[None,:,None]+np.abs(Sl[None,:,None]-S1)+(xr-E)*(2*np.abs(tet)+2*.05*np.abs(Dd))[None,:,None]
  b0=np.sqrt(((m*wr*WQ)*S1r**2).sum((0,2))).max(); w,_,_=wt(X); core=np.sqrt((w*(1+(X/8)**2)**4*WQ*R[2]**2).sum((0,2))).max()
  line='slab %d l %.4g core|rho2|_W4 %.3e zone %.3e (from y/l %.3f) sup|rho2|(y>=.1l) %.1e zone |S1|_w %.2e'%(i,el.max(),core,b4,X[f.argmax()].mean()/el.max(),(np.abs(R[2])*m).max(),b0)
  open(OUT,'a').write(line+'\n')
