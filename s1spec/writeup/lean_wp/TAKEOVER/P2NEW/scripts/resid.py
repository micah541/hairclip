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
OUT='out/resid.txt'; done=set()
if os.path.exists(OUT): done={int(l.split()[0]) for l in open(OUT) if l[0]!='#'}
else: open(OUT,'w').write('# slab |S1|_w |phi S1|_w |rho_x|_w3 |rho_xx|_w4 (tip x<20) S1(l) supD sup|te_t| sup|rho|outer(x>40)*?\n')
for i in range(2,181):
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
  w,w1,_=wt(X); s2=1+(X/8)**2; nm=lambda F,W:np.sqrt((W*WQ*F*F).sum((0,2)))
  # reflected zone: S1(x)=Sl+int_l^x rho_ext, rho_ext(x)=-rho(y)+2te'-2k(y)D ; bound |S1ext| <= |Sl|+|Sl-S1(y)|+(x-l)(2|te'|+.2*|D|*k)
  ze=(X>.75*el[None,:,None]); y=X; xr=2*el[None,:,None]-y; wr=wt(xr)[0]; S1r=np.abs(Sl)[None,:,None]+np.abs(Sl[None,:,None]-S1)+(xr-el[None,:,None])*(2*np.abs(tet)+2*.05*np.abs(Dd))[None,:,None]
  a=nm(S1,w)**2; b=((ze*wr*WQ)*S1r**2).sum((0,2)); a2=nm(S1*w1/w,w)
  line='%d %.4e %.4e %.4e %.4e %.4e %.2e %.2e %.2e zone(1..1.25l) %.2e'%(i,np.sqrt(a+b).max(),a2.max(),nm(R[1],w*s2**3).max(),nm(R[2],w*s2**4).max(),nm(R[2]*(X<20),w*s2**4).max(),abs(Sl).max(),abs(Dd).max(),abs(tet).max(),np.sqrt(b).max())
  open(OUT,'a').write(line+'\n')
