"""[cert] outer zone x>=35 for whole slabs: W = Wout (constants W_ab, W_bb, W_VV = the table values at x=35 (.06, -.05, -10; W_VV = -10 x/35 for x>=35), 1/W_GG=1/K+r0[f sqrt(35/x)+(1-f)(sqrt X1-sqrt x)/(sqrt X1-sqrt 35)], r0=1/(K-E)-1/K, X1=1.9 ell(tau), plus -(cx-Q)/2 in W_aa), base jets by element boxes from
 the project's SlabBase (t6/base.py, stored tip knots), reflected at ell, up to 1.9 ell (FORMS v2); then [X1,oo) with kappa=0 (see P2NEW/FORMS.md).  Reserve theta=1/2 in u'' (Rc=1/2).  Checks N>0 and W(oo)<=diag(0,0,0,K).
 E = value mixed from the two tables: checked for both end values and the hull in between.   (range of t = that of the inner run).   usage: outer.py out.jsonl inner.jsonl slabs"""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
from cert import *
sys.path[:0]=[MB.S4+'t6',MB.S4+'t1']
from base import SlabBase,expand
import numpy as np
RHO=arb('0.06'); IRc=arb(2); Y35=TB[0]['Y'][70]; BE,GA,NU=arb(Y35[1]*D30),-arb(Y35[2]*D30),-arb(Y35[5]*D30)
assert all([v for n,v in enumerate(T_['Y'][70]) if n!=9]==[0,Y35[1],Y35[2],0,0,Y35[5],0,0,0] for T_ in TB); EE=[8*2**30-T_['Y'][70][9] for T_ in TB]
def hull(a,b): a,b=arb(a),arb(b); lo,hi=a.lower(),b.upper(); return (lo+hi)/2+B1*((hi-lo)/2).upper()
def absup(v): return abs(v).upper()
FF=arb(0)
def mat(x,z,ks,c,Q,E,X1=None):
  """x or None (oo-cell, uses z=1/x and kappa=0)"""
  k,k1,k2,k3=ks; ph=-z*arb(fmpq(5,2)); php=z*z*arb(fmpq(5,2)); Sa=(ph*ph+php+k*k)/2
  al=-(c-k1*k1)/2+arb(fmpq(5,4))*(c-Q*z)+2*k*k2-RHO
  sa,sb=BE+Sa,-GA+ph
  N={(0,0):al-sa*sa*IRc,(1,0):BE*ph-sa*sb*IRc,(1,1):2*BE-GA*ph-sb*sb*IRc,(2,0):(-NU*x/35*k3-k if x is not None else arb(0)),(2,1):arb(0),(2,2):NU*arb(fmpq(3,70)),(3,1):arb(0),(3,2):arb(0)}
  om=(-LN[7]/2).exp()*((16*z).log()*arb(fmpq(5,4))).exp() if x is not None else arb(0)
  if x is None: return N
  den=X1.sqrt()-arb(35).sqrt(); s1=(35*z).sqrt(); s2=(X1.sqrt()-x.sqrt())/den
  if X1.lower()<x.upper(): s2=hull(0,s2.upper())
  r0=1/(8-E)-arb(1)/8; w=1/(arb(1)/8+r0*(FF*s1+(1-FF)*s2)); N[3,0]=w*om*x*k; N[3,3]=w*w*r0*(FF*s1*z/2+(1-FF)*z.sqrt()/2/den); return N
def ok(N,n=4):
  O=[3,2,1,0][4-n:] ; M={}
  # scale-free LDL (V,G first)
  for (i,j),v in N.items():
    if i<n and j<n: a,b=O.index(i),O.index(j); M[max(a,b),min(a,b)]=v
  for k in range(n):
    if not M[k,k]>0: return False
    for i in range(k+1,n):
      f=M[i,k]/M[k,k]
      for j in range(k+1,i+1): M[i,j]=M[i,j]-f*M[j,k]
  return True
def slab(i,Q35,tr):
  n=4; B=SlabBase(i,poldir=MB.S4+'t1/polished_v2'); B.mesh.xtip=np.array([fl(x) for x in XT]); B._mesh_tms(); B._scalars(); LC=[None]*37+[expand(B.local_coeffs(e)[0],B.Ns,B.D).P for e in range(37,B.N)]
  R=[]
  for j in range(n):
    r=piece(i,Q35,tr,B,LC,(arb(2*j+1)/n-1)+B1/n); R.append(r)
    if not r['ok']: break
  r=R[-1]; r['tc_pieces']=len(R); r['cells']=sum(q_.get('cells',0) for q_ in R); r['supk']=max(q_.get('supk',0) for q_ in R); return r
def piece(i,Q35,tr,B,LC,tb):
  global FF
  FF=arb(fmpq(3,20)+fmpq(min(i,38)-2,180))
  c=B.c(tb); at=lambda p:p(tb)
  k=max(n for n in range(len(TB)-1) if TB[n]['slab']<i or n==0); ew=lambda t:arb(((64-t)*EE[k]+t*EE[k+1])*D30/64); E=hull(ew(max(tr)) if EE[k]>EE[k+1] else ew(min(tr)),ew(min(tr)) if EE[k]>EE[k+1] else ew(max(tr)))
  # base kappa' on [0,35] for Q(35): from the interior run
  Q=Q35; ell=at(B.ell); NS=8; J=[]; XE=ell*arb(19)/10; nsub=0
  for e in range(37,B.N):
    xl=at(B.x[e]); h=at(B.h[e]); PJ=LC[e]; pt=[arb(1)]
    for _ in PJ[1:]: pt.append(pt[-1]*tb)
       # kappa = sum_j tc^j PJ[j](s)
    for r in range(NS):
      s0=arb_poly([arb(-1)+arb(2*r+1)/NS,1]); v=[arb(0)]*4
      for jj,P in enumerate(PJ):
        if not isinstance(P,arb_poly): P=arb_poly([P])
        R=P(s0)
        for j in range(4): v[j]=v[j]+rng(R,arb(1)/NS)*pt[jj]*(2/h)**j; R=R.derivative()
      J.append((xl+h*arb(r)/NS,xl+h*arb(r+1)/NS,v))
  J2=[(2*ell-b,2*ell-a,[v[0],-v[1],v[2],-v[3]]) for a,b,v in reversed(J)]
  X1=None; worst=None
  for a,b,v in J+J2:
    x=hull(a,b)
    if x.upper()<35: continue
    Q=hull(Q,(Q+(b-a).upper()*absup(v[1])**2).upper())
    if (a-XE)>0: break
    N=mat(x,1/x,v,c,Q,E,XE); nsub+=1
    if not ok(N): return dict(slab=i,ok=False,x=fl(x),N={str(q_):w.str(4) for q_,w in N.items()})
    X1=b
  assert (X1-XE)>0
  X1=XE; z=hull(0,1/X1.lower()); z0=arb(0)
  # [X1,oo): a,b block; V and G rows vanish with kappa=0 (W_VV'... >= 0, W_GG' >= 0)
  Z=arb(0); N=mat(None,z,[Z,Z,Z,Z],c,Q,E)
  fin=bool(N[0,0]>0 and N[1,1]>0 and N[0,0]*N[1,1]-N[1,0]**2>0)
  # total W at oo <= diag(0,0,0,K): [[-(cx-Q)/2, BE],[BE,-GA]] <=0 for x>=X1
  end=bool((c*X1-Q)/2*GA-BE*BE>0)
  return dict(slab=i,ok=fin and end,cells=nsub,X1=X1.str(5),ell=ell.str(5),c=c.str(6),supk=max(float(absup(v[0])) for a,b,v in J))
if __name__=='__main__':
  f=open(sys.argv[1],'a'); L=[]
  IN=sys.argv[2]; TM_={r['slab']:r['t'] for r in map(json.loads,open(IN))}
  done=set(json.loads(l)['slab'] for l in open(sys.argv[1]))
  for a in sys.argv[3:]: u=a.split('-'); L+=range(int(u[0]),int(u[-1])+1)
  for i in L:
    if i in done: continue
    t0=time.time(); r=slab(i,arb('0.61 +/- 0.06'),TM_.get(i)); f.write(json.dumps(r)+'\n'); f.flush(); print(r,round(time.time()-t0,1),flush=True)
