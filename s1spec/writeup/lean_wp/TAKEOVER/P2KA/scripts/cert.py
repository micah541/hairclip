"""[cert] For slab i, every tc in [-1,1] (whole slab) and every x in [0,35]:  N(tau,x) > 0 (4x4) with rate rho, theta=1/20, K=8, W=(1-t)W_n+tW_{n+1}, and W_bb(0)>=0.
 arb, prec 128.  Base: the stored polynomials of slab i (reader STEP4_RECHECK/mybase.py: C^4 Hermite + bubbles, degree 8 in tc), so kappa and its derivatives are
 EXACT polynomials in (tc,x) on each element; tc enters as a ball on sub-intervals of the slab, x as a polynomial in y=x-m on |y|<=r with interval coefficients.
 usage: cert.py rho_num/den slabs... [--mode out-file]"""
import sys,json,time,os
P2='/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/'
sys.dont_write_bytecode=True; sys.path[:0]=[P2+'P2KA/scripts',P2+'STEP4_RECHECK']
import mybase as MB
from mybase import Tip,XT
from flint import arb,arb_poly,arb_series,fmpq,ctx
ctx.prec=128
X0=35; ND=[fmpq(v) for v in (0,2,4,6,8,10,13,16)]; PH=[fmpq(0),fmpq(9,20),fmpq(1,2),fmpq(7,10),fmpq(3,5),fmpq(13,20),fmpq(3,5),fmpq(5,32)]
K0=MB.K0; B1=arb(0,1); HF=arb(1)/2; D30=fmpq(1,2**30); IRc=arb(fmpq(20,19))
TB=json.load(open(os.environ.get('KA_TABLES',P2+'P2KA/out/tables.json')))['tables']; IJ=[(i,j) for i in range(4) for j in range(i+1)]
fl=lambda a:float(a.mid())
LN=[arb(0)]                                                   # -log w at the nodes
for j in range(7): LN.append(LN[-1]+arb((PH[j]+PH[j+1])/2*(ND[j+1]-ND[j])))
def tm(f,m,r,n):
  """Taylor polynomial at m, n-th coefficient from the series on the whole cell"""
  ctx.cap=n+1; a=f(arb_series([m,1],n+1)).coeffs(); b=f(arb_series([m+B1*r,1],n+1)).coeffs(); a+= [arb(0)]*(n+1-len(a)); b+=[arb(0)]*(n+1-len(b)); return arb_poly(a[:n]+[b[n]])
class Cell:
  """fixed data of the x-cell [lo,hi] (exact doubles)"""
  def __init__(s,lo,hi):
    s.lo,s.hi=lo,hi; s.m=(arb(lo)+arb(hi))/2; s.r=(arb(hi)-arb(lo))/2; s.e=max(i for i in range(38) if fl(XT[i])<=lo+1e-13); s.n=int((lo+hi)); mid=(lo+hi)/2
    x=arb_poly([s.m,1]); s.x=x; j=max(i for i in range(8) if float(ND[i].p)/float(ND[i].q)<=mid)
    if j<7:
      sl=(PH[j+1]-PH[j])/(ND[j+1]-ND[j]); y=x-arb(ND[j]); p=y*arb(sl)+arb(PH[j]); s.ph=-p; dp=arb_poly([-arb(sl)]); L=y*y*arb(sl/2)+y*arb(PH[j])+LN[j]
      s.om=tm(lambda X:(-(((X-arb(ND[j]))**2)*arb(sl/2)+(X-arb(ND[j]))*arb(PH[j])+LN[j])/2).exp(),s.m,s.r,8)
    else:
      s.ph=tm(lambda X:-arb(fmpq(5,2))/X,s.m,s.r,8); dp=tm(lambda X:arb(fmpq(5,2))/(X*X),s.m,s.r,8); s.om=tm(lambda X:(-((X/16).log()*arb(fmpq(5,2))+LN[7])/2).exp(),s.m,s.r,8)
    s.h=s.ph*HF; s.S0=(s.ph*s.ph+dp)*HF; s.gx=s.om*x; t=x*2-s.n; s.tt=t; s.W={}
  def tab(s,k):
    if k not in s.W:
      T=TB[k]; t=s.tt; o=[]
      for q_ in range(10):
        v=arb_poly([0])
        for c in reversed(T['C'][s.n][q_]): v=v*t+arb(c*D30)
        w=(1-t)*arb(T['Y'][s.n][q_]*D30)+t*arb(T['Y'][s.n+1][q_]*D30)+t*(1-t)*v; o.append((w,w.derivative()))
      s.W[k]=o
    return s.W[k]
def rng(p,r):
  c=p.coeffs()
  if not c: return arb(0)
  v=arb(0); q=arb(1)
  for a in c[1:]: q=q*r; v=v+abs(a).upper()*q
  return c[0]+B1*v
def pd(M):
  """interval LDL^T; M dict (i,j) i>=j. returns min pivot lower bound (>0) or None"""
  A=dict(M)
  for k in range(4):
    d=A[k,k]
    if not d>0: return False
    for i in range(k+1,4):
      f=A[i,k]/d
      for j in range(k+1,i+1): A[i,j]=A[i,j]-f*A[j,k]
  return True
ORD=[3,2,1,0]
def breaks():
  b=sorted(set([fl(x) for x in XT if fl(x)<X0]+[n/2 for n in range(71)])); r=[]
  for u,v in zip(b,b[1:]):
    n=1 if v-u<=.25 else 2
    r+=[(u+(v-u)*k/n,u+(v-u)*(k+1)/n if k+1<n else v) for k in range(n)]
  return r
CELLS={}
def cell(c):
  if c not in CELLS: CELLS[c]=Cell(*c)
  return CELLS[c]
class Slab:
  def __init__(s,i): s.T=Tip(i); s.i=i; s.k=max(n for n in range(len(TB)-1) if TB[n]['slab']<i or n==0); s.kp={}
  def kap(s,c):
    """kappa on the cell: list over powers of y of polynomials in tc"""
    if (c.lo,c.hi) not in s.kp:
      e=c.e; h=XT[e+1]-XT[e]; sh=arb_poly([(c.m-XT[e])/h,1/h]); P=[p(sh).coeffs() for p in s.T.K[e]]; n=max(map(len,P)); s.kp[c.lo,c.hi]=[arb_poly([p[k] if k<len(p) else 0 for p in P]) for k in range(n)]
    return s.kp[c.lo,c.hi]
  def matrix(s,c,tb,t,cc,Q0,rho):
    TM=arb_poly([tb.mid(),1]); TR=B1*tb.rad(); k=arb_poly([p(TM)(TR) for p in s.kap(c)]); k1=k.derivative(); k2=k1.derivative(); k3=k2.derivative()
    q2=(k1*k1); QI=q2.integral(); Q=QI+(Q0-QI(-c.r))
    U,V=c.tab(s.k),c.tab(s.k+1); W={};d={}
    for q_,(i,j) in enumerate(IJ): W[i,j]=W[j,i]=U[q_][0]*(1-t)+V[q_][0]*t; d[i,j]=U[q_][1]*(1-t)+V[q_][1]*t
    g=c.gx*k; h=c.h; al=q2*HF-cc*HF-c.h*(c.x*cc-Q)+k*k2*2-rho; sg=[W[1,0]+c.S0+k*k*HF,W[1,1]+c.ph,W[1,2],W[1,3]]
    WA=lambda i,j: W[i,0]*h+W[i,2]*k3+W[i,3]*g if j==0 else W[i,0]+W[i,1]*h if j==1 else W[i,2]*h if j==2 else arb_poly([0])
    N={}
    for i,j in IJ:
      v=d[i,j]+WA(i,j)+WA(j,i)-sg[i]*sg[j]*IRc
      if (i,j)==(0,0): v=v+al
      if (i,j)==(2,0): v=v-k
      N[i,j]=v
    return N,Q0+QI(c.r)-QI(-c.r)
  def test(s,c,tb,t,cc,Q0,rho,dep):
    N,Q1=s.matrix(c,tb,t,cc,Q0,rho); s.cnt+=1
    M={}
    for (i,j),v in N.items():
      a,b=ORD.index(i),ORD.index(j); M[max(a,b),min(a,b)]=rng(v,c.r)
    if pd(M): return Q1
    if dep>=s.maxd: return None
    m=(c.lo+c.hi)/2; q=s.test(cell((c.lo,m)),tb,t,cc,Q0,rho,dep+1)
    return None if q is None else s.test(cell((m,c.hi)),tb,t,cc,q,rho,dep+1)
  def piece(s,a,b,rho,t):
    """tc in [a,b] (doubles); returns (True, Q(35)) or (False, x of failure)"""
    tb=(arb(a)+arb(b))/2+B1*((arb(b)-arb(a))/2); cc=s.T.c(tb); Q=arb(0); tq=arb(fmpq(t,64))
    w0=TB[s.k]['Y'][0][2]*(64-t)+TB[s.k+1]['Y'][0][2]*t
    if w0<0: return False,-1
    for c in BR:
      Q=s.test(cell(c),tb,tq,cc,Q,rho,0)
      if Q is None: return False,c[0]
    return True,Q
  def run(s,rho,ts,npc,maxs=8,maxd=7):
    """ts: function tc -> t in 0..64"""
    s.cnt=0; s.maxd=maxd; st=[(-1+2*k/npc,-1+2*(k+1)/npc,0) for k in range(npc)][::-1]; ok=[]
    while st:
      a,b,d=st.pop(); t=ts((a+b)/2); r=s.piece(a,b,rho,t)
      if r[0]: ok.append((a,b,t)); s.Q35=r[1]
      elif d>=maxs: return False,(a,b,t,r[1]),ok
      else: st+=[((a+b)/2,b,d+1),(a,(a+b)/2,d+1)]
    return True,None,ok
BR=breaks()
