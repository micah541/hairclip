"""outer zone, scalar version.  For slab i: element polynomials of the base (project reader t6/base.py, v42 tip knots) from element 37 on, boxes of k, k', k'', k''' on sub-cells."""
import sys; sys.path.insert(0,"/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/P2KA/scripts")
from cert import *
sys.path[:0]=[MB.S4+'t6',MB.S4+'t1']
from base import SlabBase,expand
import numpy as np
def hull(a,b): a,b=arb(a),arb(b); lo,hi=a.lower(),b.upper(); return (lo+hi)/2+B1*((hi-lo)/2).upper()
class Out:
  def __init__(s,i):
    B=s.B=SlabBase(i,poldir=MB.S4+'t1/polished_v2'); B.mesh.xtip=np.array([fl(x) for x in XT]); B._mesh_tms(); B._scalars(); s.LC={}
    for e in range(37,B.N):
      P=[p if isinstance(p,arb_poly) else arb_poly([p]) for p in expand(B.local_coeffs(e)[0],B.Ns,B.D).P]; n=max(len(p.coeffs()) for p in P)
      s.LC[e]=[arb_poly([p[k] for p in P]) for k in range(n)]          # coefficient of s^k as polynomial in tc
  def ell(s,tb): return s.at(s.B.ell,tb)
  def at(s,p,tb):
    try: return p(arb_poly([tb.mid(),1]))(B1*tb.rad())
    except TypeError: return p(tb)
  def boxes(s,tb,NS):
    """[(xlo ball, xhi ball, [k..k3])] on x in [x_37, ell] then reflected"""
    J=[]; ell=s.ell(tb); TM=arb_poly([tb.mid(),1]); TR=B1*tb.rad()
    for e,cs in s.LC.items():
      xl=s.at(s.B.x[e],tb); h=s.at(s.B.h[e],tb); P=arb_poly([p(TM)(TR) for p in cs])
      for r in range(NS):
        R=P(arb_poly([arb(-1)+arb(2*r+1)/NS,1])); v=[]
        for j in range(4): v.append(rng(R,arb(1)/NS)*(2/h)**j); R=R.derivative()
        J.append((xl+h*r/NS,xl+h*(r+1)/NS,v))
    return ell,J+[(2*ell-b,2*ell-a,[v[0],-v[1],v[2],-v[3]]) for a,b,v in reversed(J)]
C69=arb(fmpq(137,20)); KB,K3B,KKB,QB=[arb(fmpq(*q)) for q in ((7,125),(3,1000),(1,100000),(17,25))]
def outer(O,tb,g35,be,Q35,NS):
  """certify all fields of OutCert for tc in tb.  g35 = M_GG(35) (exact ball), be = beta. returns (ok, info, cells)"""
  ell,J=O.boxes(tb,NS); X=ell*arb(19)/10; c=O.at(O.B.c,tb)
  if not c>=arb(1)/4: return False,'c',0
  al=1/g35-arb(1)/8-be*(X.sqrt()-arb(35).sqrt()); S=al*arb(35).sqrt(); Q=Q35; n=0; mg=9.; last=None
  if not al>0 or not X>35: return False,'alpha '+al.str(4),0
  for a,b,v in J:
    if b.upper()<35: continue
    if a.lower()>X.upper(): break
    x=hull(a,b); lo=max(a.lower(),arb(35)); n+=1; last=b
    x=hull(lo,max(b.upper(),lo)); Q=hull(Q,(Q+(b-a).upper()*abs(v[1]).upper()**2).upper())
    if not(abs(v[0])<=KB and abs(x*v[3])<=K3B and abs(v[0]*v[2])<=KKB and Q<=QB): return False,'box %s %s'%(x.str(4),[q.str(3) for q in v]),n
    d=S+x*(be-C69*v[0]**2)                # alpha sqrt35 + beta x - 6.85 x k^2, linear in x
    if not d>=0: return False,'G x=%s d=%s'%(x.str(4),d.str(4)),n
    mg=min(mg,float((d/S).lower()))
  assert last is not None and last.lower()>=X.upper()
  return True,mg,n
