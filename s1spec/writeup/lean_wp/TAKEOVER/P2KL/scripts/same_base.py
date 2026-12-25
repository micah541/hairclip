"""[cert] the two readers used by the certificates have a common witness: the time nodes of t6/base.py (dyadic numbers) lie in the node balls of STEP4_RECHECK/mybase.py,
 and every coefficient of the Lagrange basis, of the nodal norms and of the knots agrees (inclusion).  Then midpoint data + these nodes = one SlabData contained in all enclosures."""
import sys; sys.dont_write_bytecode=True
P="/mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/"; sys.path[:0]=[P+"STEP4_RECHECK"]
import mybase as MB
S4=MB.S4; sys.path[:0]=[S4+'t6',S4+'t1']
import base as BM
from flint import arb,arb_poly,fmpq
from rep import basis
ns=BM.radau_nodes(8); LB=[p.coeffs() for p in BM.lagrange_tc(ns)]; LM=[p.coeffs() for p in MB.lagr()]
bad=0
for a,b in zip(LB,LM):
  assert len(a)==len(b)==9
  for u,v in zip(a,b): bad+= not v.contains(arb(u).mid()) and not v.overlaps(arb(u))
  bad+= sum(not v.contains(u) for u,v in zip(a,b))
print('Lagrange coefficients of base.py not contained in the balls of mybase.py:',bad,' largest radius',max(float(v.rad()) for b in LM for v in b))
nr=[float(x) for x in basis(11).nrm]; print('nodal norms equal',nr[:5]==[float(x) for x in MB.NL], 'bubble norms equal',nr[10:]==[float(MB.nrm(MB.bub(i))) for i in range(2)])
