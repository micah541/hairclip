"""The tip knots xtip (rep.Mesh) are not stored: they are recomputed with numpy float powers. Which rounding does the store need? Turning defect theta(ell)+3pi/2 at tc=0.3."""
import sys; sys.dont_write_bytecode=True
src=open('r6_resid.py').read().split("for sl in map")[0]; exec(src)
import math, platform
print(np.__version__,platform.python_version()); 
try: print(np._core._multiarray_umath.__cpu_dispatch__, [k for k,v in np._core._multiarray_umath.__cpu_features__.items() if v][-6:])
except Exception as ex: print(ex)
def turn(B,tc=arb('0.3')):
    k=[x(tc) for x in B.x]; th=arb(0)
    for e in range(B.N):
        d,_=B.local_coeffs(e); p=sum((B.Ns[q]*dq(tc) for q,dq in enumerate(d)),arb_poly([0])); P=p.integral(); th+=(P(arb(1))-P(arb(-1)))*(k[e+1]-k[e])/2
    return float((th+PI).mid())
from fractions import Fraction
B=SlabBase(40,poldir=S+'t1/polished_v2'); m=B.mesh; h0,cT,JT,XT=m.h0,m.cT,m.JT,m.XT; A=1+cT*XT/h0
v0=m.xtip.copy(); ex=[float((arb(A)**(arb(float(j/JT))) -1).mid()) for j in range(JT+1)]
var={'np array':v0,'np again':(h0/cT)*(A**(np.arange(JT+1)/JT)-1),'math.pow':np.array([(h0/cT)*(math.pow(A,j/JT)-1) for j in range(JT+1)]),'np scalar':np.array([(h0/cT)*(np.float64(A)**np.float64(j/JT)-1) for j in range(JT+1)]),'correctly rounded pow':np.array([(h0/cT)*(float((arb(A)**arb(j/JT)).mid())-1) for j in range(JT+1)])}
for k,v in var.items():
    v=v.copy(); v[-1]=XT; m.xtip=v; B._mesh_tms(); B._scalars(); print('%-24s differs from np array at %d knots (max %.1e); turning defect %.3e'%(k,(v!=v0).sum(),abs(v-v0).max(),turn(B)))
