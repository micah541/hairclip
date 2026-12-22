# axis crossing (other than tip/far end) of the arm at hand-off, in lambda units; T - t1 [float]
import sys;sys.path.insert(0,'.')
import frame as F,numpy as np
from scipy.optimize import brentq
F3=F.f3fun(); C=F.Curve(F.SCR+'M2_snap23200.npz'); (la,de,al),_,_=F.solve_frame(C,F3)
s=np.linspace(3,C.sb[-1]*0.9999,60000); y=np.concatenate([C.at(a)[0].imag for a in np.array_split(s,60)]); i=np.where(y[:-1]*y[1:]<0)[0]
for j in i: r=brentq(lambda v:C.at(np.array([v]))[0].imag[0],s[j],s[j+1]); print('crossing s/lam %.3f  x/lam from S1 centre %.3f'%(r/la,(C.at(np.array([r]))[0].real[0]-de)/la))
print('arclength tip->far end /lam',C.sb[-1]/la,'self-similar T-t ~ lam^4 =',(la*C.s0)**4)
