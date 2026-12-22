import sys;sys.path.insert(0,'.')
import frame as F,numpy as np
F3=F.f3fun()
for k in ('100','300','1000','3000','10000'):
    for tag in ('M1','M2','M3','M2x2','M3x2','P9'):
        C=F.Curve(F.SCR+tag+'_snap%s.npz'%k); (la,de,al),_,_=F.solve_frame(C,F3); print(k,tag,'lam %.9e alpha %.11e  alpha/lam^1.0246131 %.10e'%(la*C.s0,al,al/(la*C.s0)**1.02461313))
