# mesh/time dependence of the hand-off frame quantities at the same nominal snapshot; alpha compared at equal lambda through the M2 fit [float]
import sys;sys.path.insert(0,'.')
import frame as F,numpy as np,json
M=sorted([o for o in json.load(open('out/frame_M2.json')) if o['k_tip']>9e3],key=lambda o:o['lam']); fit=lambda q:np.polyfit(np.log([o['lam'] for o in M])+9.62,np.log(np.abs([o[q] for o in M])),len(M)-1)
F3=F.f3fun()
for tag in ('M0','M1','M2','M3','M2x2','P9','M3x2','T5','T5x2','T5x4','T5x8','T7','T7x2','T7x4'):
    try: C=F.Curve(F.SCR+tag+'_snap23200.npz')
    except Exception as e: print(tag,'no snapshot'); continue
    (la,de,al),_,_=F.solve_frame(C,F3); L=np.log(la*C.s0)+9.62; print('%-5s lam %.10e alpha %.10e  rel to M2 at equal lam: alpha %+.1e  xi %.13f'%(tag,la*C.s0,al,al/-np.exp(np.polyval(fit('alpha'),L))-1,C.xt+de*C.s0),flush=True)
