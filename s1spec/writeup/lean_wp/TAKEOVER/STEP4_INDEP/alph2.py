import sys;sys.path.insert(0,'.')
import frame as F,numpy as np,json
M=sorted([o for o in json.load(open('out/frame_M2.json')) if o['k_tip']>9e3],key=lambda o:o['lam']); c=np.polyfit(np.log([o['lam'] for o in M])+9.62,np.log([-o['alpha'] for o in M]),len(M)-1); F3=F.f3fun()
for tag in ('M2','M2x2','M3x2','T7x4','T5x8'):
    r=np.load(F.SCR+tag+'_rows.npy')
    for k in ('10000','22700','23200','23800'):
        C=F.Curve(F.SCR+tag+'_snap%s.npz'%k); (la,de,al),_,_=F.solve_frame(C,F3); L=la*C.s0; i=np.argmin(abs(r[:,2]-F.K0/C.s0))
        print(tag,k,'lam %.6e rel alpha %+.2e lam*k %.10f'%(L,al/-np.exp(np.polyval(c,np.log(L)+9.62))-1,la*F.K0),'N',r[i,10],'h ratio next/prev',r[i-2:i+3,11]/r[i-3:i+2,11])
