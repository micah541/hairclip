import sys;sys.path.insert(0,'.')
import frame as F
F3=F.f3fun()
for tag in ('M1','M2','M3','T7x4'):
    try: C=F.Curve(F.SCR+tag+'_snap23200.npz')
    except Exception as e: print(tag,e); continue
    r=F.solve_frame(C,F3); (la,de,al),w,o=r[0],r[1],r[2]
    print(tag,'lam %.12e alpha %.10e'%(la*C.s0,al), {k:o[k] for k in o if k in('A','B','V0','V2','sqrtLambda')} if isinstance(o,dict) else type(o))
