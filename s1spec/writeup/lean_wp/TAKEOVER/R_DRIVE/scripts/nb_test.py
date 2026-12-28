"""rate certificate at the end: pilot slab i, group g of G (Q sub-pieces, first nq only), for several Nb. Uses P1X rate2/ricc unchanged."""
import sys,time,pickle,zlib,json,resource; sys.path.insert(0,'../P1X/scripts')
import rate2 as R
from rate2 import *
i,G,Q,nq=map(int,sys.argv[1:5]); j=json.load(open(f'out/pilot/s_{i:05d}.json')); pr,CI=pickle.loads(zlib.decompress(open(f'out/pilot/s_{i:05d}.pkl.z','rb').read())); ctx.prec=pr
C=[[arb((int(v),-pr)) for v in r] for r in CI]; h=float(int(j['h'][0]))*2.**j['h'][1]; print('slab',i,'h',h,'K',len(C)-1,'M',len(C[0]),'T0',j['T'][0],'mu h est',.25*j['T'][0]**4*h)
for g in map(int,sys.argv[5].split(',')):
    Cg=C if G==1 else R.sub(C,2*g/G-1,2*(g+1)/G-1)
    for Nb in map(int,sys.argv[6].split(',')):
        t=time.time(); F=fields(Cg,Nb); tf=time.time()-t; R.fields=lambda C_,Nb_,F=F:F
        import types
        # only the first nq sub-pieces: same body, loop shortened by an exception from the log-free wrapper
        n=[0]; old=R.setup
        class Enough(Exception): pass
        def su(F_,sm):
            if n[0]==nq: raise Enough
            n[0]+=1; return old(F_,sm)
        R.setup=su; res='ok'
        try: R.rate2(Cg,h/G,Q,Nb=Nb,log=lambda *a:print(*a,flush=True))
        except Enough: pass
        except ArithmeticError as e: res=f'FAIL {e}'
        R.setup=old; print(f'group {g}/{G} Q {Q} Nb {Nb}: {res}; sub-pieces {n[0]}; fields {tf:.0f}s total {time.time()-t:.0f}s MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>10}',flush=True)
