"""times the parts of check_p1data.py on one pilot slab; and mutation tests of the checker on out/late45-like records (N.r0 too small is not noticed)"""
import sys,time,json,pickle,zlib; sys.path.insert(0,'../R_P1X/scripts')
import check_p1data as c
from flint import arb,ctx
R,k=sys.argv[1],int(sys.argv[2]); j=json.load(open(f'{R}/s_{k:05d}.json')); t=time.time(); pr,CI=pickle.loads(zlib.decompress(open(f'{R}/s_{k:05d}.pkl.z','rb').read())); ctx.prec=max(512,pr+64)
C=[[arb((int(v),-pr)) for v in r] for r in CI]; h=c.arb_fr(c.fr_dy(j['h'])); print('K',len(C)-1,'M',len(C[0]),'Q',j['Q'],'load %.1f'%(time.time()-t)); t=time.time()
r=c.own_residual_at(C,h,arb(0)); print('one node r0,r3',*[x.str(5) for x in r],'stored',j['r0'],j['r3'],'%.1f s'%(time.time()-t)); t=time.time()
c.own_length_subpieces(C,h,j['Q']); print('length %.1f s'%(time.time()-t)); t=time.time()
N=j['N'][0]
if N['A1']>1e-50:
    e=c.arb_fr(c.Fr(1,1024)); print('arith',[c.own_arith_check(n,j['T'],h/j['Q'],e) for n in j['N']][:2],'%.1f s'%(time.time()-t))
    n=dict(N); n['r0']=0.; n['mu']=0.; print('mutation r0=0, mu=0 in N: checker reports',c.own_arith_check(n,j['T'],h/j['Q'],e))
import resource; print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024)
