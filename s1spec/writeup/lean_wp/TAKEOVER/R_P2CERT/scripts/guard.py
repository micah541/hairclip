"""rerun one of the P2CERT programs with tp.py patched: every ball that enters a sup or a radius must be finite.  usage: guard.py script args..."""
import sys,os,runpy
P=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','P2CERT','scripts'); sys.path.insert(0,P); sys.dont_write_bytecode=True
import common, tp as T
from flint import arb
cnt=dict(addrad=0,tsup_sub=0,usum=0,amax=0)
def fin(v,w):
    cnt[w]+=1
    if not v.is_finite(): raise SystemExit('NONFINITE in '+w)
    return v
oa,ou,ot,om=T.addrad,T.usum,T.tsup_sub,common.amax
def addrad(c,R): fin(arb(R),'addrad'); return oa(c,R)
def usum(v): return fin(ou(v),'usum')
def tsup_sub(p,a=-1,b=1,K=16):
    a,b=arb(a),arb(b); w=(b-a)/(2*K); best=arb(0)
    for k in range(K):
        q=p(T.arb_poly([a+(2*k+1)*w,w])); best=best.max(fin(T.tsup(q),'tsup_sub'))
    r=ot(p,a,b,K); assert float(r)<=float(best.upper())*(1+1e-12) and float(r)>=float(best.upper())*(1-1e-12),(r,best); return r
def amax(a,b):
    fin(b,'amax'); return om(a,b)
T.addrad,T.usum,T.tsup_sub,common.amax=addrad,usum,tsup_sub,amax
s=sys.argv[1]; sys.argv=[os.path.join(P,s)]+sys.argv[2:]
runpy.run_path(sys.argv[0],run_name='__main__'); print('GUARD ok',s,cnt)
