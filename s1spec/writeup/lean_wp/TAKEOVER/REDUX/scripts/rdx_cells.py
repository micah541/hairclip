"""REDUX R11 / R_LEAN23 F-3: the compact form of CellsCert, `Redux.CellsCertN Cells.A15.table` (lean Hairclip/Redux/CellsSplit.lean).
For every cell c = (aup, lo, hi, U) of the table and the anchor:
 box : totS aup x + F0 <= U lyap x  on lo <= lyap x <= hi, rad2 x <= q^2 hi, q = 256 (prove(...,'tot',cap=256): D4, V4 <= 256*scale contains it)
 rad : hH aup x + totS_L aup x <= 1/2 q^2 hi on lo <= lyap x <= hi, rad2 x = q^2 hi (two faces, 2 l^2 <= q^2)
Expressions: literal Lean texts, own branch and bound of S1LINK/scripts/cells.py (LDL verdicts in arb).
usage: rdx_cells.py TAG [neg]     neg: q = 4 in the radial test and U lowered by 1e-3 in the box (must fail)"""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D+'/../../S1LINK/scripts')
sys.argv=[sys.argv[0]]+sys.argv[1:]; TAG=sys.argv[1]; NEG='neg' in sys.argv
import cells as C, json, time, hashlib
from cells import *
_f=C.frozen; RQ={}
def frozen(aup,box,mode,extra=None):
    if mode!='radN': return _f(aup,box,mode,extra)
    q,_,un=_f(aup,box,'rad'); r=Po.c(E[NS+'HJWN.rad2'](NP)*A(Fr(1,2))).d
    assert set(r)=={('D4','D4'),('V4','V4')}
    return q,r,un
C.frozen=frozen
L.load('HJWN/Defs.lean') if (NS+'HJWN.rad2') not in L.d else None
def rows():
    T=E[NS+'Cells.A15.table']; q=Fr(4) if NEG else Fr(256); l=Fr(181,256)*q; assert 2*l*l<=q*q
    cs=[('march[%d]'%i,s.cell.aup,s.cell.lo,s.cell.hi,s.cell.U,T.F0) for i,s in enumerate(T.steps)]; t=T.tail; cs.append(('anchor',t.astar,t.lo,t.hi,t.Us,A(0)))
    out=[]; t0=time.time()
    for nm,a,lo,hi,U,F0 in cs:
        assert float(hi)>0
        # rad2 with the scales: rad2 = EPS D4^2 + ME V4^2 -> D4 <= q sqrt(hi/EPS), V4 <= q sqrt(hi/ME)
        b=C.prove(a,lo,hi,A(U)-(A(Fr(1,1000)) if NEG else 0),F0,cap=256,maxn=300 if NEG else 4000)
        r=C.prove(a,lo,hi,A(0),A(0),mode='radN',cap=int(q),roots=[{'D4':(l,q),'V4':(0,q)},{'D4':(0,q),'V4':(l,q)}],maxn=300 if NEG else 4000)
        out.append(dict(cell=nm,box=b['ok'],rad=r['ok'],nodes=[b['nodes'],r['nodes']])); print(out[-1],round(time.time()-t0,1),flush=True)
    return out
r2=Po.c(E[NS+'HJWN.rad2'](NP)).d
assert set(r2)=={('D4','D4'),('V4','V4')} and (r2['D4','D4']-EPS).contains(0) and (r2['V4','V4']-ME).contains(0),r2
out=dict(tag=TAG,rows=rows()); out['all']=all(z['box'] and z['rad'] for z in out['rows'])
out['inputs']={f:hashlib.sha256(open(leanx.ROOT+f,'rb').read()).hexdigest() for f in L.files}; out['script']=hashlib.sha256(open(os.path.abspath(__file__),'rb').read()).hexdigest()
json.dump(out,open(D+'/../out/rdx_cells_%s.json'%TAG,'w'),indent=1); print('ALL',out['all'])
