"""negative tests for F-2: (1) sup1 with a non-finite cell, (2) bsup with a non-finite cell, (3) bsup where only one sign of the bound is non-finite, (4) disjoint enclosures in _tf/tm.
Each must raise EnclosureError.  argv 'old': the directory tmp/pre_fix is put first and the same tests must show the silent acceptance (reported, not asserted).  Writes nothing."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); OLD=len(sys.argv)>1
if OLD: sys.path.insert(0,D+'/../tmp/oldcode')
import base,chk,bx; from bx import *; from ad import V
NAN=arb('nan'); third=arb(1)/3
def f1(x): return x*x if not const(x).overlaps(third) else (arb_series([NAN]*x.prec,x.prec) if isinstance(x,arb_series) else NAN)
CUR=[None]; _in=bx.inputs
def inp(x,al,w0,w1,g): CUR[0]=(x,al); return _in(x,al,w0,w1,g)
bx.inputs=inp; z=arb(0)
def g1(*v):          # value 1/2, not finite where the x-cell meets 1/3
    bad=CUR[0][0].overlaps(third); return [V(NAN,[NAN]*4) if bad and isinstance(v[0],V) else (NAN if bad else (V(arb(1)/2,[z]*4) if isinstance(v[0],V) else arb(1)/2))]
AM=Q(Fr(1,4000))
def g2(*v):          # g=alpha (increasing); the point value at the lower corner alpha=-am, used for sup(-g), is not finite
    x,al=CUR[0]; return [V(NAN,[z,arb(1),z,z])] if isinstance(v[0],V) else [NAN if al.overlaps(-AM) else al]
wb=lambda a,b:(0,0); bs=lambda g:lambda:bsup(g,grid(0,Fr(1,2),1/16),wb,Fr(3,4),maxn=3000)
T=dict(sup1=lambda:sup1(f1,[(0,1)],Fr(2)),bsup=bs(g1),bsup_one_sign=bs(g2),disjoint=lambda:base._tf(arb_series([arb(1),arb(0)],2),arb_series([arb(5),arb(0),arb(0)],3),arb(0,'0.1'),2)); o={}
for n,t in T.items():
    try: r=t(); o[n]='ACCEPTED '+str([None if y is None else float(y) for y in (r if isinstance(r,tuple) else (r,))])
    except ArithmeticError as e: o[n]='ERROR '+str(e)[:90]
    print(n,o[n],flush=True)
# positive control: the same calls without the defect must work
a=sup1(lambda x:x*x,[(0,1)],Fr(2)); b=bsup(lambda *v:[v[0]*0+Q(Fr(1,2))],grid(0,Fr(1,2),1/16),wb,Fr(3,4)); assert bool(a[1]<=2) and bool(b[1]<=Q(Fr(3,4)))
if not OLD: assert all(v.startswith('ERROR') for v in o.values()); print('negnan ok')
