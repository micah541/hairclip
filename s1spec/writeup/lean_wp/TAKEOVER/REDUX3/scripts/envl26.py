"""R_REDUX2 F-1: HdTab envelopes (NumEITF.hd_A0, hd_B0, hd_EA1).  Same program as S1FINE/scripts/eit2.py envl, but a CLOSED cell [a,b] with b >= 26 uses the box |w0| <= 1/2,
because Lean BoxF has 0.02 only for x < 26 (strict).  The only cell that changes is the one that ends at 26.  Before the run every cell is checked:
box(cell) >= Lean bound at both end points (exact rationals).  argument FACTOR: literals multiplied (negative control)."""
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D+'/../../S1FINE/scripts'); F=sys.argv[1] if len(sys.argv)>1 else None; sys.argv=sys.argv[:1]
import eit2 as M; from eit2 import *
def wF(a,b): return (Fr(2,100) if bool(Q(b)<26) else Fr(1,2)),Fr(2,100)
ex=lambda z:Fr(z) if isinstance(z,(int,Fr)) else Fr(float(arb(z).mid()))
lean=lambda x:Fr(2,100) if x<26 else Fr(1,2)          # EIS/Defs.lean:204
cells=grid(Fr(65,4),30,1/64)+grid(30,57,1/16); bad=[(float(ex(a)),float(ex(b))) for a,b in cells if wF(a,b)[0]<max(lean(ex(a)),lean(ex(b)))]
old=[(float(ex(a)),float(ex(b))) for a,b in cells if M.eit.wF(a,b)[0]<max(lean(ex(a)),lean(ex(b)))]
print('cells',len(cells),'box too small: old rule',old,'new rule',bad); assert not bad and len(old)==1
M.eit.wF=wF
if F:
    class Low:
        def __init__(s,o): s.o=o
        def __getattr__(s,k): return getattr(s.o,k)*Q(Fr(F))
    M.C=Low(M.C)
M.R=Rep('envl26'+('_neg' if F else '')); M.envl(Cum(lambda x:1/wW(x),Fr(65,4),57)); print('done')
