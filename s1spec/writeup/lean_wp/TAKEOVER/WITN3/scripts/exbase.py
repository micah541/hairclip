"""THE base D of the late phase, exactly (import this module BEFORE any reader of the base).
Definition (P2CERT BASE.md, BASE_LINK.md): every stored number of polished_v2/slab_XXX.pkl is a ball (m, e; r, re); the witness uses its CENTRE m 2^e, a dyadic number.  Y_k(s) = the polynomial of degree 8 through the 9 centres
(nodes: the exact dyadic Radau numbers of t6/base.py);  D.nd, D.bb = Y_k / nrm (nrm: powers/doubles, exact), D.lc, D.gc = Y_k;  tk, C, K0: doubles, exact.   So D is determined by dyadic numbers; its coefficients are exact rationals.
The loader t6/base.py works at 128 bits with the balls: its balls contain the coefficients of D (checked for all slabs by baseD.py).  Here the loader gets the centres and 320 bits: the balls (radius < 1e-80) are D up to rounding.
Same device as P2CERT/scripts/c1j.py."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'P2CERT', 'scripts'))
import common as _c
from flint import arb, ctx
BM = _c.BM; BITS = 320; BM.PREC = BITS; _ls = BM.load_slab
def _mid(p):
    SP, d = _ls(p); assert d['prec'] == 128; SP.Yn = [[arb(v.mid()) for v in r] for r in SP.Yn]; d = dict(d); d['prec'] = BITS; ctx.prec = BITS; return SP, d
BM.load_slab = _mid; TAG = 'D = centres of polished_v2 (exbase.py, %d bit)' % BITS
