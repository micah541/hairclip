"""Loader of THE base (definition: BASE.md) and arb helpers.  Read-only use of step4/{t1,t6,p2/t6c}."""
import sys, os, json, hashlib
sys.dont_write_bytecode = True
S4 = '/home/claude/s1spec/step4'
for p in ('t1', 't6', 'p2/t6c'): sys.path.insert(0, S4 + '/' + p)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, '..', 'out')
import numpy as np, rep
KN = S4 + '/p2/out_v42/tip_knots.json'
XT = [float.fromhex(v) for v in json.load(open(KN))['xtip']]
_i = rep.Mesh.__init__
def _ini(s, *a, **k): _i(s, *a, **k); s.xtip = np.array(XT)
rep.Mesh.__init__ = _ini
import tp as T, base as BM
from base import SlabBase
from flint import arb, arb_poly, arb_series, fmpq, ctx
BM.PREC = 128
def F(a, b=1): return arb(fmpq(a, b))
POL = S4 + '/t1/polished_v2'
TCA = arb(982986695892350) / arb(2) ** 50                       # tau_a = slab 2, tc = TCA
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def polfile(i): return f'{POL}/slab_{i:03d}.pkl'
def base(i, D=20): return SlabBase(i, D=D, poldir=POL)
Z0 = T.tconst(arb(0))
def st0(): return dict(Qe=Z0, rte=Z0, the=T.tconst(-arb.pi() / 2))
def nxt(A): return dict(Qe=A['Q'].at(arb(1)), rte=A['rt'].at(arb(1)), the=A['th'].at(arb(1)))
def fin(x):
    """refuse balls that are not finite (nan, infinite radius): comparisons with them are all False"""
    if not arb(x).is_finite(): raise ArithmeticError('not finite: %s' % x)
    return x
def fmax(it): return max([fin(v) for v in it], key=float)
def fmin(it): return min([fin(v) for v in it], key=float)
def _tsup_sub(p, a=-1, b=1, K=16):
    """T.tsup_sub drops a nan (python max); here: all subinterval bounds must be finite"""
    a, b = arb(a), arb(b); w = (b - a) / (2 * K); r = arb(0)
    for k in range(K): v = fin(T.tsup(p(arb_poly([a + (2 * k + 1) * w, w])))); r = v if v > r else r
    return r.upper()
T.tsup_sub = _tsup_sub
def _addrad(c, R):
    """T.addrad drops a nan radius (`R != 0` is False for nan); here: centre and radius must be finite, the radius is >= 0"""
    R = fin(arb(R)); fin(c)
    if R.upper() < 0: raise ArithmeticError('negative radius')
    return c + arb(0, R.abs_upper()) if R != 0 else c
T.addrad = _addrad
def up(x, n=12):
    """decimal string >= x"""
    import decimal as d; fin(x)
    with d.localcontext() as c:
        c.prec = 60; v = d.Decimal(x.upper().str(40, radius=False)); v += abs(v) * d.Decimal('1e-35')
        c.prec = n; c.rounding = d.ROUND_CEILING; return format(+v, 'e')
def dn(x, n=12):
    import decimal as d; fin(x)
    with d.localcontext() as c:
        c.prec = 60; v = d.Decimal(x.lower().str(40, radius=False)); v -= abs(v) * d.Decimal('1e-35')
        c.prec = n; c.rounding = d.ROUND_FLOOR; return format(+v, 'e')
def amax(a, b):
    fin(b)
    if a is None: return b
    if a >= b: return a
    if b >= a: return b
    return a.max(b)
