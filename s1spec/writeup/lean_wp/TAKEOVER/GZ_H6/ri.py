"""Exact outward rational interval arithmetic for the GZ-H6 pre-check (no floats in any decision).
Every value is [lo, hi] with Fraction endpoints rounded OUTWARD to the grid 10^-GRID after each operation.
Transcendental functions are replaced by the Lean-shaped rational bounds named in each method's docstring."""
from fractions import Fraction as Fr
import math

GRID = 40
D = 10 ** GRID


def _fl(x):  # floor to grid
    return Fr(math.floor(x * D), D)


def _cl(x):
    return Fr(math.ceil(x * D), D)


def F(s):
    return Fr(s) if not isinstance(s, Fr) else s


class RI:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None, exact=False):
        lo = F(lo); hi = lo if hi is None else F(hi)
        assert lo <= hi, (lo, hi)
        if exact:
            self.lo, self.hi = lo, hi
        else:
            self.lo, self.hi = _fl(lo), _cl(hi)

    @staticmethod
    def c(s):
        return RI(Fr(s), Fr(s), exact=True)

    def _co(o):
        return o if isinstance(o, RI) else RI.c(o)

    def __add__(a, b):
        b = RI._co(b); return RI(a.lo + b.lo, a.hi + b.hi)
    __radd__ = __add__

    def __neg__(a):
        return RI(-a.hi, -a.lo, exact=True)

    def __sub__(a, b):
        b = RI._co(b); return RI(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        return RI._co(b) - a

    def __mul__(a, b):
        b = RI._co(b); p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi); return RI(min(p), max(p))
    __rmul__ = __mul__

    def __truediv__(a, b):
        b = RI._co(b); assert b.lo > 0 or b.hi < 0, 'division by interval containing 0'
        return a * RI(1 / b.hi, 1 / b.lo)

    def __rtruediv__(a, b):
        return RI._co(b) / a

    def __pow__(a, n):
        assert isinstance(n, int) and n >= 0 and a.lo >= 0
        return RI(a.lo ** n, a.hi ** n)

    def sqrt(a):
        """sqrt with exact integer witnesses: lo^2 <= a.lo, hi^2 >= a.hi (Lean: sqrt_le_q / le_sqrt)."""
        assert a.lo >= 0
        def isq_floor(x):
            n = x.numerator * D * D // x.denominator
            return Fr(math.isqrt(n), D)
        def isq_ceil(x):
            n = -((-x.numerator * D * D) // x.denominator)
            r = math.isqrt(n)
            if r * r < n:
                r += 1
            return Fr(r, D)
        lo, hi = isq_floor(a.lo), isq_ceil(a.hi)
        assert lo * lo <= a.lo and hi * hi >= a.hi
        return RI(lo, hi, exact=True)

    def upper(self):
        return self.hi

    def lower(self):
        return self.lo

    def __repr__(self):
        return '[%.17g, %.17g]' % (float(self.lo), float(self.hi))


def rmax(a, b):
    return RI(max(a.lo, b.lo), max(a.hi, b.hi), exact=True)


def rmin(a, b):
    return RI(min(a.lo, b.lo), min(a.hi, b.hi), exact=True)


def exp_taylor(x, n=40):
    """e^x for rational 0 <= x <= 2: [S_n, S_n + 2 x^(n+1)/(n+1)!] (remainder <= e^x x^(n+1)/(n+1)!, e^x <= 8)."""
    x = F(x); assert 0 <= x <= 2
    s = Fr(0); t = Fr(1)
    for k in range(n + 1):
        s += t; t = t * x / (k + 1)
    return s, s + 8 * t


def powp_hi(y, pnum=5123, pden=5000, sig=25):
    """Upper bound q for y^(pnum/pden), y > 0 rational, with the EXACT check q^pden >= y^pnum (Lean: rpow bound by
    `Real.rpow_natCast` / monotonicity, i.e. q^5000 >= y^5123)."""
    y = F(y); assert y > 0
    est = math.exp(pnum / pden * math.log(float(y)))
    q = Fr(math.ceil(est * (1 + 1e-13) * 10 ** sig), 10 ** sig)
    assert q.numerator ** pden * y.denominator ** pnum >= y.numerator ** pnum * q.denominator ** pden
    return q


def powp_lo(y, pnum=5123, pden=5000, sig=25):
    y = F(y); assert y > 0
    est = math.exp(pnum / pden * math.log(float(y)))
    q = Fr(math.floor(est * (1 - 1e-13) * 10 ** sig), 10 ** sig)
    assert q.numerator ** pden * y.denominator ** pnum <= y.numerator ** pnum * q.denominator ** pden
    return q
