"""UNITM_G0: outward-rounded rational interval arithmetic (Lean-shaped: every endpoint is an exact rational, every operation
rounds its result outward to a 2^-PB relative dyadic grid).  No floats anywhere in a bound.  Python stdlib only."""
from fractions import Fraction as Fr
import math

PB = 224          # relative precision of the dyadic grid (bits)


def _e2(x):
    n, d = abs(x.numerator), x.denominator
    return n.bit_length() - d.bit_length()


def rnd(x, up):
    x = Fr(x)
    if x == 0:
        return Fr(0)
    sh = PB - _e2(x)
    if sh >= 0:
        num, den = x.numerator << sh, x.denominator
    else:
        num, den = x.numerator, x.denominator << (-sh)
    q, r = divmod(num, den)
    if up and r:
        q += 1
    return Fr(q, 1 << sh) if sh >= 0 else Fr(q << (-sh))


def sqrt_up(x):
    x = Fr(x)
    assert x >= 0
    if x == 0:
        return Fr(0)
    k = max(0, (PB - _e2(x) // 2) + 2)
    n = (x.numerator << (2 * k)) // x.denominator
    s = math.isqrt(n)
    return Fr(s + 1, 1 << k)


def sqrt_dn(x):
    x = Fr(x)
    if x <= 0:
        return Fr(0)
    k = max(0, (PB - _e2(x) // 2) + 2)
    n = (x.numerator << (2 * k)) // x.denominator
    return Fr(math.isqrt(n), 1 << k)


class Iv:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        lo, hi = Fr(lo), Fr(hi)
        assert lo <= hi, (lo, hi)
        self.lo, self.hi = lo, hi

    @staticmethod
    def c(x):
        return x if isinstance(x, Iv) else Iv(x)

    def __add__(s, o):
        o = Iv.c(o); return Iv(rnd(s.lo + o.lo, False), rnd(s.hi + o.hi, True))
    __radd__ = __add__

    def __neg__(s):
        return Iv(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-Iv.c(o))

    def __rsub__(s, o):
        return Iv.c(o) - s

    def __mul__(s, o):
        o = Iv.c(o)
        p = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return Iv(rnd(min(p), False), rnd(max(p), True))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Iv.c(o)
        assert o.lo > 0 or o.hi < 0, 'division by interval containing 0'
        inv = Iv(rnd(1 / o.hi, False), rnd(1 / o.lo, True))
        return s * inv

    def __rtruediv__(s, o):
        return Iv.c(o) / s

    def sq(s):
        if s.lo >= 0:
            return Iv(rnd(s.lo * s.lo, False), rnd(s.hi * s.hi, True))
        if s.hi <= 0:
            return Iv(rnd(s.hi * s.hi, False), rnd(s.lo * s.lo, True))
        return Iv(0, rnd(max(s.lo * s.lo, s.hi * s.hi), True))

    def mag(s):
        return max(abs(s.lo), abs(s.hi))

    def magI(s):
        return Iv(s.mag())

    def sqrt(s):
        return Iv(sqrt_dn(max(s.lo, Fr(0))), sqrt_up(max(s.hi, Fr(0))))

    def inter(s, o):
        return Iv(max(s.lo, o.lo), min(s.hi, o.hi))

    def contains(s, x):
        return s.lo <= x <= s.hi

    def __repr__(s):
        return f'[{float(s.lo):.17g}, {float(s.hi):.17g}]'


def isum(it):
    t = Iv(0)
    for x in it:
        t = t + x
    return t


def imax_up(lst):
    """upper bound of the max of intervals (as a point interval)."""
    return Iv(max(Iv.c(x).hi for x in lst))


def lam_max2_up(s11, s12, s22):
    """upper bound of lambda_max of a symmetric 2x2 matrix with entries in the given intervals."""
    disc = (s11 - s22).sq() + 4 * s12.sq()
    return ((s11 + s22 + disc.sqrt()) * Fr(1, 2)).hi
