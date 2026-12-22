"""UNITM_S1: a tiny exact-rational expression DSL that carries, for every node, (a) its exact Fraction value and (b) the
Lean text of the same expression over the fields of the record `C : ModC` (and `CE : EIC`, `C2 : E02C`).
Every closed fact recorded with `fact(...)` is asserted here in exact arithmetic and printed as one field of the Lean
structure `ModArith`; Lean proves it by `norm_num` at the hair-clip literals.  Python stdlib only."""
from fractions import Fraction as Fr
import math


def dec_str(q):
    """exact decimal text of a Fraction whose denominator is 2^a 5^b."""
    q = Fr(q)
    if q == 0:
        return '0'
    s = '-' if q < 0 else ''
    q = abs(q)
    d = q.denominator
    k = 0
    while d % 10 == 0 and False:
        pass
    a = b = 0
    t = d
    while t % 2 == 0:
        t //= 2; a += 1
    while t % 5 == 0:
        t //= 5; b += 1
    assert t == 1, 'not a terminating decimal'
    e = max(a, b)
    n = q.numerator * (10 ** e) // d
    assert Fr(n, 10 ** e) == q
    txt = str(n)
    if e == 0:
        return s + txt
    if len(txt) <= e:
        txt = '0' * (e - len(txt) + 1) + txt
    out = txt[:-e] + '.' + txt[-e:]
    out = out.rstrip('0').rstrip('.')
    # scientific form for very small / long numbers
    if len(out) > 28:
        m = Fr(n, 1)
        ex = -e
        while m.numerator % 10 == 0 and m != 0:
            m = Fr(m.numerator // 10); ex += 1
        mt = str(m.numerator)
        lead = mt[0] + ('.' + mt[1:] if len(mt) > 1 else '')
        ex2 = ex + len(mt) - 1
        out = f'{lead}e{ex2}'
        assert Fr(out) == q, (out, q)
    return s + out


def dec_round(x, digits, up):
    """round x to `digits` significant decimal digits, up (towards +inf) or down."""
    x = Fr(x)
    if x == 0:
        return Fr(0)
    e = math.floor(math.log10(abs(float(x)))) if abs(float(x)) > 0 else 0
    # correct e exactly
    while Fr(10) ** e > abs(x):
        e -= 1
    while Fr(10) ** (e + 1) <= abs(x):
        e += 1
    sc = Fr(10) ** (e - digits + 1)
    q = x / sc
    n = math.ceil(q) if up else math.floor(q)
    return n * sc


DIG = 20
cpu = lambda x: dec_round(x, DIG, True)
cpd = lambda x: dec_round(x, DIG, False)


class X:
    """expression node: exact value v, Lean text l, precedence p (9 atom, 7 mul/div, 6 add/sub, 5 neg)."""
    __slots__ = ('v', 'l', 'p')

    def __init__(s, v, l, p=9):
        s.v = Fr(v); s.l = l; s.p = p

    @staticmethod
    def c(o):
        if isinstance(o, X):
            return o
        o = Fr(o)
        t = dec_str(o) if o.denominator in (1,) or _term(o) else f'({o.numerator} / {o.denominator})'
        if o < 0:
            return X(o, f'({t})', 9)
        return X(o, t, 9)

    def par(s, p):
        return s.l if s.p >= p else f'({s.l})'

    def __add__(s, o):
        o = X.c(o); return X(s.v + o.v, f'{s.par(6)} + {o.par(7)}', 6)

    def __radd__(s, o):
        return X.c(o) + s

    def __sub__(s, o):
        o = X.c(o); return X(s.v - o.v, f'{s.par(6)} - {o.par(7)}', 6)

    def __rsub__(s, o):
        return X.c(o) - s

    def __mul__(s, o):
        o = X.c(o); return X(s.v * o.v, f'{s.par(7)} * {o.par(8)}', 7)

    def __rmul__(s, o):
        return X.c(o) * s

    def __truediv__(s, o):
        o = X.c(o); return X(s.v / o.v, f'{s.par(7)} / {o.par(8)}', 7)

    def __neg__(s):
        return X(-s.v, f'-{s.par(8)}', 5)

    def sq(s):
        return X(s.v * s.v, f'{s.par(9)} ^ 2', 8)


def _term(q):
    d = q.denominator
    while d % 2 == 0:
        d //= 2
    while d % 5 == 0:
        d //= 5
    return d == 1


def xsum(it):
    it = list(it)
    t = it[0]
    for x in it[1:]:
        t = t + x
    return t


class Rec:
    """the Lean record `ModC`: ordered fields with literal, doc and @cert tag."""

    def __init__(s):
        s.fields = []          # (name, value Fr, doc, tag or None)
        s.byname = {}

    def add(s, name, val, doc, tag=None):
        assert name not in s.byname, name
        val = Fr(val)
        assert _term(val), (name, val)
        s.fields.append((name, val, doc, tag)); s.byname[name] = val
        return X(val, f'C.{name}')


class Facts:
    def __init__(s):
        s.items = []           # (name, lhs X, rel, rhs X, doc)
        s.names = set()

    def le(s, name, a, b, doc='', strict=False):
        a = X.c(a); b = X.c(b)
        ok = a.v < b.v if strict else a.v <= b.v
        assert name not in s.names, name
        s.names.add(name)
        room = None
        if b.v != 0:
            room = float((b.v - a.v) / abs(b.v))
        s.items.append(dict(name=name, lhs=a, rel='<' if strict else '≤', rhs=b, doc=doc, ok=ok, room=room))
        if not ok:
            import re as _re, sys as _s, os as _o, json as _j
            if _re.fullmatch(r'(CE|C2)\.\w+|C\.(stripBR2|qblSup|stripABR2)', b.l):
                _j.dump(dict(fact=name, field=b.l, need=str(a.v), have=str(b.v)), open(_o.path.join(_o.environ['RP_OUT'], 'bump.json'), 'w')); print('BUMP', b.l, float(a.v), float(b.v)); _s.exit(7)
            raise AssertionError(f'FACT FAILS: {name}: {float(a.v)!r} {"<" if strict else "<="} {float(b.v)!r}')
        return ok
