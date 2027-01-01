"""EXPORT2 numbers.  Values of Lean reals: int, fmpq (exact) | arb | TM (function of the cell variables u0, u1 in [-1,1]) | LN (such a value + exact linear form in named atoms) | Jet (Taylor coefficients, for deriv).
A comparison answers True / False only if proved; otherwise it raises Undecided (possibly with the exact point where a cell must be split)."""
import sys, math
from flint import arb, acb, fmpq, arb_poly, acb_poly, arb_series, ctx
Q = (int, fmpq)
class Undecided(Exception):
    def __init__(s, msg='', split=None): super().__init__(msg); s.split = split
class NotCovered(Exception): pass
def A(x): return x if isinstance(x, arb) else arb(x)
def finite(x):
    if not x.is_finite(): raise Undecided('not finite')
    return x
# ---------------- Taylor models: arb_poly in z, u_i = z^(stride_i)
class Cfg: pass
C = Cfg(); C.cbits = 10 ** 9
def degrees(*d):
    C.d = d; C.st = []; n = 1
    for k in d: C.st.append(n); n *= 2 * k + 1
    C.len = n; keep = []
    for i in range(n):
        e = []; r = i
        for k in d: e.append(r % (2 * k + 1)); r //= 2 * k + 1
        keep.append(all(a <= k for a, k in zip(e, d)) and sum(a / k for a, k in zip(e, d)) <= 1.0001)
    C.keep = keep; C.exp = [tuple((i // st) % (2 * k + 1) for st, k in zip(C.st, d)) for i in range(n)]; C.one = len(d) == 1
degrees(16)
def trunc(p):
    c = p.coeffs(); r = arb(0); D = C.d[0] + 1
    if C.one:
        if len(c) <= D: return p
        for v in c[D:]: r += abs(v)
        c = c[:D]
    else:
        ch = False; z = arb(0)
        for i, v in enumerate(c):
            if not C.keep[i]:
                if v != 0: r += abs(v)
                c[i] = z; ch = True
        if not ch: return p
    if not r.is_finite(): raise Undecided('truncation')
    c[0] = c[0] + arb(0, r.upper()); return arb_poly(c)
def absrest(p):
    r = arb(0)
    for v in p.coeffs()[1:]: r += abs(v)
    return r
def ow(a, b):
    if a is b: return a
    r = list(a)
    for i, x in enumerate(b):
        if x is not None:
            if r[i] is None: r[i] = x
            elif r[i] is not x: raise NotCovered('two different variables in one slot')
    return tuple(r)
class TM:
    __slots__ = ('p', 'o')
    def __init__(s, p, o): s.p, s.o = p, o
    def __add__(a, b):
        if isinstance(b, TM): return TM(a.p + b.p, ow(a.o, b.o))
        if isinstance(b, (LN, Jet, CX)): return NotImplemented
        return TM(a.p + A(b), a.o)
    __radd__ = __add__
    def __neg__(a): return TM(-a.p, a.o)
    def __sub__(a, b):
        if isinstance(b, TM): return TM(a.p - b.p, ow(a.o, b.o))
        if isinstance(b, (LN, Jet, CX)): return NotImplemented
        return TM(a.p - A(b), a.o)
    def __rsub__(a, b): return TM(-(a.p - A(b)), a.o)
    def __mul__(a, b):
        if isinstance(b, TM): return TM(trunc(a.p * b.p), ow(a.o, b.o))
        if isinstance(b, (LN, Jet, CX)): return NotImplemented
        return TM(a.p * A(b), a.o)
    __rmul__ = __mul__
    def c0(a): c = a.p.coeffs(); return c[0] if c else arb(0)
    def range(a): return finite(a.c0() + arb(0, 1) * absrest(a.p))
def ser(f, x, N, b=None):
    """Taylor coefficients g^(k)(x)/k!, k < N"""
    old = ctx.cap; ctx.cap = N
    try:
        s = arb_series([x, 1], N)
        y = {'inv': lambda: 1 / s, 'sqrt': s.sqrt, 'exp': s.exp, 'sin': s.sin, 'cos': s.cos, 'log': s.log, 'tan': s.tan, 'rpow': lambda: (s.log() * A(b)).exp() if b is not None else None}[f]()
        c = y.coeffs(); return [c[k] if k < len(c) else arb(0) for k in range(N)]
    finally: ctx.cap = old
def compose(f, a, b=None):
    """f(TM): Taylor polynomial at the constant term with the Lagrange remainder"""
    c0 = a.c0(); R = a.range(); m = c0.mid(); e = arb_poly([a.p.coeffs()[0] - m] + a.p.coeffs()[1:]); rho = float((abs(c0 - m) + absrest(a.p)).upper())
    if f in ('inv', 'sqrt', 'log', 'rpow') and not (R > 0 or (f == 'inv' and R < 0)): raise Undecided(f + ' domain')
    q = rho / abs(float(m)) if f in ('inv', 'sqrt', 'log', 'rpow') else rho / 3
    N = 2 if q == 0 else min(40, max(3, int(-min(ctx.prec, C.cbits) * .69 / math.log(min(q, .97))) + 2)); N = min(N, 2 * C.d[0] + 4 if rho < 1 else 40)
    t = ser(f, m, N, b); rem = ser(f, R, N + 1, b)[N]; y = arb_poly([t[-1]])
    for c in reversed(t[:-1]): y = trunc(y * e) + c
    w = (abs(c0 - m) + absrest(a.p)).upper(); z = arb(1)                           # arb ** int is nan if the ball contains 0: power of the upper end
    for _ in range(N): z = (z * w).upper()
    return TM(y + arb(0, 1) * finite(abs(rem) * z), a.o)
# ---------------- exact linear forms
class Atom:
    __slots__ = ('n', 'v')
    def __init__(s, n, v): s.n, s.v = n, v
class LogAtom(Atom):
    """log x; exp of it is x itself"""
    __slots__ = ('x',)
LOGAT = [False]
class Cell:
    """open cell lo < x < hi; variable slot k"""
    __slots__ = ('lo', 'hi', 'k')
    def __init__(s, lo, hi, k): s.lo, s.hi, s.k = lo, hi, k
class LN:
    __slots__ = ('v', 'l')
    def __init__(s, v, l): s.v, s.l = v, l
    def __add__(a, b):
        if isinstance(b, LN):
            l = dict(a.l)
            for k, c in b.l.items():
                c = l.get(k, 0) + c
                if c == 0: l.pop(k, None)
                else: l[k] = c
            return mkln(a.v + b.v, l)
        if isinstance(b, Q): l = dict(a.l); l[1] = l.get(1, 0) + b; return mkln(a.v + b, l)
        if isinstance(b, (Jet, CX)): return NotImplemented
        return a.v + b
    __radd__ = __add__
    def __neg__(a): return LN(-a.v, {k: -c for k, c in a.l.items()})
    def __sub__(a, b): return a + (-b) if isinstance(b, (LN,) + Q) else NotImplemented if isinstance(b, (Jet, CX)) else a.v - b
    def __rsub__(a, b): return (-a) + b
    def __mul__(a, b):
        if isinstance(b, Q): return LN(a.v * b, {k: c * b for k, c in a.l.items()}) if b != 0 else 0
        if isinstance(b, LN): return a.v * b.v
        if isinstance(b, (Jet, CX)): return NotImplemented
        return a.v * b
    __rmul__ = __mul__
def mkln(v, l):
    r = [k for k in l if k != 1]
    if not r: c = l.get(1, 0); return c
    return LN(v, l)
def atom(name, v): return v if isinstance(v, Q) else LN(v, {Atom(name, v): 1})
def plain(x): return x.v if isinstance(x, LN) else x
def subst(x, cell, y):
    c = x.l[cell]; r = LN(x.v, {k: z for k, z in x.l.items() if k is not cell and k != 1}); con = x.l.get(1, 0); val = con
    for k, z in r.l.items(): val = val + LN(k.v if isinstance(k, Atom) else cellvar(k).v, {k: 1}) * z
    return val + y * c
def cellvar(c):
    lo, hi = plain(c.lo), plain(c.hi); u = [None] * len(C.d); u[c.k] = c; m, r = (lo + hi) * fmpq(1, 2), (hi - lo) * fmpq(1, 2); z = TM(arb_poly([0] * C.st[c.k] + [1]), tuple(u)); return LN(z * A(r) + m if isinstance(r, Q) else z * r + m, {c: 1})
SHARP = [False]
def sharplo(d, s):
    """lower bound of s d on [-1, 1]^n: a variable in which the polynomial (midpoints of the coefficients) is monotone is set to the end where it is smallest; the radii of all coefficients are added up separately"""
    q = d.p.coeffs(); rho = arb(0); P = {}
    for i, c in enumerate(q):
        if c != 0: P[(i,) if C.one else C.exp[i]] = arb(c.mid()) * s; rho += arb(c.rad())
    n = len(C.d); left = set(range(n)); go = True
    while go and left:
        go = False
        for k in sorted(left):
            g = arb(0); h = arb(0)
            for e, c in P.items():
                if e[k] == 0: continue
                if e[k] == 1 and not any(e[:k]) and not any(e[k + 1:]): g += c
                else: h += abs(c) * e[k]
            t = -1 if g - h >= 0 else 1 if g + h <= 0 else 0
            if t:
                N = {}
                for e, c in P.items(): f = e[:k] + (0,) + e[k + 1:]; N[f] = N.get(f, arb(0)) + (c * t if e[k] % 2 else c)
                P = N; left.discard(k); go = True; break
    return sum((c if not any(e) else -abs(c) for e, c in P.items()), arb(0)) - rho
def sgn(d):
    """sign of a real: +1, -1, 0 if proved, else None"""
    if isinstance(d, Q): return (d > 0) - (d < 0)
    if isinstance(d, Jet): return sgn(d.c[0])
    if isinstance(d, LN):
        cs = [k for k in d.l if isinstance(k, Cell)]
        if cs:
            k = cs[0]; a, b = sgn(subst(d, k, k.lo)), sgn(subst(d, k, k.hi))
            if a is None or b is None: d = d.v
            elif a >= 0 and b >= 0: return 1 if a or b else 0
            elif a <= 0 and b <= 0: return -1
            else: c = d.l[k]; raise Undecided('split', (subst(d, k, 0) * (fmpq(-1) / c), k))
        else: d = d.v
    if isinstance(d, TM):                                                          # ends to full precision (the radius of a ball has 30 bits only)
        c = d.c0(); r = absrest(d.p); finite(c); finite(r)
        if c - r > 0: return 1
        if c + r < 0: return -1
        if SHARP[0] and not (c == 0 and r == 0):
            if c > 0 and sharplo(d, 1) > 0: return 1
            if c < 0 and sharplo(d, -1) > 0: return -1
            return None
        return 0 if c == 0 and r == 0 else None
    r = finite(d); return 1 if r > 0 else -1 if r < 0 else 0 if r == 0 else None
class Stat: room = None; n = 0; log = True
def lo_up(d): r = d.range() if isinstance(d, TM) else A(d); return r
class Hole:
    """number still to be found (first pass of an automatic existential witness): le(a, Hole) records the size of a; every other comparison with it is passed over; the second pass checks everything with the numbers found"""
    __slots__ = ('v',)
    def __init__(s): s.v = None
    def _h(s, *a): return Hole()
    __add__ = __radd__ = __sub__ = __rsub__ = __mul__ = __rmul__ = __neg__ = _h
class EZ:
    """zero at an exact rational end h of a cell (rule `endzero` of ev.py).  mode 1: y = h exactly: the order of the zero of b - a at h is recorded; mode 2: y in the cell: g(y) = g^(m)(xi)/m! (y - h)^m (Lagrange)"""
    mode = 0; side = 0; rec = []; i = 0
def ezle(a, b, strict):
    g = b - a
    if not isinstance(g, Jet) or strict: return None
    if EZ.mode == 1:
        m = next((k for k, c in enumerate(g.c) if not (isinstance(c, Q) and c == 0)), None)
        if m is None: raise Undecided('zero of too high order')
        EZ.rec.append(m)
        if m == 0: return None
        return True
    if EZ.i >= len(EZ.rec): raise Undecided('endzero: other comparisons')
    m = EZ.rec[EZ.i]; EZ.i += 1
    if m == 0: return None
    c = plain(g.c[m]) * (EZ.side ** m); r = lo_up(c)
    if not r.lower() >= 0: raise Undecided('endzero: derivative %d' % m)
    note(0, c); return True
def le(a, b, strict=False):
    if EZ.mode and not isinstance(a, Hole) and not isinstance(b, Hole):
        r = ezle(a, b, strict)
        if r is not None: return r
    if isinstance(b, Hole):
        if not isinstance(a, Hole): u = A(lo_up(plain(val0(a))).upper()); finite(u); b.v = u if b.v is None else b.v.max(u)
        return True
    if isinstance(a, Hole): return True
    if isinstance(a, Q) and isinstance(b, Q):
        note(a, b); return dbgf(a < b if strict else a <= b, a, b)
    d = val0(b) - val0(a); s = sgn(d)
    if s is None:
        if not strict and not isinstance(plain(d), TM) and lo_up(plain(d)).lower() >= 0: s = 1
        else: raise Undecided('comparison: %s <= %s' % tuple(lo_up(plain(val0(v))).str(8) for v in (a, b)))
    note(a, b); return dbgf(s > 0 if strict else s >= 0, a, b)
def absle(a, b, strict=False):
    """|a| <= b"""
    if isinstance(a, Hole) or isinstance(b, Hole) or EZ.mode: return le(fabs(a), b, strict)
    return le(a, b, strict) and le(-a, b, strict)
DBGF = [False]
def dbgf(r, a, b):
    if DBGF[0] and not r: print('  FALSE comparison: %s <= %s' % tuple(lo_up(plain(val0(v))).str(8) for v in (a, b)))
    return r
def note(a, b):
    """thinnest relative margin seen (for the report only)"""
    if not Stat.log: return
    try:
        x, y = [lo_up(plain(val0(v))) for v in (a, b)]; x, y = float(x.upper()), float(y.lower()); m = max(abs(x), abs(y)); r = (y - x) / m if m else 0.; Stat.n += 1
        if r >= 0 and (Stat.room is None or r < Stat.room): Stat.room = r
    except (Undecided, OverflowError): pass
def eq(a, b):
    a, b = val0(a), val0(b); d = a - b
    if isinstance(d, Q): return d == 0
    s = sgn(d)
    if s is None: raise Undecided('equality')
    return s == 0
def val0(x):
    while isinstance(x, Jet): x = x.c[0]
    return x
# ---------------- jets: f(x + e) = sum c_k e^k, level lv
class Jet:
    __slots__ = ('c', 'lv')
    def __init__(s, c, lv): s.c, s.lv = c, lv
    def _co(a, b):
        if isinstance(b, Jet):
            if b.lv == a.lv: return b.c
            if b.lv > a.lv: return None
        return [b] + [0] * (len(a.c) - 1)
    def __add__(a, b):
        if isinstance(b, CX): return NotImplemented
        q = a._co(b); return b.__radd__(a) if q is None else Jet([x + y for x, y in zip(a.c, q)], a.lv)
    __radd__ = __add__
    def __neg__(a): return Jet([-x for x in a.c], a.lv)
    def __sub__(a, b): return a + (-b)
    def __rsub__(a, b): return (-a) + b
    def __mul__(a, b):
        if isinstance(b, CX): return NotImplemented
        if not isinstance(b, Jet) or b.lv < a.lv: return Jet([x * b for x in a.c], a.lv)
        if b.lv > a.lv: return b * a
        r = []
        for n in range(len(a.c)):
            t = 0
            for i in range(n + 1):
                x, y = a.c[i], b.c[n - i]
                if not (isinstance(x, int) and x == 0 or isinstance(y, int) and y == 0): t = t + x * y
            r.append(t)
        return Jet(r, a.lv)
    __rmul__ = __mul__
def jcomp(f, a, b=None):
    """f(jet) = sum f^(k)(c0)/k! d^k"""
    n = len(a.c); c0 = a.c[0]; d = Jet([0] + a.c[1:], a.lv); t = tay(f, c0, n, b); y = Jet([t[-1]] + [0] * (n - 1), a.lv)
    for c in reversed(t[:-1]): y = y * d + c
    return y
def tay(f, x, n, b):
    """[f^(k)(x)/k!] for x of any lower type"""
    if f == 'inv': i = div(1, x); r = [i]; [r.append(-r[-1] * i) for _ in range(n - 1)]; return r
    if f == 'exp': e = fexp(x); return [e * fmpq(1, math.factorial(k)) for k in range(n)]
    if f in ('sin', 'cos'): s, c = fsin(x), fcos(x); q = [s, c, -s, -c] if f == 'sin' else [c, -s, -c, s]; return [q[k % 4] * fmpq(1, math.factorial(k)) for k in range(n)]
    if f == 'sqrt': b = fmpq(1, 2); r = [fsqrt(x)]
    elif f == 'rpow': r = [rpow(x, b)]
    elif f == 'log': i = div(1, x); return [flog(x)] + [i ** k * fmpq((-1) ** (k + 1), k) if k > 1 else i for k in range(1, n)]
    elif f == 'tan' and n <= 3: t = ftan(x); return [t, 1 + t * t, t * (1 + t * t)][:n]
    else: raise NotCovered('jet ' + f)
    i = div(1, x) if n > 1 else 0
    for k in range(1, n): r.append(r[-1] * i * ((fmpq(b) - (k - 1)) / k))
    return r
# ---------------- functions
def fn(f, x, b=None):
    x = plain(x)
    if isinstance(x, Jet): return jcomp(f, x, b)
    if isinstance(x, TM): return compose(f, x, b)
    return None
def div(a, b):
    if isinstance(a, Hole) or isinstance(b, Hole): return Hole()
    if isinstance(b, Q):
        if b == 0: return 0                                                       # Lean: a / 0 = 0
        return a * (fmpq(1) / b) if not isinstance(a, Q) else fmpq(a) / b if isinstance(a, int) else a / b
    if isinstance(a, CX) or isinstance(b, CX): return cdiv(a, b)
    if isinstance(a, int) and a == 0: return 0
    r = fn('inv', b)
    if r is None:
        b = plain(b)
        if not (b > 0 or b < 0): raise Undecided('division by ' + b.str(5))
        return plain(a) / b if not isinstance(a, (Jet, TM)) and not (isinstance(a, LN) and isinstance(a.v, TM)) else a * (1 / b)
    return a * r
def fexp(x):
    if isinstance(x, Q) and x == 0: return 1
    if isinstance(x, LN) and len(x.l) == 1:
        (k, c), = x.l.items()
        if isinstance(k, LogAtom) and c == 1: return k.x
    r = fn('exp', x); return A(plain(x)).exp() if r is None else r
def flog(x):
    r = fn('log', x); r = finite(A(plain(x)).log()) if r is None else r
    if LOGAT[0] and not isinstance(r, Jet): k = LogAtom('log', r); k.x = x; return LN(r, {k: 1})      # x > 0 was proved by the evaluation of the logarithm
    return r
def fsin(x): r = fn('sin', x); return A(plain(x)).sin() if r is None else r
def fcos(x): r = fn('cos', x); return A(plain(x)).cos() if r is None else r
def ftan(x): r = fn('tan', x); return finite(A(plain(x)).tan()) if r is None else r
def fsqrt(x):
    if isinstance(x, Hole): return x
    """Lean: sqrt of a negative number is 0"""
    if isinstance(x, Q):
        if x <= 0: return 0
        x = A(x)
    r = fn('sqrt', x)
    if r is not None: return r
    x = finite(plain(x))
    if x > 0: return x.sqrt()
    u = x.upper() if isinstance(x, arb) else x.range().upper(); return A(u).sqrt() * arb(0.5, 0.5) if u > 0 else arb(0)          # 0 <= sqrt(x) <= sqrt(upper end)
def rpow(x, b):
    """real power, positive base only"""
    if isinstance(b, Q) and fmpq(b).q == 1 and fmpq(b).p >= 0: return npow(x, int(fmpq(b).p))
    if not isinstance(b, Q): return fexp(flog(x) * b)
    r = fn('rpow', x, b)
    if r is not None: return r
    x = A(plain(x))
    if not x > 0: raise Undecided('rpow')
    return (x.log() * A(b)).exp()
def npow(x, n):
    if n < 0: return div(1, npow(x, -n))
    if isinstance(x, Q): return (x ** n if isinstance(x, int) or n > 0 else fmpq(1)) if n else 1
    x = plain(x)
    if isinstance(x, Hole): return Hole()
    if n == 0: return 1                                                            # arb ** int is nan if the ball contains 0: use products
    r = None
    while n:
        if n & 1: r = x if r is None else r * x
        n >>= 1
        if n: x = x * x
    return r
def fabs(x):
    if isinstance(x, Hole): return x
    if isinstance(x, Q): return abs(x)
    if isinstance(x, Jet): s = sgn(x.c[0])
    elif isinstance(plain(x), arb): return abs(plain(x)) if not isinstance(x, LN) or sgn(x) is None else x if sgn(x) >= 0 else -x
    else:
        s = sgn(x)
        if s is None and Abs.ball: r = abs(plain(x).range()); return r
    if s is None: raise Undecided('abs')
    return x if s >= 0 else -x
class Abs: ball = True                                                             # |TM| of unknown sign: ball containing all values
def fmaxm(a, b, mx):
    d = val0(a) - val0(b); s = sgn(d)
    if s == 0 and EZ.mode:                                                         # tie at the end: the sign of a - b next to it, on the side of the cell
        q = a - b; q = q.c if isinstance(q, Jet) else [q]
        for k, c in enumerate(q[1:], 1):
            t = sgn(c)
            if t is None: raise Undecided('tie')
            if t: s = t * EZ.side ** k; break
    if s is None:
        if isinstance(a, Jet) or isinstance(b, Jet): raise Undecided('max of jets')      # the derivatives would need the order
        a, b = plain(a), plain(b)
        if isinstance(a, (Q, arb)) and isinstance(b, (Q, arb)): a, b = A(a), A(b); return a.max(b) if mx else a.min(b)
        r = A(plain(val0(d)).range() if isinstance(plain(val0(d)), TM) else plain(val0(d))); lo, hi = r.lower(), r.upper(); finite(lo); finite(hi)
        e0, e1 = max(arb(0), -lo), max(arb(0), hi); w = lambda e: arb(e.upper() / 2, (e.upper() / 2).upper())                  # a - b in [-e0, e1]: max = a + [0, e0] = b + [0, e1], min = b - [0, e0] = a - [0, e1]
        if bool(e0 <= e1): return a + w(e0) if mx else b - w(e0)
        return b + w(e1) if mx else a - w(e1)
    return a if (s >= 0) == mx else b
# ---------------- complex
class CX:
    __slots__ = ('re', 'im')
    def __init__(s, re, im=0): s.re, s.im = re, im
    def __add__(a, b): b = cx(b); return CX(a.re + b.re, a.im + b.im)
    __radd__ = __add__
    def __neg__(a): return CX(-a.re, -a.im)
    def __sub__(a, b): return a + (-cx(b))
    def __rsub__(a, b): return cx(b) - a
    def __mul__(a, b): b = cx(b); return CX(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re)
    __rmul__ = __mul__
def cx(z): return z if isinstance(z, CX) else CX(z)
def cdiv(a, b):
    a, b = cx(a), cx(b)
    if isinstance(b.im, Q) and b.im == 0: return CX(div(a.re, b.re), div(a.im, b.re))
    n = b.re * b.re + b.im * b.im; z = a * CX(b.re, -b.im); return CX(div(z.re, n), div(z.im, n))
CSA = {}
def csatom(x):
    """cos x, sin x of a real known by atoms (exact linear form): the same atoms for the same x"""
    k = tuple(sorted((id(a), str(c)) for a, c in x.l.items() if c != 0))
    if k not in CSA: CSA[k] = (x, atom('cos', fcos(x.v)), atom('sin', fsin(x.v)))              # x is kept: ids stay valid
    return CSA[k][1:]
def cexp(z):
    z = cx(z)
    if isinstance(z.re, Q) and z.re == 0 and isinstance(z.im, LN) and all(isinstance(a, Atom) or a == 1 for a in z.im.l): return CX(*csatom(z.im))
    return cexp0(z)
def cexp0(z): z = cx(z); e = fexp(z.re); return CX(e * fcos(z.im), e * fsin(z.im))
def cnorm(z): z = cx(z); return fsqrt(z.re * z.re + z.im * z.im)
def _holes(K):
    """arithmetic with a number still to be found gives such a number"""
    for n in ('__add__', '__radd__', '__sub__', '__rsub__', '__mul__', '__rmul__'):
        f = K.__dict__.get(n)
        if f: setattr(K, n, (lambda f: lambda a, b: Hole() if isinstance(b, Hole) else f(a, b))(f))
for K in (TM, LN, Jet, CX): _holes(K)
