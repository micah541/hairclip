"""EXPORT2 evaluator: translates the exported terms (reader.Exp) into Python functions over num.py.  No formula, domain, literal or direction of the theorem is typed here.
Every head symbol must be a definition of the export, an entry of P (primitives of Lean/Mathlib, meaning in the comment or name) or an entry of ATOM (opaque objects, supplied by a driver); anything else is an error.
Quantifiers over reals: open cells (bisection, split at the exact points where a comparison changes) + the cell ends as points.  Integrals: sums of integrals of Taylor models over open cells."""
import sys, math, itertools
from num import *
import os
from reader import Exp
sys.setrecursionlimit(1000000)
NS = 'CWFlow.Hairclip.'
class Fn:
    __slots__ = ('f', 'key', 'm')
    def __init__(s, f, key=None): s.f, s.key, s.m = f, key if key is not None else ('fn', id(s)), None
    def __call__(s, x): return s.f(x)
class Rec:
    __slots__ = ('t', 'a')
    def __init__(s, t, a): s.t, s.a = t, a
CTOR = {}
def ctor_(t, *a):
    """value of an inductive type: constructor name and arguments; equal values are one object"""
    k = (t,) + tuple(map(kid, a)); r = CTOR.get(k)
    if r is None: r = CTOR[k] = Rec(t, a)
    return r
class LS:
    """Lean list: array + offset"""
    __slots__ = ('a', 'i')
    def __init__(s, a, i=0): s.a, s.i = a, i
    def it(s): return itertools.islice(s.a, s.i, None)
    def __len__(s): return len(s.a) - s.i
class Pol:
    """real polynomial, coefficient list"""
    __slots__ = ('c',)
    def __init__(s, c): s.c = c
    def __add__(a, b): n = max(len(a.c), len(b.c)); return Pol([(a.c[i] if i < len(a.c) else 0) + (b.c[i] if i < len(b.c) else 0) for i in range(n)])
    def __neg__(a): return Pol([-x for x in a.c])
    def __sub__(a, b): return a + (-b)
    def __mul__(a, b):
        r = [0] * max(0, len(a.c) + len(b.c) - 1)
        for i, x in enumerate(a.c):
            if not (isinstance(x, Q) and x == 0):
                for j, y in enumerate(b.c): r[i + j] = r[i + j] + x * y
        return Pol(r)
    def ev(a, x):
        r = 0
        for c in reversed(a.c): r = r * x + c
        return r
    def comp(a, b):
        r = Pol([])
        for c in reversed(a.c): r = r * b + Pol([c])
        return r
def poly(x): return x if isinstance(x, Pol) else Pol([x])
TCH = {0: Pol([1]), 1: Pol([0, 1])}
def cheb(n):
    n = abs(n)
    for k in range(2, n + 1):
        if k not in TCH: TCH[k] = Pol([0, 2]) * TCH[k - 1] - TCH[k - 2]
    return TCH[n]
def kid(x):
    if isinstance(x, Tail): return ('tail', x.n, x.k)
    if isinstance(x, (int, str)): return x
    if isinstance(x, fmpq): return ('q', int(x.p), int(x.q))
    if isinstance(x, Fn): return x.key
    if isinstance(x, LN) and len(x.l) == 1:
        (k, c), = x.l.items()
        if c == 1: return ('l', id(k))
    if Conf.intern and isinstance(x, LN): return ('L', lkey(x))                       # same exact linear form
    if isinstance(x, tuple): return tuple(map(kid, x))
    if isinstance(x, arb) and not x.is_finite(): return ('a', 'not finite')         # the enclosure 'any number'
    if isinstance(x, arb): m, e = x.mid().man_exp(); r, f = x.rad().man_exp(); return ('a', int(m), int(e), int(r), int(f), ctx.prec)          # same ball: the stored enclosure is valid for every number in it
    return ('o', id(x))
MEMO = {}; KEEP = []; MCNT = [0, 560, 0]
def shrink():
    """forget stored values (they are computed again when needed) and give the memory back"""
    import ctypes; z = {k: v for k, v in MEMO.items() if k[0] in Conf.keepn} if Conf.keepn else {}; MEMO.clear(); MEMO.update(z if len(z) < Conf.keepmax else {}); z = None; CI.clear() if not MEMO else None; ctypes.CDLL(None).malloc_trim(0); MCNT[2] += 1
    if Conf.keepn and rss() > MCNT[1] - 80: MEMO.clear(); CI.clear(); ctypes.CDLL(None).malloc_trim(0)
    if Conf.trace: print('   memory:', rss(), 'MB after clearing', flush=True)
CI = {}; LIVE = set()
def cellof(l, h, k):
    """the cell (l, h): the stored one, so that values computed on it for another clause are found again; a new one if the stored one belongs to a variable that is in use now"""
    if not Conf.intern: return Cell(l, h, k)
    key = (lkey(l), lkey(h), k); c = CI.get(key)
    if c is None: c = CI[key] = Cell(l, h, k)
    elif id(c) in LIVE: c = Cell(l, h, k)
    return c
def memo(n, f, a, cap=400000):
    k = (n,) + tuple(map(kid, a)); r = MEMO.get(k)
    if r is None:
        if len(MEMO) > cap: MEMO.clear()
        MCNT[0] += 1
        if MCNT[0] % 500 == 0 and rss() > MCNT[1]: shrink()
        r = MEMO[k] = (f(*a), a)
    return r[0]
def app(f, *a):
    for x in a: f = f(x)
    return f
# ---------------- sums, matrices
def fsum(D, f):
    r = 0
    for i in D: r = r + f(i)
    return r
def psum(D, f):
    r = Pol([])
    for i in D: r = r + f(i)
    return r
def _mat(f):
    c = {}
    def g(i, j):
        if (i, j) not in c: c[i, j] = f(i, j)
        return c[i, j]
    return Fn(lambda i: Fn(lambda j: g(i, j)))
def det(M, n):
    if n == 1: return M(0)(0)
    return fsum(range(n), lambda j: (-1) ** j * M(0)(j) * det(_mat(lambda a, b: M(a + 1)(b + (b >= j))), n - 1))
def matmul(M, N, n): return _mat(lambda i, j: fsum(range(n), lambda k: M(i)(k) * N(k)(j)))
def psd(M, n):
    """0 <= v . M v for all v: pivots of the symmetric part"""
    B = [[(M(i)(j) + M(j)(i)) * fmpq(1, 2) for j in range(n)] for i in range(n)]
    for k in range(n):
        p = B[k][k]
        if not le(0, p, True): return False
        for i in range(k + 1, n):
            for j in range(k + 1, n): B[i][j] = B[i][j] - div(B[i][k] * B[k][j], p)
    return True
# ---------------- quantifiers over reals, integrals, derivatives
class Conf:
    rs = 0                                                                         # slots kept for constants (sigmaTip)
    maxcells = 4000; mindepth = 0; depth = 40; quant = {}; W = fmpq(1, 2); tol = 1e-9; atol = 1e-60; slot = {}; cells = 0; pieces = {}; only = {}; partial = set(); at = {}; knots = []; prime = None; dbg = False; tmdepth = 0; skipf = set(); trace = False; go = False; rep = []; moving = False; ez = False; cert = False; s1 = 0; lv = 0; corner = False; cdepth = 8; intern = False; keepn = (); keepmax = 20000; tlim = None
class TimeUp(NotCovered): pass
def tick():
    import time
    if Conf.tlim and time.time() > Conf.tlim: raise TimeUp('time limit of this run')
def between(a, b, t):
    """a point a + t (b - a); if an end is not rational: a rational number near it, proved to lie between"""
    x = a + (b - a) * t
    if isinstance(x, Q) or Conf.moving: return x                                # moving: keep a + t (b - a) (strategy only)
    try:
        w, v = [plain(z) for z in (b - a, x)]; w, v = [float(A(z.c0() if isinstance(z, TM) else z).mid()) for z in (w, v)]; e = 8 - math.frexp(w)[1]; m = fmpq(math.floor(v * 2. ** e)) * (fmpq(1, 2 ** e) if e >= 0 else fmpq(2 ** -e))
        if sgn(m - a) == 1 and sgn(b - m) == 1: return m
    except (Undecided, OverflowError, ValueError): pass
    return x
def mid(a, b): return between(a, b, fmpq(1, 2))
def ends(a): return a if isinstance(a, (LN,) + Q) else atom('end', plain(a))
def exlo(v): m, e = v.man_exp(); m, e = int(m), int(e); return fmpq(m) * fmpq(2) ** e if e >= 0 else fmpq(m, 2 ** -e)
def endzero(c, l, h, body):
    """the cell [l, h] with an exact rational end where both sides of a comparison vanish"""
    if EZ.mode: raise Undecided('endzero: nested')
    for e, side in ((h, -1), (l, 1)):
        if not isinstance(e, Q): continue
        o = Conf.lv
        try:
            Conf.lv = 90
            z = [1] + [0] * 5; EZ.side, EZ.rec, EZ.mode = side, [], 1
            if not body(Jet([e] + z, 90)) or not any(EZ.rec): continue
            EZ.mode, EZ.i = 2, 0
            if body(Jet([cellvar(c)] + z, 90)) and EZ.i == len(EZ.rec): return True
        except (Undecided, NotCovered): pass
        finally: EZ.mode = 0; Conf.lv = o
    return False
def allreal(v, a, b, ca, cb, body):
    if EZ.mode: raise Undecided('endzero: quantifier inside')
    """for all x between a and b (ca, cb: end included)"""
    if any(isinstance(z, (TM, arb)) and not (isinstance(z, arb) and z.is_exact()) for z in (a, b)):      # ends known as enclosures (depend on an outer variable): all x between the outer bounds
        ra, rb = lo_up(plain(a)), lo_up(plain(b))
        if bool(ra > rb): return True
        a, b, ca, cb = exlo(ra.lower()), exlo(rb.upper()), True, True
    a, b = ends(a), ends(b); s = sgn(val0(b) - val0(a))
    if s is None: raise Undecided('order of the ends')
    if s < 0: return True
    if s == 0: return body(a) if ca and cb else True
    mode = Conf.quant.get(v)
    if mode and mode[0] == 'ball':                                                 # x = ball, mode[1] equal parts, parts mode[2]
        n = mode[1]; w = b - a
        if len(mode) > 2: Conf.partial.add((v, len(mode[2]), n))
        for i in (mode[2] if len(mode) > 2 else range(n)):
            l, h = a + w * fmpq(i, n), a + w * fmpq(i + 1, n); y0, y1 = A(plain(l)), A(plain(h)); x = arb(((y0 + y1) / 2).mid(), max(abs((y1 - ((y0 + y1) / 2).mid())).upper(), abs((((y0 + y1) / 2).mid() - y0)).upper()))
            x = atom(v, x); Conf.knots = Conf.prime(v, x) if Conf.prime else []
            if not body(x): return False
        Conf.knots = []; return True
    if mode and mode[0] == 'tm':                                                   # n closed cells, x = Taylor model on [-1, 1] (no exact comparison with the ends)
        n, k = mode[1], mode[2]; w = b - a; st = [(fmpq(i, n), fmpq(i + 1, n), 0) for i in (mode[3] if len(mode) > 3 else range(n))][::-1]
        while st:
            q0, q1, d = st.pop(); c = Cell(a + w * q0, a + w * q1, k); [z.clear() for z in (MEMO, CUM, CI, JV) if Conf.intern and not LIVE]
            try:
                x = atom(v, plain(cellvar(c))); Conf.knots = Conf.prime(v, x) if Conf.prime else []
                if not body(x): return False
            except Undecided as e:
                if d >= Conf.tmdepth: raise
                if Conf.trace: print('  halve', v, q0, q1, str(e)[:200], flush=True)
                m = (q0 + q1) / 2; st += [(m, q1, d + 1), (q0, m, d + 1)]
        Conf.knots = []
        if len(mode) > 3: Conf.partial.add((v, len(mode[3]), n))
        return True
    if mode and mode[0] == 'at':                                                   # sampling: only for estimates, reported as such
        Conf.partial.add((v, 0, 'SAMPLED'))
        for q in mode[1]:
            if not body(a + (b - a) * q): return False
        return True
    if ca and not body(a): return False
    if cb and not body(b): return False
    n0 = Conf.pieces.get(v, 1); pt = presplit(a, b) if n0 == 1 else [a] + [between(a, b, fmpq(i, n0)) for i in range(1, n0)] + [b]; st = [(pt[i], pt[i + 1], 0) for i in range(len(pt) - 1)]; st.reverse(); k = Conf.slot.get(v, 0); cnt = 0
    for (l, h, d) in st[1:]:
        if not body(h): return False
    while st:
        l, h, d = st.pop(); cnt += 1; Conf.cells += 1; tick()
        if cnt > Conf.maxcells: raise Undecided(f'{v}: more than {Conf.maxcells} cells; near {float(A(plain(l)).mid())}')
        c = cellof(l, h, k); LIVE.add(id(c))
        try:
            if not body(cellvar(c)): return False
        except Undecided as e:
            LIVE.discard(id(c))
            if Conf.ez and d >= 3 and endzero(c, l, h, body): continue
            if e.split is not None and e.split[1] is c: m = e.split[0]
            elif d >= Conf.depth: raise Undecided(f'{v}: depth, near {float(A(plain(l)).mid())}: {e}')
            else: m = mid(l, h); d = d + 1
            if not body(m): return False
            st.append((m, h, d)); st.append((l, m, d))
        finally: LIVE.discard(id(c))
    return True
def intc(f, l, h):
    """integral over the open cell"""
    c = cellof(l, h, 0); LIVE.add(id(c))
    try: z = f(cellvar(c))
    finally: LIVE.discard(id(c))
    z = plain(z); r = plain(h - l) * fmpq(1, 2)
    if isinstance(z, CX): return CX(ip(z.re, c, r), ip(z.im, c, r))
    return ip(z, c, r)
def ip(z, c, r, u=None):
    z = plain(z)
    if isinstance(z, Jet): return Jet([ip(x, c, r) for x in z.c], z.lv)
    if not isinstance(z, TM) or z.o[0] is None: return z * r * 2
    if z.o[0] is not c: raise NotCovered('integrand depends on another cell variable')
    q = z.p.coeffs()
    if C.one: return sum((q[i] * fmpq(2, i + 1) for i in range(0, len(q), 2)), arb(0)) * r
    t = [arb(0)] * len(q)
    for i, x in enumerate(q):
        e = C.exp[i][0] if i < C.len else 0
        if e % 2 == 0: t[i - e] += x * fmpq(2, e + 1)
    o = (None,) + z.o[1:]; y = TM(arb_poly(t), o) if any(x is not None for x in o) else (t[0] if t else arb(0)); return y * r
def prim(z, c, r, o):
    """int_{-1}^{u} z du * r, variable renamed to the owner o"""
    z = plain(z)
    if isinstance(z, Jet): return Jet([prim(x, c, r, o) for x in z.c], z.lv)
    if isinstance(z, CX): return CX(prim(z.re, c, r, o), prim(z.im, c, r, o))
    u = TM(arb_poly([1, 1]), (o,) + (None,) * (len(C.d) - 1))
    if not isinstance(z, TM) or z.o[0] is None: return z * r * u
    if z.o[0] is not c: raise NotCovered('integrand depends on another cell variable')
    q = z.p.coeffs(); t = [arb(0)] * (len(q) + 1 if C.one else C.len + 1)
    for i, x in enumerate(q):
        e = i if C.one else C.exp[i][0]; y = x * fmpq(1, e + 1); t[i + 1] += y; t[i - e] += y if e % 2 == 0 else -y                    # u^(e+1) - (-1)^(e+1)
    return TM(trunc(arb_poly(t)), ow((o,) + (None,) * (len(C.d) - 1), (None,) + z.o[1:])) * r
def radius(z):
    z = plain(z)
    if isinstance(z, CX): return max(radius(z.re), radius(z.im))
    if isinstance(z, Jet): return max(radius(x) for x in z.c)
    if isinstance(z, TM): z = z.c0()
    if isinstance(z, Q): return 0., abs(float(fmpq(z).p) / float(fmpq(z).q)) if z else 0.
    return float(z.rad()), abs(float(z.mid()))
def flo(z):
    r = lo_up(plain(z)); return float(r.lower()), float(r.upper())
def presplit(a, b):
    """a < p1 < .. < b through the suggested points (proved)"""
    if not Conf.knots: return [a, b]
    r = [a]; al, bh = flo(a)[0], flo(b)[1]
    if not isinstance(Conf.knots[0], tuple): Conf.knots[:] = [(p,) + flo(p) for p in Conf.knots]
    for p, u, w in Conf.knots:
        if w < al or u > bh: continue
        try:
            if sgn(p - r[-1]) == 1 and sgn(b - p) == 1: r.append(p)
        except Undecided: pass
    return r + [b]
def cells(f, a, b, g):
    """adaptive cells of (a, b), a < b; g(l, h, value)"""
    pt = presplit(a, b); st = [(pt[i], pt[i + 1], 0, 1e999) for i in range(len(pt) - 1)][::-1]; cnt = 0
    while st:
        l, h, d, pr = st.pop(); cnt += 1; Conf.cells += 1; tick()
        if cnt > Conf.maxcells: raise Undecided(f'integral: more than {Conf.maxcells} cells')
        w = A(plain(h - l)) if not isinstance(plain(h - l), TM) else plain(h - l).c0()
        W_ = A(Conf.W) * max(1., flo(l)[0] / 16)                                     # longer cells far out (integrands there vary on the scale of the variable); strategy only
        if w > W_: n = int(float((w / W_).upper())) + 1; n = min(n, 64); q = [l] + [between(l, h, fmpq(i, n)) for i in range(1, n)] + [h]; st.extend(reversed([(q[i], q[i + 1], d, pr) for i in range(n)])); continue
        try:
            z = intc(f, l, h); rr = radius(z)
            if d < Conf.depth and rr[0] > Conf.tol * rr[1] + Conf.atol and rr[0] < .3 * pr: pr = rr[0]; raise Undecided('radius')          # stop when halving no longer helps
        except Undecided as e:
            if d >= Conf.depth: raise
            if Conf.dbg: print('halve', d, 'cell', cnt, flo(l), flo(h), str(e)[:90], z if str(e) == 'radius' else '', flush=True)
            m, d = (e.split[0], d) if e.split is not None and isinstance(e.split[1], Cell) and e.split[1].lo is l and e.split[1].hi is h else (mid(l, h), d + 1)
            st.append((m, h, d, pr)); st.append((l, m, d, pr)); continue
        g(l, h, z)
CUM = {}
def lkey(x): return ('q', int(fmpq(x).p), int(fmpq(x).q)) if isinstance(x, Q) else tuple(sorted((id(k) if k != 1 else 1, str(c)) for k, c in x.l.items()))
def integ(f, a, b):
    """int_a^b f; a <= b must be decidable (or b <= a: sign changed)"""
    if isinstance(a, Jet) or isinstance(b, Jet): return jinteg(f, a, b)
    a, b = ends(a), ends(b); cb = [k for k in b.l if isinstance(k, Cell)] if isinstance(b, LN) else []
    if isinstance(a, LN) and any(isinstance(k, Cell) for k in a.l): raise NotCovered('variable lower end')
    s = sgn(b - a)
    if s is None: raise Undecided('order of the ends of an integral')
    if s == 0: return 0
    if s < 0:
        if not cb: return -integ(f, b, a)
    k = (f.key, lkey(a)); T = CUM.get(k)
    if T is None and s > 0: T = CUM[k] = [f, {lkey(a): 0}, [(a, 0)]]
    if cb:
        c = cb[0]; z = b.l[c]; e0, e1 = subst(b, c, c.lo), subst(b, c, c.hi); lo, hi = (e0, e1) if z > 0 else (e1, e0); base = cum(T, f, lo) if s > 0 else -integ(f, lo, a); d = Cell(lo, hi, 0); r = plain(hi - lo) * fmpq(1, 2)
        try: v = f(cellvar(d))
        except Undecided as e:
            if e.split is not None and e.split[1] is d: raise Undecided('split', ((e.split[0] - subst(b, c, 0)) * (fmpq(1) / z), c))
            raise
        o = c if c.k == 0 else None
        if o is None: raise NotCovered('integral end in slot 1')
        y = prim(v, d, r, o)
        if z < 0: y = flip(y)
        return base + y
    return cum(T, f, b)
def flip(y):
    if isinstance(y, Jet): return Jet([flip(x) for x in y.c], y.lv)
    if isinstance(y, CX): return CX(flip(y.re), flip(y.im))
    if not isinstance(y, TM): return y
    return TM(arb_poly([-x if (i if C.one else C.exp[i][0]) % 2 else x for i, x in enumerate(y.p.coeffs())]), y.o)
import bisect
def cum(T, f, b):
    k = lkey(b)
    if k in T[1]: return T[1][k]
    # nearest stored point below b: candidates in the order of their midpoints (strategy), the order is proved by sgn
    if len(T) == 3: T.append([]); T.append([])
    for p, v in T[2][len(T[4]):]: z = sum(flo(p)) / 2; i = bisect.bisect_right(T[3], (z, 1e99)); T[3].insert(i, (z, len(T[4]))); T[4].append(z)
    best = None; i = bisect.bisect_left(T[3], (sum(flo(b)) / 2 + 1e-9, -1))
    while i > 0:
        i -= 1; p, v = T[2][T[3][i][1]]
        try: z = sgn(b - p)
        except NotCovered: continue                                                # stored point of another piece of the outer variable
        if z == 1: best = (p, v); break
    if best is None: raise Undecided('no stored point below')
    r = [best[1]]
    def g(l, h, z): r[0] = r[0] + z; T[1][lkey(h)] = r[0]; T[2].append((h, r[0]))
    cells(f, best[0], b, g); T[1][k] = r[0]; T[2].append((b, r[0])); return r[0]
def jinteg(f, a, b):
    """d/de of int_a^{b(e)} f: only for lower end free of e"""
    if isinstance(a, Jet): raise NotCovered('jet lower end')
    r = integ(f, a, b.c[0]); d = Jet([0] + b.c[1:], b.lv); n = len(b.c); r = r if isinstance(r, Jet) and r.lv == b.lv else Jet([r] + [0] * (n - 1), b.lv)
    lv = max(Conf.lv, b.lv) + 1; o = Conf.lv; Conf.lv = lv
    try: y = f(Jet([b.c[0], 1] + [0] * (n - 2), lv))
    finally: Conf.lv = o
    if isinstance(y, Jet) and y.lv > lv: raise Undecided('levels of jets')
    y = y.c if isinstance(y, Jet) and y.lv == lv else [y]; t = d
    for k, c in enumerate(y): r = r + t * c * fmpq(1, k + 1); t = t * d
    return r
LVN = [0]; JV = {}
def jetvar(x, n, lv):
    """the derivative variable at x: one object per point, order and level (stored values are found again)"""
    if not Conf.intern: return Jet([x, 1] + [0] * (n - 1), lv)
    if len(JV) > 20000: JV.clear()
    k = (kid(x), n, lv); return JV.setdefault(k, (Jet([x, 1] + [0] * (n - 1), lv), x))[0]
def deriv(f, x, n=1):
    if n == 0: return f(x)
    def g(f, x):
        # level: above every jet in use, also those that f has captured
        lv = max(Conf.lv, x.lv if isinstance(x, Jet) else 0) + 1; o = Conf.lv
        if lv != (x.lv if isinstance(x, Jet) else 0) + 1: LVN[0] += 1
        Conf.lv = lv
        try: y = f(jetvar(x, n, lv))
        finally: Conf.lv = o
        if isinstance(y, Jet) and y.lv > lv: raise Undecided('levels of jets')
        return y.c[n] * math.factorial(n) if isinstance(y, Jet) and y.lv == lv else 0
    return memo(('deriv', n), g, (f, x))
Conf.balls = {}; Conf.nprime = {}; Conf.box = set()
class Wit: w = {}
def exists(v, body, sc):
    """existential: the witness comes from the driver (table) or from a rule of the driver; the body is checked"""
    if v not in Wit.w: raise NotCovered('no witness for ' + v)
    w = Wit.w[v]
    if isinstance(w, tuple) and w[0] == 'auto': return auto(w, body)
    if isinstance(w, tuple) and w[0] == 'num': return autonum(w, body)
    w = w(sc) if callable(w) and not isinstance(w, Fn) else w
    return body(w)
def autonum(w, body):
    """witness number: as `auto`, for one real"""
    h = Hole(); go = Conf.go; Conf.go = False
    try:
        if not body(h): return False
        f = float(h.v) * (1 + w[1]) if h.v is not None and h.v > 0 else 0.; m, e = math.frexp(f); return body(fmpq(int(m * 2 ** 53)) * (fmpq(2) ** (e - 53) if e >= 53 else fmpq(1, 2 ** (53 - e))))
    finally: Conf.go = go
def sci_(z):
    """decimal string -> exact"""
    from fractions import Fraction; q = Fraction(z); return fmpq(q.numerator, q.denominator)
def auto(w, body):
    """witness k -> (smallest number found that makes 'expression <= w k' true) (1 + w[1]): pass 1 finds the numbers, pass 2 checks the whole body with them"""
    H = {}; go = Conf.go; Conf.go = False
    try:
        if not body(Fn(lambda k: H.setdefault(k, Hole()))): return False
        q = {}
        for k, h in H.items(): f = float(h.v) * (1 + w[1]) if h.v is not None and h.v > 0 else 0.; m, e = math.frexp(f); q[k] = fmpq(int(m * 2 ** 53)) * (fmpq(2) ** (e - 53) if e >= 53 else fmpq(1, 2 ** (53 - e)))
        return body(Fn(lambda k: q.get(k, 0)))
    finally: Conf.go = go
def natall(v, lo, hi, body):
    R = range(lo, hi)
    if v in Conf.only: R = [i for i in Conf.only[v] if lo <= i < hi]; Conf.partial.add((v, len(R), hi - lo))
    for i in R:
        Conf.at[v] = i
        if v in Conf.nprime: Conf.knots = Conf.nprime[v](i)
        if not body(i): return False
    if v in Conf.nprime: Conf.knots = []
    return True
def listall(v, l, body):
    q = list(l.it())
    def go(i): Conf.at[v + '#'] = q[i]; return body(q[i])
    return natall(v, 0, len(q), go)
def fld(n, f):
    """one field of a structure (Conf.skipf: fields left out, recorded)"""
    if n in Conf.skipf: Conf.partial.add(('field', n, 'NOT CHECKED')); return True
    if not Conf.trace: return f()
    import time; t0 = time.time(); n0 = Stat.n; keep = Stat.room; Stat.room = None
    try: r = f(); st = r
    except (Undecided, NotCovered) as e:
        if not Conf.go: raise
        if Conf.debug: import traceback; traceback.print_exc(limit=-18)
        st = str(e)[:300]; r = True; Conf.partial.add(('field', n, st[:120]))
    print('   ', n, st, 'room', Stat.room, 'n', Stat.n - n0, 't', round(time.time() - t0, 1), flush=True); Conf.rep.append((n, str(st), Stat.room, round(time.time() - t0, 1)))
    if keep is not None and (Stat.room is None or keep < Stat.room): Stat.room = keep
    return r
class NeedMore(Exception): pass
class Tail:
    """an arbitrary natural number >= n (plus k, k an integer)"""
    __slots__ = ('n', 'k')
    def __init__(s, n, k=0): s.n, s.k = n, k
    def _c(s, o):
        if not isinstance(o, int): raise NotCovered('comparison of an unbounded index with ' + type(o).__name__)
        if o - s.k > s.n - 1: raise NeedMore(o - s.k + 1)
        return True                                                               # s > o
    def __lt__(s, o): s._c(o); return False
    def __le__(s, o): s._c(o); return False
    def __gt__(s, o): return s._c(o)
    def __ge__(s, o): return s._c(o)
    def __eq__(s, o): s._c(o); return False
    def __ne__(s, o): return s._c(o)
    __hash__ = None
    def __add__(s, o): return Tail(s.n, s.k + o) if isinstance(o, int) else NotImplemented
    __radd__ = __add__
    def __sub__(s, o): return Tail(s.n, s.k - o) if isinstance(o, int) else NotImplemented
def natinf(v, body):
    """all natural numbers: 0 .. n-1 one by one, and one evaluation with an arbitrary index >= n; anything that cannot be decided for that index is refused"""
    n = 1
    while True:
        try: r = body(Tail(n)); break
        except NeedMore as e:
            n = max(n + 1, e.args[0])
            if n > 200000: raise NotCovered('unbounded quantifier over Nat: ' + v)
    return bool(r) and all(body(i) for i in range(n))
def raise_(m): raise NotCovered(m)
def eqany(a, b):
    if isinstance(a, CX) or isinstance(b, CX): a, b = cx(a), cx(b); return eq(a.re, b.re) and eq(a.im, b.im)
    return eq(a, b)
def nth(l, i, d): i += l.i; return l.a[i] if i < len(l.a) else d
def flat(l): r = []; [r.extend(x.it()) for x in l.it()]; return LS(r)
def lmap(f, l): return LS([f(x) for x in l.it()])
def lsum(l):
    r = 0
    for x in l.it(): r = r + x
    return r
# ---------------- translation
P = {  # name -> (python format of the explicit arguments); types are arguments too
 'Real.pi': 'PI()', 'Real.exp': 'fexp({0})', 'Real.log': 'flog({0})', 'Real.sin': 'fsin({0})', 'Real.cos': 'fcos({0})', 'Real.tan': 'ftan({0})', 'Real.sqrt': 'fsqrt({0})', 'abs': 'fabs({1})', 'Complex.I': 'CX(0,1)', 'Complex.re': 'cx({0}).re', 'Complex.im': 'cx({0}).im', 'Complex.ofReal': 'CX({0})', 'Complex.exp': 'cexp({0})', 'Complex.re': 'cx({0}).re',
 'Int.natAbs': 'abs({0})', 'Nat.factorial': 'math.factorial({0})', 'Nat.descFactorial': 'math.perm({0},{1})', 'Nat.succ': '({0}+1)', 'Fin.val': '{1}', 'Fin.mk': '{1}', 'Prod.mk': '({2},{3})', 'Prod.fst': '{2}[0]', 'Prod.snd': '{2}[1]',
 'List.nil': 'LS([])', 'List.getD': 'nth({1},{2},{3})', 'List.length': 'len({1})', 'List.sum': 'lsum({1})', 'List.map': 'lmap({2},{3})', 'List.flatten': 'flat({1})', 'HAppend.hAppend': 'LS(list({3}.it())+list({4}.it()))', 'List.tail': 'LS({1}.a,{1}.i+1)',
 'Finset.range': 'range({0})', 'Finset.Icc': 'range({1},{2}+1)', 'Finset.Ico': 'range({1},{2})', 'Finset.univ': '{0}', 'Finset.erase': '[z for z in {1} if z!={2}]', 'Polynomial.support': 'range(len({1}.c))',
 'Polynomial.coeff': '({1}.c[{2}] if {2}<len({1}.c) else 0)', 'Polynomial.eval': '{2}.ev({1})', 'Polynomial.comp': '{1}.comp({2})', 'Polynomial.Chebyshev.T': 'cheb({1})', 'Polynomial.X': 'Pol([0,1])', 'intervalIntegral': 'integ({1},{2},{3})', 'deriv': 'deriv({2},{3})', 'iteratedDeriv': 'deriv({3},{4},{2})',
 'Matrix.of': None, 'Matrix.vecEmpty': 'Fn(None)', 'Matrix.vecCons': 'vcons({2},{3})', 'Matrix.transpose': '_mat(lambda i,j,M={3}: M(j)(i))', 'Matrix.vecMulVec': '_mat(lambda i,j,a={3},b={4}: a(i)*b(j))', 'Matrix.det': 'det({2},{0}.stop)', 'HSMul.hSMul': '_mat(lambda i,j,a={3},M={4}: a*M(i)(j))',
 'Norm.norm': 'cnorm({1})', 'Inner.inner': 'inner({2},{3})', 'Inv.inv': 'div(1,{1})', 'Monotone': 'mono_({2})', 'Nat.choose': 'math.comb({0},{1})', 'Metric.closedBall': None, 'False': 'False'}
def vcons(a, v): return Fn(lambda i: a if i == 0 else v(i - 1))
def inner(a, b): a, b = cx(a), cx(b); return a.re * b.re + a.im * b.im
PIC = {}
def PI():
    if ctx.prec not in PIC: PIC[ctx.prec] = arb.pi()
    return PIC[ctx.prec]
TY = {'Real', 'Nat', 'Int', 'Rat', 'Complex', 'ENat'}
class Ev:
    def __init__(s, exp, atoms=None, mark=(), kernels=None):
        s.x = exp; s.atom = {}; s.src = {}; s.g = {**globals(), 'S': s}; s.id = 0; s.mark = set(mark); s.kern = kernels or {}; s.nomemo = set(); s.marks = {}; s.used = set(); s.kused = set()
        for n, f in (atoms or {}).items(): s.atom[n] = f
    # names
    def full(s, n): return n
    PN = {}
    def pn(s, n):
        if n not in s.PN: s.PN[n] = 'D_' + ''.join(c if c.isalnum() else '_%d_' % ord(c) for c in n)
        return s.PN[n]
    def need(s, n):
        p = s.pn(n)
        if p in s.g: return p
        s.used.add(n)
        if n in s.kern: ar, f = s.kern[n]; s.kused.add(n); s.g[p] = (ar, s.marked(n, f) if n in s.mark else f); return p
        if n in s.x.df: e = s.x.df[n]
        elif n in s.x.eqn: s.g[p] = None; s.g[p] = s.eqs(n); return p
        elif n in s.x.prop: e = s.x.prop[n]
        else: raise NotCovered('no rule for ' + n)
        vs = []
        while e[0] == 'fun' and isinstance(e[1], str): vs.append(e[1]); e = e[3]
        s.g[p] = None; src = f'def F_{p}({",".join(vs)}): return {s.t(e, vs)}\n'; loc = {}; s.src[n] = src; exec(compile(src, n, 'exec'), s.g, loc); f = loc['F_' + p]
        g = (lambda *a: memo(n, f, a)) if n not in s.x.prop and n not in s.nomemo else f; ab = s.abstract(e, vs) if n not in s.x.prop and n not in s.nomemo else None
        if ab:                                                                     # the value depends on some arguments only through fields: key = these fields
            occ, pl = ab; g = lambda *a: memo(n, lambda *z: f(*a), tuple(a[vs.index(r)].a[i](a[vs.index(p)]) for r, i, p in occ) + tuple(a[j] for j in pl))
        if n in s.mark: g = s.marked(n, g)
        s.g[p] = (len(vs), g); return p
    def marked(s, n, g0):
        """value as an atom: the same atom for the same exactly known arguments (a ball argument gives no identity)"""
        def g(*a):
            k = [i for i, z in enumerate(a) if isinstance(z, Jet)]
            if k: r = g0(*a); b = tuple(z.c[0] if isinstance(z, Jet) else z for z in a); return Jet([g(*b)] + r.c[1:], r.lv) if isinstance(r, Jet) else g(*b)
            if any(isinstance(z, (arb, TM)) for z in a): return g0(*a)
            def h(*b): r = g0(*b); return r if isinstance(r, Q + (LN,)) else atom(n, r)
            k = (n,) + tuple(map(kid, a))
            if k not in s.marks: s.marks[k] = (h(*a), a)                          # never cleared inside a clause: the identity of the atoms must persist
            return s.marks[k][0]
        return g
    def abstract(s, e, vs):
        """index parameters p that occur only as (field r p) with r a record parameter that occurs only so"""
        occ = set(); free = set()
        def go(z):
            if isinstance(z, str):
                if z in vs: free.add(z)
                return
            if isinstance(z[0], str) and z[0] in s.x.prj and s.x.prj[z[0]][2] == 0 and len(z) == 3 and z[1] in vs and z[2] in vs: occ.add((z[1], s.x.prj[z[0]][1], z[2])); return
            for q in z: go(q)
        go(e); u = {r for r, i, p in occ} | {p for r, i, p in occ}
        return None if not occ or u & free else (sorted(occ), [i for i, v in enumerate(vs) if v not in u])
    def eqs(s, n):
        L = []
        for q in s.x.eqn[n]:
            vs = []; hy = []
            while q[0] in ('all', 'imp'):
                if q[0] == 'all': vs.append(q[1]); q = q[3]
                else: hy.append(q[1]); q = q[2]
            assert q[0] == 'Eq', n
            lhs, rhs = q[2], q[3]; assert lhs[0] == n
            pats = lhs[1:]; cond = []; bd = {}
            for i, z in enumerate(pats): s.pat(z, f'a[{i}]', cond, bd, vs)
            hs = []
            for h in hy:                                                           # h1 -> h2 -> .. -> False: not all of them
                hh = []
                while h[0] == 'imp': hh.append(h[1]); h = h[2]
                assert h == 'False' and hh, h; hs.append('not (%s)' % ' and '.join(s.t(z, list(bd)) for z in hh))
            names = list(bd); loc = {}; src = f'def E({",".join(names)}): return {s.t(rhs, names)}\ndef M(a): return {" and ".join(cond) or "True"}\ndef B(a): return [{",".join(bd[k] for k in names)}]\ndef H({",".join(names)}): return {" and ".join(hs) or "True"}\n'
            s.src[n] = s.src.get(n, '') + src; exec(compile(src, n, 'exec'), s.g, loc); L.append((len(pats), loc['M'], loc['B'], loc['H'], loc['E']))
        ar = L[0][0]; assert all(q[0] == ar for q in L), n
        def call(*a):
            for _, M, B, H, E in L:
                if M(a):
                    b = B(a)
                    if H(*b): return E(*b)
            raise NotCovered('no equation fits: ' + n)
        return ar, lambda *a: memo(n, call, a)
    def pat(s, z, w, cond, bd, vs):
        if isinstance(z, str) and z in vs: assert z not in bd; bd[z] = w; return
        if z[0] in ('num', 'nat'): cond.append(f'{w}=={int(z[-1])}'); return
        if z[0] == 'Nat.succ': cond.append(f'{w}>=1'); return s.pat(z[1], f'({w}-1)', cond, bd, vs)
        if z[0] == 'HAdd.hAdd' and z[1] == 'Nat' and z[5][0] == 'num': k = int(z[5][2]); cond.append(f'{w}>={k}'); return s.pat(z[4], f'({w}-{k})', cond, bd, vs)
        if z[0] in ('list', 'List.nil') and len(z) == 2: cond.append(f'len({w})==0'); return
        if z[0] == 'listapp' and len(z) == 4: cond.append(f'len({w})>0'); s.pat(z[3], f'{w}.a[{w}.i]', cond, bd, vs); return s.pat(z[2], f'LS({w}.a,{w}.i+1)', cond, bd, vs)
        if z[0] == 'Prod.mk': s.pat(z[3], w + '[0]', cond, bd, vs); return s.pat(z[4], w + '[1]', cond, bd, vs)
        h = z if isinstance(z, str) else z[0]
        if h in s.x.ctor and s.x.ctor[h][0] in s.x.ind:
            cond.append(f'{w}.t=={h!r}')
            for i, y in enumerate(() if isinstance(z, str) else z[1 + s.x.ind[s.x.ctor[h][0]][0]:]): s.pat(y, f'{w}.a[{i}]', cond, bd, vs)
            return
        raise NotCovered('pattern ' + str(z))
    # types as python ranges for Fin n
    def ty(s, T, sc): return f'range({s.t(T[1], sc)})' if isinstance(T, tuple) and T[0] == 'Fin' else 'None'
    def lam(s, v, body, sc):
        s.id += 1; fv = sorted(z for z in fv_(body) if z in sc and z != v); return f'Fn(lambda {v}: {s.t(body, sc + [v])},(-{s.id},' + ''.join(f'kid({z}),' for z in fv) + '))'
    def call(s, n, args, sc):
        a = [s.t(z, sc) for z in args]
        if n in s.atom: s.used.add(n); s.g['ATOM'] = s.atom; ar = s.atom[n][0]; f = f'ATOM[{n!r}][1]'
        else: p = s.need(n); ar = s.arity(n); f = f'{p}[1]'
        if len(a) >= ar: h = f'{f}({",".join(a[:ar])})'; return h + ''.join(f'({z})' for z in a[ar:])
        return f'part({n!r},{f},{ar},({"".join(z + "," for z in a)}))'
    def arity(s, n):
        q = s.g.get(s.pn(n))
        if q: return q[0]
        if n in s.x.eqn: e = s.x.eqn[n][0]
        else:
            k = 0; e = s.x.df.get(n) or s.x.prop.get(n)
            while e[0] == 'fun': k += 1; e = e[3]
            return k
        while e[0] in ('all', 'imp'): e = e[3] if e[0] == 'all' else e[2]
        return len(e[2]) - 1
    def t(s, e, sc):
        if isinstance(e, str):
            if e in sc: return e
            if e in P and P[e]: return P[e] if '{0}' not in P[e] else s.t((e,), sc)
            if e == 'True': return 'True'
            if e in s.x.df or e in s.x.eqn or e in s.atom or e in s.x.prop: return s.call(e, [], sc)
            if e in s.x.data or e in s.x.ind: return 'None'
            if e in s.x.ctor and s.x.ctor[e][0] in s.x.ind: return f'ctor_({e!r})'
            if e in TY or e == '_': return 'None'
            raise NotCovered('symbol ' + e)
        h = e[0]; a = e[1:]
        if isinstance(h, tuple): raise NotCovered('head')
        if h.endswith('NumUHair.PwLe') and len(a) >= 4:                            # samp.py only: predicate with a set argument is unfolded
            b = s.x.df[h]; r = list(a); m = {}
            while r and b[0] == 'fun': m[b[1]] = r.pop(0); b = b[3]
            return s.t(subs(b, m), sc)
        if h == 'Function.update' and len(a) == 5: z = [s.t(y, sc) for y in a[-3:]]; return f'upd({z[0]},{z[1]},{z[2]})'
        if h == '@': return s.t(a[0], sc) + ''.join(f'({s.t(z, sc)})' for z in a[1:])
        if h == 'num':
            T = a[0]; k = a[1]
            if T == 'Complex': return f'CX({k})'
            if isinstance(T, tuple) and T[0] == 'Polynomial': return f'Pol([{k}])'
            if T[0] == 'pi': return f'(lambda *_: {k})'                             # samp.py only: numeral as a constant function
            assert T in ('Real', 'Nat', 'Int', 'Rat') or T[0] == 'Fin', T; return k
        if h == 'nat': return a[0]
        if h == 'sci': return f'fmpq({a[1]},{10 ** int(a[3])})' if a[2] == 'true' else f'({a[1]}*{10 ** int(a[3])})'
        if h == 'fun': return s.lam(a[0], a[2], sc)
        if h == 'let': return f'(lambda {a[0]}: {s.t(a[2], sc + [a[0]])})({s.t(a[1], sc)})'
        if h in ('pi', 'Set', 'Matrix', 'List', 'Prod', 'Option', 'Polynomial', 'WithTop', 'Finset', 'Equiv', 'RingHom', 'LinearMap'): return 'None'
        if h == 'Fin': return s.ty(e, sc)
        if h == 'List.toFinset' or h in ('Insert.insert', 'Singleton.singleton', 'Union.union') and ('Finset', 'Real') in a[:3]: return 'None'      # finite sets of reals: no value (any use is refused)
        if h == 'list': return 'S.lst(%s)' % s.const([s.t(z, sc) for z in a[1:]])
        if h == 'listapp': return f'LS([{",".join(s.t(z, sc) for z in a[2:])}]+list({s.t(a[1], sc)}.it()))'
        if h == 'fields': return '(' + ' and '.join(f'fld({z[0]!r},lambda: {s.t(z[1], sc)})' for z in a) + ')'
        if h in ('HAdd.hAdd', 'HSub.hSub', 'HMul.hMul', 'HDiv.hDiv'):
            T = a[2]; x, y = s.t(a[3], sc), s.t(a[4], sc); o = {'HAdd.hAdd': '+', 'HSub.hSub': '-', 'HMul.hMul': '*', 'HDiv.hDiv': '/'}[h]
            if isinstance(T, tuple) and T[0] == 'Matrix':
                if o == '*': assert a[0][0] == a[1][0] == 'Matrix' and a[0][2] == a[1][1] and a[0][2][0] == 'Fin' and a[0][3] == a[1][3] == 'Real'; return f'matmul({x},{y},{s.t(a[0][2][1], sc)})'
                assert o in '+-'; return f'_mat(lambda i,j,M={x},N={y}: M(i)(j){o}N(i)(j))'
            assert T in ('Real', 'Nat', 'Int', 'Rat', 'Complex') or T[0] == 'Polynomial', T
            if o == '/': return f'({x}//{y})' if T == 'Nat' else f'div({x},{y})' if T != 'Int' and T[0] != 'Polynomial' else raise_('division ' + str(T))
            if o == '-' and T == 'Nat': return f'max({x}-{y},0)'
            return f'({x}{o}{y})'
        if h == 'HPow.hPow':
            x, y = s.t(a[3], sc), s.t(a[4], sc); T, U = a[0], a[1]
            if U in ('Nat', 'Int'):
                if T == 'Complex' or isinstance(T, tuple): return f'cpow({x},{y})'
                return f'npow({x},{y})'
            assert T == U == 'Real', e; return f'rpow({x},{y})'
        if h == 'Neg.neg': return f'(-{s.t(a[1], sc)})'
        if h in ('Nat.cast', 'Int.cast', 'Rat.cast'): z = s.t(a[1], sc); return f'CX({z})' if a[0] == 'Complex' else z
        if h in ('Max.max', 'Min.min'): return f'fmaxm({s.t(a[1], sc)},{s.t(a[2], sc)},{h == "Max.max"})'
        if h == 'Finset.sum': return f'{"psum" if isinstance(a[1], tuple) and a[1][0] == "Polynomial" else "fsum"}({s.t(a[2], sc)},lambda {a[3][1]}: {s.t(a[3][3], sc + [a[3][1]])})' if a[3][0] == 'fun' else f'fsum({s.t(a[2], sc)},{s.t(a[3], sc)})'
        if h == 'ite': return f'({s.t(a[2], sc)} if {s.cond(a[1], sc)} else {s.t(a[3], sc)})'
        if h == 'dite': return f'((lambda {a[2][1]}: {s.t(a[2][3], sc + [a[2][1]])})(None) if {s.cond(a[1], sc)} else (lambda {a[3][1]}: {s.t(a[3][3], sc + [a[3][1]])})(None))'
        if h == 'DFunLike.coe': return s.coe(a, sc)
        if h == 'Matrix.mulVec': return f'mulvec({s.t(a[3], sc)},{s.t(a[4], sc)},{s.t(a[1], sc)})'
        # propositions
        if h == 'And': return f'({s.t(a[0], sc)} and {s.t(a[1], sc)})'
        if h == 'Or': return f'({s.t(a[0], sc)} or {s.t(a[1], sc)})'
        if h == 'Not': return f'(not {s.t(a[0], sc)})'
        if h == 'imp': return f'(not {s.t(a[0], sc)} or {s.t(a[1], sc)})'
        if h in ('LE.le', 'LT.lt'):
            if s.cnd and a[0] in ('Real', 'Rat'): return f'le_({s.t(a[1], sc)},{s.t(a[2], sc)}{",True" if h == "LT.lt" else ""})'
            if Conf.cert and a[1][:2] == ('abs', 'Real'): return f'absle({s.t(a[1][2], sc)},{s.t(a[2], sc)}{",True" if h == "LT.lt" else ""})'
            x, y = s.t(a[1], sc), s.t(a[2], sc)
            if a[0] in ('Nat', 'Int') or isinstance(a[0], tuple) and a[0][0] == 'Fin': return f'({x}{"<=" if h == "LE.le" else "<"}{y})'
            assert a[0] in ('Real', 'Rat'), e; return f'le({x},{y}{",True" if h == "LT.lt" else ""})'
        if h in ('Eq', 'Ne'):
            x, y = s.t(a[1], sc), s.t(a[2], sc); z = f'({x} is {y})' if a[0] in s.x.ind and not isinstance(a[0], tuple) else f'({x}=={y})' if a[0] in ('Nat', 'Int') or isinstance(a[0], tuple) and a[0][0] == 'Fin' else f'eqany({x},{y})'; assert z[0] == '(' or a[0] in ('Real', 'Rat', 'Complex'), e; return z if h == 'Eq' else f'(not {z})'
        if h == 'Exists': b = a[1]; return f'exists({b[1]!r},lambda {b[1]}: {s.t(b[3], sc + [b[1]])},{{' + ','.join(f'{z!r}:{z}' for z in sc) + '})'
        if h == 'all': return s.all(e, sc)
        if h == 'Membership.mem': return s.mem(a[2], a[3], sc)
        if h in s.x.prj:
            t, i, k = s.x.prj[h]; z = f'{s.t(a[k], sc)}.a[{i}]'; return z + ''.join(f'({s.t(q, sc)})' for q in a[k + 1:])
        if h in s.x.ind: return 'None'
        if h in s.x.ctor: t, k = s.x.ctor[h]
        if h in s.x.ctor and t in s.x.ind: return f'ctor_({",".join([repr(h)] + [s.t(z, sc) for z in a[s.x.ind[t][0]:]])})'
        if h in s.x.ctor: return f'Rec({t!r},[{",".join(s.t(z, sc) for z in a[k:])}])'
        if h in s.atom or h in s.x.df or h in s.x.eqn or h in s.x.prop: return s.call(h, a, sc)
        if h in P:
            if P[h] is None: raise NotCovered('use of ' + h)
            n = max([-1] + [int(z) for z in __import__('re').findall(r'\{(\d)\}', P[h])]) + 1
            if len(a) == n - 1: v = s.fresh(); return s.t(('fun', v, '_', (h,) + tuple(a) + (v,)), sc)               # f without its last argument: x -> f x
            q = [s.t(z, sc) if i < n else '' for i, z in enumerate(a)]
            r = P[h]
            for i in range(n): r = r.replace('{%d}' % i, q[i])
            return r + ''.join(f'({s.t(z, sc)})' for z in a[n:]) if h in ('Matrix.vecCons', 'Matrix.transpose') else r
        raise NotCovered('no rule for ' + h)
    def cond(s, e, sc):
        """condition of if-then-else: decided by le_ (never recorded for the corners)"""
        o = s.cnd; s.cnd = True
        try:
            pass
            return s.t(e, sc)
        finally: s.cnd = o
    cnd = False
    def fresh(s): s.id += 1; return 'v9%09d' % s.id
    def const(s, l): k = 'K%d' % len(s.g); s.g[k] = eval('[' + ','.join(l) + ']', s.g); return k
    def lst(s, k): return LS(k)
    def coe(s, a, sc):
        F, f, r = a[0], a[3], a[4:]
        if f == ('Polynomial.C', 'Real'): return f'Pol([{s.t(r[0], sc)}])'
        if f == ('Polynomial.derivative', 'Real'): return f'dpol({s.t(r[0], sc)})'
        if f == ('starRingEnd', 'Complex'): return f'conj({s.t(r[0], sc)})'
        if isinstance(f, tuple) and f[0] == 'Matrix.of': return s.t(r[0], sc) + ''.join(f'({s.t(z, sc)})' for z in r[1:])
        raise NotCovered('coercion ' + str(f)[:60])
    def mem(s, S, x, sc):
        if S[0] in ('Set.Icc', 'Set.Ico', 'Set.Ioo') and S[1] == 'Real':
            y = s.t(x, sc); return f'(lambda y: le({s.t(S[2], sc)},y{",True" if S[0] == "Set.Ioo" else ""}) and le(y,{s.t(S[3], sc)}{"" if S[0] == "Set.Icc" else ",True"}))({y})'
        if S[0] == 'Finset.Icc': y = s.t(x, sc); return f'({s.t(S[2], sc)}<={y}<={s.t(S[3], sc)})'
        if S[0] == 'Set.ofPred': return f'(lambda {S[2][1]}: {s.t(S[2][3], sc + [S[2][1]])})({s.t(x, sc)})'
        if S[0] in s.x.df:                                                         # a set defined in the project: unfold
            b = s.x.df[S[0]]; r = list(S[1:]); sub = {}
            while r and b[0] == 'fun': sub[b[1]] = r.pop(0); b = b[3]
            assert not r; return s.mem(subs(b, sub), x, sc)
        if isinstance(S, str): raise NotCovered('membership in ' + S)
        raise NotCovered('membership ' + str(S)[:60])
    def dnf(s, h, vs):
        """hypothesis -> list of branches (lists of hypotheses); definitions without own quantifiers are unfolded, x = a is x <= a, a <= x"""
        if h[0] in s.x.df and fv_(h) & vs:
            b = s.x.df[h[0]]; r = list(h[1:]); m = {}
            while r and b[0] == 'fun': m[b[1]] = r.pop(0); b = b[3]
            if not r and (b[0] in ('Or', 'And') or Conf.cert and b[0] == 'imp'): return s.dnf(subs(b, m), vs)
        if h[0] == 'Or': return [r for z in h[1:] for r in s.dnf(z, vs)]
        if h[0] == 'And':
            br = [[]]
            for z in h[1:]: br = [r + c for r in br for c in s.dnf(z, vs)]
            return br
        if h[0] == 'imp' and Conf.cert: return [[('Not', h[1])]] + [p + c for p in s.dnf(h[1], vs) for c in s.dnf(h[2], vs)]      # (A -> B) is (not A) or (A and B)
        if h[0] == 'Eq' and h[1] == 'Real' and h[2] in vs: return [[('LE.le', 'Real', h[2], h[3]), ('LE.le', 'Real', h[3], h[2])]]
        return [[h]]
    def all(s, e, sc):
        v, T, b = e[1:]; g = []
        if T == 'Real' and b[0] == 'all':                                          # all x, all y .., h1 -> h2 -> ..: a hypothesis on x alone is moved to x (equivalent)
            q = [v]; z = b
            while z[0] == 'all': q.append(z[1]); z = z[3]
            hs = []
            while z[0] == 'imp': hs.append(z[1]); z = z[2]
            br = [[]]
            for h in hs: br = [r + c for r in br for c in s.dnf(h, set(q))]
            if len(br) > 1 or br[0] != hs:                                         # (A or B) -> C is (A -> C) and (B -> C): one statement per branch
                r = []
                for c in br:
                    y = z
                    for h in reversed(c): y = ('imp', h, y)
                    for w in reversed(q): y = ('all', w, 'Real', y)
                    r.append(s.all(y, sc))
                return '(' + ' and '.join(r) + ')'
            free = [h for h in hs if not fv_(h) & set(q)] if Conf.cert else []
            if free:                                                               # hypotheses without these variables are checked first
                y = z
                for h in reversed([h for h in hs if h not in free]): y = ('imp', h, y)
                for w in reversed(q): y = ('all', w, 'Real', y)
                return '(' + ''.join(f'not {s.cond(h, sc)} or ' for h in free) + s.all(y, sc) + ')'
            mine = [h for h in hs if v in fv_(h) and not fv_(h) & set(q[1:])]
            if mine:
                for h in reversed([h for h in hs if h not in mine]): z = ('imp', h, z)
                bs = []; y = b
                while y[0] == 'all': bs.append(y); y = y[3]
                for y in reversed(bs): z = ('all', y[1], y[2], z)
                for h in reversed(mine): z = ('imp', h, z)
                b = z
        while b[0] == 'imp': g.append(b[1]); b = b[2]
        if Conf.cert: g = [z for z in g if not (z[0] == 'Not' and z[1][0] == 'Membership.mem' and z[1][2] == ('Finset', 'Real') and z[1][4] == v)]      # x not in B (finite set): hypothesis not used, the statement is checked for all x
        sc2 = sc + [v]
        def body(rest):
            return ''.join(f'not {s.cond(z, sc2)} or ' for z in rest) + s.t(b, sc2)
        if T == 'Nat':
            lo, hi, rest = '0', None, []
            for z in g:
                if hi is None and z[0] in ('LT.lt', 'LE.le') and z[2] == v and v not in fv_(z[3]): hi = s.t(z[3], sc) + ('+1' if z[0] == 'LE.le' else '')
                elif hi is None and z[0] in ('LT.lt', 'LE.le') and z[2][0] == 'HAdd.hAdd' and z[2][1] == 'Nat' and z[2][4] == v and z[2][5][0] == 'num' and v not in fv_(z[3]): hi = f'max(0,{s.t(z[3], sc)}{"+1" if z[0] == "LE.le" else ""}-{z[2][5][2]})'       # v + k < h
                elif lo == '0' and z[0] == 'LE.le' and z[3] == v and v not in fv_(z[2]): lo = s.t(z[2], sc)
                else: rest.append(z)
            return f'natall({v!r},{lo},{hi},lambda {v}: {body(rest)})' if hi else f'natinf({v!r},lambda {v}: {body(g)})'
        for i, z in enumerate(g):
            if z[0] == 'Membership.mem' and z[4] == v and z[1] == T and isinstance(z[2], tuple) and z[2][0] == 'List': return f'listall({v!r},{s.t(z[3], sc)},lambda {v}: {body(g[:i] + g[i + 1:])})'
        if isinstance(T, tuple) and T[0] == 'Fin': return f'natall({v!r},0,{s.t(T[1], sc)},lambda {v}: {body(g)})'
        if T == 'Real':
            nr = [i for i, z in enumerate(g) if z[0] == 'LE.le' and z[2][0] == 'abs' and z[2][2][0] == 'HSub.hSub' and z[2][2][4] == v and v not in fv_(z[2][2][5]) | fv_(z[3])]
            if nr and any(z[0] == 'Membership.mem' and z[4] == v for z in g):          # |v - c| <= r and v in S: checked for all v with |v - c| <= r (S is not used: a stronger statement)
                z = g[nr[0]]; return f'near({s.t(z[2][2][5], sc)},{s.t(z[3], sc)},lambda {v}: {body([y for i, y in enumerate(g) if i != nr[0] and not (y[0] == "Membership.mem" and y[4] == v)])})'
            for i, z in enumerate(g):
                if z[0] == 'Membership.mem' and z[4] == v:
                    S = z[3]
                    while S[0] in s.x.df:
                        q = s.x.df[S[0]]; r = list(S[1:]); m = {}
                        while r and q[0] == 'fun': m[q[1]] = r.pop(0); q = q[3]
                        S = subs(q, m)
                    if S[0] in ('Set.Icc', 'Set.Ico', 'Set.Ioo'): return f'allreal({v!r},{s.t(S[2], sc)},{s.t(S[3], sc)},{S[0] != "Set.Ioo"},{S[0] == "Set.Icc"},lambda {v}: {body(g[:i] + g[i + 1:])})'
                if z[0] == 'LE.le' and z[2][0] == 'abs' and z[2][2][0] == 'HSub.hSub' and z[2][2][4] == v and v not in fv_(z[2][2][5]) | fv_(z[3]):
                    c, r = s.t(z[2][2][5], sc), s.t(z[3], sc); return f'absreal({v!r},{c},{r},lambda {v}: {body(g[:i] + g[i + 1:])})'
            for i, z in enumerate(g):
                if Conf.cert and z[0] == 'LE.le' and z[2] == ('abs', 'Real', v) and v not in fv_(z[3]): return f'sym({v!r},{s.t(z[3], sc)},lambda {v}: {body(g[:i] + g[i + 1:])})'
                if Conf.cert and z[0] == 'Membership.mem' and z[4] == v and z[3][0] in ('Insert.insert', 'Singleton.singleton'):
                    S = z[3]; l = []
                    while S[0] == 'Insert.insert': l.append(S[3]); S = S[4]
                    assert S[0] == 'Singleton.singleton' and len(S) == 4; l.append(S[3]); return f'all((lambda {v}: {body(g[:i] + g[i + 1:])})(z_) for z_ in [{",".join(s.t(y, sc) for y in l)}])'
            lo = [z for z in g if z[0] in ('LE.le', 'LT.lt') and z[3] == v and v not in fv_(z[2])]; hi = [z for z in g if z[0] in ('LE.le', 'LT.lt') and z[2] == v and v not in fv_(z[3])]
            if lo and hi: return f'allreal({v!r},{s.t(lo[0][2], sc)},{s.t(hi[0][3], sc)},{lo[0][0] == "LE.le"},{hi[0][0] == "LE.le"},lambda {v}: {body([z for z in g if z is not lo[0] and z is not hi[0]])})'
        if isinstance(T, tuple) and T[0] == 'pi' and isinstance(T[2], tuple) and T[2][0] == 'Fin' and T[3] == 'Real':
            if not g and b[0] == 'LE.le' and b[2] == ('num', 'Real', '0') and b[3][0] == 'dotProduct' and b[3][3] == v and b[3][4][0] == 'Matrix.mulVec' and b[3][4][5] == v and v not in fv_(b[3][4][4]): return f'psd({s.t(b[3][4][4], sc)},{s.t(T[2][1], sc)})'
            if Conf.cert and g and g[0][0] == 'all' and g[0][2] == T[2] and g[0][3][0] == 'LE.le' and g[0][3][2] == ('abs', 'Real', ('@', v, g[0][1])) and v not in fv_(g[0][3][3]):      # |v i| <= r i for all i
                w = g[0][1]; return f'box_({v!r},lambda {w}: {s.t(g[0][3][3], sc + [w])},{s.t(T[2][1], sc)},lambda {v}: {body(g[1:])})'
            if len(g) == 1 and g[0][0] == 'Membership.mem' and g[0][4] == v and g[0][3][0] == 'Metric.closedBall': return f'allball({v!r},{s.t(g[0][3][2], sc)},{s.t(g[0][3][3], sc)},{s.t(T[2][1], sc)},lambda {v}: {body([])})'
        if isinstance(T, tuple) and T[0] == 'pi' and T[2] == 'Nat' and T[3] == 'Real' and len(g) == 1:
            q = g[0]; w = q[1] if q[0] == 'all' else None
            if w and q[3][0] == 'imp' and q[3][1][:1] == ('LE.le',) and q[3][1][2] == w and q[3][2][0] == 'LE.le' and q[3][2][2] == ('abs', 'Real', ('@', v, w)) and v not in fv_(q[3][2][3]):
                return f'natball(lambda {w}: {s.t(q[3][2][3], sc + [w])},{s.t(q[3][1][3], sc)},lambda {v}: {body([])})'
        return f'raise_("quantifier {v}: {str(T)[:50]!s}")'.replace("'", '')
def absreal(v, c, r, body):
    """all v with |v - c| <= r: v = c + r [-1, 1] if c is a Taylor model of an outer variable, else cells"""
    return near(c, r, body) if isinstance(plain(c), TM) or v in Conf.box else allreal(v, c - r, c + r, True, True, body)
class Grp:
    """chain of quantifiers |v| <= r: (1) all v as balls; (2) v as jets over the balls: for every comparison 0 <= d the signs of the derivatives of d on the whole box; (3) each comparison at the corner where d is smallest (v with unknown sign: centre, minus half width * sup |derivative|)"""
    def __init__(s): s.mode, s.i, s.n, s.rec, s.t, s.k = 'ball', 0, 0, [], None, 0
GRP = [None]
def dcoef(g, lv):
    while isinstance(g, Jet) and g.lv > lv: g = g.c[0]
    return val0(g.c[1]) if isinstance(g, Jet) and g.lv == lv else 0
def symc(v, r, body):
    g = GRP[0]; r = plain(r)
    if g is not None:
        j = g.i; g.i += 1; g.n = max(g.n, g.i); o = Conf.lv; l, h = g.box[j] if j < len(g.box) else (fmpq(-1), fmpq(1)); b = r * ((l + h) / 2) + r * ((h - l) / 2) * arb(0, 1)
        try:
            if g.mode == 'ball': return body(b)
            if j == 0: g.lv0 = o
            Conf.lv += 1; c = 0 if g.mode == 'jet' else g.t[j]; g.rad[j] = A(r) * ((h - l) / 2); return body(Jet([(b if g.mode == 'jet' else r * ((l + h) / 2)) if c == 0 else r * (h if c > 0 else l), 1], Conf.lv))
        finally: g.i -= 1; Conf.lv = o
    g = GRP[0] = Grp(); g.box = []; g.rad = {}; run_ = lambda: symc(v, r, body)
    try:
        try: return run_()
        except Undecided: pass
        st = [([(fmpq(-1), fmpq(1))] * g.n, None, 0)]
        while st:
            tick(); g.box, need, d = st.pop(); g.mode, g.rec, g.pen = 'jet', [], []; run_(); rec = g.rec; need = set(range(len(rec))) if need is None else need
            for t in sorted({rec[k] for k in need}):
                g.mode, g.t, g.k, g.need = 'chk', t, 0, {k for k in need if rec[k] == t}
                try:
                    if not run_(): return False
                    if g.k != len(rec): raise NotCovered('corners: number of comparisons')
                except Undecided:
                    z = [j for j in range(g.n) if t[j] == 0]
                    if not z or d >= Conf.cdepth: raise
                    j = max(z, key=lambda j: (g.box[j][1] - g.box[j][0], -j)); l, h = g.box[j]
                    for p in ((l, (l + h) / 2), ((l + h) / 2, h)): st.append((g.box[:j] + [p] + g.box[j + 1:], g.need, d + 1))
        return True
    finally: GRP[0] = None
_le = le_ = le
def le(a, b, strict=False):
    g = GRP[0]
    if g is None or g.mode == 'ball' or isinstance(a, Hole) or isinstance(b, Hole): return _le(a, b, strict)
    d = b - a
    if not isinstance(d, Jet) or d.lv <= g.lv0: return _le(a, b, strict)
    if g.mode == 'jet':
        t, u = [], []
        for j in range(g.n):
            c = dcoef(d, g.lv0 + 1 + j)
            try: z = sgn(c)
            except Undecided: z = None
            t.append(-z if z else 0); u.append(0 if z is not None else A(lo_up(plain(c))).abs_upper())
        g.rec.append(tuple(t)); g.pen.append(u); return True
    k = g.k; g.k += 1
    if k not in g.need: return True
    pen = False
    for j, z in enumerate(g.pen[k]):                                               # sign of the derivative unknown: value at the centre and half width * sup |derivative|
        if g.t[j] == 0 and not (isinstance(z, int) and z == 0): a = a + z * g.rad[j]; pen = True
    r = _le(a, b, strict)
    if not r and pen: raise Undecided('comparison with centre form: %s <= %s' % tuple(lo_up(plain(val0(v))).str(8) for v in (a, b)))
    return r
def absle(a, b, strict=False):
    if isinstance(a, Hole) or isinstance(b, Hole) or EZ.mode: return le(fabs(a), b, strict)
    return le(a, b, strict) and le(-a, b, strict)
def sym(v, r, body):
    if Conf.corner and v not in Conf.quant and not (len(C.d) > 1 and Conf.s1 < len(C.d) - 1 - Conf.rs): return symc(v, r, body)
    """all v with |v| <= r: the ball, or Conf.quant[v] = ('ball', n): n equal parts"""
    if len(C.d) > 1 and Conf.s1 < len(C.d) - 1 - Conf.rs and v not in Conf.quant:            # v as a further variable of the Taylor models
        Conf.s1 += 1; k = Conf.s1; o = [None] * len(C.d); o[k] = Atom(v, None)
        try: return body(TM(arb_poly([0] * C.st[k] + [A(plain(r))]), tuple(o)))
        finally: Conf.s1 -= 1
    m = Conf.quant.get(v) or Conf.quant.get('sym'); n = m[1] if m else 1; r = A(plain(r)); return all(body((r * (2 * i + 1 - n) + r * arb(0, 1)) / n) for i in range(n))
def box_(v, r, n, body): z = [A(plain(r(i))) * arb(0, 1) for i in range(n)]; return body(Fn(lambda i: z[i]))
def mono_(f):
    """Monotone f, f : Nat -> Real a witness with f.m = N: constant from N on (by construction of the witness)"""
    if not isinstance(f, Fn) or f.m is None: raise NotCovered('Monotone')
    return all(le(f(i), f(i + 1)) for i in range(f.m))
def upd(f, i, v): return lambda j: v if j == i else f(j)
def near(c, r, body):
    """all v with |v - c| <= r: v as a ball; if undecided, v = c + r u, all u in [-1, 1]"""
    p = plain(r)
    try: return body(c + (p if isinstance(p, TM) else A(p)) * arb(0, 1))
    except Undecided:
        if isinstance(c, LN) and isinstance(r, (LN, Q)): return allreal('near', c - r, c + r, True, True, body)      # exact ends: cells
        return allreal('near', -1, 1, True, True, lambda u: body(c + r * u))
def natball(B, J, body):
    """for all d with |d j| <= B j, j <= J"""
    r = [A(plain(B(j))) * arb(0, 1) for j in range(J + 1)]; return body(Fn(lambda j: r[j] if 0 <= j <= J else arb(0, float('inf'))))       # no hypothesis on d j, j > J: any real
def allball(v, c, r, n, body):
    """closed ball of Fin n -> R (maximum norm)"""
    z = [A(plain(c(i))) + A(plain(r)) * arb(0, 1) for i in range(n)]
    if v in Conf.balls:                                                            # coordinate k cut into N equal parts (all of them checked)
        if Conf.balls[v][0] == 'tm':                                               # coordinate k as a variable of the Taylor models (slot 1)
            k = Conf.balls[v][1]; o = [None] * len(C.d); o[1] = Atom(v, None); t = TM(arb_poly([A(plain(c(k)))] + [0] * (C.st[1] - 1) + [A(plain(r))]), tuple(o)); return body(Fn(lambda i: t if i == k else z[i]))
        k, N = Conf.balls[v]; h = A(plain(r)) / N
        return all(body(Fn(lambda i, y=y: y if i == k else z[i])) for y in [A(plain(c(k))) - A(plain(r)) + h * (2 * j + 1) + h * arb(0, 1) for j in range(N)])
    return body(Fn(lambda i: z[i]))
def mulvec(M, v, R): return Fn(lambda i: fsum(R, lambda j: M(i)(j) * v(j)))
def dpol(p): return Pol([c * k for k, c in enumerate(p.c)][1:])
def conj(z): z = cx(z); return CX(z.re, -z.im)
def cpow(x, n):
    r = x
    if n == 0: return CX(1) if isinstance(x, CX) else Pol([1])
    for _ in range(n - 1): r = r * x
    return r
def part(n, f, ar, a):
    k = ('part', n) + tuple(map(kid, a)); return Fn(lambda x: f(*a, x) if len(a) + 1 == ar else part(n, f, ar, a + (x,)), k) if ar else f()
FV = {}
def fv_(e):
    """free variable names (every binder of the export has its own name)"""
    if isinstance(e, str): return frozenset([e]) if e[0] == 'v' and e[1:].isdigit() else frozenset()
    r = FV.get(id(e))
    if r is None: r = frozenset().union(*map(fv_, e)); FV[id(e)] = r; KEEP.append(e)
    return r
def subs(e, m):
    if isinstance(e, str): return m.get(e, e)
    return tuple(subs(z, m) for z in e)
def alpha(e):
    """text of a term with bound variables numbered in order of appearance"""
    d = {}
    def g(z):
        if isinstance(z, str): return ('x%d' % d.setdefault(z, len(d))) if z[0] == 'v' and z[1:].isdigit() else z
        return '(' + ' '.join(map(g, z)) + ')'
    return g(e)
RSSCAP = 790
def codesha():
    """hash of the program files used (written into the result files)"""
    import hashlib; d = os.path.dirname(os.path.abspath(__file__)); return {n: hashlib.sha256(open(os.path.join(d, n), 'rb').read()).hexdigest()[:10] for n in ('reader.py', 'num.py', 'ev.py', 'kernels.py', 'p1f.py', 'late.py', 'fincyl.py', 'tiprd.py')}
def rss():
    """resident memory now, MB"""
    return int(open('/proc/self/statm').read().split()[1]) * 4096 // 2 ** 20
def run(f):
    """large recursion; the process ends itself above RSSCAP MB"""
    import threading, os, time; r = []
    def dog():
        while True:
            time.sleep(.25)
            if rss() > RSSCAP: print('RSS LIMIT', rss(), 'MB: stopped', flush=True); os._exit(3)
    threading.Thread(target=dog, daemon=True).start()
    def h():
        try: r.append((True, f()))
        except BaseException as e: r.append((False, e))
    threading.stack_size(1 << 29); t = threading.Thread(target=h); t.start(); t.join()
    if not r[0][0]: raise r[0][1]
    return r[0][1]
