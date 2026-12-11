"""LU_GATE common helpers: pins, hashes, arb/fmpq conversion, exact polynomials.  Import-safe (no side effects).

Rules: every number is an arb ball with outward rounding (python-flint 0.9.0) or an exact fmpq.  No sympy arithmetic touches an
arb (sympy Rational x arb silently becomes a sympy Float midpoint: the 'alloc radius drop' of weights_t2.py).  sympy is used only to
unpickle the pinned tables (their entries are converted to fmpq at once)."""
import os, sys, json, math, hashlib, platform
from flint import arb, fmpq, fmpz, ctx

ROOT = '/home/claude/s1spec'
CH = ROOT + '/writeup/lemmaU/bulk/fix13_v37chain'
MANIFEST_V39 = ROOT + '/step4/p2/out_v39/FINAL_manifest_v39.json'
REPO = '/mnt/c/Users/micahw/hairclip'
CERT5 = REPO + '/certificates/cert5_lemmaU/lemmaU_cert.json'
GATE = ROOT + '/writeup/lean_wp/TAKEOVER/LU_GATE'


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


_PINS = None
def pins():
    """path -> set of sha256 from manifest_v39 (all nested {path, sha256} entries)"""
    global _PINS
    if _PINS is None:
        m = json.load(open(MANIFEST_V39)); P = {}
        def walk(o):
            if isinstance(o, dict):
                if 'path' in o and 'sha256' in o and isinstance(o['path'], str):
                    P.setdefault(o['path'], set()).add(o['sha256'])
                for v in o.values(): walk(v)
            elif isinstance(o, list):
                for v in o: walk(v)
        walk(m); _PINS = P
    return _PINS


INPUTS = {}      # path -> dict(sha, pin)
def use(path, pin_required=True, expect=None):
    """register an input file; assert its sha256 against manifest_v39 (or an expected hash from a pinned document)"""
    h = sha(path); P = pins().get(path)
    if P is not None:
        assert h in P, ('PIN MISMATCH', path, h, P)
        st = 'manifest_v39'
    elif expect is not None:
        assert h.startswith(expect), ('HASH MISMATCH', path, h, expect)
        st = 'expected ' + expect
    else:
        assert not pin_required, ('UNPINNED input', path, h)
        st = 'UNPINNED'
    INPUTS[path] = dict(sha256=h, pin=st)
    return path


def args_block(extra=None):
    d = dict(argv=sys.argv, python=platform.python_version(), flint=__import__('flint').__version__, prec=ctx.prec,
             env={k: os.environ.get(k) for k in ('PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE')},
             inputs={p: INPUTS[p] for p in sorted(INPUTS)})
    if extra: d.update(extra)
    return d


# ------------------------------------------------------------------ numbers
def Q(x, y=None):
    """exact fmpq from int / 'a/b' / decimal string / (num, den)"""
    if y is not None: return fmpq(int(x), int(y))
    if isinstance(x, fmpq): return x
    if isinstance(x, int): return fmpq(x)
    s = str(x).strip()
    if '/' in s:
        a, b = s.split('/'); return fmpq(int(a), int(b))
    from decimal import Decimal
    t = Decimal(s).as_tuple(); n = int(''.join(map(str, t.digits))) * (-1 if t.sign else 1); e = t.exponent
    return fmpq(n * 10**e) if e >= 0 else fmpq(n, 10**(-e))


def A(q):
    """exact rational -> arb ball containing it"""
    q = Q(q) if not isinstance(q, fmpq) else q
    return arb(q.p) / arb(q.q)


def AD(x):
    """a JSON double (python float) -> exact arb (a double is exact in arb)"""
    return arb(float(x))


def upf(x):
    """upper endpoint of an arb as a python float rounded up"""
    v = x.upper() if isinstance(x, arb) else arb(x); f = float(v)
    if f != f: return math.inf
    return f if arb(f) >= v else math.nextafter(f, math.inf)


def lof(x):
    v = x.lower() if isinstance(x, arb) else arb(x); f = float(v)
    if f != f: return -math.inf
    return f if arb(f) <= v else math.nextafter(f, -math.inf)


def ub(x):
    """replace an arb by an exactly representable upper endpoint (no radius growth)"""
    return arb(upf(x))


def astr(x, n=17):
    return x.str(n, radius=True)


def hull(lo, hi):
    return arb(lo).union(arb(hi))


def ipow(x, k):
    r = arb(1)
    for _ in range(k): r = r * x
    return r


# ------------------------------------------------------------------ exact multivariate polynomials: dict {exponent tuple: fmpq}
def padd(*ps):
    o = {}
    for p in ps:
        for e, c in p.items():
            v = o.get(e, fmpq(0)) + c
            if v == 0: o.pop(e, None)
            else: o[e] = v
    return o


def pscale(p, c):
    c = Q(c) if not isinstance(c, fmpq) else c
    return {e: v * c for e, v in p.items()} if c != 0 else {}


def pmul(p, q):
    o = {}
    for e1, c1 in p.items():
        for e2, c2 in q.items():
            e = tuple(a + b for a, b in zip(e1, e2)); v = o.get(e, fmpq(0)) + c1 * c2
            if v == 0: o.pop(e, None)
            else: o[e] = v
    return o


def pdiff(p, i):
    o = {}
    for e, c in p.items():
        if e[i] == 0: continue
        e2 = list(e); e2[i] -= 1; o[tuple(e2)] = c * e[i]
    return o


def peval(p, xs):
    """arb evaluation (term by term, exact coefficients)"""
    tot = arb(0)
    for e, c in p.items():
        t = A(c)
        for x, k in zip(xs, e): t = t * ipow(x, k)
        tot += t
    return tot


def pcentred(p, xs):
    """centred (Taylor) form at the ball midpoints: exact Taylor coefficients at the (exact) midpoint, then powers of the offsets"""
    n = len(xs); mids = [arb(x.mid()) for x in xs]; offs = [x - m for x, m in zip(xs, mids)]
    # Taylor expansion: substitute x_i = m_i + h_i  -> polynomial in h with arb coefficients (exact up to arb rounding)
    tot = arb(0)
    # build sum over multi-index of derivatives: do it by expanding each monomial binomially
    acc = {}
    for e, c in p.items():
        # product over variables of (m+h)^k = sum_j C(k,j) m^(k-j) h^j
        terms = [((), A(c))]
        for i, k in enumerate(e):
            new = []
            for idx, v in terms:
                for j in range(k + 1):
                    new.append((idx + (j,), v * math.comb(k, j) * ipow(mids[i], k - j)))
            terms = new
        for idx, v in terms:
            acc[idx] = acc.get(idx, arb(0)) + v
    for idx, v in acc.items():
        t = v
        for h, j in zip(offs, idx): t = t * ipow(h, j)
        tot += t
    return tot


def bell_partial(n, k):
    """exact partial Bell polynomial B_{n,k}(x_1..x_{n-k+1}) as dict {exponent tuple of length n: integer coefficient} (index i -> x_{i+1})"""
    # recursion: B_{n,k} = sum_{i=1}^{n-k+1} C(n-1, i-1) x_i B_{n-i,k-1};  B_{0,0} = 1
    memo = {}
    def B(n, k):
        if (n, k) in memo: return memo[(n, k)]
        if n == 0 and k == 0: r = {tuple([0] * N): fmpq(1)}
        elif n == 0 or k == 0: r = {}
        else:
            r = {}
            for i in range(1, n - k + 2):
                sub = B(n - i, k - 1)
                for e, c in sub.items():
                    e2 = list(e); e2[i - 1] += 1; e2 = tuple(e2)
                    r[e2] = r.get(e2, fmpq(0)) + c * math.comb(n - 1, i - 1)
        memo[(n, k)] = r; return r
    N = max(n, 1)
    return B(n, k)
