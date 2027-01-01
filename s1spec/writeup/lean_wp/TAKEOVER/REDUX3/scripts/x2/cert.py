"""cert.py EXPORT OUT.jsonl [Cert1I.hA,...|prefix] : the premises Cert1I, Cert2I, Cert3I from the export, clause by clause.
Readers (trusted): S1FINE/data/prof_A.pkl (k, m, p, q, angle of S1), adj_A.pkl (W 0 of F3Ex.Wadj), sigma_tip.
Derivatives of S1 functions: k' = m, m' = p/4, p' = -k q, q' = 1 + k p, T' = i k T (fields unit, profile of Shrinker and the definitions of k, m, p, q); derivatives of W 0: derivatives of the polynomial pieces (their last coefficient encloses
W^(N)/N! on the whole piece)."""
import sys, os, json, pickle, time
AR = sys.argv[1:]; sys.argv = ['x', AR[0], AR[1], 'none']
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import late; from late import *
import tiprd; from tiprd import rd
base = load(T + 'S1FINE/scripts/base.py', 'base'); assert 'S1FINE' in os.path.abspath(base.SCR)
def comp(t, x):
    """f(jet) from the Taylor coefficients t of f at x.c[0]"""
    n = len(x.c); d = Jet([0] + x.c[1:], x.lv); y = Jet([t[-1]] + [0] * (n - 1), x.lv)
    for c in reversed(t[:-1]): y = y * d + c
    return y
def chi1(E): return None
class RC(CX):
    """z = Gamma x or T x with its ray coordinates: y = Re (conj rayDir * z), h = Im (conj rayDir * z), computed without the cancellation ray * conj ray = 1"""
    __slots__ = ('f', 'y', 'h')
    def __init__(s, f, y, h): s.f, s.y, s.h = f, y, h
    re = property(lambda s: s.f().re); im = property(lambda s: s.f().im)
def up_(b, k):
    r = arb(1); u = abs(b).upper()
    for _ in range(k): r = (r * u).upper()
    return r
def rays(pf):
    """D(i) = coefficients of ang(x) = theta(x) - theta_inf on piece i; E(i) = coefficients of x + sigmaTip - rayY(Gamma x) = int_x^oo (1 - cos ang).
    Used: T x = rayDir exp(i ang x) (k = theta', rayDir = lim T), rayY(Gamma x) - x -> sigmaTip (q_asymp and p ang -> 0, q - q cos ang -> 0); |ang x| <= |ang 80| exp(-(x - 80)) for x >= 80 (tail bound of S1Facts, as in S1FINE/scripts/base.py)"""
    op = ctx.prec; ctx.prec = 300; n = len(pf.c); D = {}; E = {}; h = fmpq(1, 16)
    def ang(i): return [pf.thb[i]] + [z / (j + 1) for j, z in enumerate(pf.c[i][0])]
    e = arb(0, 1) * up_(pf.thb[n], 2); L0 = int(15.5 * 16)
    for i in range(n - 1, L0 - 1, -1):
        a = ang(i); D[i] = a; A_ = arb_poly(a); b = A_(arb(0, 1) * arb(h)); q = A_ * A_; q = q * arb(0.5) - q * q * (arb(1) / 24); c = q.coeffs(); c[0] = c[0] + arb(0, 1) * up_(b, 6) / 720      # 1 - cos a = a^2/2 - a^4/24 + r, |r| <= a^6/720
        t = [z / (j + 1) for j, z in enumerate(c)]; s_ = arb(0)
        for z in reversed(t): s_ = (s_ + z) * arb(h)
        e = e + s_; E[i] = [e] + [-z for z in t]
    ctx.prec = op; return D, E, L0
def s1(L, E):
    pf = base.S; n = len(pf.c); par = (1, -1, 1, -1); TH = {}
    v = [lambda x, j=j: rd(lambda i: pf.c[i][j], x, n, par[j]) for j in range(4)]
    def th0(x):
        def c(i):
            if i not in TH: TH[i] = [pf.th[i]] + [z / (j + 1) for j, z in enumerate(pf.c[i][0])]
            return TH[i]
        return rd(c, x, n, -1)
    def sys_(x, N):
        """Taylor coefficients of k, m, p, q, theta at x"""
        a = [[val(j, x)] for j in range(5)]; k, m, p, q, t = a
        for i in range(N - 1):
            f = fmpq(1, i + 1); kq = sum((k[j] * q[i - j] for j in range(i + 1)), 0); kp = sum((k[j] * p[i - j] for j in range(i + 1)), 0)
            z = k[i] * f; k.append(m[i] * f); m.append(p[i] * (f / 4)); p.append(-kq * f); q.append((kp + (1 if i == 0 else 0)) * f); t.append(z)
        return a
    def val(j, x):
        if isinstance(x, LN) or not isinstance(x, Jet): return memo('S1.%d' % j, v[j] if j < 4 else th0, (x,))
        N = len(x.c); return comp(memo('S1.sys', sys_, (x.c[0], N))[j], x)
    T_ = lambda x: (lambda a: CX(fcos(a), fsin(a)))(val(4, x) - arb.pi() / 2); G = lambda x: CX(val(3, x), val(2, x)) * T_(x)
    DA, EA, L0 = rays(pf); far = lambda x: not isinstance(x, (Jet, CX)) and bool(lo_up(plain(x)).lower() > 15.6)
    def ry(x): return x + sig - memo('S1.E', lambda x: rd(lambda i: EA[i], x, n), (x,))
    def an(x): return memo('S1.ang', lambda x: rd(lambda i: DA[i], x, n), (x,))
    T0, G0 = T_, G
    T_ = lambda x: (lambda a: RC(lambda: T0(x), fcos(a), fsin(a)))(an(x)) if far(x) else T0(x)
    G = lambda x: RC(lambda: G0(x), ry(x), None) if far(x) else G0(x)
    sig = atom('sigmaTip', arb(base.sig)); px = L.x.prj; ix = lambda s: px[[z for z in px if z.endswith('Shrinker.' + s)][0]][1]; the_ = atom('thRay', arb(base.S.thinf) - arb.pi() / 2); fs = {ix('rayDir'): cexp(CX(0, the_)), ix('Γ'): Fn(G, ('S1.G',)), ix('sigmaTip'): sig}
    S1 = Rec('Shrinker', [fs.get(i) for i in range(max(fs) + 1)]); E.kern[NS + 'S1Ex.S1'] = (0, lambda: S1)
    for s, f in {'k': lambda x: val(0, x), 'm': lambda x: val(1, x), 'p': lambda x: val(2, x), 'q': lambda x: val(3, x), 'turning': lambda x: val(4, x), 'T': T_}.items():
        nm = [z for z in L.x.df if z.endswith('Shrinker.' + s)]
        if nm: E.kern[nm[0]] = (2, lambda S, x, f=f: f(x))
    for s, w in (('rayY', 'y'), ('rayH', 'h')):
        nm = [z for z in L.x.df if z.endswith('Shrinker.' + s)]
        def f(S, z, w=w, c=w == 'y'):
            if isinstance(z, RC) and getattr(z, w) is not None: return getattr(z, w)
            v = CX(fs[ix('rayDir')].re, -fs[ix('rayDir')].im) * z; return v.re if c else v.im
        if nm: E.kern[nm[0]] = (2, f)
    d = pickle.load(open(base.SCR + 'adj_A.pkl', 'rb')); op = ctx.prec; ctx.prec = 300; c = [[arb(m, r) for m, r in z] for z in d['pieces']]; t = [z[-1] for z in c]
    for i, z in enumerate(c):
        for o in t[max(i - 1, 0):i + 2]: z[-1] = z[-1].union(o)
    ctx.prec = op; na = len(c); DC = [c]
    def w(x, j):
        """W0^(j)/j!"""
        while len(DC) <= j: DC.append([[z[i] * math.comb(i, len(DC)) for i in range(len(DC), len(z))] for z in c])
        return rd(lambda i: DC[j][i], x, na)
    def W0(x, j=0): return comp([W0(x.c[0], j + i) * math.comb(j + i, j) for i in range(len(x.c))], x) if isinstance(x, Jet) else memo('W0.%d' % j, lambda x: w(x, j), (x,))
    E.kern[[z for z in L.x.df if z.endswith('F3Ex.Wadj')][0]] = (2, lambda S, x: Fn(lambda j: W0(x) if j == 0 else raise_('component of Wadj')))
    return S1, sig
def mk(f, n):
    """witness Nat -> Real, constant from index n on"""
    c = [f(i) for i in range(n + 1)]; r = Fn(lambda i: c[n] if isinstance(i, Tail) else c[min(i, n)]); r.m = n; return r
def wits(L):
    F = ftab(L, NS + 'TipRay.ChartNumI')['ramp_chi']; a, b, c = evs(F)[:3]; n = int(os.environ.get('NCH', 600)); E = L.E; ws = E.g[E.need([z for z in L.x.df if z.endswith('SA.ws19')][0])][1]()
    lo, hi = 14 - ws, 28 + ws; Wit.w[a] = mk(lambda i: lo + (hi - lo) * fmpq(i, n), n); Wit.w[b] = ('auto', 1e-9); Wit.w[c] = n - 1
class Lx:
    def __init__(s, exp):
        s.x = Exp(exp); s.E = Ev(s.x); s.S1, s.sig = s1(s, s.E)
DONE = set()
def walk(L, path, P, args, out, want):
    E = L.E
    for n in names(E, P):
        p = path + '.' + n; e = ftab(L, P)[n]
        if want and not any(p.startswith(w) or w.startswith(p + '.') for w in want): continue
        if e[0] in L.x.prop and L.x.prop[e[0]] != 'False':
            vs = []; q = L.x.prop[P]
            while q[0] == 'fun': vs.append(q[1]); q = q[3]
            try: a = [eval(compile(f'lambda {",".join(vs)}: {E.t(z, vs)}', 'arg', 'eval'), E.g)(*args) for z in e[1:]]
            except NotCovered as z: check(p + '.*', lambda z=str(z): raise_('arguments: ' + z), out); continue
            walk(L, p, e[0], a, out, want); continue
        if isinstance(e, str) and e in L.x.prop: walk(L, p, e, [], out, want); continue
        if want and not any(p.startswith(w) for w in want): continue
        try: f = field(E, P, args, n)
        except NotCovered as z: f = lambda z=str(z): raise_(z)
        if os.environ.get('TLIM'): Conf.tlim = time.time() + float(os.environ['TLIM'])
        if p not in DONE: check(p, f, out)
def main():
    Conf.cert = True; Conf.corner = os.environ.get('CORNER', '1') == '1'
    import num; num.LOGAT[0] = num.SHARP[0] = True; num.DBGF[0] = bool(os.environ.get('DBG')); L = Lx(AR[0]); E = L.E; out = AR[1]; open(out, 'a').write(json.dumps(dict(code=codesha(), cert=__import__('hashlib').sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()[:10], export=L.x.sha, args=AR)) + '\n')
    if os.environ.get('RESUME'): DONE.update(z['clause'] for z in map(json.loads, open(out)) if 'clause' in z and z['status'] == 'PASS')
    Wit.w = {}; Conf.prime = None; Conf.quant = {}; ctx.prec = int(os.environ.get('PREC', 200)); degrees(*map(int, os.environ.get('DEG', '16').split(','))); Conf.maxcells = int(os.environ.get('MAXC', 20000)); Conf.depth = 30
    if os.environ.get('SIGS'):                                                     # sigmaTip as the last Taylor variable (degree >= 1): differences of S1 quantities at x and x + sigmaTip do not lose its radius
        Conf.rs = 1; at = next(a for a in L.sig.l if isinstance(a, Atom)); v = A(plain(L.sig)); o = [None] * len(C.d); o[-1] = at; at.v = L.sig.v = TM(arb_poly([arb(v.mid())] + [0] * (C.st[-1] - 1) + [arb(v.rad())]), tuple(o)); MEMO.clear()
    import p1f; Conf.debug = p1f.Conf.debug = bool(os.environ.get('TB')); wits(L); want = AR[2].split(',') if len(AR) > 2 else []
    for h in ('Cert1I', 'Cert2I', 'Cert3I'):
        if not want or any(w.startswith(h) or h.startswith(w) for w in want): walk(L, h, NS + 'Main.' + h, [], out, want)
if __name__ == '__main__': run(main)
