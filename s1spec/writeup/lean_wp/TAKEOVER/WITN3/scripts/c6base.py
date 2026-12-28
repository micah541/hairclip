"""COPY of P2CERT/scripts/c6base.py; only the source of S1 and f3 is changed (S1FINE instead of S1LINK).
C6 common part: the base at the end of slab 180 (tc = 1 exactly) as piecewise polynomials in x, its position g~, the shrinker S1 and the slow functions
(TAKEOVER/S1FINE/scripts/base.py with data/prof_A.pkl: profile enclosure of the Lean theorem S1_fine, slow functions from the Lean text; read only), f3 (S1FINE/data/adj_A.pkl = F3 of Lean).
Frame q = (xc, L, al) (P2T/Cert.lean, zF): c_q(x) = (g~(x) - xc)/L, g~(0) = 0 (tip), g~' = e^{i th~}, th~(0) = -pi/2;  xc is near 2.5009.
S1 point at sg: Gamma = q T + p nu, T = -i e^{i th(sg)}, nu = i T.  Foot point: <c_P(x) - Gamma(sg), T(sg)> = 0, u = <c_P(x) - Gamma(sg), nu(sg)>.
Taylor recursion: x' = L (1 - k u)/cos d, u' = (1 - k u) tan d, d = th~(x) + pi/2 - th(sg)."""
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'P2CERT', 'scripts')); os.environ['INDEP_PROF'] = 'prof_A.pkl'
from common import *
import slabc as SC, importlib.util, pickle
from flint import acb, acb_poly, arb_mat, acb_series
from math import comb
S1D = os.path.abspath(os.path.join(HERE, '..', '..', 'S1FINE', 'scripts')); sys.path.append(S1D)
_sp = importlib.util.spec_from_file_location('s1base', S1D + '/base.py'); sb = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(sb)
ctx.prec = 160; ctx.cap = 40
S1P = sb.S; Qr = sb.Q
import hashlib as _hl
S1SHA = {p: _hl.sha256(open(sb.SCR + p, 'rb').read()).hexdigest() for p in ('prof_A.pkl', 'adj_A.pkl')}; assert 'S1FINE' in os.path.abspath(sb.SCR)
def ball(a, b):
    lo, hi = arb(a).lower(), arb(b).upper(); m = arb(((lo + hi) / 2).mid()); return m + arb(0, 1) * (hi - m).max(m - lo).upper()
def e_i(t): return acb(t.cos(), t.sin())
class End:
    """slab 180 at tc = 1.  el[e] = (xl, h, th(s), kappa(s) as arb_poly in s in [-1,1])"""
    def __init__(s, xmax=None):
        B = base(180); op = ctx.prec; st = st0(); s.el = []; one = arb(1); s.l = B.ell(one); s.B = B
        for e in range(B.N):
            A = SC.std_element(B, e, st); th = arb_poly([0])
            for q in A['th'].P: th = th + q                                                 # list over tc-powers of polynomials in s; tc = 1
            xl, h = B.x[e](one), B.h[e](one); s.el.append((xl, h, th, th.derivative() * (2 / h))); st = nxt(A)
            if xmax and float(xl) > xmax: break
        s.xl = [float(a[0]) for a in s.el] + [float(s.el[-1][0] + s.el[-1][1])]; s.nodes = {}; s.lamt = B
        ctx.prec = op
    def idx(s, x):
        import bisect; return max(0, min(bisect.bisect_right(s.xl, float(x)) - 1, len(s.el) - 1))
    def loc(s, e, x): xl, h = s.el[e][:2]; return (x - xl) * 2 / h - 1
    def th(s, e, x):
        """th~ (element e) at an arb or arb_series"""
        t = s.loc(e, x)
        if not isinstance(x, arb_series): return s.el[e][2](t)
        a = s.el[e][2](arb_poly([t[0], 1])); return _comp(a, t)
    def kap(s, e, x, j=0):
        """kappa~^(j) at an arb"""
        p = s.el[e][3]
        for _ in range(j): p = p.derivative() * (2 / s.el[e][1])
        return p(s.loc(e, x))
    # position: sub-nodes in every element, spacing so that |kappa| * step is moderate
    NS = 8; ORD = 36
    def gseg(s, e, a, b, x):
        """int over [a, x], x in [a, b] (a, b, x arb; s-variable) of e^{i th~} dx, th~ on element e; rigorous Taylor at the midpoint of [a, b]"""
        m = arb(((a + b) / 2).mid()); r = ((b - a) / 2).abs_upper() * F(101, 100); p = s.el[e][2](arb_poly([m, r])); c = p.coeffs(); t0 = c[0]; q = acb_poly([acb(0)] + [acb(0, 1) * v for v in c[1:]])
        n = s.ORD; op = ctx.cap; ctx.cap = n; E = q.exp_series(n) if hasattr(q, 'exp_series') else acb_series(q, n).exp(); E = [E[i] for i in range(n)]; ctx.cap = op
        R = arb(6); M = arb(0); pw = R                                                      # |coefficient of t^i| <= sup_{|t| = R} |e^{i(..)}| / R^i
        for v in c[1:]: M += abs(v) * pw; pw *= R
        rem = (M.exp() / R ** n * 2).upper()
        P = acb_poly(E).integral(); u, v = (a - m) / r, (x - m) / r
        return e_i(t0) * (P(acb(v)) - P(acb(u)) + acb(arb(0, 1), arb(0, 1)) * rem) * r * s.el[e][1] / 2
    def _node(s, e, k):
        """g~ at s = -1 + 2k/NS on element e"""
        key = (e, k)
        if key in s.nodes: return s.nodes[key]
        if e == 0 and k == 0: v = acb(0)
        elif k == 0: v = s._node(e - 1, s.NS)
        else: a, b = arb(-1) + F(2 * k - 2, s.NS), arb(-1) + F(2 * k, s.NS); v = s._node(e, k - 1) + s.gseg(e, a, b, b)
        s.nodes[key] = v; return v
    def g(s, e, x):
        """g~(x) for an arb x (small ball) in element e (slight overhang allowed: value of the continued polynomial)"""
        t = s.loc(e, x); k = max(0, min(s.NS - 1, int((float(t.mid()) + 1) * s.NS / 2)))
        for ee in range(e):                                                              # iterative fill (no deep recursion)
            if (ee, s.NS) not in s.nodes:
                for kk in range(s.NS + 1): s._node(ee, kk)
        for kk in range(k + 1): s._node(e, kk)
        a, b = arb(-1) + F(2 * k, s.NS), arb(-1) + F(2 * k + 2, s.NS); m = arb(t.mid()); v = s.nodes[e, k] + s.gseg(e, a, b, m)
        r = (t - m) * s.el[e][1] / 2                                                      # remaining ball: |g'| = 1
        if r.rad() == 0 and r == 0: return v
        return v + e_i(s.th(e, x)) * r if float(r.rad()) > 1e-30 else v + acb(arb(0, 1), arb(0, 1)) * r.abs_upper()
def _comp(a, t):
    """polynomial a (centred at t[0]) composed with the series t - t[0]"""
    n = t.prec; z = arb_series([arb(0)] + [t[j] for j in range(1, n)], n); c = a.coeffs()[:n]; r = arb_series([c[-1]], n)
    for v in reversed(c[:-1]): r = r * z + v
    return r
def cser(v, n): return arb_series([v], n)
def _int(f, c0, n): return arb_series([c0] + [f[j] / (j + 1) for j in range(n - 1)], n)
class Tip:
    """u_P on the tip chart.  P = (xc, L) balls"""
    def __init__(s, E, xc, L): s.E, s.xc, s.L = E, xc, L
    def foot(s, sg, e, x0):
        """x, u at a point sg (arb, exact), element e, x0 float start; interval Newton"""
        k, p, q, th = sb.k(sg), sb.p(sg), sb.q(sg), S1P.theta(sg); Tc = acb(0, 1) * e_i(-th)            # conj(T) = i e^{-i th}
        f = lambda x: Tc * (s.E.g(e, x) - acb(s.xc, 0)) / s.L; x = arb(x0); cL = s.L
        for _ in range(60):
            z = f(x); d = s.E.th(e, x) + arb.pi() / 2 - th; dx = ((z.real - q) * s.L / d.cos()).mid(); x = arb((x - dx).mid())
            if abs(float(dx)) < 1e-24: break
        r0 = f(x).real - q; r = (4 * abs(r0) * s.L + arb('1e-28')).upper(); X = x + arb(0, 1) * r; dm = (s.E.th(e, X) + arb.pi() / 2 - th).cos() / s.L
        assert dm > 0; N = x - r0 / dm; assert X.contains(N), ('foot', float(sg), N, X)
        # u at the root: Im(Tc c(x)) - p, mean value form
        z = f(x); du = (s.E.th(e, N) + arb.pi() / 2 - th).sin() / s.L; return N, z.imag - p + du * (N - x)
    def series(s, sg, e, x0, u0, n):
        """Taylor coefficients of (x, u, d) at sg (arb ball allowed), x0, u0 enclosures there"""
        k = sb.k(arb_series([sg, 1], n)); th = S1P.theta(arb_series([sg, 1], n)); x, u = cser(x0, n), cser(u0, n); pi2 = arb.pi() / 2
        for it in range(n):
            d = s.E.th(e, x) + pi2 - th; a = 1 - k * u; c, sn = d.cos(), d.sin(); x = _int(a / c * s.L, x0, n); u = _int(a * sn / c, u0, n)
        d = s.E.th(e, x) + pi2 - th; return x, u, d
    def cell(s, a, b, e, x0, n):
        """point expansion at the midpoint m (order n) and enclosure of the n-th coefficients on [a, b]:  returns m, r, (xm, um, dm), (xI, uI, dI) with series of length n+1 on the ball"""
        I = ball(a, b); m = arb(I.mid()); r = arb(I.rad()).upper(); xm, um = s.foot(m, e, x0); kI, thI = sb.k(I), S1P.theta(I)
        X, U_ = xm + arb(0, 1) * r * F(3, 2), um + arb(0, 1) * r * F(1, 2); Z = arb(0, 1) * r
        for it in range(8):                                                                # a priori enclosure of x, u on the cell
            d = s.E.th(e, X) + arb.pi() / 2 - thI; A = 1 - kI * U_; X1, U1 = xm + A / d.cos() * s.L * Z, um + A * d.tan() * Z
            ok = X.contains(X1) and U_.contains(U1); X, U_ = X1, U1
        assert ok, ('apriori', float(a), float(b))
        return m, r, s.series(m, e, xm, um, n), s.series(I, e, X, U_, n + 1)
def f3obj():
    """rho f3 (without chi) on [0, 32 - sigma_tip], from S1FINE/data/adj_A.pkl (class Orig of S1FINE/scripts/f3.py)"""
    d = pickle.load(open(sb.SCR + 'adj_A.pkl', 'rb')); op = ctx.prec; ctx.prec = 300; c = [[arb(m, r) for m, r in w] for w in d['pieces']]; t = [w[-1] for w in c]
    for i, w in enumerate(c):
        for o in t[max(i - 1, 0):i + 2]: w[-1] = w[-1].union(o)
    c = [arb_poly(w) for w in c]; F1, F3 = [arb(*d[z]) for z in ('F1', 'F3')]; ctx.prec = op
    T0 = F(2884857583980813, 281474976710656); assert Qr(d['T0']) == T0; cc = (8 - sb.sig) / T0; LF = 4 * cc; a, b = cc * F1, cc ** 3 * F3 + cc * F1 * F(24, 16)
    def rf3(x):
        x0 = x[0]; i = min(int(float(x0.mid()) * 16), len(c) - 1); w = c[i](arb_poly([arb(x0.mid()) - F(i, 16), 1])); w = w(arb_poly([x0 - arb(x0.mid()), 1])); n = x.prec
        w = arb_series([w[j] for j in range(n)], n)
        if not arb(x0.mid()) < LF: return w
        v = x / LF; z = 1 - v * v; z = z * z; z = z * z; return w - sb.rho(x) * (a * 4 * v * z + b * F(32, 3) * v * v * v * z)
    return rf3, LF
def taylor_int(pt, bl, h0, h1):
    """integral over [m + h0, m + h1] of a function with point Taylor coefficients pt[0..n-1] and n-th coefficient enclosure bl on the cell"""
    s = arb(0); n = len(pt); a, b = h0, h1
    for j in range(n): s += pt[j] * (b - a) / (j + 1); a, b = a * h0, b * h1
    r = h0.abs_upper().max(h1.abs_upper()); return s + arb(0, 1) * (bl.abs_upper() * 2 * r ** (n + 1) / (n + 1)).upper()
REF = (arb('2.500907067935192'), arb('0.9999950987042785'), arb('-1.1305273069129123e-4'))

class Cells:
    """sigma-cells covering [a, b], cut at the S1 pieces (1/16), slow and weight breaks, chi kinks, LF and the preimages of the base nodes; every cell lies in one base element"""
    def __init__(s, T, a, b, h, extra=()):
        s.T = T; E = T.E; pre = []
        for e in range(1, len(E.el)):
            xe = E.el[e][0]; g = float(xe)
            if g > float(Qr(b)) + .5 or g < float(Qr(a)): continue
            for _ in range(6): g -= (float(T.foot(arb(g), E.idx(g), g)[0]) - float(xe))
            r = 1e-20                                                                        # x(sigma) increasing: bracket of the preimage
            while True:
                lo, hi = arb(g) - arb(r), arb(g) + arb(r); x1, x2 = T.foot(lo, e - 1, float(xe))[0], T.foot(hi, e, float(xe))[0]
                if x1 < xe and x2 > xe: break
                r *= 4; assert r < 1e-6, (e, g)
            pre.append(arb(g) + arb(0, 1) * arb(r))
        s.pre = pre; sb.BALLS[:] = list(extra) + pre; s.c = sb.grid(a, b, h)
    def __iter__(s):
        for a, b in s.c:
            m = float(((a + b) / 2).mid()); e = s.T.E.idx(m * 1.0) 
            # element of the midpoint of the cell in x: decided by the preimages, not by floats
            e = sum(1 for q in s.pre if float(q) < m) + s.first(); yield a, b, e, m
    def first(s):
        if not s.pre: m = float(((s.c[0][0] + s.c[0][1]) / 2).mid()); return s.T.E.idx(float(s.T.foot(arb(m), s.T.E.idx(m), m)[0]))
        g = float(s.pre[0]); return min(range(1, len(s.T.E.el)), key=lambda e: abs(s.T.E.xl[e] - g)) - 1
def frameP():
    """q0 and the cube B' (half width R) from out/c6tip.json"""
    d = json.load(open(os.path.join(OUT, 'c6tip.json'))); P = [arb(int(v)) / arb(2) ** 80 for v in d['q0_times_2_80']]; R = arb(2) ** -32; return P, [p + arb(0, 1) * R for p in P], R
def part(f, box):
    """enclosures over the box (list of arb) of the partial derivatives of f (returns a list of values):  [ [d f_m / d A_i for i] for m ]"""
    c = []
    for i in range(len(box)): v = f(*[arb_series([b, 1], 2) if j == i else arb_series([b], 2) for j, b in enumerate(box)]); c.append([z[1] if isinstance(z, arb_series) else arb(0) for z in v])
    return [[c[i][m] for i in range(len(box))] for m in range(len(c[0]))]
def ujet(k, m, p):
    """u, u', u'', u''' over S1 (curvature k, m = k', k'' = p/4) as functions of (t, K0, K1, K2, u): t = tan d, K_j = L^(j+1) kappa^(j)   (T3; K2 enters u''' only through K1's derivative: not present)"""
    def f(t, K0, K1, u):
        a = 1 - u * k; q = (1 + t * t).sqrt(); u1 = a * t; g = a * q; d1 = K0 * g - k; t1 = (1 + t * t) * d1; a1 = -(u * m + u1 * k); u2 = a1 * t + a * t1; a2 = -(u * p / 4 + u1 * (2 * m) + u2 * k); g1 = a1 * q + a * t * t1 / q
        d2 = K1 * g * g + K0 * g1 - m; t2 = 2 * t * t1 * d1 + (1 + t * t) * d2; return [u, u1, u2, a2 * t + 2 * a1 * t1 + a * t2]
    return f
KC = [arb(v) for v in ('5.61', '10.4', '31.6', '392', '2770')]
def kbd(j, x):
    """C1(1): |kappa~^(j)| <= Kc_j sg^(-(j+1)/2) at x and beyond"""
    return (KC[j] / (1 + arb(x) ** 2 / 64).sqrt() ** (j + 1)).upper()

import common as _cm
def up(x, n=12):
    assert x.is_finite(), 'not finite'; return _cm.up(x, n)
def dn(x, n=12):
    assert x.is_finite(), 'not finite'; return _cm.dn(x, n)
def zpow(r, n):
    """(+-r)^n as a ball (n >= 1); python-flint's ball ** n is nan when 0 is inside"""
    return arb(0, 1) * r ** n if n % 2 else (arb(0, 1) + 1) / 2 * r ** n
