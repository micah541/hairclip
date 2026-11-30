#!/usr/bin/env python3
"""R_L2 independent re-certification of the NumD1L2 hypotheses (the only numeric trust base of PW2.M.SA_level_atT_2
besides NumD1).  Everything is read from the LEAN TEXT (NumD1L2.lean, NumD1L2Basis.lean, NumD1L2Comps.lean): basis
polynomials, coefficient lists, literals.  No chain / export code is imported.  Arithmetic: python-flint arb (prec 128),
slope (mean-value) forms + adaptive bisection; a field passes only if  upper(F on every cell) <= literal  is certain.
Usage: recert_fields.py [--only REGEX]   -> out/recert_fields.json
"""
import re, sys, json, time, argparse
from fractions import Fraction
from flint import arb, ctx
ctx.prec = 128
S = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'
TXT = open(S + 'NumD1L2.lean', encoding='utf8').read()
BAS = open(S + 'NumD1L2Basis.lean', encoding='utf8').read()
CMP = open(S + 'NumD1L2Comps.lean', encoding='utf8').read()
NB1 = open(S + 'NumD1Basis.lean', encoding='utf8').read()

def lit(s):
    """exact rational of a Lean decimal literal"""
    s = s.strip()
    m = re.fullmatch(r'(-?\d+)(?:\.(\d+))?(?:e(-?\d+))?', s)
    assert m, s
    ip, fp, ex = m.group(1), m.group(2) or '', int(m.group(3) or 0)
    return Fraction(int(ip + fp)) * Fraction(10) ** (ex - len(fp))
def A(x):
    if isinstance(x, Fraction): return arb(x.numerator) / arb(x.denominator)
    return arb(x)

class SI:
    """slope interval: for a cell X with midpoint m: mid = f(m) (thin), rng >= f(X), sl with f(x)-f(m) in sl*(x-m)."""
    __slots__ = ('mid', 'rng', 'sl')
    R = None  # [-rad, rad]
    def __init__(s, mid, rng, sl):
        s.mid, s.rng, s.sl = mid, rng, sl
    @staticmethod
    def const(c):
        c = c if isinstance(c, arb) else A(c)
        return SI(c, c, arb(0))
    @staticmethod
    def var(X):
        m = arb(X.mid()); SI.R = X - m
        return SI(m, X, arb(1))
    def tight(s):
        """enclosure of f(X) by the slope form intersected (as upper/lower) with rng"""
        return s.mid + s.sl * SI.R
    def upper(s):
        a = s.rng.upper(); b = s.tight().upper()
        return a if a < b else b
    def lower(s):
        a = s.rng.lower(); b = s.tight().lower()
        return a if a > b else b
    def hull(s):
        return arb.union(arb(s.lower()), arb(s.upper())) if hasattr(arb, 'union') else s.rng
    def __add__(s, o):
        o = o if isinstance(o, SI) else SI.const(o)
        return SI(s.mid + o.mid, s.rng + o.rng, s.sl + o.sl)
    __radd__ = __add__
    def __neg__(s): return SI(-s.mid, -s.rng, -s.sl)
    def __sub__(s, o):
        o = o if isinstance(o, SI) else SI.const(o)
        return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        o = o if isinstance(o, SI) else SI.const(o)
        return SI(s.mid * o.mid, s.rng * o.rng, s.sl * o.rng + s.mid * o.sl)
    __rmul__ = __mul__
    def inv(s):
        assert not s.rng.contains(0), 'inv of interval with 0'
        return SI(1 / s.mid, 1 / s.rng, -s.sl / (s.rng * s.mid))
    def __truediv__(s, o):
        o = o if isinstance(o, SI) else SI.const(o)
        return s * o.inv()
    def __rtruediv__(s, o): return SI.const(o) * s.inv()
    def __pow__(s, n):
        assert isinstance(n, int)
        if n < 0: return (s ** (-n)).inv()
        if n == 0: return SI.const(1)
        r = s
        for _ in range(n - 1): r = r * s
        if n % 2 == 0:  # range of an even power is >= 0
            pass
        return r
    def abs(s):
        g = abs(s.sl)
        up = g.upper()
        return SI(abs(s.mid), abs(s.rng), arb(0).union(arb(up)).union(-arb(up)) if hasattr(arb, 'union') else arb(0, up))
    def exp(s):
        return SI(s.mid.exp(), s.rng.exp(), s.rng.exp() * s.sl)
    def sin(s):
        return SI(s.mid.sin(), s.rng.sin(), s.rng.cos() * s.sl)
    def cos(s):
        return SI(s.mid.cos(), s.rng.cos(), -s.rng.sin() * s.sl)

def sym(up):
    """symmetric ball [-up, up] from a nonneg arb upper bound"""
    return arb(0, up) if True else None

# fix abs with arb(mid, rad) constructor
def _abs(s):
    g = abs(s.sl).upper()
    return SI(abs(s.mid), abs(s.rng), arb(0, g))
SI.abs = _abs

LOG2 = arb(2).log(); PI = arb.pi(); LOG75 = (arb(7) / 5).log()
YSH = Fraction(22490776515, 10000000000)

# ---- basis functions from the Lean text ----
def parse_defs(txt):
    d = {}
    for m in re.finditer(r'^def (\w+) \(t : ℝ\) : ℝ :=\n((?:    .*\n)+)', txt, re.M):
        body = ' '.join(l.strip() for l in m.group(2).splitlines())
        body = re.sub(r'Real\.log 2', 'L', body).replace('^', '**')
        assert re.fullmatch(r'[-+*/() \dtL.]+', body), (m.group(1), body)
        d[m.group(1)] = compile(body, m.group(1), 'eval')
    return d
DEFS = parse_defs(BAS); DEFS1 = parse_defs(NB1)
def ev(name, t):
    c = DEFS.get(name) or DEFS1[name]
    return eval(c, {'__builtins__': {}}, {'t': t, 'L': SI.const(LOG2)})
def basis(prefix):
    keys = {}
    m = re.search(r'^def %s : ℕ → ℕ → ℝ → ℝ\n((?:  \|.*\n)+)' % prefix, BAS, re.M)
    for l in m.group(1).splitlines():
        k = re.match(r'\s*\| (\d+), (\d+) => (\w+)', l)
        if k: keys[(int(k.group(1)), int(k.group(2)))] = k.group(3)
    return keys
BASES = {b: basis(b) for b in ('BR', 'BR3', 'BO', 'BOE', 'BO3')}
COMPS = {}
for m in re.finditer(r'^def (c_\w+) : Comps := \[(.*)\]\s*$', CMP, re.M):
    COMPS[m.group(1)] = [(int(a), int(b), lit(c)) for a, b, c in re.findall(r'\((\d+), (\d+), ([-\de.]+)\)', m.group(2))]

def prof(B, l, t):
    r = SI.const(0)
    for (m, q, c) in COMPS[l]:
        assert c >= 0, 'negative coefficient in comps'
        if (m, q) in BASES[B]:
            r = r + SI.const(A(c)) * ev(BASES[B][(m, q)], t).abs()
    return r
def y_of(t, base): return SI.const(base) * (t * SI.const(LOG2)).exp()
def epsOm(y): return SI.const(28) * (y ** 5).inv()
def convY(y, M):
    w = (SI.const(1) + (y + SI.const(A(YSH))) ** 2) ** 2
    e = 2 * M - 1
    return (y ** e) * w
def sP(t): return 10 * t ** 3 - 15 * t ** 4 + 6 * t ** 5
def sP1(t): return 30 * t ** 2 * (1 - t) ** 2
def sP2(t): return 60 * t * (1 - t) * (1 - 2 * t)

# ---- adaptive sup check ----
def sup_le(F, a, b, L, n0=64, maxdepth=44):
    """certify F(t) <= L for all t in [a,b] (a,b Fractions). returns (ok, ncells, max upper seen, min width)"""
    La = A(L) * A(SHRINK)
    stack = [(a + (b - a) * Fraction(i, n0), a + (b - a) * Fraction(i + 1, n0), 0) for i in range(n0)]
    n = 0; mx = None; mw = b - a
    while stack:
        lo, hi, d = stack.pop()
        X = A(lo).union(A(hi))
        f = F(SI.var(X), lo, hi)
        u = arb(f.upper())
        n += 1
        if u <= La:
            if mx is None or u > mx: mx = u
            if hi - lo < mw: mw = hi - lo
            continue
        if d >= maxdepth:
            return False, n, u, hi - lo
        mid = (lo + hi) / 2
        stack.append((lo, mid, d + 1)); stack.append((mid, hi, d + 1))
    return True, n, mx, mw

RES = []
def run(name, F, a, b, L, **kw):
    if ARGS.only and not re.search(ARGS.only, name): return
    t0 = time.time()
    try:
        ok, n, mx, mw = sup_le(F, a, b, L, **kw)
    except Exception as e:
        ok, n, mx, mw = False, 0, None, None; print('EXC', name, repr(e))
    room = None
    if ok and mx is not None:
        room = float((A(L) - mx) / A(L))
    RES.append(dict(field=name, ok=bool(ok), cells=n, lit=str(L.numerator) + '/' + str(L.denominator), lit_float=float(L),
                    max_upper=(mx.str(20) if mx is not None else None), rel_room_of_my_bound=room, min_cell=float(mw) if mw else None))
    print('%-34s %s cells=%-6d lit=%.14g room(my enclosure)=%s  %.1fs' % (name, 'PASS' if ok else 'FAIL', n, float(L), ('%.2e' % room) if room is not None else '-', time.time() - t0), flush=True)

def field_lines():
    out = {}
    for m in re.finditer(r'^  (\w+) : (.*)$', TXT, re.M):
        out[m.group(1)] = m.group(2)
    return out
FL = field_lines()
def lastlit(name):
    return lit(FL[name].split('≤')[-1].strip())

def main():
    Z, O = Fraction(0), Fraction(1)
    # ---------- F1: derivatives 4..6 of coefA, coefB (sympy closed forms, evaluated in slope form) ----------
    import sympy as sp
    p = sp.symbols('p')
    fa = 1 / (1 + p ** 2) ** 2; fb = -3 * p / (1 + p ** 2) ** 3
    der = {}
    for nm, f in (('A', fa), ('B', fb)):
        for k in (4, 5, 6):
            d = sp.together(sp.diff(f, p, k)); num, den = sp.fraction(d)
            num = sp.Poly(sp.expand(num), p);
            e = sp.factor(den)
            # den must be c*(1+p^2)^r
            r = sp.degree(sp.Poly(den, p)) // 2
            c = sp.Poly(den, p).LC()
            assert sp.expand(den - c * (1 + p ** 2) ** r) == 0
            der[(nm, k)] = ([int(x) for x in num.all_coeffs()], int(c), int(r))
    def Fder(nm, k):
        co, c, r = der[(nm, k)]
        def F(t, lo, hi):
            h = SI.const(0)
            for a in co: h = h * t + a
            return (h / (c * (1 + t ** 2) ** r)).abs()
        return F
    nF1 = 0
    for name, body in FL.items():
        m = re.match(r'∀ p : ℝ, \|p\| ≤ (\d+) / (\d+) → \|iteratedDeriv (\d) coef([AB]) p\| ≤ (\S+)$', body)
        if m:
            M0 = Fraction(int(m.group(1)), int(m.group(2)))
            run('F1/' + name, Fder(m.group(4), int(m.group(3))), -M0, M0, lit(m.group(5))); nF1 += 1
    assert ARGS.only or nF1 == 24, nF1
    # ---------- predicate fields ----------
    npred = 0
    for name, body in FL.items():
        m = re.match(r'(RampTab2|RampQ2|RampYoung2|RampPlain2|OuterT2b|OuterT3b|OuterEnv) (c_\w+) (.*)$', body)
        if not m: continue
        npred += 1
        P, l, rest = m.group(1), m.group(2), m.group(3).split()
        if P == 'RampTab2':
            M = int(rest[0]); L = lit(rest[1])
            def F(t, lo, hi, l=l, M=M):
                y = y_of(t, 14); return prof('BR', l, t) * epsOm(y) * convY(y, M)
        elif P == 'RampQ2':
            G, YC, M, L = lit(rest[0]), lit(rest[1]), int(rest[2]), lit(rest[3])
            def F(t, lo, hi, l=l, M=M, G=G, YC=YC):
                y = y_of(t, 14); e = epsOm(y)
                return (prof('BR', l, t) * e + (SI.const(A(G)) * (e * sP(t) ** 2) + SI.const(A(YC)) * (e * ev('rhoR', t).abs() / 2))) * convY(y, M)
        elif P == 'RampYoung2':
            M = int(rest[0]); L = lit(rest[1])
            def F(t, lo, hi, l=l, M=M):
                y = y_of(t, 14); return (prof('BR3', l, t) / (10 - 15 * t + 6 * t ** 2)) ** 2 * epsOm(y) * convY(y, M)
        elif P == 'RampPlain2':
            L = lit(rest[0])
            def F(t, lo, hi, l=l): return prof('BR', l, t)
        elif P == 'OuterT2b':
            L = lit(rest[0])
            def F(t, lo, hi, l=l): return prof('BO', l, t) * epsOm(y_of(t, 350))
        elif P == 'OuterT3b':
            L = lit(rest[0])
            def F(t, lo, hi, l=l): return (prof('BO3', l, t) / (1 + 3 * t + 6 * t ** 2)) ** 2 * epsOm(y_of(t, 350))
        elif P == 'OuterEnv':
            L = lit(rest[0])
            def F(t, lo, hi, l=l): return prof('BOE', l, t)
        run(P + '/' + name, F, Z, O, L)
    assert ARGS.only or npred == 25 + 8, npred
    # ---------- direct fields ----------
    L2c = SI.const(LOG2)
    assert FL['C_eta'].startswith('∀ t ∈ Icc (0 : ℝ) 1, |-5 * sPoly t * sPoly1 t / Real.log 2 + sPoly1 t ^ 2 / Real.log 2 ^ 2 + sPoly t * sPoly2 t / Real.log 2 ^ 2| ≤')
    run('C_eta', lambda t, lo, hi: (-5 * sP(t) * sP1(t) / L2c + sP1(t) ** 2 / L2c ** 2 + sP(t) * sP2(t) / L2c ** 2).abs(), Z, O, lastlit('C_eta'))
    for M in (1, 2):
        nm = 'infl_tab_2_%d' % M
        assert FL[nm].startswith('∀ t ∈ Icc (0 : ℝ) 1, |dS2 t / Real.log 2 * (28 / yR t)| * convY (yR t) %d ≤' % M)
        def F(t, lo, hi, M=M):
            y = y_of(t, 14); return (ev('dS2', t) / L2c * (28 / y)).abs() * convY(y, M)
        run(nm, F, Z, O, lastlit(nm))
    assert FL['HS'].startswith('∀ t ∈ Icc (0 : ℝ) 1, epsOmY (yO t) * (2 * 900 * t ^ 4 * (1 - t) / ((1 + 3 * t + 6 * t ^ 2) * Real.log 2 ^ 2) - 2 * sPoly2 t / Real.log 2 ^ 2 + 10 * sPoly1 t / Real.log 2) ^ 2 ≤')
    run('HS', lambda t, lo, hi: epsOm(y_of(t, 350)) * (2 * 900 * t ** 4 * (1 - t) / ((1 + 3 * t + 6 * t ** 2) * L2c ** 2) - 2 * sP2(t) / L2c ** 2 + 10 * sP1(t) / L2c) ** 2, Z, O, lastlit('HS'))
    assert FL['T5comb'].startswith('∀ t ∈ Icc (0 : ℝ) 1, epsOmY (yO t) * (t ^ 4 / (1 + 3 * t + 6 * t ^ 2) ^ 2 / (4 * (93 / 10000000) * (16 / 25)) + |auxTh2 t| / 2) ≤')
    kT = Fraction(4) * Fraction(93, 10000000) * Fraction(16, 25)
    run('T5comb', lambda t, lo, hi: epsOm(y_of(t, 350)) * (t ** 4 / (1 + 3 * t + 6 * t ** 2) ** 2 / SI.const(A(kT)) + ev('auxTh2', t).abs() / 2), Z, O, lastlit('T5comb'))
    assert FL['sup_e1'].startswith('∀ t ∈ Icc (0 : ℝ) 1, epsOmY (yO t) * |auxE1 t| ≤')
    run('sup_e1', lambda t, lo, hi: epsOm(y_of(t, 350)) * ev('auxE1', t).abs(), Z, O, lastlit('sup_e1'))
    assert FL['sup_e2_over_theta'].startswith('∀ t ∈ Icc (0 : ℝ) 1, epsOmY (yO t) * (1 - t) ^ 5 ≤')
    run('sup_e2_over_theta', lambda t, lo, hi: epsOm(y_of(t, 350)) * (1 - t) ** 5, Z, O, lastlit('sup_e2_over_theta'))
    assert FL['sup_thetaQ'].startswith('∀ t ∈ Icc (0 : ℝ) 1, epsOmY (yO t) * t ^ 4 / (1 + 3 * t + 6 * t ^ 2) ^ 2 ≤')
    run('sup_thetaQ', lambda t, lo, hi: epsOm(y_of(t, 350)) * t ** 4 / (1 + 3 * t + 6 * t ** 2) ** 2, Z, O, lastlit('sup_thetaQ'))
    assert FL['sup_theta_pp'].startswith('∀ t ∈ Icc (0 : ℝ) 1, epsOmY (yO t) * |auxTh2 t| ≤')
    run('sup_theta_pp', lambda t, lo, hi: epsOm(y_of(t, 350)) * ev('auxTh2', t).abs(), Z, O, lastlit('sup_theta_pp'))
    # ---------- F3: Yz2 ----------
    mY = re.search(r'^def Yz2 \(t : ℝ\) : ℝ :=\n((?:  .*\n)+)', TXT, re.M)
    yb = ' '.join(l.strip() for l in mY.group(1).splitlines())
    yb = yb.replace('√(chiA t)', 'sA').replace('√(chiB t)', 'sB').replace('chiA t', 'cA').replace('chiB t', 'cB')
    yb = yb.replace('qZ t', 'q').replace('gZ2 t', 'g').replace('Real.log 2', 'L').replace('^', '**')
    yb = re.sub(r'(?<![\w.])(\d+\.\d+e-?\d+)', lambda m: 'K("%s")' % m.group(1), yb)
    assert re.fullmatch(r'[-+*/() \dLKsABcqg".e]+', yb), yb
    ycode = compile(yb, 'Yz2', 'eval')
    mw = re.search(r'^def wBz \(t : ℝ\) : ℝ := if t ≤ 4 / 5 then (\S+) else (\S+) \+ (\S+) \* \(5 \* t - 4\)$', TXT, re.M)
    mw1 = re.search(r'^def wB1z \(t : ℝ\) : ℝ := if t ≤ 4 / 5 then 0 else 5 \* (\S+) / Real\.log \(7 / 5\)$', TXT, re.M)
    assert re.search(r'^def gZ2 \(t : ℝ\) : ℝ := \(5 \* √\(chiB t\) \+ qZ t\) \* wBz t \+ √\(chiB t\) \* wB1z t$', TXT, re.M)
    wS, wS2, dW, dW1 = lit(mw.group(1)), lit(mw.group(2)), lit(mw.group(3)), lit(mw1.group(1))
    assert wS == wS2 and dW == dW1
    print('F3 link literals in wBz/wB1z: wS =', float(wS), ' dW =', float(dW))
    def FY(t, lo, hi):
        ang = SI.const(PI / 2) * sP(t)
        cs, sn = ang.cos(), ang.sin()
        cA, cB = cs * cs, sn * sn
        sA, sB = cs.abs(), sn.abs()          # sqrt(cos^2) = |cos|
        q = SI.const(PI) * sP1(t).abs() / SI.const(LOG75)
        if hi <= Fraction(4, 5):
            wb = SI.const(A(wS)); wb1 = SI.const(0)
        else:
            assert lo >= Fraction(4, 5)
            wb = SI.const(A(wS)) + SI.const(A(dW)) * (5 * t - 4); wb1 = SI.const(5 * A(dW) / LOG75)
        g = (5 * sB + q) * wb + sB * wb1
        return eval(ycode, {'__builtins__': {}}, dict(sA=sA, sB=sB, cA=cA, cB=cB, q=q, g=g, L=SI.const(LOG2), K=lambda s: SI.const(A(lit(s)))))
    nm = 'Ycoef_250_350_lvl2'
    assert FL[nm].startswith('∀ t ∈ Icc (0 : ℝ) 1, Yz2 t ≤')
    LY = lastlit(nm)
    run('F3/' + nm + '[0,4/5]', FY, Z, Fraction(4, 5), LY)
    run('F3/' + nm + '[4/5,1]', FY, Fraction(4, 5), O, LY)
    # ---------- F6: Feps2_2 (integral; upper Riemann sum of cell enclosures) ----------
    # F6/Feps2_2: the plain-interval version below (feps2) is too coarse (upper 3.0966e-16 > literal at N = 6000);
    # the field is certified by tools/feps2_check.py (mean-value form, N = 400000): out/feps2_check.json.
    if ARGS.feps2_plain:
        feps2(sp)
    json.dump(dict(results=RES, n=len(RES), fails=[r['field'] for r in RES if not r['ok']]), open(ARGS.out, 'w'), indent=1)
    print('SUMMARY: %d checks, %d FAIL' % (len(RES), sum(1 for r in RES if not r['ok'])))

def feps2(sp):
    """int_{ln14}^{ln700} 28 e^{-s} (d_s^2 R)^2 ds, R = -e^{-4s}(D^2-5D+6) g(U), U = cU*alpha*e^{p s},
    g(U) = a(U)(p^2-p)U + b(U) p^2 U^2  (slopeG with V' = pV, V'' = p^2 V).  Even in alpha; R = alpha*r(beta = alpha^2, s)."""
    assert FL['Feps2_2'].startswith('∀ α : ℝ, |α| ≤ alpha1 → (∫ s in Real.log 14..Real.log 700, Cut.om s * iteratedDeriv 2 (RepsF α) s ^ 2) ≤')
    L = lastlit('Feps2_2')
    s, be = sp.symbols('s beta')
    pE = sp.Rational(5123, 5000); cU = sp.Rational(816, 625)
    u = cU * sp.exp(pE * s)                      # U/alpha
    g = (pE ** 2 - pE) * u / (1 + be * u ** 2) ** 2 - 3 * pE ** 2 * be * u ** 3 / (1 + be * u ** 2) ** 3   # g(U)/alpha
    r = -sp.exp(-4 * s) * (sp.diff(g, s, 2) - 5 * sp.diff(g, s) + 6 * g)
    r2 = sp.diff(r, s, 2)
    # substitute E = exp(pE*s), keep exp(-4s) separately:  r2 = exp(-4s) * rational(E, beta)
    E = sp.symbols('E')
    rat = sp.simplify(r2 * sp.exp(4 * s)).subs(sp.exp(pE * s), E)
    rat = sp.together(rat.subs(sp.exp(sp.Rational(5123, 5000) * s), E))
    assert not rat.has(s), 'residual s'
    num, den = sp.fraction(rat)
    f = sp.lambdify((E, be), rat, modules=[{'__builtins__': {}}])
    a1 = Fraction(3, 20000)
    B = arb(0).union(A(a1 * a1))
    lo, hi = arb(14).log(), arb(700).log()
    N = 6000
    tot = arb(0)
    for i in range(N):
        sa = lo + (hi - lo) * i / N; sb = lo + (hi - lo) * (i + 1) / N
        X = sa.union(sb)
        Ev = (arb(5123) / 5000 * X).exp()
        v = f(Ev, B) * (-4 * X).exp()
        integ = 28 * (-X).exp() * v * v
        tot += arb(integ.upper()) * (sb - sa)
    tot = tot * A(a1 * a1)
    ok = tot <= A(L)
    RES.append(dict(field='F6/Feps2_2', ok=bool(ok), cells=N, lit_float=float(L), max_upper=tot.str(20), rel_room_of_my_bound=float((A(L) - tot) / A(L)) if ok else None,
                    note='plain interval evaluation of the sympy rational form on 6000 uniform s-cells; beta = alpha^2 in [0, alpha1^2] as one interval'))
    print('%-34s %s upper=%s lit=%.14g' % ('F6/Feps2_2', 'PASS' if ok else 'FAIL', tot.str(12), float(L)), flush=True)

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--only'); ap.add_argument('--feps2-plain', action='store_true'); ap.add_argument('--shrink', default='1'); ap.add_argument('--out', default='/home/claude/s1spec/writeup/lean_wp/R_L2/out/recert_fields.json')
    ARGS = ap.parse_args()
    SHRINK = Fraction(ARGS.shrink)
    main()
