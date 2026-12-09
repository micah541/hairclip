#!/usr/bin/env python3
"""Decide the generic NumFlux2.k0_le / k2_le (Flux2/Flux2.lean:41-48): are they true for every w satisfying Flux2Standing?

Flux2Standing gives, on OR = [57, 60]: |w'| <= 0.02 (EIBox.Bc), |w| <= 1/2 (Bd), |alpha| <= 2.5e-4, |a|, |b| <= 1e-6 and continuity in
tau -- NO bound on w'' (box B-e) and NO bound on N_l (l <= 2).  The certificate (flux2_coef.py:344-355, flux2_assemble.py) uses both:
|g'| <= s1 = S1V/54.75 inside K0nl_coef, x3, X2_pt_coef, and N_l <= Nbar_l inside Kbar0, D_pt, X_pt.

[sym]  Leading-order algebra in the FLAT model (k = m = p = 0 on OR; alpha = a = b = 0, so u0 = 0, u = w, EA/EB/Qu/Cu terms vanish), with
       the Lean definitions EIS.K0OR / K2OR / orRest / commG / K3 / K4 / D2v and GraphOp.cq, Nlow (graph_struct.pkl G110, G300):
       g = w', c = 1 - Ji^4, Ji = (1 + g^2)^(-1/2), N_low = 10 Ji^6 g g' g'' + 3 Ji^6 (1 - 6 Ji^2 g^2) g'^3,
       cc = ccH = q/4 (q from the S1 arm), commG = -4 z1 g''' - 6 z2 g'' - 4 z3 g' - (z4 + cc z1) g.
       Checked here: N_low is the graph-CDF nonlinearity (F recomputed from -J kappa_ss of a graph, exact), and the coefficient of g'^4 in
       K0OR after integration by parts is +(1/3) W zeta^2 + O(g^2) > 0  (quartic grows: K0OR unbounded above at fixed |g| <= eps).
[float, diagnostic] mpmath quadrature (20 digits) of K0OR, K2OR and the k2_le right side for g = eps phi(x) sin((x - 57)/delta),
       phi = (1 - (x - 58.5)^2)^8 on [57.5, 59.5], eps = 0.01 (so |w'| <= 0.01 < 0.02), delta -> 0; W = W57 exp(-psi1 (x - 57)), psi1 = 1.3
       (verifier psi' in [1.2827, 1.3048] on OR), q = x - 2.2490776515 (S1 arm, |k| <= 3.7e-44 there: flat up to 1e-43 relative).
       The k-dependent terms of the true S on OR are <= 1e-40 relative to what is computed here (flux2_coef profile kb, mb, pb).
Output GATES/out/k_decide.json."""
import sys, os, json, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcommon as G
import sympy as sp
import mpmath as mp

mp.mp.dps = 20
CHK = {}


def ok(name, val):
    CHK[name] = bool(val); print('%-96s %s' % (name, bool(val)), flush=True); assert val, name


x = sp.Symbol('x', real=True)
GS = '/home/claude/s1spec/step3nl_v4c/graph_struct.pkl'
GSd = pickle.load(open(GS, 'rb'))
Ji, al, k, m, p, u0, u1 = sp.symbols('Ji al k m p u0 u1')
flat = {k: 0, m: 0, p: 0}
sy = {s.name: s for e in GSd.values() for s in sp.sympify(e).free_symbols}
fl = {sy[n]: 0 for n in ('k', 'm', 'p') if n in sy}
G110 = sp.sympify(GSd[(1, 1, 0)]).subs(fl); G300 = sp.sympify(GSd[(3, 0, 0)]).subs(fl); G001 = sp.sympify(GSd[(0, 0, 1)]).subs(fl)
others = [sp.simplify(sp.sympify(GSd[key]).subs(fl)) for key in ((0, 0, 0), (0, 1, 0), (1, 0, 0), (2, 0, 0))]
ok('graph_struct flat (k=m=p=0): G000 = G010 = G100 = G200 = 0', all(o == 0 for o in others))
JiS, u1S = sy['Ji'], sy['u1']
ok('graph_struct: G110 = 10 Ji^6 u1, G300 = -3 Ji^6 (6 Ji^2 u1^2 - 1), G001 = -Ji^4',
   sp.simplify(G110 - 10 * JiS ** 6 * u1S) == 0 and sp.simplify(G300 + 3 * JiS ** 6 * (6 * JiS ** 2 * u1S ** 2 - 1)) == 0 and sp.simplify(G001 + JiS ** 4) == 0)
# independent check: graph CDF  u_t = -J kappa_ss = -((1/J)(u'' J^-3)')'
U = sp.Function('U')(x); J = sp.sqrt(1 + U.diff(x) ** 2)
F = -sp.diff((1 / J) * sp.diff(U.diff(x, 2) * J ** -3, x), x)
a2, a3, a4 = sp.symbols('a2 a3 a4'); tt = sp.Symbol('tt', positive=True)
a1 = (tt - 1 / tt) / 2                      # 1 + a1^2 = ((tt + 1/tt)/2)^2: rational parametrisation, J = (tt + 1/tt)/2
Fs = F.subs({U.diff(x, 4): a4}).subs({U.diff(x, 3): a3}).subs({U.diff(x, 2): a2}).subs({U.diff(x): a1})
Fs = Fs.subs(sp.sqrt(1 + a1 ** 2), (tt + 1 / tt) / 2)
Jis = 2 / (tt + 1 / tt)
Fg = (G001 * a4 + G110 * a2 * a3 + G300 * a2 ** 3).subs({JiS: Jis, u1S: a1})
ok('graph_struct flat F == -J kappa_ss of a graph (exact, rational parametrisation)', sp.cancel(sp.together(sp.powsimp(sp.expand(Fs - Fg)))) == 0)

# ---------------------------------------------------------------- leading quartic coefficient of K0OR (sym, generic functions)
Wf = sp.Function('W')(x); Zf = sp.Function('Z')(x); g = sp.Function('g')(x)
gj = lambda l: g.diff(x, l) if l else g
Jig = (1 + g ** 2) ** sp.Rational(-1, 2)
Nlow_g = 10 * Jig ** 6 * g * gj(1) * gj(2) + 3 * Jig ** 6 * (1 - 6 * Jig ** 2 * g ** 2) * gj(1) ** 3
# the N_low part of K0OR: -int (W Z^2 g)' N_low.  Terms with g'^2 g'' are total derivatives modulo g'^3: c(x,g) g'^2 g'' = (c g'^3/3)' - (c_x + c_g g') g'^3/3
term = sp.expand(-sp.diff(Wf * Zf ** 2 * g, x) * Nlow_g)
# collect the coefficient structure in (g', g''): write term = A g'^4 + B g'^2 g'' + (lower in g')
q1, q2 = sp.symbols('q1 q2')
ts = term.subs({gj(2): q2}).subs({gj(1): q1})
A4 = sp.expand(ts).coeff(q1, 4).coeff(q2, 0); B22 = sp.expand(ts).coeff(q1, 2).coeff(q2, 1)
gs_ = sp.Symbol('gs')
A4s = A4.subs(g, gs_); B22s = B22.subs(g, gs_)
# B22 g'^2 g'' -> -(1/3)(d/dx B22 + d/dg B22 g') g'^3 ; quartic part: -(1/3) dB22/dg g'^4
quartic = sp.simplify(A4s - sp.Rational(1, 3) * sp.diff(B22s, gs_))
lead = sp.simplify(sp.series(quartic, gs_, 0, 1).removeO())
ok('K0OR (flat): net g\'^4 coefficient of the N_low part = W Z^2 (1/3 + O(g^2))  [sym]', sp.simplify(lead - Wf * Zf ** 2 / 3) == 0)
# the linear-commutator g'^2 coefficient: from W Z g (4 Z' g''' + 6 Z'' g'') -> 6 W Z'(Z' - psi' Z) g'^2 (W' = -psi' W), >= 0 where Z' <= 0
print('quartic coefficient (exact in g):', quartic)

# ---------------------------------------------------------------- float diagnostic
psi1 = mp.mpf('1.3'); W57 = mp.mpf('1.3403048e-18'); STIP = mp.mpf('2.2490776515')
LIT = {k_: mp.mpf(v) for k_, v in dict(K0bar='3.40978e-21', Dpt='2.54222e-10', Xpt='2.73027e-10', a3='4.43318', x3='2.93117', d110='0.411424', N2bar='1.46185e-12').items()}
uu = sp.Symbol('uu')
S7 = uu ** 4 * (35 - 84 * uu + 70 * uu ** 2 - 20 * uu ** 3)
Zx = S7.subs(uu, (60 - x) / 3)
Wx = sp.Float(str(W57), 30) * sp.exp(-sp.Float('1.3', 30) * (x - 57)); dpsi = sp.Float('1.3', 30); psi2 = 0
cc = (x - sp.Float(str(STIP), 30)) / 4


EPSs = sp.Symbol('epsS')


def integrands(gx):
    gd = [sp.diff(gx, x, l) for l in range(5)]
    z = [sp.diff(Zx, x, l) for l in range(5)]
    Jx = (1 + gd[0] ** 2) ** sp.Rational(-1, 2)
    c = 1 - Jx ** 4; cpr = sp.diff(c, x)
    K3 = 3 * z[1] * gd[2] + 3 * z[2] * gd[1] + z[3] * gd[0]
    K4 = 4 * z[1] * gd[3] + 6 * z[2] * gd[2] + 4 * z[3] * gd[1] + z[4] * gd[0]
    commG = -4 * z[1] * gd[3] - 6 * z[2] * gd[2] - 4 * z[3] * gd[1] - (z[4] + cc * z[1]) * gd[0]
    orRest = -commG - c * K4 - cpr * K3
    Nl = 10 * Jx ** 6 * gd[0] * gd[1] * gd[2] + 3 * Jx ** 6 * (1 - 6 * Jx ** 2 * gd[0] ** 2) * gd[1] ** 3
    v = Zx * gd[0]
    k0_int = Wx * v * orRest - sp.diff(Wx * Zx * v, x) * Nl
    vd = [sp.diff(v, x, l) for l in range(5)]
    D2v = vd[4] - 2 * dpsi * vd[3] + (dpsi ** 2 - psi2) * vd[2]
    k2_int = Wx * D2v * (orRest + Zx * sp.diff(Nl, x))
    f = lambda e: sp.lambdify((x, EPSs), e, 'mpmath')
    return dict(k0=f(k0_int), k2=f(k2_int), N3=f(Wx * gd[3] ** 2), N4=f(Wx * gd[4] ** 2))


def quad(fn, a=mp.mpf('57.5'), b=mp.mpf('59.5'), n=400):
    pts = [a + (b - a) * i / n for i in range(n + 1)]
    return mp.quad(fn, pts)


phi = (1 - (x - sp.Rational(117, 2)) ** 2) ** 8
# (1) oscillating family g = eps phi sin((x - 57)/delta): K0OR at eps = 0.01; K2OR at eps = 0.02 and 0.01 (Richardson split
#     K2 = L eps^2 + N eps^4 + O(eps^6): N = (K2(eps) - 4 K2(eps/2)) / (0.75 eps^4)); analytic leading N = (1/8) delta^-8 int W zeta^2 phi^4
lead_nl = mp.quad(sp.lambdify(x, Wx * Zx ** 2 * phi ** 4, 'mpmath'), [57.5 + i * 0.25 for i in range(9)]) / 8
rows = []
for delta in (mp.mpf('0.1'), mp.mpf('0.05'), mp.mpf('0.025')):
    B = integrands(EPSs * phi * sp.sin((x - 57) / sp.Float(str(delta), 30)))
    n = int(max(100, 4 * 2 / delta))
    e1, e2 = mp.mpf('0.01'), mp.mpf('0.02')
    K0 = quad(lambda t: B['k0'](t, e1), n=n)
    K2a = quad(lambda t: B['k2'](t, e2), n=n); K2b = quad(lambda t: B['k2'](t, e1), n=n)
    N3 = mp.sqrt(quad(lambda t: B['N3'](t, e2), n=n)); N4 = mp.sqrt(quad(lambda t: B['N4'](t, e2), n=n))
    # analytic bounds (no sampling): |g| <= eps (|phi| <= 1); |g''| <= eps (sup|phi''| + 2 sup|phi'|/delta + 1/delta^2), phi = (1 - t^2)^8:
    # sup|phi'| = 16 max t (1-t^2)^7 < 2.6 (< 4.2 used), sup|phi''| < 28.7 (32 used): over-estimates s2 -> rhs larger -> conservative
    s2 = e2 * (32 + 2 * mp.mpf('4.2') / delta + 1 / delta ** 2)
    rhs = (LIT['Dpt'] + N4 + LIT['a3'] * N3) * (LIT['Xpt'] + LIT['x3'] * N3 + LIT['d110'] * LIT['N2bar'] * s2)
    Nnl = (K2a - 4 * K2b) / (mp.mpf('0.75') * e2 ** 4); Llin = (K2a - Nnl * e2 ** 4) / e2 ** 2
    r = dict(delta=str(delta), K0OR_eps001=float(K0), K0OR_over_K0bar=float(K0 / LIT['K0bar']), K2OR_eps002=float(K2a), K2OR_eps001=float(K2b),
             k2_rhs_eps002=float(rhs), absK2_over_rhs=float(abs(K2a) / rhs), N3=float(N3), N4=float(N4), s2_bound=float(s2),
             K2_quartic_coef_N=float(Nnl), N_times_delta8=float(Nnl * delta ** 8), analytic_leading_N_times_delta8=float(lead_nl), K2_quadratic_coef_L=float(Llin))
    rows.append(r)
    print('delta %s: K0OR(eps .01) %.4e (x%.3g K0bar) | K2OR(eps .02) %.4e rhs %.4e ratio %.4g | N d^8 %.4e (analytic %.4e) L %.4e' % (
        delta, float(K0), float(K0 / LIT['K0bar']), float(K2a), float(rhs), float(abs(K2a) / rhs), float(Nnl * delta ** 8), float(lead_nl), float(Llin)), flush=True)
ok('diagnostic: K0OR > K0bar at delta = 0.05 and 0.025 (|w\'| <= 0.01): generic k0_le violated', rows[1]['K0OR_over_K0bar'] > 1 and rows[2]['K0OR_over_K0bar'] > 1)
ok('diagnostic: K0OR increases as delta decreases (unbounded family)', all(rows[i + 1]['K0OR_eps001'] > rows[i]['K0OR_eps001'] for i in range(len(rows) - 1)))
ok('diagnostic: K2 quartic coefficient N delta^8 within x2 of the analytic leading (1/8) int W zeta^2 phi^4 at delta = 0.025',
   0.5 < rows[2]['N_times_delta8'] / rows[2]['analytic_leading_N_times_delta8'] < 2)
# crossing estimate: |N| eps^4 = |L| eps^2 + rhs, with N ~ delta^-8, L ~ delta^-7, rhs ~ delta^-7 (fitted from the last two rows)
import math as _m
d1, d2 = float(rows[1]['delta']), float(rows[2]['delta'])
def fit(key):
    y1, y2 = abs(rows[1][key]), abs(rows[2][key]); pexp = _m.log(y2 / y1) / _m.log(d2 / d1); return y2, pexp
(Ny, Np), (Ly, Lp), (Ry, Rp) = fit('K2_quartic_coef_N'), fit('K2_quadratic_coef_L'), fit('k2_rhs_eps002')
e2f = 0.02
lo, hi = 1e-9, d2
f_ = lambda d: Ny * (d / d2) ** Np * e2f ** 4 - Ly * (d / d2) ** Lp * e2f ** 2 - Ry * (d / d2) ** Rp
for _ in range(200):
    mid = _m.sqrt(lo * hi)
    if f_(mid) > 0: lo = mid
    else: hi = mid
cross = dict(N_exponent=Np, L_exponent=Lp, rhs_exponent=Rp, delta_star_eps002=lo, note='extrapolated power laws; |K2OR| > k2_le rhs for delta < delta_star (eps = 0.02)')
print('K2 crossing estimate:', cross, flush=True)
ok('diagnostic: K2 nonlinear part grows faster than the k2_le right side (exponents N %.2f vs rhs %.2f)' % (Np, Rp), Np < Rp - 0.5)
# (2) low-frequency family: g quadratic on OR (N3 = N4 = 0), |g| <= 0.02: rhs = Dpt (Xpt + d110 N2bar s2)
tt_ = (x - sp.Rational(117, 2)) / sp.Rational(3, 2)
QB = {'T0': sp.Integer(1), 'T1': tt_, 'T2': 2 * tt_ ** 2 - 1}
lowf = []
cands = [('T0', 1, 0, 0), ('T1', 0, 1, 0), ('T2', 0, 0, 1), ('T1+T2', 0, sp.Rational(1, 2), sp.Rational(1, 2)), ('T1-T2', 0, sp.Rational(1, 2), -sp.Rational(1, 2)),
         ('T0+T2', sp.Rational(1, 2), 0, sp.Rational(1, 2)), ('T0-T2', sp.Rational(1, 2), 0, -sp.Rational(1, 2)), ('T0+T1', sp.Rational(1, 2), sp.Rational(1, 2), 0)]
for nm, a0, a1_, a2_ in cands:
    gx = EPSs * (a0 * QB['T0'] + a1_ * QB['T1'] + a2_ * QB['T2'])        # |g| <= eps on [57, 60] (Chebyshev, convex weights)
    B = integrands(gx)
    K2v = mp.quad(lambda t: B['k2'](t, mp.mpf('0.02')), [57 + i * 0.25 for i in range(13)])
    s2v = mp.mpf('0.02') * abs(a2_) * 4 / mp.mpf('2.25')
    rhs = LIT['Dpt'] * (LIT['Xpt'] + LIT['d110'] * LIT['N2bar'] * s2v)
    lowf.append(dict(g=nm, K2OR=float(K2v), rhs=float(rhs), ratio=float(abs(K2v) / rhs)))
    print('low-frequency g = 0.02 (%s): K2OR %.4e rhs %.4e ratio %.4g' % (nm, float(K2v), float(rhs), float(abs(K2v) / rhs)), flush=True)
h = G.dump('k_decide.json', dict(stage='GATES k0_le/k2_le decision', checks=CHK, quartic_coefficient=str(quartic), diagnostic=rows, k2_crossing=cross, low_frequency=lowf, analytic_K2_leading=dict(avg_coefficient='1/8', note='g = eps phi sin(x/delta): N_low\' cubic part 19 g\'^2 g\'\' + 10 g g\'\'^2 + 10 g g\' g\'\'\' times zeta g\'\'\'\' averages to (-19 + 30 - 10)/8 = 1/8 per eps^4 delta^-8 W zeta^2 phi^4'),
                                 verdict=dict(k0_le_generic='FALSE', k2_le_generic='FALSE'),
                                 args=G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gcommon.py'), GS])))
print('k_decide.json sha', h)
