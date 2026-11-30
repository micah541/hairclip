"""R_WP20S2 recheck 2 (independent of gen_e0t.py): the Lean text of E0TDefs.lean / Gard.lean against the verifier's symbolic objects.
 (a) TcC0..2, cdrF (Lean text, transliterated) == tc_weighted.pkl C, c_dr  at random points (mpmath, 40 digits);
 (b) X = 1: sum_l C_l W_l == nlin_E0.pkl Tc;  T2 == d^2/de^2 Tc(U + e H)[W]  (so Lean R3 = int_0^1 (1-t) T2(u0+th)[h,h;h] dt);
     T2 is a polynomial of degree <= 2 in U2 (the script expands d = 0,1,2 only);
 (c) comA, comB, comCoef0..3 (Lean text) == coup_common.AB_poly(5), coef_poly(5)  (exact, sympy);
 (d) Gard.lean c1tR, c1tR', c0tR, e1R, e0R == garding_cert.py formulas (exact, sympy), and K6.mu1Form == forms(c2,c1,c0) (exact);
     EIS c1t = -11km - q/4 is the same construction for L_1 (a1 = -(7km + q/4)).
Float/mpmath comparisons are labelled [float]; sympy identities [exact]."""
import re, sys, pickle, random
import sympy as sp, mpmath as mp
mp.mp.dps = 40
SNAP = '/home/claude/s1spec/writeup/lean_wp/WP20S2/snap/'
src = open(SNAP + 'E0TDefs.lean').read()
def lean_body(name):
    m = re.search(r'def ' + name + r' \(([^)]*) : ℝ\) : ℝ :=\n(.*?)\n\n', src, re.S)
    args = m.group(1).split(); body = m.group(2)
    body = re.sub(r'\(\((-?\d+) : ℝ\)\)', r'(\1)', body)
    body = re.sub(r'\(\((-?\d+) / (\d+) : ℝ\)\)', r'(sp.Rational(\1,\2))', body)
    body = body.replace('Real.sqrt', 'sp.sqrt').replace('^', '**')
    assert 'ℝ' not in body, body[:200]
    return args, body
def lean_expr(name):
    args, body = lean_body(name); syms = sp.symbols(args)
    return syms, eval(body, {'sp': sp, **{a: s for a, s in zip(args, syms)}})
random.seed(20261128)
def rnd(lo, hi): return mp.mpf(random.uniform(lo, hi))
def num(e, sub): return mp.mpf(sp.N(e.subs(sub), 40))
Q = pickle.load(open('/home/claude/s1spec/step3nl_v4c/v4bcert/out/tc_weighted.pkl', 'rb'))
P = pickle.load(open('/home/claude/s1spec/step3nl/nlin_E0.pkl', 'rb'))
names = 'phi1 phi2 k m p q X X1 X2 U0 U1 U2 W0 W1 W2 H0 H1 H2'.split(); S = {n: sp.Symbol(n) for n in names}
def point():
    d = {S[n]: sp.Rational(random.randint(-900, 900), 1000) for n in names}
    d[S['U0']] = sp.Rational(random.randint(-200, 200), 1000); d[S['U1']] = sp.Rational(random.randint(-300, 300), 1000)
    return d
worst = 0
for j, nm in enumerate(['TcC0', 'TcC1', 'TcC2']):
    syms, e = lean_expr(nm); e = e.subs({s: S[str(s)] for s in syms})
    for _ in range(6):
        pt = point(); a = num(e, pt); b = num(Q['C'][j], pt); worst = max(worst, abs(a - b) / (1 + abs(b))); assert mp.isfinite(a) and mp.isfinite(b) and b != 0
syms, e = lean_expr('cdrF'); e = e.subs({s: S[str(s)] for s in syms})
for _ in range(6):
    pt = point(); a = num(e, pt); b = num(Q['c_dr'], pt); worst = max(worst, abs(a - b) / (1 + abs(b)))
print('(a) Lean TcC0..2, cdrF vs tc_weighted.pkl: worst rel diff [float 40 dps]', mp.nstr(worst, 3))
# (b)
W = [S['W0'], S['W1'], S['W2']]; U = [S['U0'], S['U1'], S['U2']]; H = [S['H0'], S['H1'], S['H2']]
TcX = sum(c * w for c, w in zip(Q['C'], W)); one = {S['X']: 1, S['X1']: 0, S['X2']: 0}
w1 = 0; w2 = 0
eps = sp.Symbol('eps')
for _ in range(5):
    pt = point(); a = num(TcX.subs(one), pt); b = num(P['Tc'], pt); w1 = max(w1, abs(a - b) / (1 + abs(b)))
    # second directional derivative by mpmath differentiation of the Lean-side object
    f = sp.lambdify(eps, TcX.subs(one).subs({U[i]: pt[U[i]] + eps * pt[H[i]] for i in range(3)}).subs({k_: v for k_, v in pt.items() if k_ not in U}), 'mpmath')
    d2 = mp.diff(f, 0, 2); t2 = num(P['T2'], pt); w2 = max(w2, abs(d2 - t2) / (1 + abs(t2)))
    assert mp.isfinite(d2) and mp.isfinite(t2) and mp.isfinite(a) and t2 != 0 and b != 0
    print('     sample: Tc', mp.nstr(b, 12), ' d2', mp.nstr(d2, 25), ' T2', mp.nstr(t2, 25))
print('(b) X=1: sum C_l W_l vs nlin_E0.pkl Tc [float]', mp.nstr(w1, 3), ';  d^2/de^2 Tc(U+eH)[W] vs pkl T2 [float, mp.diff]', mp.nstr(w2, 3))
d3 = sp.diff(P['T2'], S['U2'], 3); print('    d^3 T2/dU2^3 == 0 [exact]:', d3 == 0 or sp.simplify(d3) == 0)
trilin = all(sp.diff(P['T2'], h, h2, h3) == 0 for h in H for h2 in H for h3 in H) and all(sp.diff(P['T2'], w, w_) == 0 for w in W for w_ in W)
print('    T2 quadratic in H and linear in W [exact]:', trilin)
# (c)
sys.path.insert(0, '/home/claude/s1spec/writeup/lean_wp/R_WP20S2/tools')
cs = sp.symbols('c0:6'); Ps = sp.symbols('P1:6'); k_, m_, p_, q_ = sp.symbols('k m p q')
_rules = {**{cs[i]: cs[i + 1] for i in range(5)}, **{Ps[i]: Ps[i + 1] for i in range(4)}, k_: m_, m_: p_ / 4, p_: -k_ * q_, q_: 1 + k_ * p_}
def Dsym(e): return sp.expand(sum(sp.diff(e, v) * r for v, r in _rules.items() if e.has(v)))
def Dw(e): return sp.expand(Dsym(e) - Ps[0] * e)
c0, c1, c2, c3, c4 = cs[:5]; g1, g2, g3, g4 = c0 * c1, c0 * c2, c0 * c3, c0 * c4; a5 = 5
A = sp.expand(-2 * Dw(Dw(Dw(g1))) + 3 * Dw(Dw(g2)) - 2 * Dw(g3) + g4 - Dw(k_**2 * g1) + c0 * (k_**2 * c2 + (a5 * k_ * m_ + q_ / 4) * c1))
Bc = sp.expand(6 * Dw(g1) - 6 * g2)
coef = [c4 + k_**2 * c2 + (a5 * k_ * m_ + q_ / 4) * c1, 4 * c3 + 2 * k_**2 * c1, 6 * c2, 4 * c1]
okc = True
for nm, ref in [('comA', A), ('comB', Bc)] + [(f'comCoef{j}', coef[j]) for j in range(4)]:
    syms, e = lean_expr(nm); e = e.subs({s: sp.Symbol(str(s)) for s in syms})
    z = sp.expand(e - ref); okc = okc and z == 0
    if z != 0: print('   MISMATCH', nm, z)
print('(c) Lean comA, comB, comCoef0..3 == coup_common AB_poly(5), coef_poly(5) (re-derived here) [exact]:', okc)
# independent derivation of the commutator: [L,chi]g = L(chi g) - chi L g = -sum coef_j g^(j) ?
g = sp.symbols('g0:5')
r2 = {**_rules, **{g[i]: g[i + 1] for i in range(4)}}
def D2(e): return sp.expand(sum(sp.diff(e, v) * r for v, r in r2.items() if e.has(v)))
def Lop(f0):
    d = [f0]
    for _ in range(4): d.append(D2(d[-1]))
    return -d[4] - k_**2 * d[2] - (5 * k_ * m_ + q_ / 4) * d[1] + (sp.Rational(1, 4) - 3 * m_**2 - k_ * p_) * d[0]
comm = sp.expand(Lop(c0 * g[0]) - c0 * Lop(g[0]))
print('    [L,chi]g == -sum_j coef_j g^(j) [exact]:', sp.expand(comm + sum(coef[j] * g[j] for j in range(4))) == 0)
# (d) Garding
gs = open(SNAP + 'Gard.lean').read()
Xs = sp.Symbol('X'); phi = (1 + Xs**2) ** sp.Rational(2, 3) / 4
rules = {p_: -k_ * q_, q_: 1 + k_ * p_, k_: m_, m_: p_ / 4}
def D(e): return sp.diff(e, Xs) + sum(sp.diff(e, v) * r for v, r in rules.items())
a2, a1, a0 = -k_**2, -(5 * k_ * m_ + q_ / 4), sp.Rational(1, 4) - 3 * m_**2 - k_ * p_
c1t = 2 * D(a2) + a1; c0t = D(D(a2)) + 2 * D(a1) + a0; e1 = D(D(a1)) + 2 * D(a0); e0 = D(D(a0))
lean = dict(c1tR=-(9 * k_ * m_) - q_ / 4, c1tRp=-(9 * m_**2) - sp.Rational(5, 2) * k_ * p_ - sp.Rational(1, 4), c0tR=-(15 * m_**2) - sp.Rational(9, 2) * k_ * p_ - sp.Rational(1, 4),
            e1R=sp.Rational(7, 2) * k_**2 * q_ - 9 * m_ * p_, e0R=k_**3 * p_ + k_**2 + sp.Rational(9, 2) * k_ * m_ * q_ - sp.Rational(5, 8) * p_**2)
for txt in ['-(9 * S.k x * S.m x) - S.q x / 4', '-(9 * S.m x ^ 2) - 5 / 2 * S.k x * S.p x - 1 / 4', '-(15 * S.m x ^ 2) - 9 / 2 * S.k x * S.p x - 1 / 4',
            '7 / 2 * S.k x ^ 2 * S.q x - 9 * S.m x * S.p x', 'S.k x ^ 3 * S.p x + S.k x ^ 2 + 9 / 2 * S.k x * S.m x * S.q x - 5 / 8 * S.p x ^ 2']:
    assert txt in gs, txt
okd = all(sp.expand(x) == 0 for x in [lean['c1tR'] - c1t, lean['c1tRp'] - D(c1t), lean['c0tR'] - c0t, lean['e1R'] - e1, lean['e0R'] - e0])
print('(d) Gard.lean c1tR, c1tR\', c0tR, e1R, e0R == garding_cert.py (operator L, a1 = -(5km+q/4)) [exact]:', okd)
P1 = sp.diff(phi, Xs)
def rr2(f): return D(D(f)) - 2 * P1 * D(f) + (P1**2 - D(P1)) * f
def forms(c2_, c1_, c0_):
    A_ = 2 * (P1**2 - D(P1)) - c2_; r4 = rr2(P1**2 - D(P1)); V = c0_ - (D(c1_) - P1 * c1_) / 2 + rr2(c2_) / 2 - r4 / 2
    return -A_**2 / 2 - rr2(A_) / 2 - V
def mu1Form(P1, P2, P3, P4, a2, a2p, a2pp, a1, a1p, a0):
    h = P1**2 - P2; hp = 2 * P1 * P2 - P3; hpp = 2 * P2**2 + 2 * P1 * P3 - P4
    A_ = 2 * h - a2; Ap = 2 * hp - a2p; App = 2 * hpp - a2pp
    rrA = App - 2 * P1 * Ap + h * A_; rra2 = a2pp - 2 * P1 * a2p + h * a2; rrh = hpp - 2 * P1 * hp + h * h
    V = a0 - (a1p - P1 * a1) / 2 + rra2 / 2 - rrh / 2
    return -A_**2 / 2 - rrA / 2 - V
Pd = [sp.diff(phi, Xs, j) for j in range(1, 5)]
leanmu = mu1Form(*Pd, a2, -(2 * k_ * m_), -(2 * m_**2 + k_ * p_ / 2), lean['c1tR'], lean['c1tRp'], lean['c0tR'])
ref = forms(a2, c1t, c0t); wd = 0
for _ in range(6):
    pt = {Xs: sp.Rational(random.randint(0, 3400), 100), k_: sp.Rational(random.randint(-150, 150), 100), m_: sp.Rational(random.randint(-90, 90), 100),
          p_: sp.Rational(random.randint(-300, 300), 100), q_: sp.Rational(random.randint(-300, 3000), 100)}
    a = mp.mpf(sp.N(leanmu.subs(pt), 40)); b = mp.mpf(sp.N(ref.subs(pt), 40)); wd = max(wd, abs(a - b) / (1 + abs(b)))
print('    mu2R (K6.mu1Form with P_j = phi^(j), a2H, a2H\', a2H\'\', c1tR, c1tR\', c0tR) vs garding_cert forms(a2, c1t, c0t) [float 40 dps]:', mp.nstr(wd, 3))
# L1 version (EIS): a1 -> -(7km + q/4), a0 -> a0 + a1'
a1L1 = a1 + D(a2); a0L1 = a0 + D(a1)
print('    L_1 (v = w\'): a1 =', sp.expand(a1L1), ';  level-2 c1t for L_1 =', sp.expand(2 * D(a2) + a1L1), '(EIS.c1t = -11km - q/4);  c0t =', sp.expand(D(D(a2)) + 2 * D(a1L1) + a0L1))
