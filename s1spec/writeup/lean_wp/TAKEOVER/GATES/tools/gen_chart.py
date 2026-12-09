#!/usr/bin/env python3
"""Gate A0, part 1 (DESIGN1 sec. 2.2 A0): the chart identity C:lem:id (d), (e) for k <= 3 and k = 4 (shell), generated in the
EXACT Lean-atom form of DESIGN1 sec. 2.1 / A4, with term counts per stage, structure facts, and an exact identification with
the certified n1_chart / chart4_shell construction.

Lean atoms at one sigma (x = sigma + cs):   s = sigma, Y = Yc sigma, rY = S.rayY (S.T x), rH = S.rayH (S.T x),
  k_i = iteratedDeriv i S.k x (i <= 5), u = ub x, b_i = iteratedDeriv (i+1) ub x (i <= 5), iq = 1/Yc'(sigma).
Derivative rules (all are compiled Lean facts or chain rule):  s' = 1, Y' = Yp := al rY - b0 rH (al = 1 - k0 u), rY' = -k0 rH,
  rH' = k0 rY, k_i' = k_{i+1}, u' = b0, b_i' = b_{i+1}, iq' = -iq^2 Yp'.
  Fx = (al rH + b0 rY) iq;  Top G = Y iq G';  E_k := Top^k (Fx - U o Yc) = Top^k Fx - p^k U(Yc)   (U = cU alpha y^p).
Certified construction (n1_chart.py / chart4_shell.py, copied verbatim below): chi_k = (T^k - D^k) b + T^k Phi with T = (1 + eps) D,
  symbols (s, e0, d_0..d_6 = delta-jets, u0, b0..b5).  Identification map: rY = cos d0, rH = sin d0, k_i = d_{i+1}, Y = s + e0, u = u0.
  Claim (exact):  Top^k Fx - D^k b == chi_k  (so E_k = D^k (b - U(sigma)) + chi_k + p^k (U(sigma) - U(Y)) ).
  Test: both sides are rational functions of (tan(d0/4), s, e0, d_1..d_6, u0, b_0..b_5); compared EXACTLY at random rational points
  (Weierstrass substitution of sin, cos of d0 and d0/2), NPTS points per k, plus a symbolic cancel of the difference for k <= KSYM.
Outputs: GATES/out/gen_chart.json (counts, checks), GATES/out/chart_exprs.json (srepr of EA_k, EB_ki, EB422 in Lean atoms, the r-jet
operator coefficients, Fx-jets), GATES/out/chart_lean_E.txt (pretty Lean-ready text of the atomised stages)."""
import sys, os, json, random, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gcommon as G
import sympy as sp

T0 = time.time()
NPTS = int(os.environ.get('GEN_NPTS', '6')); KSYM = int(os.environ.get('GEN_KSYM', '2'))
CHK = {}
rss = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024


def ok(name, val):
    CHK[name] = bool(val); print('%-100s %s  (%.0fs, %d MB)' % (name, bool(val), time.time() - T0, rss()), flush=True); assert val, name


# ======================================================================= Lean-atom form
s, Y, rY, rH, u, iq = sp.symbols('s Y rY rH u iq')
K = sp.symbols('k0:6'); Bs = sp.symbols('b0:6')
al = 1 - K[0] * u
Yp = al * rY - Bs[0] * rH
RULE = {s: sp.Integer(1), Y: Yp, rY: -K[0] * rH, rH: K[0] * rY, u: Bs[0]}
for i in range(5):
    RULE[K[i]] = K[i + 1]; RULE[Bs[i]] = Bs[i + 1]


def Dsig(e):
    """total d/dsigma by the atom rules; iq' = -iq^2 D(Yp)"""
    out = sum((sp.diff(e, a) * r for a, r in RULE.items() if e.has(a)), sp.Integer(0))
    if e.has(iq):
        out += sp.diff(e, iq) * (-iq ** 2 * Dsig(Yp))
    return out


assert not Dsig(Yp).has(iq)
Fx = (al * rH + Bs[0] * rY) * iq
TopL = lambda F: sp.expand(Y * iq * Dsig(F))
E = [sp.expand(Fx)]
for k in range(1, 5):
    E.append(TopL(E[-1]))
    print('Top^%d Fx built: %d monomials (%.0fs, %d MB)' % (k, len(sp.Add.make_args(E[-1])), time.time() - T0, rss()), flush=True)
raw_counts = [len(sp.Add.make_args(e)) for e in E]
b2, b3, b4, b5 = Bs[2], Bs[3], Bs[4], Bs[5]
for k in range(5):
    e = E[k]; P = sp.Poly(e, b2, b3, b4, b5)
    degs = {m for m in P.monoms()}
    allowed = {(0, 0, 0, 0)} | ({(1, 0, 0, 0)} if k >= 2 else set()) | ({(0, 1, 0, 0)} if k >= 3 else set()) | ({(0, 0, 1, 0)} if k >= 4 else set()) | ({(2, 0, 0, 0)} if k == 4 else set())
    ok('Lean-form Top^%d Fx: monomials in (b2,b3,b4,b5) = %s, allowed %s' % (k, sorted(degs), sorted(allowed)), degs <= allowed)
# leading coefficient check for k >= 2 explicitly
for k in range(2, 5):
    lead = sp.expand(sp.diff(E[k], Bs[k]))
    if k == 4:
        lead = lead  # b4 enters linearly only
    ok('Top^%d Fx: d/db_%d = (Y iq)^%d * dFx/db0 = (Y iq)^%d (rY iq + N rH iq^2)  [= al iq^2 (Y iq)^%d on rY^2 + rH^2 = 1]' % (k, k, k, k, k),
       sp.expand(lead - (Y * iq) ** k * (rY * iq + (al * rH + Bs[0] * rY) * rH * iq ** 2)) == 0)
EA = {k: sp.expand(E[k].subs({b2: 0, b3: 0, b4: 0})) for k in range(5)}
EB = {(k, i): sp.expand(sp.diff(E[k], Bs[i]).subs({b2: 0, b3: 0, b4: 0})) for k in range(5) for i in (2, 3, 4) if E[k].has(Bs[i])}
EB422 = sp.expand(sp.diff(E[4], b2, 2) / 2)
ok('Lean form: E_k == EA_k + sum EB_ki b_i (+ EB422 b2^2 at k = 4), exactly', all(
    sp.expand(E[k] - EA[k] - sum((EB[(k, i)] * Bs[i] for i in (2, 3, 4) if (k, i) in EB), sp.Integer(0)) - (EB422 * b2 ** 2 if k == 4 else 0)) == 0 for k in range(5)))
ok('Lean form: EA, EB, EB422 free of b2, b3, b4, b5', all(not any(x.has(bb) for bb in (b2, b3, b4, b5)) for x in list(EA.values()) + list(EB.values()) + [EB422]))
ok('Lean form: no k5 and no b5 for k <= 4; no k4 for k <= 3', all(not E[k].has(b5) for k in range(5)) and all(not E[k].has(K[4]) for k in range(4)))

# ======================================================================= atomised stage structure
# Top^k G = sum_j c_kj(r, r', ...) G^(j), r = Y iq;  r-jets and Fx-jets are named atoms (Lean defs) -> stage lemmas are small.
x_ = sp.Symbol('x_'); rf = sp.Function('r')(x_); Gf = sp.Function('Gg')(x_)
op = Gf
ops = []
for k in range(1, 5):
    op = sp.expand(rf * sp.diff(op, x_)); ops.append(op)
Rj = sp.symbols('r0:4'); Gj = sp.symbols('G1:5')
def atomise(expr):
    for j in range(4, 0, -1):
        expr = expr.subs(sp.diff(Gf, x_, j), Gj[j - 1])
    for j in range(3, 0, -1):
        expr = expr.subs(sp.diff(rf, x_, j), Rj[j])
    return sp.expand(expr.subs(rf, Rj[0]))
opA = [atomise(o) for o in ops]
op_counts = [len(sp.Add.make_args(o)) for o in opA]
rjet = [sp.expand(Y * iq)]
for j in range(3):
    rjet.append(sp.expand(Dsig(rjet[-1])))
rjet_counts = [len(sp.Add.make_args(e)) for e in rjet]
fxj = [sp.expand(Fx)]
for j in range(4):
    fxj.append(sp.expand(Dsig(fxj[-1])))
fxj_counts = [len(sp.Add.make_args(e)) for e in fxj]
# finer: Fx = N iq, iq-jets via Yp-jets (Faa di Bruno), N-jets and Yp-jets as atoms
Nf = sp.expand(al * rH + Bs[0] * rY)
Nj = [Nf]; Pj = [sp.expand(Yp)]
for j in range(4):
    Nj.append(sp.expand(Dsig(Nj[-1]))); Pj.append(sp.expand(Dsig(Pj[-1])))
N_counts = [len(sp.Add.make_args(e)) for e in Nj]; P_counts = [len(sp.Add.make_args(e)) for e in Pj]
# iq^(m) in atoms iq, P1..P4:
Pa = sp.symbols('P1:5'); qf = sp.Function('q')(x_); pf = sp.Function('pp')(x_)
iqj_atom = []
qexpr = 1 / pf
for m in range(1, 5):
    qexpr = sp.diff(qexpr, x_)
    ex = qexpr
    for j in range(4, 0, -1):
        ex = ex.subs(sp.diff(pf, x_, j), Pa[j - 1])
    ex = sp.expand(ex.subs(pf, 1 / iq))
    iqj_atom.append(ex)
iqj_counts = [len(sp.Add.make_args(e)) for e in iqj_atom]
# check the atomised assembly reproduces E_k exactly
SUBP = {Pa[j]: Pj[j + 1] for j in range(4)}
iq_jets = [iq] + [sp.expand(e.subs(SUBP)) for e in iqj_atom]
ok('Faa di Bruno iq-jets (atoms iq, P_j = Yp^(j)) == direct d/dsigma iq-jets', all(
    sp.expand(iq_jets[m] - (lambda e: [e := sp.expand(Dsig(e)) for _ in range(m)][-1] if m else e)(iq)) == 0 for m in range(5)))
fx_from = [sp.expand(sum((sp.binomial(j, i) * Nj[i] * iq_jets[j - i] for i in range(j + 1)), sp.Integer(0))) for j in range(5)]
ok('Fx-jets == sum binom N^(i) iq^(j-i)  (j <= 4)', all(sp.expand(fx_from[j] - fxj[j]) == 0 for j in range(5)))
E_from = [fxj[0]] + [sp.expand(opA[k - 1].subs({**{Gj[j]: fxj[j + 1] for j in range(4)}, **{Rj[j]: rjet[j] for j in range(4)}})) for k in range(1, 5)]
ok('E_k == sum_j c_kj(r-jets) Fx^(j)  (k <= 4; the atomised stage form)', all(sp.expand(E_from[k] - E[k]) == 0 for k in range(5)))

# ======================================================================= certified construction (copied from chart4_shell.py, NMAX = 4)
ss = sp.Symbol('s', positive=True)
dlf = sp.Function('dl')(ss); uf = sp.Function('u')(ss); ef = sp.Function('e')(ss); Ef = sp.Function('E')(ss)
kf = dlf.diff(ss); bf = uf.diff(ss)
ETA = 2 * sp.sin(dlf / 2) ** 2 + bf * sp.sin(dlf) + uf * kf * sp.cos(dlf)
EPS = (ef / ss + ETA) / (1 - ETA)
NUM = (1 - kf * uf + bf ** 2) * sp.sin(dlf) + kf * uf * bf * sp.cos(dlf); DEN = (1 - kf * uf) * sp.cos(dlf) - bf * sp.sin(dlf); PHI = NUM / DEN
NJ = 7
DS = sp.symbols('d0:%d' % NJ); US = sp.symbols('u0 cb0 cb1 cb2 cb3 cb4 cb5'); E0 = sp.Symbol('e0')


def to_syms(ex, Kk):
    for i in range(Kk, -1, -1): ex = ex.subs(Ef.diff(ss, i) if i else Ef, EPS.diff(ss, i) if i else EPS)
    for n in range(NJ, 0, -1): ex = ex.subs(ef.diff(ss, n), -ETA.diff(ss, n - 1))
    for n in range(NJ - 1, -1, -1): ex = ex.subs(uf.diff(ss, n) if n else uf, US[n])
    for n in range(NJ - 1, -1, -1): ex = ex.subs(dlf.diff(ss, n) if n else dlf, DS[n])
    return ex.subs(ef, E0)


TopC = lambda F: (1 + Ef) * ss * F.diff(ss); DopC = lambda F: ss * F.diff(ss)
CHI = {}; Fb = bf; Fp = PHI; Db = bf
for kk in range(5):
    if kk: Fb, Fp, Db = TopC(Fb), TopC(Fp), DopC(Db)
    CHI[kk] = to_syms(sp.expand(Fb - Db), kk) + to_syms(Fp, kk)
print('certified chi_k rebuilt (%.0fs, %d MB)' % (time.time() - T0, rss()), flush=True)
ok('certified chi_k: no unresolved functions/derivatives', all(not CHI[k].atoms(sp.Derivative) for k in range(5)))

# ======================================================================= exact identification
STIR = {0: {}, 1: {1: 1}, 2: {1: 1, 2: 1}, 3: {1: 1, 2: 3, 3: 1}, 4: {1: 1, 2: 7, 3: 6, 4: 1}}
MAPL = {s: ss, Y: ss + E0, rY: sp.cos(DS[0]), rH: sp.sin(DS[0]), u: US[0], iq: 1 / ((1 - DS[1] * US[0]) * sp.cos(DS[0]) - US[1] * sp.sin(DS[0]))}
MAPL.update({K[i]: DS[i + 1] for i in range(6)}); MAPL.update({Bs[i]: US[i + 1] for i in range(6)})


def Dk_b(k):
    return US[1] if k == 0 else sum((c * ss ** m * US[m + 1] for m, c in STIR[k].items()), sp.Integer(0))


tq = sp.Symbol('tq')                       # tan(d0/4): sin(d0/2) = 2tq/(1+tq^2), cos(d0/2) = (1-tq^2)/(1+tq^2)
sh, ch = 2 * tq / (1 + tq ** 2), (1 - tq ** 2) / (1 + tq ** 2)
TRIG = {sp.sin(DS[0] / 2): sh, sp.cos(DS[0] / 2): ch, sp.sin(DS[0]): 2 * sh * ch, sp.cos(DS[0]): ch ** 2 - sh ** 2}


def weier(ex):
    ex = ex.subs(TRIG)
    bad = [f for f in ex.atoms(sp.sin, sp.cos)]
    assert not bad, bad
    return ex


rng = random.Random(20261208)
ident = {}
from fractions import Fraction as Fq
from sympy.printing.pycode import PythonCodePrinter


class FracPrinter(PythonCodePrinter):
    """prints rationals as Fraction(p, q) so the lambdified code is exact on Fraction inputs"""
    def _print_Rational(self, e): return 'Fraction(%d, %d)' % (e.p, e.q)
    _print_Half = _print_Rational


FRAC = lambda args, ex: sp.lambdify(args, ex, modules=[{'Fraction': Fq}], printer=FracPrinter({'fully_qualified_modules': False, 'inline': True,
                                                                                               'allow_unknown_functions': True, 'user_functions': {}}))
LEANARGS = [s, Y, rY, rH, u, iq] + list(K) + list(Bs)
CHIARGS = [ss, E0, tq] + list(DS[1:]) + list(US)
for k in range(5):
    fl = FRAC(LEANARGS, E[k])                                      # pure +, -, *, /, ** on Fractions: exact
    rhs_w = weier(CHI[k])
    assert not (rhs_w.free_symbols - set(CHIARGS)), rhs_w.free_symbols - set(CHIARGS)
    fr = FRAC(CHIARGS, rhs_w)
    good = 0
    for t in range(NPTS):
        sv = Fq(rng.randint(14000, 60000), 1000); e0v = Fq(rng.randint(-99, 99), 10 ** 4); tqv = Fq(rng.randint(-97, 97), rng.randint(500, 997))
        dv = [Fq(rng.randint(-97, 97), rng.randint(97, 997)) for _ in range(NJ - 1)]          # d_1..d_6
        uv = [Fq(rng.randint(-97, 97), rng.randint(97, 997)) for _ in range(NJ)]              # u0, b0..b5
        shv, chv = 2 * tqv / (1 + tqv ** 2), (1 - tqv ** 2) / (1 + tqv ** 2)
        rYv, rHv = chv ** 2 - shv ** 2, 2 * shv * chv                                        # cos d0, sin d0
        iqv = 1 / ((1 - dv[0] * uv[0]) * rYv - uv[1] * rHv)
        lv = fl(sv, sv + e0v, rYv, rHv, uv[0], iqv, *dv[:6], *uv[1:7]) - (uv[1] if k == 0 else sum(c * sv ** m * uv[m + 1] for m, c in STIR[k].items()))
        rv = fr(sv, e0v, tqv, *dv, *uv)
        assert isinstance(lv, Fq) and isinstance(rv, Fq), (type(lv), type(rv))
        good += (lv == rv)
    sym_ok = None
    if k <= KSYM:
        lhs = weier((E[k].subs(MAPL, simultaneous=True)) - Dk_b(k))
        sym_ok = sp.cancel(sp.together(lhs - rhs_w)) == 0
    ident[k] = dict(points=NPTS, points_equal=good, symbolic_cancel=sym_ok)
    ok('identification k=%d: Lean Top^k Fx - D^k b == certified chi_k at %d/%d exact rational points%s' % (
        k, good, NPTS, '' if sym_ok is None else ', symbolic cancel %s' % sym_ok), good == NPTS and sym_ok in (None, True))

# ======================================================================= chi split (C:lem:bd, D-form) in Lean atoms
# chi_k = Top^k Fx - D^k b + p^k (U(sigma) - U(Y)) ;  chi_k = A_k + B_k2 b2 + B_k3 b3 (k <= 3), b2 = (D^2 w' - D w')/s^2 + P'',
# b3 = (D^3 w' - 3 D^2 w' + 2 D w')/s^3 + P''', D w' = s w2:  beta_k2 = B_k2/s^2 - 3 B_k3/s^3, beta_k3 = B_k3/s^3,
# chiAdd_k = A_k + B_k2 P2 + B_k3 P3 + (2 B_k3/s^3 - B_k2/s^2) s w2 + p^k (Us - Uy).
pE, Us, Uy, P2, P3, w2 = sp.symbols('pE Us Uy P2 P3 w2')
CHIL = {k: sp.expand(E[k] - Dk_b(k).subs({ss: s, **{US[m + 1]: Bs[m] for m in range(5)}})) for k in range(4)}
AL_ = {k: sp.expand(CHIL[k].subs({b2: 0, b3: 0})) for k in range(4)}
BL2 = {k: sp.expand(sp.diff(CHIL[k], b2)) for k in range(4)}; BL3 = {k: sp.expand(sp.diff(CHIL[k], b3)) for k in range(4)}
ok('Lean chi_k (k <= 3) affine in (b2, b3); B_02 = B_03 = B_12 = B_13 = B_23 = 0', all(not BL2[k].has(b2) and not BL2[k].has(b3) and not BL3[k].has(b3) for k in range(4))
   and all(BL2[k] == 0 for k in (0, 1)) and all(BL3[k] == 0 for k in (0, 1, 2)))
beta22 = BL2[2] / s ** 2; beta32 = BL2[3] / s ** 2 - 3 * BL3[3] / s ** 3; beta33 = BL3[3] / s ** 3
chiAdd = {k: AL_[k] + BL2[k] * P2 + BL3[k] * P3 + (2 * BL3[k] / s ** 3 - BL2[k] / s ** 2) * s * w2 + pE ** k * (Us - Uy) for k in range(4)}
cnt = lambda e: len(sp.Add.make_args(sp.expand(e)))
counts = dict(raw_TopkFx=raw_counts, EA=[cnt(EA[k]) for k in range(5)], EB={'%d%d' % kk: cnt(v) for kk, v in EB.items()}, EB422=cnt(EB422),
              operator_c_kj_in_r_jets=op_counts, r_jets_in_atoms=rjet_counts, Fx_jets_in_atoms=fxj_counts, N_jets=N_counts, Yp_jets=P_counts,
              iq_jets_in_iq_P=iqj_counts, chiL_A=[cnt(AL_[k]) for k in range(4)], chiL_B2=[cnt(BL2[k]) for k in range(4)], chiL_B3=[cnt(BL3[k]) for k in range(4)])
# the largest generated object in the finest atomisation (N-jets, Yp-jets, iq-jets via P, operator coefficients):
finest_max = max(N_counts + P_counts + iqj_counts + op_counts + rjet_counts)
medium_max = max(fxj_counts + op_counts + rjet_counts)
print('COUNTS', json.dumps(counts))
ok('kill criterion: largest stage object in the finest atomisation = %d <= 400 monomials' % finest_max, finest_max <= 400)
# Lean size estimate for A4 (generated part): one def + one HasDerivAt lemma per atomised object, size ~ monomials * ~35 chars / 100 per line
chars = lambda e: len(str(e))
gen_objs = Nj + Pj + iqj_atom + opA + rjet
gen_chars = sum(chars(e) for e in gen_objs)
est = dict(objects=len(gen_objs), chars=gen_chars,
           gen_lines_defs=gen_chars // 90 + 2 * len(gen_objs),
           gen_lines_derivlemmas=4 * len(gen_objs) + gen_chars // 60,
           note='defs: expression text / 90 chars per line + header; HasDerivAt lemmas: statement + `by unfold; fun_prop`/`ring` proof per object; '
                'plus 5 assembly lemmas E_k = sum c_kj Fx^(j) (ring) and 4 Top-stage lemmas; hand part (cjet, Yc, Fx, Top, atom HasDerivAt from TipRayCompare, '
                'chiAdd/beta defs, chartIdC_of_charts, chart4_of_charts) per DESIGN1 600-900 lines')
chi_raw_chars = sum(chars(e) for e in list(AL_.values()) + list(BL2.values()) + list(BL3.values()))
est['raw_expanded_chars_E4'] = chars(E[4]); est['raw_expanded_chars_chiL'] = chi_raw_chars
print('A4 estimate', json.dumps(est))
# ------------------------------------------------------------------ write
EXPR = dict(atoms=['s', 'Y', 'rY', 'rH', 'u', 'iq'] + [str(q) for q in K] + [str(q) for q in Bs], rules={str(a): str(r) for a, r in RULE.items()} | {'iq': '-iq**2*D(Yp)'},
            Yp=sp.srepr(Yp), Fx=sp.srepr(Fx),
            EA={str(k): sp.srepr(v) for k, v in EA.items()}, EB={'%d%d' % kk: sp.srepr(v) for kk, v in EB.items()}, EB422=sp.srepr(EB422),
            op_c={str(k + 1): sp.srepr(v) for k, v in enumerate(opA)}, r_jets=[sp.srepr(v) for v in rjet], N_jets=[sp.srepr(v) for v in Nj],
            Yp_jets=[sp.srepr(v) for v in Pj], iq_jets_in_P=[sp.srepr(v) for v in iqj_atom],
            chiL_A={str(k): sp.srepr(v) for k, v in AL_.items()}, chiL_B2={str(k): sp.srepr(v) for k, v in BL2.items()}, chiL_B3={str(k): sp.srepr(v) for k, v in BL3.items()},
            beta22=sp.srepr(beta22), beta32=sp.srepr(beta32), beta33=sp.srepr(beta33), chiAdd={str(k): sp.srepr(v) for k, v in chiAdd.items()})
hE = G.dump('chart_exprs.json', EXPR)
with open(os.path.join(G.OUT, 'chart_lean_E.txt'), 'w') as f:
    f.write('-- generated by GATES/tools/gen_chart.py (gate A0); atomised stage objects in Lean atoms\n')
    for nm, lst in (('Njet', Nj), ('Ypjet', Pj), ('iqjet_P', iqj_atom), ('rjet', rjet)):
        for j, e in enumerate(lst):
            f.write('%s %d := %s\n' % (nm, j, sp.sstr(e)))
    for k, e in enumerate(opA):
        f.write('Top^%d G = %s\n' % (k + 1, sp.sstr(e)))
out = dict(stage='GATES A0 gen_chart', checks=CHK, identification=ident, counts=counts, finest_max=finest_max, medium_max=medium_max,
           A4_estimate=est, chart_exprs_sha256=hE,
           args=G.args_block([os.path.abspath(__file__), os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gcommon.py'),
                              '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/code/chart4_shell.py',
                              '/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/n1/n1_chart.py'], extra=dict(NPTS=NPTS, KSYM=KSYM, seed=20261208)))
out['timing'] = dict(runtime_s=round(time.time() - T0, 1), maxrss_MB=rss())
h = G.dump('gen_chart.json', out)
print('gen_chart.json sha', h, '(%.0fs, %d MB)' % (time.time() - T0, rss()))
