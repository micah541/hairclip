"""[cert] Profile premises about the true S1: TipEncl, TipS, ArmEndS, ArmRampS, ArmCoreS, GS2Cells, GS2Sups, and NumModFF.agC/agS (which contains
the strip check of fe_strip_k and the exact recheck of ag_exact), against the Lean literals.

Object.  S1 is the CAPD-certified shrinker of step 1 (s1_tight).  Lean's parameter x = arclength from the tip; sigma = x + sigma_tip;
tau = 8 - sigma = TT - x, TT = 8 - sigma_tip.  CAPD rows (p, q, k, m, th)(tau) with d th/d tau = -k: hulls over [ta, tb] and centre
enclosures at tc, exact doubles.  Lean: p = <Gamma, iT>, q = <Gamma, T>, so Gamma = (q + i p) T and, with delta = theta(x) - theta_inf,
   rayY(Gamma) = q cos delta - p sin delta,  rayY(T) = cos delta,  rayH(T) = sin delta,  theta' = k.
 * sigma <= 13: prof_tight.txt (tau in [0, TT.hi]) and ext813_prof.txt (tau in [-5, 0]).  For x in [xa, xb] and every TT in the bracket,
   tau lies in [TT.lo - xb, TT.hi - xa]; the min/max of the row hulls meeting that interval (no gap between rows: asserted exactly) encloses
   the state.  No sampling: the hulls hold on whole tau-intervals.
 * sigma >= 13: step-1 tail theorem hstail.profile_bounds(s) = (kb, mb, pb, qs): |k|, |m|, |p|, |q - sigma| at sigma = s; all four are
   decreasing for s >= 8 (E' = mu = (s/4)^(1/3); (ln kb)' = -mu - 1/(3s), (ln mb)' = -mu, (ln pb)' = 1/(3s) - mu < 0; qs is a sum of
   products of decreasing functions), so the value at the lowest sigma of a range bounds the range.  |delta(s)| <= int_s^oo |k| <= kb(s)/mu(s)
   since kb = R (8/s)^(1/3) e^{-E}, E' = mu increasing.
psi3, h2: the C^4 functions c4fun.PSI, c4fun.H2 = SDDef.psi3C, h2C (the data of SDDef/Data.lean is compared with c4fun's, exactly).
x-cells of width 1/64 or less, closed, adjacent cells share end points; bisection when a cell bound exceeds the literal."""
import sys; sys.path.insert(0, "/home/claude/s1spec/step3nl_v4c_premises")
from common import *
import numpy as np, bisect
sys.path[:0] = [f'{S1S}/step3', f'{S1S}/step3nl_v4c/agent_int/v3']
import hstail as HT
import c4fun as C4
import lintail2 as LT
R = Rec(); info = {}
# ------------------------------------------------------------------ Lean statements (asserted verbatim up to comments/white space)
lean_has('SAD1/ChartTrue.lean', 'def tipLo : ℝ := 22490776505754 / 10 ^ 13', 'def tipHi : ℝ := 22490776515195 / 10 ^ 13',
         'def TipEncl (S : Shrinker) : Prop := tipLo ≤ -S.sigmaTip ∧ -S.sigmaTip ≤ tipHi')
lean_has('M1Tip.lean', 'turning_ge : (3.4321 : ℝ) ≤ |S.turning S.X0| X0_le : S.X0 ≤ 10.2491 X0_nonneg : 0 ≤ S.X0 k0_ge : (1.5398 : ℝ) ≤ S.k 0 D_le : S.D ≤ 2.5009')
lean_has('Glue/RegOpenField.lean', 'def ArmEndS (S : Shrinker) : Prop := 57 ≤ S.rayY (S.Γ 60) ∧ |S.rayH (S.T 60)| ≤ 1 / 10',
         'def ArmRampS (S : Shrinker) : Prop := (∀ x ∈ Icc (0 : ℝ) 15, S.rayY (S.Γ x) ≤ 13.25) ∧ ∀ x ∈ Icc (15 : ℝ) 60, 0.99 ≤ S.rayY (S.T x) ∧ |S.rayH (S.T x)| ≤ 0.1')
lean_has('Glue/TipRayCompare.lean', '''def ArmCoreS (S : Shrinker) : Prop := ∀ x ∈ Icc (28 : ℝ) 60, |S.k x| ≤ 1e-6 ∧ |deriv S.k x| ≤ 1e-6 ∧ |S.rayH (S.T x)| ≤ 1e-6 ∧
    |S.rayY (S.Γ x) - (x - yShift)| ≤ 1e-3''')
lean_has('Glue/GS2Boot.lean', 'def GS2Cells (S : Shrinker) (D : SlowData) : Prop := ∀ x ∈ Icc (0 : ℝ) 8, |S.k x| * (1e-4 + 2.5e-4 * |D.psi3 x| + (2.5e-4) ^ 2 * |D.h2 x|) ≤ 5.40e-4',
 '''def GS2Sups (S : Shrinker) (D : SlowData) : Prop := (∀ x ∈ Icc (8 : ℝ) 16.25, |S.k x| ≤ 5e-3 ∧ |D.psi3 x| ≤ 140 ∧ |D.h2 x| ≤ 430) ∧
  (∀ x ∈ Icc (16.25 : ℝ) 60, |S.k x| ≤ 1e-4 ∧ |D.psi3 x| ≤ 2400 ∧ |D.h2 x| ≤ 32100) ∧
  (∀ x ∈ Icc (0 : ℝ) 60, |deriv D.psi3 x| ≤ 83.4 ∧ |deriv D.h2 x| ≤ 1700)''')
lean_has('DefsEnergy.lean', 'def yShift : ℝ := 22490776515 / 10000000000')
lean_has('DefsCutoff.lean', 'def xChi0 : ℝ := 29 - S.sigmaTip', 'def xChi1 : ℝ := 32 - S.sigmaTip')
AGLT = '0.983055791092600994574013384408317506313323974609375'
lean_has('ModM/FFields.lean', f'def AGL : ℝ := {AGLT}', 'agC : ∀ x ∈ Icc (0 : ℝ) S.xChi0, |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + 0.01) ≤ 1 - AGL',
         'agS : ∀ x ∈ Icc S.xChi0 S.xChi1, |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + 0.02) ≤ 1 - AGL')
lean_has('Shrinker.lean', 'def p (x : ℝ) : ℝ := inner ℝ (S.Γ x) (S.nu x)', 'def q (x : ℝ) : ℝ := inner ℝ (S.Γ x) (S.T x)', 'def nu (x : ℝ) : ℂ := Complex.I * S.T x',
         'def rayY (z : ℂ) : ℝ := (conj S.rayDir * z).re', 'def rayH (z : ℂ) : ℝ := (conj S.rayDir * z).im', 'def X0 : ℝ := 8 - S.sigmaTip', 'def D : ℝ := ‖S.Γ 0‖',
         'def turning (X : ℝ) : ℝ := ∫ x in (0 : ℝ)..X, S.k x')
# ------------------------------------------------------------------ slow data: Lean Data.lean = c4fun data
def lean_data():
    f = 'SDDef/Data.lean'; LEANF.add(f'{LEAN}/{f}'); s = _strip_(open(f'{LEAN}/{f}', encoding='utf-8').read()); d = {}
    for m in re.finditer(r'def (\w+) : ℝ := \(?(-?\d+)(?: / (\d+))?(?: : ℝ)?\)?', s): d[m[1]] = Fr(int(m[2]), int(m[3] or 1))
    for n in ('psiCoefL', 'h2CoefL'):
        t = re.search(r'def %s : List \(List ℝ\) := \[(.*?)\]\s*\]' % n, s, re.S)[1] + ']'
        d[n] = [[Fr(int(a), int(b or 1)) for a, b in re.findall(r'\((-?\d+)(?: / (\d+))? : ℝ\)', r)] for r in re.findall(r'\[(.*?)\]', t)]
    return d
from common import _strip as _strip_
LD = lean_data()
from gen_hs3 import LAMT
assert LD['slowLAMT'] == Fr(LAMT)
for pre, Cf, lamf in (('psi', C4.PSI, 1), ('h2', C4.H2, 2)):
    M = Cf.M
    for nm, v in (('STIP', M.STIP), ('XC', M.XC), ('C1', M.C1), ('C2', M.C2)): assert LD[pre + nm] == q_of(v), (pre, nm)
    assert q_of(M.LAM) == lamf * Fr(LAMT)
    co = LD[pre + 'CoefL']; assert len(co) == 20 == len(M.PIECES)
    for e, P in enumerate(M.PIECES): assert co[e] == [q_of(c) for c in P.cfs[0]], (pre, e)
    br = [q_of(P.a) for P in M.PIECES] + [q_of(M.PIECES[-1].b)]
    assert all(q_of(M.PIECES[e].b) == br[e + 1] for e in range(20)) and br[0] == 0 and br[20] == 28
info['slow_data'] = 'SDDef/Data.lean = c4fun data (20 x 15 coefficients each, STIP, X, c_poly, c_dec, LAMT; break points contiguous on [0, 28]): exact equality'
# ------------------------------------------------------------------ S1 rows
PT, EX, BR = '/home/claude/s1_tight/prof/prof_tight.txt', '/home/claude/s1_tight/ext813/ext813_prof.txt', '/home/claude/s1_tight/curve_br2.txt'
def load(p):
    r = []; ended = False
    for l in open(p):
        if l.startswith('END'): ended = True; break
        assert not l.startswith('EXC'); r.append([float(t) for t in l.split()])
    assert ended; return r
T = load(EX); T.sort(); T += load(PT); T = np.array(T)            # ascending tau
assert T.shape[1] == 23 and (T[1:, 0] == T[:-1, 1]).all() and T[0, 0] == -5 and (T[:, 0] < T[:, 1]).all()          # contiguous, exact
assert (T[:, 13::2] <= T[:, 14::2]).all() and (T[:, 3:13:2] <= T[:, 4:13:2]).all() and np.isfinite(T).all()
ta, tb = T[:, 0].tolist(), T[:, 1].tolist()
b = open(BR).read().split('\n'); assert b[0].startswith('TIP ')
TTlo, TThi = map(float, b[0].split()[1:]); TIP = [tuple(map(float, l.split())) for l in b[1:5]]      # CAPD state (p, q, k, m) at q = 0
assert TThi == tb[-1] and T[-1, 0] < TTlo
iv = lambda a, c: arb(a).union(arb(c))
TT = iv(TTlo, TThi); STlo, SThi = 8 - Fr(TThi), 8 - Fr(TTlo)      # sigma_tip in [STlo, SThi]
def rows(xa, xb):
    """indices of the rows meeting every tau = TT - x, x in [xa, xb] (Fractions), sigma <= 13"""
    a, c = Fr(TTlo) - Fr(xb), Fr(TThi) - Fr(xa); assert a >= -5 and a <= c
    c = min(c, Fr(TThi)); a = min(a, c)                          # tau <= TT <= TT.hi for x >= 0
    i = bisect.bisect_right(ta, a) - 1; j = bisect.bisect_left(tb, c); return i, j
def hull(xa, xb, j):                                              # component j of (p, q, k, m, th): exact doubles lo, hi
    i, e = rows(xa, xb); return float(T[i:e + 1, 13 + 2 * j].min()), float(T[i:e + 1, 14 + 2 * j].max())
X13 = Fr(13) - SThi                                               # x <= X13 => sigma <= 13 for every sigma_tip
def supk(xa, xb):
    """Fraction >= sup |k| on [xa, xb]"""
    K = Fr(0); xa, xb = Fr(xa), Fr(xb); xs = min(xb, X13)
    if xa <= xs: l, h = hull(xa, xs, 2); K = max(K, Fr(abs(l)), Fr(abs(h)))
    if xb > X13: K = max(K, hi(HT.profile_bounds(A(max(xa, X13) + STlo))[0]))
    return K
mu = lambda s: (s / 4) ** (arb(1) / 3)
def tail(xa):
    """bounds for all x >= xa (sigma >= xa + STlo): |k|, |m|, |p|, |q - sigma|, |delta|"""
    s = A(Fr(xa) + STlo); assert s >= 8
    kb, mb, pb, qs = HT.profile_bounds(s); return [arb(v.upper()) for v in (kb, mb, pb, qs, kb / mu(s))]
# consistency of the two enclosures on 8 <= sigma <= 13 (each row's hull midpoint inside the tail bound; informative cross check of both sources)
def _chk():
    for r in T[T[:, 1] <= 0][::500]:
        kb, mb, pb, qs = HT.profile_bounds(arb(8) - arb(r[1])); g = r[13:23]
        assert arb(min(abs(g[4]), abs(g[5]))) <= kb and arb(min(abs(g[6]), abs(g[7]))) <= mb and arb(min(abs(g[0]), abs(g[1]))) <= pb
_chk()
# ------------------------------------------------------------------ TipEncl, TipS
R.down('TipEncl.lo', -SThi, Fr(22490776505754, 10 ** 13), '-sigma_tip = TT - 8, CAPD return-time bracket (curve_br2.txt, line TIP)')
R.up('TipEncl.hi', -STlo, Fr(22490776515195, 10 ** 13), 'same')
R.down('TT.lo', Fr(TTlo), Fr('10.2490776505754'), 'x of sigma = 8 (SAD1/TipCert.lean ttLo)'); R.up('TT.hi', Fr(TThi), Fr('10.2490776515195'), 'same (ttHi)')
lean_has('SAD1/TipCert.lean', '10.2490776505754', '10.2490776515195')
last = T[-1]; tc = arb(last[2]); D = TT - tc; c = [iv(last[3 + 2 * j], last[4 + 2 * j]) for j in range(5)]; h = [iv(last[13 + 2 * j], last[14 + 2 * j]) for j in range(5)]
assert last[0] <= TTlo and TThi <= last[1]
tip_row = [c[0] + h[2] * h[1] * D, c[1] + (-1 - h[2] * h[0]) * D, c[2] - h[3] * D, c[3] - h[0] / 4 * D, c[4] - h[2] * D]      # mean value form at tau = TT
for j in range(4): assert tip_row[j].overlaps(iv(*TIP[j])), j
Dd = iv(-TIP[0][1], -TIP[0][0])                                    # D = |Gamma(0)| = |p(0)| (q(0) = 0; Lean abs_p_zero)
R.up('TipS.X0_le', Fr(TThi), Fr('10.2491'), 'X0 = 8 - sigma_tip = TT'); R.down('TipS.X0_nonneg', Fr(TTlo), Fr(0), 'X0 = TT')
R.down('TipS.k0_ge', Fr(TIP[2][0]), Fr('1.5398'), 'k at x = 0 (CAPD state at the first return q = 0)')
R.up('TipS.D_le', Dd, Fr('2.5009'), 'D = |p(0)|')
R.down('TipS.turning_ge', abs(tip_row[4]), Fr('3.4321'), 'int_0^{X0} k dx = theta(sigma = 8) - theta(tip) = -th(TT), th(tau = 0) = 0 (row 0 checked below)')
r0 = T[np.searchsorted(T[:, 0], 0.0)]; assert r0[0] == 0.0
th0 = iv(r0[11], r0[12]) + iv(r0[17], r0[18]) * arb(r0[2]); assert th0.contains(0) and th0.rad() < 1e-11   # th normalised to 0 at tau = 0
R.rows['TipS.turning_ge']['raw'] = dn(lo(abs(tip_row[4]) - abs(th0))); assert lo(abs(tip_row[4]) - abs(th0)) >= Fr('3.4321')
info['tip_state'] = dict(TT=[TTlo, TThi], p=TIP[0], q=TIP[1], k=TIP[2], m=TIP[3])
# ------------------------------------------------------------------ ArmEndS, ArmRampS, ArmCoreS
def ray_from(xa, xb):
    """x in [xa, xb], sigma >= 8: (sup|sin delta|, inf cos delta, sup |rayY(Gamma) - sigma|)"""
    k_, m_, p_, q_, d_ = tail(xa); s1 = A(Fr(xb) + SThi); assert d_ < 1
    return d_, 1 - d_ * d_ / 2, q_ + (s1 + q_) * d_ * d_ / 2 + p_ * d_
d_, c_, e_ = ray_from(60, 60)
R.down('ArmEndS.rayY', A(60 + STlo) - e_, Fr(57), 'x = 60: rayY(Gamma) >= sigma - |q - sigma| - |q|(1 - cos delta) - |p sin delta|')
R.up('ArmEndS.rayH', d_, Fr(1, 10), 'x = 60: |sin delta| <= |delta|')
m = Fr(0); N = 15 * 64
for i in range(N):
    xa, xb = Fr(i, 64), Fr(i + 1, 64); p = hull(xa, xb, 0); q = hull(xa, xb, 1)
    P, Q = max(abs(p[0]), abs(p[1])), max(abs(q[0]), abs(q[1])); m = max(m, Fr(P) ** 2 + Fr(Q) ** 2)
R.up('ArmRampS.rayY_Gamma', A(m).sqrt(), Fr('13.25'), 'x in [0, 15] (960 closed cells, row hulls; sigma <= 12.76): rayY(Gamma) <= |Gamma| = (p^2 + q^2)^(1/2)')
d_, c_, e_ = ray_from(15, 60)
R.down('ArmRampS.rayY_T', c_, Fr('0.99'), 'x in [15, 60]: cos delta >= 1 - delta^2/2'); R.up('ArmRampS.rayH_T', d_, Fr('0.1'), 'x in [15, 60]')
k_, m_, p_, q_, dd = tail(28); d_, c_, e_ = ray_from(28, 60); X60 = 'x in [28, 60], tail bounds at sigma = 28 + sigma_tip.lo'
R.up('ArmCoreS.k', k_, Fr(1, 10 ** 6), X60); R.up('ArmCoreS.dk', m_, Fr(1, 10 ** 6), X60); R.up('ArmCoreS.rayH_T', d_, Fr(1, 10 ** 6), X60)
ys = Fr(22490776515, 10 ** 10); sh = max(abs(STlo + ys), abs(SThi + ys))
R.up('ArmCoreS.pos', e_ + A(sh), Fr(1, 1000), X60 + '; |rayY(Gamma) - sigma| + |sigma_tip + yShift|')
# ------------------------------------------------------------------ cells for psi3, h2, k
def slow(xa, xb, n):
    X = A(xa).union(A(xb)); xc = float((xa + xb) / 2); return C4.PSI.jets_any(X, xc, n), C4.H2.jets_any(X, xc, n)
def cover(f, a, b, w=Fr(1, 64), lit=None, depth=14):
    """max over a closed cover of [a, b] of the cell upper bounds f(cell) (tuple of Fractions); bisects cells above the literals"""
    a, b = Fr(a), Fr(b); n = math.ceil((b - a) / w); st = [(a + (b - a) * i / n, a + (b - a) * (i + 1) / n, 0) for i in range(n)]; best = None; nc = 0; tot = Fr(0)
    while st:
        u, v, d = st.pop(); r = f(u, v)
        if d < depth and any(x > l for x, l in zip(r, lit)): m_ = (u + v) / 2; st += [(u, m_, d + 1), (m_, v, d + 1)]; continue
        nc += 1; tot += v - u; best = r if best is None else tuple(map(max, best, r))
    assert tot == b - a; return best, nc
def fcell(eta, c1, c2):
    def f(u, v):
        ps, hh = slow(u, v, 1); return (hi(A(supk(u, v)) * (A(eta) + A(c1) * abs(ps[0]) + A(c2) * abs(hh[0]))),)
    return f
L = Fr('5.40e-4'); r, nc = cover(fcell(Fr('1e-4'), Fr('2.5e-4'), Fr('2.5e-4') ** 2), 0, 8, Fr(1, 256), (L,))
R.up('GS2Cells', r[0], L, f'x in [0, 8], {nc} closed cells')
W1 = Fr('16.25'); f3 = lambda u, v: (supk(u, v),) + tuple(hi(abs(j[0])) for j in slow(u, v, 1)); f1 = lambda u, v: tuple(hi(abs(j[1])) for j in slow(u, v, 2))
for nm, a, b_, lits in (('A', 8, W1, ('5e-3', 140, 430)), ('B', W1, 60, ('1e-4', 2400, 32100))):
    ls = tuple(Fr(x) for x in lits); r, nc = cover(f3, a, b_, lit=ls)
    for n_, v, l in zip(('k', 'psi3', 'h2'), r, ls): R.up(f'GS2Sups.{nm}.{n_}', v, l, f'x in [{float(Fr(a))}, {float(Fr(b_))}], {nc} closed cells')
ls = (Fr('83.4'), Fr(1700)); r, nc = cover(f1, 0, 60, lit=ls)
for n_, v, l in zip(('dpsi3', 'dh2'), r, ls): R.up(f'GS2Sups.C.{n_}', v, l, f'x in [0, 60], {nc} closed cells (even C^4 extension: derivative 0 at x = 0)')
AG = 1 - Fr(AGLT)
r, nc = cover(fcell(Fr(1, 100), Fr(1, 1000), Fr(1, 10 ** 6)), 0, 29 - STlo, Fr(1, 256), (AG,)); R.up('NumModFF.agC', r[0], AG, f'x in [0, 29 - sigma_tip.lo] (covers xChi0 for every sigma_tip), {nc} cells')
r, nc = cover(fcell(Fr(1, 50), Fr(1, 1000), Fr(1, 10 ** 6)), 29 - SThi, 32 - STlo, Fr(1, 64), (AG,)); R.up('NumModFF.agS', r[0], AG, f'x in [29 - sigma_tip.hi, 32 - sigma_tip.lo], {nc} cells (|w| box 0.02 on the strip: the content of fe_strip_k)')
finish('s1_arms.json', R, [PT, EX, BR, f'{S1S}/step3nl/psi3md2_14.json', f'{S1S}/step3nl/h2md_14.json'], dict(info=info, description=__doc__))
