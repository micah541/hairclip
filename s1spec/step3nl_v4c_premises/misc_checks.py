"""[cert] Three smaller groups.
(1) Launch constants (LemmaU LaunchLink / NumUHair fields c2_*, c3_*): the TRUE suprema c2True a b, c3True a b of LemmaU/LaunchDefs.lean, by interval covers,
  without the two hand facts "monotone in y_c" and "W unimodal" of R_QH F-2.  Both are replaced by a two-line proof used below:
  1/W(s) = e^{-4(s + 3/10)} + 1 + e^{4(s - l - 3/10)}, l = ln(3/2), is convex with its only critical point where the exponents agree, s = l/2.  Hence on [s0, s1]
  sup W = W(clip(l/2, s0, s1)).
  c2: for y in a cell [u, v] and y_c in [a, b], s = ln(y/y_c) runs over [ln(u/b), ln(v/a)]; D and phi decrease (Lean DU_anti, phiU_anti): cell bound
     supW * D(ln u) phi(ln u) * v/28.  Cells of [28, 60] are bisected until the bound is <= literal.  So the domain [a,b] x [28,60] is covered, y_c included.
  c3: wSup(a, b, y_k, 1.5 y_k) = sup of W over [ln(y_k/b), ln(1.5 y_k/a)] (exact image of the rectangle), other factors at the exact y_k = 50 (3/2)^k.
(2) Cells/Table.lean lamtAbs = 0.2561532 (tag cites constants.py): 0.2561532 <= |slowLAMT| = 576805778605229/2^51, exact.
(3) NumEIT.hd_A0, hd_B0, hd_EA1 (existence of an integrable majorant): f = explicit step function on the boxes of c2_t3d_boxes.json.  Checked: the boxes ZA + ZB
  cover [16.25, 57] without gaps, values finite and >= 0; int W f^2 and int W f^2 PhiH are bounded by sums over the boxes with W <= W(left end), PhiH <= its upper
  sum; compared exactly with the Lean literals.  A step function with finitely many jumps times the continuous wW, PhiH is interval integrable.  That each box value
  bounds the coefficient on the box is the pinned c2_t3d stage (c4fun = Lean psi3C/h2C), with the end slivers of the V-1 stage."""
import sys; sys.path.insert(0, "/home/claude/s1spec/step3nl_v4c_premises")
from common import *
R = Rec(); info = {}
lean_has('Defs2Far.lean', 'def ell1 : ℝ := Real.log (3 / 2)', 'def WU (σ : ℝ) : ℝ := (Real.exp (-(4 * (σ + 3 / 10))) + 1 + Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹', 'def gU : ℝ := 361147',
         'def DU (s : ℝ) : ℝ := 1 + gU * Real.exp (-(4 * s))', 'def Kb : ℝ := 1 / 1000', 'def phiU (s : ℝ) : ℝ := Real.exp (Kb * Real.exp (-s))')
lean_has('LemmaU/LaunchDefs.lean', 'def c2Fun (yc y : ℝ) : ℝ := WU (Real.log (y / yc)) * DU (Real.log y) * phiU (Real.log y) * y / 28',
  "def c2True (a b : ℝ) : ℝ := sSup ((fun p : ℝ × ℝ => c2Fun p.1 p.2) '' (Icc a b ×ˢ Icc 28 60))", 'def yWk (k : ℕ) : ℝ := 50 * (3 / 2) ^ k',
  "def wSup (a b y0 y1 : ℝ) : ℝ := sSup ((fun p : ℝ × ℝ => WU (Real.log (p.2 / p.1))) '' (Icc a b ×ˢ Icc y0 y1))",
  'wSup a b (yWk k) (3 / 2 * yWk k) * (3 / 2 * yWk k / 28) * DU (Real.log (yWk k)) * phiU (Real.log (yWk k))', 'def c3True (a b : ℝ) : ℝ := ∑ k ∈ Finset.range 5, c3Term a b k')
ell = (arb(3) / 2).log(); t3 = arb(3) / 10
WU = lambda s: 1 / ((-(4 * (s + t3))).exp() + 1 + (4 * (s - ell - t3)).exp())
def supW(q0, q1):
    """>= sup of W(ln q) over q in [q0, q1] (Fractions)"""
    s0, s1 = A(q0).log(), A(q1).log(); c = ell / 2
    if s1 < c: return WU(s1)
    if s0 > c: return WU(s0)
    return WU(c)
DU = lambda y: 1 + 361147 / A(y) ** 4
phi = lambda y: (1 / (1000 * A(y))).exp()
S = open(f'{LEAN}/LemmaU/LaunchDefs.lean', encoding='utf-8').read(); N = open(f'{LEAN}/LemmaU/NumUHair.lean', encoding='utf-8').read(); LEANF.add(f'{LEAN}/LemmaU/NumUHair.lean')
fr = lambda s: Fr(s.replace(' ', ''))
cells = re.findall(r'c2True \(([\d /]+) : ℝ\) \(([\d /]+) : ℝ\) ≤ Q\.(c2_\w+) ∧ c3True \(([\d /]+) : ℝ\) \(([\d /]+) : ℝ\) ≤ Q\.(c3_\w+)', S); assert len(cells) == 18
prev = Fr(56); worst = {}
for a, b, n2, a_, b_, n3 in cells:
    a, b = fr(a), fr(b); assert (a, b) == (fr(a_), fr(b_)) and a == prev; prev = b
    L2, L3 = [Fr(re.search(r'\b%s : Q\.%s ≤ ([\d.e+-]+)' % (n, n), N)[1]) for n in (n2, n3)]
    st = [(Fr(28), Fr(60), 0)]; best = Fr(0); nc = 0; tot = Fr(0)
    while st:
        u, v, d = st.pop(); x = hi(supW(u / b, v / a) * DU(u) * phi(u) * A(v) / 28)
        if x > L2 and d < 50: m = (u + v) / 2; st += [(u, m, d + 1), (m, v, d + 1)]; continue
        best = max(best, x); nc += 1; tot += v - u
    assert tot == 32
    R.up('LaunchLink.' + n2, best, L2, f'y_c in [{a}, {b}], y in [28, 60], {nc} cells'); acc = arb(0)
    for k in range(5): y = 50 * Fr(3, 2) ** k; acc += supW(y / b, y * Fr(3, 2) / a) * A(y * Fr(3, 2) / 28) * DU(y) * phi(y)
    R.up('LaunchLink.' + n3, acc, L3, f'y_c in [{a}, {b}], five windows')
assert prev == 253
# (2)
lean_has('Cells/Table.lean', 'def lamtAbs : ℚ := 2.561532e-1'); lean_has('SDDef/Data.lean', 'def slowLAMT : ℝ := (-576805778605229 / 2251799813685248 : ℝ)')
R.down('Cells.lamtAbs', Fr(576805778605229, 2251799813685248), Fr('2.561532e-1'), '|slowLAMT|, exact rational')
# (3)
BX = f'{S1S}/step3nl_v4c/v4cert/out/c2_t3d_boxes.json'; V2 = f'{S1S}/step3nl_v4c/agent_int/v2'; sys.path.insert(0, V2); import int_common as IC
SLV = json.load(open(f'{S1S}/step3nl_v4c_sliver/out/run_A/sliver_summary.json')); assert SLV['all_needed_ok']
B = json.load(open(BX))['boxes']; bs = sorted(B['ZA_0.00025'] + B['ZB_0.00025'], key=lambda t: t['xa']); f0, f1 = Fr(65, 4), Fr(57)
assert Fr(bs[0]['xa']) <= f0 and all(Fr(p['xb']) >= Fr(q['xa']) and p['xa'] < q['xa'] for p, q in zip(bs, bs[1:])) and Fr(bs[-1]['xb']) >= 60
nb = [t for t in bs if Fr(t['xa']) < f1 and Fr(t['xb']) > f0]; assert Fr(nb[-1]['xb']) >= f1
HN = 1 / 64; ND = int((60 - 16.25) * 64); xs = [16.25 + i * HN for i in range(ND + 1)]; Ph = [arb(0)]
for i in range(ND): Ph.append(Ph[-1] + arb(HN) / IC.W_lo('2', xs[i + 1]))
def Phu(x): i = min(ND, max(0, math.ceil((x - 16.25) / HN - 1e-12))); i += (Fr(xs[i]) < Fr(x) and i < ND); return Ph[i]
E = open(f'{LEAN}/EIS/Const.lean', encoding='utf-8').read(); LEANF.add(f'{LEAN}/EIS/Const.lean')
for key in ('A0', 'B0', 'EA1'):
    h = H = arb(0)
    for t in nb:
        assert math.isfinite(t[key]) and t[key] >= 0; xa, xb = max(Fr(t['xa']), f0), min(Fr(t['xb']), f1)
        z = A(xb - xa) * IC.W_up('2', float(max(t['xa'], 16.25))) * arb(t[key]) ** 2; h += z; H += z * Phu(min(t['xb'], 57.0))
    for nm, v in (('h' + key, h), ('H' + key, H)):
        lit = Fr(re.search(r'\n\s*%s := ([\d.e+-]+)' % nm, E)[1]); R.up('NumEIT.hd_%s.%s' % (key, nm), v.sqrt(), lit, f'step majorant on {len(nb)} boxes covering [16.25, 57]')
info['hd_boxes'] = len(nb)
finish('misc_checks.json', R, [BX, f'{S1S}/step3nl_v4c/v4cert/out/c4_hardy.json', f'{S1S}/step3nl_v4c_sliver/out/run_A/sliver_summary.json'], dict(description=__doc__, info=info))
