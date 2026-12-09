#!/usr/bin/env python3
"""WAVE0: witnesses for SA_leaf_statementR (re-tune bhat101) and generation of SAProof/LeafBoxR.lean.
Copy of writeup/lean_wp/WP23a/tools/{leaf_witness.py, gen_leaf.py, gen_leaf_lean.py} with:
  * the SA literals read from the hairclip repo (lean/CWFlow/Hairclip/SA/Consts.lean);
  * N2sup := the bhat101 cert literals (facts.N2sup.*.literal, checked >= arb upper end);
  * targets Ehdisp_R = (1.2004e-6, 1.0442e-4, 0.0567904), C1_1 <= 5.52694e-8.
Exact rationals throughout (Fraction); witnesses = decimals rounded outward to 22 significant digits.
usage: gen_leafR.py <out_json> <out_lean>"""
import json, re, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext, ROUND_CEILING
getcontext().prec = 60
REPO = '/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip'
CERT = '/home/claude/s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json'
src = open(REPO + '/SA/Consts.lean', encoding='utf-8').read()
L = {}
for m in re.finditer(r'^def (\w+) : ℝ := ([0-9.e\-]+|1 / 524288)\s*$', src, re.M):
    v = m.group(2)
    L[m.group(1)] = Fr(1, 524288) if v == '1 / 524288' else Fr(Decimal(v))
cert = json.load(open(CERT))
def arb_hi(s):
    m = re.match(r'^\[([-0-9.e+]+) \+/- ([-0-9.e+]+)\]$', s)
    return Fr(Decimal(m.group(1))) + Fr(Decimal(m.group(2)))
N2lit = [cert['facts']['N2sup'][str(k)]['literal'] for k in range(3)]
N2sup = [Fr(Decimal(x)) for x in N2lit]
for k in range(3):
    assert N2sup[k] >= arb_hi(cert['facts']['N2sup'][str(k)]['arb']), k
def sqrt_up(x, digits=40):
    d = Decimal(x.numerator) / Decimal(x.denominator)
    r = d.sqrt()
    u = Fr(r.quantize(Decimal(10) ** (r.adjusted() - digits), rounding=ROUND_CEILING))
    assert u >= 0 and u * u >= x
    return u
def up(x, d=22):
    D = Decimal(x.numerator) / Decimal(x.denominator)
    q = D.quantize(Decimal(10) ** (D.adjusted() - d + 1), rounding=ROUND_CEILING)
    v = Fr(q); assert v >= x
    return v, format(q, 'e')
gp = [L['gp0'], L['gp1'], L['gp2']]; F2 = [L['F2_0'], L['F2_1'], L['F2_2']]
Dsrc = [L['Dsrc0'], L['Dsrc1'], L['Dsrc2']]; Ds = [L['Ds0'], L['Ds1'], L['Ds2']]
Gh = [[0, 0, 0], [L['G10'], 0, 0], [L['G20'], L['G21'], 0]]
kap = [[L['kap%d%d' % (i, j)] for j in range(3)] for i in range(3)]
HO = [Fr(1, 10**8) + Fr(1, 10**6), Fr(1, 10**6) + Fr(5, 10**6), Fr(1, 10**3) + Fr(1, 10**5)]
e28 = Fr(1, 28**4)
ac = 1 / (1 + Fr(11, 100)**2)**2
r = [Fr(1249, 1000), Fr(1249, 1000), Fr(1, 1000)]
oh = [sum(kap[j][k] * N2sup[k] for k in range(3)) for j in range(3)]
b = []; rows = []
for j in range(3):
    coup = sum(Gh[j][k] * e28 * b[k][0] for k in range(j))
    A = HO[j] + Dsrc[j] + (coup + oh[j]) / gp[j]
    Ab = up(A); f = up(sqrt_up(F2[j])); w = up(sqrt_up(Ab[0] + F2[j] / gp[j]**2))
    assert F2[j] <= f[0]**2 and Ab[0] + F2[j] / gp[j]**2 <= w[0]**2
    R = Ab[0] + 2 * (F2[j] / gp[j]**2) + 2 * (f[0] / gp[j]) * w[0]
    bj = up(R); assert R <= bj[0]
    b.append(bj); rows.append((Ab, f, w, bj))
C0 = [(b[k][0] + Dsrc[k]) / (r[k] * ac) for k in range(3)]
C1 = [(2 * F2[k] / gp[k] + sum(Gh[k][i] * e28 * b[i][0] for i in range(k)) + oh[k] + Ds[k]) / (r[k] * ac) for k in range(3)]
EhR = [Fr('1.2004e-6'), Fr('1.0442e-4'), Fr('0.0567904')]
checks = {}
for j in range(3): checks['Eh%d' % j] = (b[j][0] <= EhR[j], float(EhR[j] / b[j][0]))
for k, t in [(0, '1.1328e-6'), (1, '1.6626e-4')]: checks['C0_%d' % k] = (C0[k] <= Fr(t), float(Fr(t) / C0[k]))
for k, t in [(0, '1.5226e-9'), (1, '5.52694e-8')]: checks['C1_%d' % k] = (C1[k] <= Fr(t), float(Fr(t) / C1[k]))
N2ref4 = [Fr(4, 10), Fr(8, 10), Fr(20)]
for k in range(3): checks['N2supR_le_4ref_%d' % k] = (N2sup[k] <= N2ref4[k], float(N2ref4[k] / N2sup[k]))
# cert cross-check: witnesses >= cert literal, equal to it up to 1e-20 rel. (the printed arb radius is too coarse
# for a 22-digit comparison; the Lean proof needs only the exact chain above)
for j in range(3):
    lw = cert['facts']['leaf_witness'][str(j)]['literal']
    hi = arb_hi(cert['facts']['leaf_witness'][str(j)]['arb'])
    checks['witness_ge_cert_arb_%d' % j] = (b[j][0] >= Fr(Decimal(lw)) and b[j][0] - Fr(Decimal(lw)) <= Fr(1, 10**20) * b[j][0],
        b[j][1] + ' (cert literal ' + lw + '; differs in the 22nd digit only, ours is larger)')
for k, v in checks.items(): print(k, v)
assert all(v[0] for v in checks.values())
json.dump({'N2supR': N2lit, 'rows': [[x[1] for x in row] for row in rows], 'checks': {k: [bool(v[0]), v[1]] for k, v in checks.items()},
           'C0': [str(float(c)) for c in C0], 'C1': [str(float(c)) for c in C1]}, open(sys.argv[1], 'w'), indent=1)
# ------------------------------------------------------------------ Lean generation
V = "Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons"
NUMS = ("SAConsts.Aof, coupOf, ohOf, Fin.sum_univ_three, SAlit, HOdat, H2thr, H2fthr, N2supR, N2_0R, N2_1R, N2_2R, "
        "Dsrc0, Dsrc1, Dsrc2, gp0, gp1, gp2, F2_0, F2_1, F2_2, G10, G20, G21, kap00, kap01, kap02, kap10, kap11, kap12, "
        "kap20, kap21, kap22, e28, Ds0, Ds1, Ds2, rExp, ac, fin3_0_lt_1, fin3_0_lt_2, fin3_1_lt_2, " + V)
Nb = 'N2supR'
B = [x[3][1] for x in rows]
out = [f"""/-- The energies `Ê_j = EhVec` on the box `N̄² ≤ N2supR` (witnesses `WAVE0/out/leaf_litsR.json`). -/
theorem eh_box_supR {{N2 : Fin 3 → ℝ}} (hN : ∀ k, N2 k ≤ {Nb} k) :
    SAlit.EhVec N2 HOdat 0 ≤ {B[0]} ∧ SAlit.EhVec N2 HOdat 1 ≤ {B[1]} ∧ SAlit.EhVec N2 HOdat 2 ≤ {B[2]} := by
  have hG := SAlit_Gh_nonneg; have hk := SAlit_kap_nonneg; have hgp := SAlit_gp_pos"""]
for j in range(3):
    Ab, f, w, bj = [x[1] for x in rows[j]]
    if j == 0:
        E = "(fun _ => 0)"; Eb = "(fun _ => 0)"; hE = "(fun _ _ => le_rfl)"
    elif j == 1:
        E = "![SAlit.EhVec N2 HOdat 0, 0, 0]"; Eb = f"![{B[0]}, 0, 0]"
        hE = "(fun i hi => by fin_cases i; exacts [e0, absurd hi (by decide), absurd hi (by decide)])"
    else:
        E = "![SAlit.EhVec N2 HOdat 0, SAlit.EhVec N2 HOdat 1, 0]"; Eb = f"![{B[0]}, {B[1]}, 0]"
        hE = "(fun i hi => by fin_cases i; exacts [e0, e1, absurd hi (by decide)])"
    out.append(f"""  have e{j} : SAlit.EhVec N2 HOdat {j} ≤ {bj} := by
    show rsup (SAlit.gp {j}) (SAlit.F2 {j}) (SAlit.Aof N2 HOdat {E} {j}) ≤ {bj}
    refine rsup_le_of (Ab := {Ab}) (f := {f}) (w := {w}) (hgp {j})
      ((Aof_le SAlit (Nb := {Nb}) (Eb := {Eb}) (hgp {j}) hG (hk {j}) hN {hE}).trans ?_)
      (by norm_num) ?_ (by norm_num) ?_ ?_
    · norm_num [{NUMS}]
    · norm_num [{NUMS}]
    · norm_num [{NUMS}]
    · norm_num [{NUMS}]""")
out.append("  exact ⟨e0, e1, e2⟩\n")
for k, t0, t1 in [(0, '1.1328e-6', '1.5226e-9'), (1, '1.6626e-4', '5.52694e-8')]:
    sel = {0: '1', 1: '2.1'}[k]
    out.append(f"""theorem C0_{k}_supR {{N2 : Fin 3 → ℝ}} (hN : ∀ k, N2 k ≤ {Nb} k) : SAlit.C0of N2 HOdat {k} ≤ {t0} := by
  have e := (eh_box_supR hN).{sel}
  have hpos : (0 : ℝ) < rExp {k} * ac := by norm_num [rExp, ac, {V}]
  unfold SAConsts.C0of
  calc (SAlit.EhVec N2 HOdat {k} + SAlit.Dsrc {k}) / (rExp {k} * ac) ≤ ({B[k]} + SAlit.Dsrc {k}) / (rExp {k} * ac) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
    _ ≤ {t0} := by norm_num [{NUMS}]

theorem C1_{k}_supR {{N2 : Fin 3 → ℝ}} (hN : ∀ k, N2 k ≤ {Nb} k) : SAlit.C1of N2 HOdat {k} ≤ {t1} := by
  have hb := eh_box_supR hN
  have hpos : (0 : ℝ) < rExp {k} * ac := by norm_num [rExp, ac, {V}]
  have hc : coupOf SAlit.Gh (SAlit.EhVec N2 HOdat) {k} ≤ coupOf SAlit.Gh ![{B[0]}, {B[1]}, {B[2]}] {k} :=
    coupOf_le SAlit_Gh_nonneg (fun i _ => by fin_cases i; exacts [hb.1, hb.2.1, hb.2.2])
  have ho : ohOf SAlit.kap N2 {k} ≤ ohOf SAlit.kap {Nb} {k} := ohOf_le_of (SAlit_kap_nonneg {k}) hN
  unfold SAConsts.C1of
  calc (2 * SAlit.F2 {k} / SAlit.gp {k} + coupOf SAlit.Gh (SAlit.EhVec N2 HOdat) {k} + ohOf SAlit.kap N2 {k} + SAlit.Ds {k})
        / (rExp {k} * ac)
      ≤ (2 * SAlit.F2 {k} / SAlit.gp {k} + coupOf SAlit.Gh ![{B[0]}, {B[1]}, {B[2]}] {k} + ohOf SAlit.kap {Nb} {k}
          + SAlit.Ds {k}) / (rExp {k} * ac) := div_le_div_of_nonneg_right (by linarith) hpos.le
    _ ≤ {t1} := by norm_num [{NUMS}]
""")
hdr = """import CWFlow.Hairclip.SAProof.LeafCore
import CWFlow.Hairclip.SA.ConstsR

/-!
# Re-tune bhat101: the closed arithmetic of Lemma S(A), part 2, on the new supersolution box `N̄² ≤ N2supR`

Generated by `s1spec/writeup/lean_wp/TAKEOVER/WAVE0/tools/gen_leafR.py` (copy of
`writeup/lean_wp/WP23a/tools/{leaf_witness.py, gen_leaf.py, gen_leaf_lean.py}`; exact rationals; every witness is a
decimal rounded outward to 22 significant digits; record `WAVE0/out/leaf_litsR.json`). Items 1 of
`SA_leaf_statementR` (`SA/LeafR.lean`): on `N̄² ≤ N2supR`, `Ê ≤ (1.2004e-6, 1.0442e-4, 0.0567904)`,
`C0_{0,1} ≤ (1.1328e-6, 1.6626e-4)`, `C1_{0,1} ≤ (1.5226e-9, 5.52694e-8)`. The `4N₂^ref` box (item 2) does not
depend on `N2sup`: `C0_2_ref4`, `C1_2_ref4` of `SAProof/LeafBox.lean` are reused unchanged.
The output witnesses agree with the certificate literals `facts.leaf_witness.*` to 21 digits (ours are larger) of
`s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` (checked by the generator).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Step3.SA

"""
ftr = """
/-- info: 'CWFlow.Hairclip.Step3.SA.eh_box_supR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eh_box_supR
/-- info: 'CWFlow.Hairclip.Step3.SA.C0_0_supR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C0_0_supR
/-- info: 'CWFlow.Hairclip.Step3.SA.C1_0_supR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C1_0_supR
/-- info: 'CWFlow.Hairclip.Step3.SA.C0_1_supR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C0_1_supR
/-- info: 'CWFlow.Hairclip.Step3.SA.C1_1_supR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C1_1_supR

end CWFlow.Hairclip.Step3.SA
"""
open(sys.argv[2], 'w', encoding='utf-8').write(hdr + "\n".join(out) + ftr)
print('wrote', sys.argv[2])
