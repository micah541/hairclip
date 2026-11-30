# LOG_D3 (fork D3: CutOutSpec2)
2026-11-28T00:54:54-08:00 start
- Read outer_L2.py (chain), l2tree.py §4 (export outer tree), NumD1L2 outer fields/comps, PW1Out/PW1OutPt, PW1Cut (level-1 IBP uses K0' : DR_{q+1} − 4 DR_q).
- tools/d3_probe4p.py (arb, chain At at O): merged class comps of outer_L2.level_classes(2) as coded = the NumD1L2Comps
  c_F4_outer_2_* literals (all 8 classes, to 13 digits). **With the ε-derivative factor 4**p in the Leibniz expansion** (as
  ramp_rep.level_terms has, `c0 = A(v*mult*4**p*co)`; outer_L2.py:126 has `c0 = A(v*mult*co)`) the IBP'd classes grow:
  (0,2) (1,0) 90.75→125.03; (1,2) (1,0) 563.8→890.5; (2,2) (1,0) 717.0→1164.6, (2,0) 131.7→186.0, (3,0) 2.04→5.04, ...;
  (2,2,2) (1,0) 144.6→171.8; (2,3) (1,0) 42.8→48.3. (2,4), (2,2,3) unchanged (d = 0 / p = 0 only).
  Reason: cQ2 = εω·cutQ2 with ε = e^{−4s}, D[m,q] = (d/ds − 1)^q rem_m (ω absorbed); d/ds(εω rem A) = εω[(D_{q+1} − 4D_q)A + D_q A′].
  outer_L2 accounts for it in T5/T6/T7 (KAP = 5, "+4 D[m,q]") but not in level_classes (routes T4, P(i) top pair, P(i) (2,3)).
- tools/d3_est4p.py (estimate, NOT a certificate; chain outer_L2.main rerun, only --out into D1_L2/out/): as coded reproduces
  the tree kappa nodes exactly (6.2311586485e-9, 3.9144813510e-8, 1.2415080940e-5); with 4**p: 6.7221817708e-9, 4.2237458652e-8,
  1.2446353392e-5 = SAlit kap20/21/22 × 1.0788 / 1.0790 / 1.0025 (pad 1e-9). logs/d3_est_{asis,patched}.log, out/d3_est_outer_*.json.
- Consequence: the NumOuter2 class fields (functions built on the coded comps) do not majorise the true IBP'd outer weights;
  CutOutSpec2 with k_i that M can fit under SAlit kap2i is not provable on the chain route; no route can absorb +7.9% in k0, k1.
  **STOP** per rules (no Lean written; nothing weakened; no number invented).
- Point term at ln 350 (R_L2S R-6) checked [sympy exact, tools/d3_pointterm.py, logs/d3_pointterm.log]: net lower-endpoint
  term of the (3,3) and (2,3) IBPs = −120·εω(350)·A₂(350)/ln2³·z₂(350)² ≤ 0 (c(350) = 0; |coef| 1.92e-9 per A₂z₂², matches
  D1EXPORT_L2 §4.2 3.84e-9/1.92e-9 parts); all boundary terms vanish at ln 700. Sign holds since A₂ ≥ a_O > 0.
## STOP (no READY)

## RESUMED (2026-11-28, coordinator: Micah approved ROUTE_OUT2 option 1; export L2c 0d1b59a4, 68 fields incl. T5comb)
Plan: flux identity on [ln350, ln700]: K0·cutQ2 = G + F′ with F = c03 z0z2 + c13 z1z2 + ½c23 z2² + c33 z2z3 − ½c33′ z2²
(c_ab = coefficient of z_a z_b, derivatives in the BO basis: BO[m,q]′ = BO[m,q+1] + BO[m,q], K0′ = −5K0); F(ln700) = 0,
F(ln350) = +120 K0 A2 z2²/ln2³ ≥ 0 (point term). G bounded pointwise into classes (T2 (0,2),(1,2),(2,2); T3 (2,4); env (2,2,2),
(2,3); T7 κ_a, κ_b exact top jets); then T6, T7, AM-GM + T5comb. Pre-check tools/d3_gen.py (sympy exact).
- tools/d3_gen.py (sympy exact, Lean jet-bound forms at the O box): identity K·cutQ2 = G + F′ OK; true class coefficients with 4^p
  (correct ε derivative) vs NumD1L2Comps (L2c) literals: ALL OK, min room 2.50e-14 rel; κ coefficients a1: −1·ρ₁₀, b0: +5/2·ρ₁₀;
  CutOutSpec2 constants (L2c literals, addendum μ/δ, T5comb): k0 6.226823411952e-9, k1 3.911188671140e-8, k2 1.190776324362e-5,
  dl 0.2395231476647 (k2 + Ỹ_O·supRho + ofoot = 1.22138e-5 = addendum κ22; dl + 1/100 = addendum reserve 0.24952) — out/d3_gen.json.
- tools/d3_ftc.py: Fi/Bd2 (κ z2³/3 folded into the flux, as fork D1), Bd2(ln700) = 0, Bd2(ln350) = +120 K a20 z2²/L³ [sympy].
- SAD1/PW2OutBasis.lean (tools/d3_gen_basis.py, adapted from fork D1's generator): compile d3a rc=0.
- SAD1/PW2OutFTC.lean (tools/d3_gen_ftc.py): d3a/d3b rc=1 (Vk continuity only on Ioo → V atoms as zJ + Uk; Pi.mul_apply; Uk
  continuity), d3d rc=0: hasDerivAt_Bdo, cQ2_out_eq, Bdo_hi, Bdo_lo, **cQ2_out_le** (Lemma P(i) point term at ln 350 ≤ 0, A₂ ≥ 0).
- SAD1/PW2OutTools.lean (hand: hasDerivAt_mul_abs, flux_int, t6_int (T6), t5_int (T5), mono_bd, eo/th/th1 + derivatives):
  d3a/d3b rc=1 (Pi forms, x|x| derivative), d3c rc=0.
- SAD1/PW2OutPt.lean (tools/d3_gen_pt.py; 71 monomials after a12 = r12 + 𝔟(V)z3, a23 = r23 + 𝔞′(V)z3; jet constants rounded up to
  17 digits; exact pre-check of every class coefficient vs the L2c comps literals: ALL OK, min rel slack 2.50e-14): d3a/d3b rc=1
  (positivity on def constants → inlined literals; heartbeats in one big theorem → split fo_eq / fo_ch_0..5 / fo_rg / fo_fin / fo_pt),
  d3c rc=0: **fo_pt**.
- SAD1/PW2OutCst.lean (tools/d3_gen_cst.py; 27 O-box jet forms ≤ literals, norm_num): d3a rc=1 (PW0Num import), d3b rc=0.
- SAD1/PW2OutJets.lean (hand: split12, split23 (top-jet splits), lin1/2/3/5, jets_O): d3a/d3b rc=1 (`B.` vs variable B → `PW2.B.`), d3c rc=0.
- SAD1/PW2Out.lean (hand: constants k0 k1 k2 dl + field literals, young_div, Dd, **fo_le_D**): d3c..d3e rc=1, d3f rc=0.
- SAD1/PW2OutInt.lean (hand: int6, **cutOut2_at**, **cutOutSpec2_holds**; T6, (2,3)-chain AM-GM, T5): d3a..d3c rc=1, d3d rc=0.
- Checks: 8 files, 2179 lines, sha at end of each last compile = current; int_lint 0, int_plus_lint 0, token scan 0, heavy=[] (≤ 2982 MB);
  guards std; numerics_table --strict SAD1 149 OK / 0 FAIL (new files carry no @cert tags: field literals of NumD1L2 L2c and
  norm_num-proved jet literals). Snapshot snap/d3/ + SHA256SUMS. No lake build, no commit, no lean.exe left by this fork.

## READY
- **`PW2.D3.cutOutSpec2_holds : PW2.CutOutSpec2 k0 k1 k2 dl`** (SAD1/PW2OutInt.lean; axioms [propext, Classical.choice, Quot.sound]),
  hypotheses only SAHypT, NumD1, NumD1L2 (L2c fields: cls02/12/22 sup_w, cls24 w²/Θ, cls222 K, cls23 K, cls223a1/b0 K′, sup_e1,
  sup_e2_over_theta, T5comb; NumD1: fab, uprof.U_700; NumD1L2.fab (order 4)).
- Constants (namespace `CWFlow.Hairclip.Step3.SA.D1.PW2.D3`, SAD1/PW2Out.lean):
  k0 = s02·μ02/2 = 6.226823411952e-9; k1 = s12·μ12/2 = 3.911188671140e-8;
  k2 = c2a + Zo1·e1·Ke + CA·(μC/2·T5c + e2/(2μC)) = 1.190776324362e-5 (c2a = s02/(2μ02) + s12/(2μ12) + s22 + s24/(4δ24 a_O),
  Ke = K222 + Ka/3 + Kb/3, CA = K23 + 2·Zo1·Ke = 323767.787); dl = δ24 + CA·μC·δT5/2 = 0.2395231476647;
  μ02 = 131/20, μ12 = 463/100, δ24 = 423/10000, μC = 131/1000, δT5 = 93/10⁷, Zo1 = 583/500, a_O = 16/25. Exact values: out/d3_consts.json.
- For unit M: k0 ≤ kap20 (×0.999304), k1 ≤ kap21 (×0.999159); k2 + Ỹ_O·supRho + outer-foot `of`s ≤ kap22 (addendum total
  1.22137610129e-5 = ×0.98378 of SAlit); reserve dl + 1/100 (S33 foot) = 0.2495231 ≤ 1/4.
- Lemma P(i) point term at ln 350 proved in Lean (PW2OutFTC.cQ2_out_le): Bdo(ln350) = K0(350)A₂(350)z₂(350)²·120/ln³2 ≥ 0.
- Tightest rooms: class coefficients vs comps literals 2.50e-14 rel (jet constants rounded up to 17 digits, exact pre-check).
- Open: none for CutOutSpec2. Note (chain/text): outer_L2.py:100 4^p omission and T5 sum-of-sups (fixed by the addendum route).
