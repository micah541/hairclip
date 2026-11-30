# LOG_D1 (fork D1: CutRampSpec2)
2026-11-28 start. No Lean file written, nothing compiled, no lean.exe started.

## Pre-check (exact rationals, done)
- tools/d1_comps.py -> out/d1_comps.json: chain ramp_rep.level_terms at j = 2 (pairs mode J, top pair mode IBP, no PM3-direct),
  Lean F1 literals (NumD1 orders 0-3 + NumD1L2 orders 4-6, ramp box (1/20, 9/10, 1/20), folds 1/50, 9/10): all 25 ramp_2 lists of
  NumD1L2Comps hold (true <= literal per (m,q) key), ALL OK. Tightest room 2.28e-15 (cls223a1/top223a1 key (1,0)); others 1.7e-14 .. 1.7e-13.
- tools/d1_expr.py -> out/d1_expr.json, out/d1_bd.json (sympy, exact): parsed PW2Q.cutQ2; with dK = -5K, d rho[m,q] = rho[m,q+1] + rho[m,q]:
  K*cutQ2 = E + d(Bd) identically, E = K(P02 z0z2 + P12 z1z2 + P22 z2^2 + P24 z2z4) (62 terms; linear forms per (pair, rho key) printed),
  Bd = G03 z0z2 + G13 z1z2 + G23 z2^2/2 + G33 z2z3 - G33' z2^2/2. One FTC replaces the 4 IBPs.
- Point term (Lemma P(i), hand + sympy forms): Bd(lo) = 0 (all BR m q (0) = 0); at y = 28 (t = 1, BR10 = BR20 = BR11 = 0):
  Bd(l28) = K a2_0 (BR30(1) - 2 BR21(1)) z2^2 = -K a2_0 J z2^2 <= 0 if BR30(1) = BR21(1) = J = 120/ln2^3 (to be confirmed in Lean by norm_num) and a2_0 >= amin > 0.
- (2,2,3) classes: merged z2^2-slot coefficients a1_2: +5/2 rho10, a2_3: -rho10 -> kappa = K rho10 (5/2 coefB(V0) - coefA1(V0)), vanishing at both ends;
  merged Lean bounds are tighter than the chain's (4+1.5 and 1+2).

## PAUSED (coordinator STOP, D3 finding outer_L2.py:100 missing 4**p; Micah to decide)
- Compiles: none. Lean files: none.
- Remaining plan: PW2CutBasis (rr m q s = BR m q (tin s), 5 derivative lemmas, endpoint values, ramp_basis rewrite), PW2CutFTC (HasDerivAt Bd2 = K cutQ2 - F,
  Bd2 = Bd + kappa z2^3/3), PW2CutPt (generated pointwise bound of F = E_rest - kappa' z2^3/3 vs the tables; Young topY / cls24 as PW1CutYoung),
  PW2Cut (cutRampSpec2_holds). Needs level-2 coefficient bounds for a0_3, a1_3, a2_3 and splits a1_2 = rest + coefB(V0) z3,
  a2_3 = rest + coefA1(V0) z3 on the ramp box (fork B; LOG_B.md not present at pause).

## RESUMED (2026-11-28T07:52:25-08:00)
- Coordinator: ROUTE_OUT2 option 1 approved; export now step3nl_v4c_d1export_L2c (NumD1L2Comps header cites d1_export_L2c 0d1b59a4).
- The 25 c_F2_ramp_2_* def lines are byte-identical to WP23b_R2/snap/NumD1L2Comps.lean (diff empty); d1_comps.py rerun: ALL OK, results identical (out/d1_comps_pre_L2c.json kept).
- LOG_B: no COEF READY yet -> coefficient-free parts first (PW2CutBasis, PW2CutFTC).
- PW2CutBasis.lean (generated, tools/d1_gen_basis.py) run d1c rc=0 sha edcfa170: rr, hasDerivAt_rr_{1_0,2_0,3_0,1_1,2_1}, rr_cont_*, **rr_one (BR10=BR20=BR11=0, BR21=BR30=120/ln³2 at ln 28)**, rr_zero, ramp_basis2; guards std. (d1a/d1b: rr_zero tactic + combinator parenthesisation fixes.)
- Pre-check tools/d1_ftc.py (sympy exact): K·cutQ2 = Fi + Bd2′ (Bd2 28 monomials, Fi 70), Bd2(l28) = −J K a2_0 z2², Bd2(lo) = 0.
- Pre-check tools/d1_pt.py (exact): merged pointwise route (slots P02, P12, P22′ with exact b(V)z3 / a′(V)z3 splits, P24, κ′/3) vs lists: ALL OK; tightest 3.68e-14 (z2² key (1,2) vs top2), z0/z1/z23/z24/top 5e-14..1.7e-13; z2² keys (1,0),(1,1),(2,0) ×1.48+, cubic ×2.08+.
- PW2CutNum run n2 rc=0 sha 7f5ce5b4 (23 numeric checks T ≤ lit per key by norm_num, slot-sum nonneg, Tz0..Tcub_le). n1: missing imports.
- PW2CutFTC f3 rc=0 sha 1277da82 (f1: placeholder; f2: Vk-continuity only on Ioo -> atoms coefB/coefA1(Vsl), V1 = derivWithin Vsl; Pi-apply simp).
- PW2CutPt p1 rc=0 sha d514345b (ramp2_pt, slot lemmas). PW2CutSplit s2 rc=0 sha 3ca59f85 (r12_bound, r23_bound; s1: `B.` namespace clash with BSData var).
- PW2Cut c3 rc=0 sha 347888dc (c1/c2: prof_young_eq rewrite, integrability lambdas, paren chain).

## READY (2026-11-28)
- **`CWFlow.Hairclip.Step3.SA.D1.PW2.D1.cutRampSpec2_holds : PW2.CutRampSpec2`** (SAD1/PW2Cut.lean), axioms [propext, Classical.choice, Quot.sound] (#guard_msgs).
  No hypothesis beyond the spec's own (SAHypT, NumD1, NumD1L2); statement files untouched.
- Files (all new, snap/D1/ + SHA256SUMS): PW2CutBasis (edcfa170), PW2CutNum (7f5ce5b4, generated), PW2CutFTC (1277da82, generated),
  PW2CutPt (d514345b, generated), PW2CutSplit (3ca59f85), PW2Cut (347888dc); 1386 lines, 21 guards; generators tools/d1_gen_{basis,ftc,pt}.py.
- Route: one FTC (Bd2) for the IBPs of pairs (0,3), (1,3) (once), (2,3) (−½c′z₂²), top pair (route IBP) and the (2,2,3) classes
  (exact top-jet splits); **Lemma P(i) in Lean**: rr_one (BR10=BR20=BR11=0, BR21=BR30=120/ln³2 at ln 28) ⇒ Bd2(ln28) = −εω(28)A₂(28)(120/ln³2)z₂(28)² ≤ 0
  (Bd2_l28_nonpos, A₂ = 𝔞(V) > 0); Bd2(ln14) = 0. Merged Lean coefficients ≤ chain sums.
- Tightest rooms (exact, tools/d1_pt.py, = norm_num lemmas n_*): 3.68e-14 (z₂² key (1,2) vs top2), others 5e-14..1.7e-13; z₂² keys (1,0),(1,1),(2,0) ≥ ×1.48;
  cubic vs Kcls ≥ ×2.08; Young usage (δ_top + δ₂₄) a_min = 0.3255 a_min (statement's). Chain-list check d1_comps.py: 25/25 lists OK (tightest 2.28e-15).
- Checks: int_lint 0, int_plus_lint 0, token scan 0, heavy=[] (≤ 2971 MB closure), numerics_table --strict SAD1 149 OK / 0 FAIL (no new @cert tags; literals = NumD1L2/PW0 ones).
  No committed file modified (git status: only untracked). No lean.exe of mine left.
- Findings: none against the chain (merged route has more room than ramp_rep's term-by-term sums; the chain's A_REPAIR "c, c′ vanish at t = 1" remark is false for the top pair,
  as SA:241 already says; the net point term is −g_c z₂(28)² exactly, g_c = εω𝔞·120/ln³2).
- Open: none for CutRampSpec2. Not reviewed; per-file compiles only (no lake build/aggregator).
