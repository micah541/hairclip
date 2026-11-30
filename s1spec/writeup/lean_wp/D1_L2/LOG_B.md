# LOG_B (fork B: PW2Coef, PW2Base, PW2Sum)
2026-11-28T01:04:45-08:00 start; pre-check first.
## Pre-check (tools/b_base.py -> out/b_consts.json): 112 checks, 0 fail
- Lean structured A-jet bounds (i<=2, r<=3) == chain weights_exact.build_At_sym, symbolic (U, M1 free), all 12 keys.
- baseQ2 merged coefficients |c_ir| <= chain sum_m co_(m,i,r), every pair; no other jets.
- Level-2 classification (exact Fractions, Lean F1 literals, orders 0-4): Lean YC0..3, U = amin/10 (one Young item P(3,4)),
  W2/W3/Ws == chain exactly, and == PW2W.W2X/W3X/WsX exactly (C, S, O). Float agreement with chain arb Reg.level <= 1e-12 rel.
  core YC = 3.01543762136551, 118.552128587544, 216.664632730994, 356.946228739258; seg 8.09904704375786, 137.491528462773,
  247.121029888482, 410.01670755133; O 73.9408833881389, 554.110222806396, 743.806774419756, 1355.72297496554 (exact in json).
- tools/b_jetforms.py: Lean forms of the r = 3 bound coefficients.
## PAUSED (2026-11-28T01:04:45-08:00, coordinator STOP: D3 finding outer_L2.py:100 4^p factor)
- SAD1/PW2Coef.lean written (sha 2454f1124937a74c54d7303431d7e286e4cac42ec9d834623905fd4e3410b461), NOT compiled (no compile was queued or run by fork B; no lean.exe of mine).
  Content: cA4/cB4 = iteratedDeriv 4 coefA/B (+ HasDerivAt, continuity), Wddd, Gq3, Gq2_hasDerivAt, iteratedDeriv_three_of,
  A2_jet3, A1_jet3, A0_jet3, Ab03/At03z2/z3, Ab13/At13z2/z3/z4/z22, Ab23/At23z2/z3, Gq3_bound, Sups4, coef_bounds2, sups4_C/S/O/R.
- No COEF READY line (not compiled). Remaining: compile PW2Coef (tools/compile.sh SAD1/PW2Coef.lean b1) and fix errors;
  PW2Base (CZ2 decomposition, base_pt2 by the pair/item table in out/b_consts.json, baseSpec2_C/S/O); PW2Sum (sumSpec2_holds).
- Outer-type omission question: B's objects use no integration by parts and no eps derivatives. The base form is Theta*baseQ2
  (X_m = (-1)^m Xi exactly; all cutoff/eps-omega parts are in cutQ2, out of B's scope); the At tables are s-jets of A_i only
  (profile jets U_k = p^k U, verified symbolically against build_At_sym). No 4^p-type factor can hide here.
## RESUMED (2026-11-28T07:52:12-08:00) coordinator: ROUTE_OUT2 option 1 approved; NumD1L2* regenerated from d1export_L2c (F1 unchanged)
- 2026-11-28T07:53:53-08:00 PW2Coef run b1 rc=1 (pow Pi-apply, congr_deriv metavariable, positivity on pExp), b2 rc=0, guards std.
COEF READY 7893cf94f6826cf73cd5b18d23e7ff13a8314485b783c80d4acdae23e41497f3
  import CWFlow.Hairclip.SAD1.PW2Coef; namespace CWFlow.Hairclip.Step3.SA.D1.PW2.B.
  coef_bounds2 (h : SAReg B τ') (hlt : B.τ₁ < τ') (hτ : τ ∈ Icc B.τ₁ τ') (hs : s ∈ Ioo lo hi) (hb : BoxAt B M0 M1 Z0 Z1 τ (exp s))
    (hU : |Usl B τ s| ≤ Um) (hUM0 : Um ≤ M0) (hUM1 : pExp*Um ≤ M1) (hM1 : 0 ≤ M1) (ha : PW0.SupsA M0 a) (hbb : PW0.SupsB M0 b)
    (h4 : Sups4 M0 a4 b4) : (PW1.coef_bounds1 conclusion: all r ≤ 2 incl. A1'') ∧ |aJ 0 3| ≤ Ab03 a b a4 b4 M1 Um + At03z2 a b M1 Um*|z2| + At03z3 a b Um*|z3|
    ∧ |aJ 1 3| ≤ Ab13 a b M1 Um + At13z2*|z2| + At13z3*|z3| + At13z4 b*|z4| + At13z22 b*|z2|^2 ∧ |aJ 2 3| ≤ Ab23 a M1 Um + At23z2 a M1*|z2| + At23z3 a*|z3|.
  Sups4 M0 a4 b4 := ∀ q, |q| ≤ M0 → |cA4 q| ≤ a4 ∧ |cB4 q| ≤ b4 (cA4 = iteratedDeriv 4 coefA); instances sups4_C/S/O/R (hF : NumD1L2.NumFabL2) with Fa4X/Fb4X.
  Also: A0_jet3/A1_jet3/A2_jet3 (aJ i 3 = explicit), Gq3, Gq2_hasDerivAt, Gq3_bound, iteratedDeriv_three_of, hasDerivAt_coefA3/B3, iteratedDeriv3_coefA/B.
## TAKEOVER (2026-11-28T08:56:31-08:00, new agent)
- PW2Base.lean b3 rc=0 at 08:05:35 (sha b369f27c..., current file identical; guards std, lints 0): baseSpec2_C/S/O compiled.
- Pre-check rerun tools/b_base.py on L2c-regenerated NumD1L2: 112 checks, FAILED: [], out/b_consts.json byte-identical to the 07:54 run.
- PW2Sum.lean (sha b1eaae9d..., written 08:01) not compiled yet -> compiling run t1.
- 2026-11-28T08:57:21-08:00 PW2Sum run t1 rc=0 (1 unused-simp-arg lint warning only), guard std, int_lint 0, int_plus_lint 0, token scan 0. Snapshot snap/B/ + SHA256SUMS.
## READY
B READY (namespace CWFlow.Hairclip.Step3.SA.D1.PW2.B; statements are the PW2Spec defs verbatim, unchanged)
- sumSpec2_holds : SumSpec2                                               (SAD1/PW2Sum.lean  b1eaae9d4fbb32f64a83298c58bc8463eddf60cee0f2703b64c8c9d9dfe34bda)
- baseSpec2_C : BaseSpec2 14 60 YC0C YC1C YC2C YC3C UC W2C W3C WsC        (SAD1/PW2Base.lean b369f27cd4eadceb6f2272e91d1165d09518e026cc72fb9862094b7121cf1ef4)
- baseSpec2_S : BaseSpec2 60 350 YC0S YC1S YC2S YC3S US W2S W3S WsS
- baseSpec2_O : BaseSpec2 350 700 YC0O YC1O YC2O YC3O UO W2O W3O WsO
- helper: SAD1/PW2Coef.lean 7893cf94f6826cf73cd5b18d23e7ff13a8314485b783c80d4acdae23e41497f3 (coef_bounds2, Sups4, sups4_C/S/O/R)
- constant defs (PW2Base): YC0X/YC1X = JX.YC0/YC1, YC2X = JX.YC2 Z0 Z1, YC3X = JX.YC3 Z0 Z1 (a_X/10), UX = a_X/10, JX = jt Fa/Fb/Fa4/Fb4 M1 Um
  (C: Z0 1/50, Z1 13/25, Um 1/20; S: 161/1000, 61/100, 2/25; O: 331/500, 583/500, 81/500). Exact values in out/b_consts.json; class weights
  JX.W2/W3/Ws = PW2W W2X/W3X/WsX exactly (wC/wS/wO). Pre-check 112/0 against L2c.
- open items: none for B. Compiled per file (lq.sh), not lake-built, not committed.
