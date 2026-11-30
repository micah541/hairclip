# WP-19 log (proofs of (P2′), U-1; bridges to EIReg / SAHypT)

Resumable. Files in repo `CWFlow/Hairclip/U1P/` (new files only). Compile: `./compile.sh U1P/<X>` (lq.sh 4000).

## 2026-11-28 17:15 PT start
- Read: PLAN_CORE_v2 WP-19 row + AT-core; WP19S report; RC3 (F-1 fixed, F-2, F-4, N-2, N-6); RC5 F-3; WP15b; RC2 E-1/E-2;
  U1_regularity_v44 l.118–205; Lean U1/*, Lift/*, K5JoinV2*, K5JoinOpen, EIS/Hyp (EIReg), SAD1/HypT (SAHypT), EI/SupsReg.
- Plan (priority order):
  1. U1P/Slow: SlowData5 local smoothness off breakpoints, bounds of 5th derivs, Lipschitz of 4th.
  2. U1P/Chart: chart along the path (frame_path_extend + chart_family), uniform tube, bump-extended chart
     `uC` smooth on `T ×ˢ univ` (resolves RC3 F-2 by the choice of the existential `uC`).
  3. U1P/U1Proof: `U1_statement` via a stronger `U1ConclX` (adds `Icc τ₁ τ′ ×ˢ univ ⊆ W`, `|k uC| < 1`).
  4. U1P/Bridge: `U1ConclX → EIReg (w τ)` for every τ, → SAHypT regularity fields.
  5. U1P/Graph: (GS°) openness (+ evenness); 6. ModA (parametric integrals, IFT not needed: explicit `𝒜`);
  7. ModB (maximal ODE solution); 8. ModC; 9. Bmod_closed (GS-4 limit argument) if time.

## 17:44 PT
- Compiled rc=0: U1P/Slow (pieces, jet bounds, Lipschitz-off-finite), U1P/Chart (PathChart, bump-extended uC smooth on T×ℝ),
  U1P/Slice (px/pt/pxk, Schwarz commutation), U1P/U1A (U1Hyp; fields path_smooth, mod_smooth, u_gsU, u_chart, |k uC|<1,
  w_cont, w_tau, w_d5, w_d5_cont, w_d5_bdd, w_lip, w_far), U1P/U1W (reflect_tipChart, u_even, w_eq, w_eq_x).
- Next: U1R (EIReg bridge + v fields), U1E (energy identities), U1Main (U1_statement).

## 17:58 PT — U-1 (a),(b) PROVED
- U1P/U1R (EIReg bridge for construction + v fields), U1P/U1E (A², V₀², V₂² via WP-17/WP-21c, ibp0), U1P/U1B (B² flux),
  U1P/U1Main: `U1X_holds : U1X_statement` (U1ConclX = U1Concl + W ⊇ [τ₁,τ′]×ℝ + |k uC|<1), `U1_holds : U1_statement`,
  `eiReg_of_U1ConclX`, `sa_u_smooth_of_U1Concl`, `sa_alpha_smooth_of_U1Concl`. All rc=0, guards clean.
- Next: Graph (OGS open, evenness, global 𝒰), ModA, ModB (maximal ODE), ModC, Bmod_closed.

## 18:15 PT — (P2′)(a) PROVED
- U1P/Graph: `local_GSo` (GS° persists near a GS° point under SymAbout, jointly smooth local chart), `OGS_open`, `gsU_even`.
- U1P/PInt: `contDiffOn_param_integral` (C^∞ parametric integrals, continuous weight).
- U1P/ModA: `modulation_a_holds : modulation_a_statement` (cMod smooth, OMod open, AMod smooth by Cramer, (c_j∘P)'=0).
- Next: ODE (maximal solution), ModB, ModC, Bmod_closed, global graphLemma.

## 18:24 PT — (P2′)(b), (c) PROVED
- U1P/ODE: generic `ode_unique`, `ode_local`, `ode_maximal` (EReal τ_m, one-sided at τ₁).
- U1P/ModB: `modulation_b_holds`. U1P/ModC: `modulation_c_holds` (Lipschitz log λ, Cauchy limit, ContSet.closed, ode_extend).
- Next: gsGap_open (generalize local_GSo thresholds), N-6 (SlowData6), N-2 lemma, aggregator; then Bmod_closed (GS-4), global graphLemma.

## 18:34 PT — gsGap, N-6, N-2, aggregator
- U1P/Graph2: `local_chart_thr` (thresholds A ≤ 1, B), `gsGap_open_holds : gsGap_open_statement`.
- U1P/Misc: `SlowData6` (+ f3_cont) and (P2′)(a,b,c) corollaries without the loose hypothesis (N-6); `mem_BmodSet_of`,
  `path_mem_BmodSet` (N-2).
- U1P/All: aggregator, 15 axiom guards, rc=0. int_lint 0 / int_plus_lint 0 in 18 files; token scan clean.
- Snapshot snap/ (SHA256SUMS). Next: Bmod_closed (GS-4 limit argument), global graphLemma.

## 18:42 PT — report written, stopping
- WP19_REPORT.md written. Remaining (not attempted in code): Bmod_closed_statement (GS-4 limit argument + continuity of
  ValidityBox/LamOf; route designed in the report), global part of graphLemma_statement (local charts not compared past ±60),
  U-1 (c)/(d) (not stated in WP-19-S). To resume: start from U1P/All.lean (imports everything), add U1P/Bmod*.lean.

## 18:41 PT — continuation (coordinator): Bmod_closed, U-1 (c),(d). Snapshot files frozen; new files only.
- GS4A.lean: chart_vec/chart_T, footF, rootIn, exists_lower_bound_deriv (helpers for GS-4).

## 19:25 PT — continuation done (Bmod_closed, glue)
- GS4A/B/C/D: chart_vec/chart_T, chart_near (window construction), gs_limit_curve (GS-4 for one curve), gs_limit_frame.
- BmodC: `Bmod_closed_holds : Bmod_closed_statement`; `Bmod_closed_zero` (𝔅_mod ∩ {c_j = 0}, review N-2).
- Glue: U1_along_modulation / U1_along_maximal (all U-1 path hypotheses discharged), maximal_noExt, BmodSet_alpha.
- All2 aggregator rc=0; lints 0/0 in 25 files; token scan clean. Snapshot snap2/ (7 files). U-1 (c),(d): not started.

## 19:45 PT — item 1 of the 3rd request (Join.lean, rc=0, snap3/)
- rhsV0_eq_pair0, rhsV2_eq_pair2 (any U1Concl; b_graph = −Ab), symAbout_of_conj (light link from cdf_symmetric's
  conclusion to SymAbout (Ioo 0 T) for the Lift γ, θtip = 0), HandOffObl + P1_mem_OMod (#print in raw_U1P_Join_2.log).
- Not done: A²/B² right sides vs E0/E2 lemmas; heavy one-line glue cdf_symmetric → symAbout_of_conj (HairclipGlue);
  U-1 (c), (d) and the ray-chart family (stopped: agent context budget).
