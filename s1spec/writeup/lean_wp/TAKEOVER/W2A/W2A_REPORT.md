# W2A report — A5/A6 chart units (U1, U2, U3, U4, U5, RB), Dec 8–9 2026

Spec `R_A5/DESIGN_A5.md`. Repo `/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/TipRay/`, new untracked files only,
no commits. Final sequential per-file recompile (`lq_hc.sh`, 1 thread, autoImplicit=false) in dependency order:
all rc=0 (`out/compile_seq_*.log`). Scan: no sorry/admit/axiom/native_decide/implemented_by/maxHeartbeats.
`#guard_msgs in #print axioms` = [propext, Classical.choice, Quot.sound] on every main theorem.

| file | unit | lines | sha256 |
|---|---|---|---|
| Split.lean | U1 | 434 | 42a79cacf13e25e52a1d9c0b3f70a948e9497ed0a874d31e7a31864145fddb69 |
| SDerJets.lean | U3 | 154 | 0ddc62e50f078ba36ff09028f7dfdc3be0c15b101ebc20984ebeb4ea3137dde5 |
| RampBoxDefs.lean | RB/U2 | 30 | 07321928a7cebf12febefdc0f094c87fde80ae99805e52709c23cb16ed43c31b |
| RampSupNum.lean | RB | 149 | 57c5b5e9517b18e2a023260d7ae7e144283bebb82534c167c5f1df54a8df7f47 |
| RampBoxFeed.lean | RB | 280 | 056556ba99fb1d1296da37e323eaecdf305ef588088f971dec8867c742d5a80f |
| ChartNum.lean | U2 | 157 | 25e245d6778acdee7e134fbc66e9d5de0cd635565c35a6419609584286c6912c |
| ChartIdBase.lean | U4 | 251 | ee62296ff5c76b7a23b42d39e0d48493cefc1361257bcecdd9ae9b1a9084a475 |
| ChartId.lean | U4 | 135 | 825fd964137e54c2a0fe4caa60cb13652498a5c60fad84ced2e3894002e88660 |
| ChartId2.lean | U4 | 252 | b93735d4403d3a71c62d4eb1f48cc3bf83a7dc4cb0b793af0e16882b966260e1 |
| Canon.lean | U5 | 345 | f9418cc175438c29d8550408169f9f3b37001fa1dff9dca7cdef4fc750b8eda5 |

## Main results (namespace CWFlow.Hairclip.TipRay)
- U1: menvOf, Ek, ChartSys.top_iter_Fx_Ek, Ek_congr, setB, EA/EB2/EB3/EB4/EQ (evaluation differences), Ek_setB,
  Ek_split, EB2/EB3/EB4/EQ_eq_zero, rr/cB/dcB/dEB22, EB2_two (= r² c_B), ChartSys.hasDerivAt_EB22 — design §2.1 verbatim.
  Staged route (opaque mid data LJ, one ring per k); nothing expanded in base atoms.
- U3: Top_id, sDer_of_jets, idSysOn/idSys, top_id_iter_U, ChartSys.sDer_b_sub_U — design §3.1.
- U2: ChartNum S D (fields ramp_chi, ramp_jet, core, shell), chartVal, Pj, Ak/Bk2/Bk3/Bk4, chiAddV, beta*, dbeta22V,
  CoreBox, ShellBox, shell literals with @cert tags → step3nl_v4c_chart_addendum/out/chart_addendum.json.
  `#print ChartNum` in out/print_ChartNum.log.
- U4: wj, cv, chartW, LowEq (+EA/EB/EQ/dEB22 congruence), cv_lowEq, yp_pos, chartW_Y, chartW_dY,
  **chart_master** (k ≤ 4, x-derivative form, design §3.2 statement verbatim), **chartIdC_of_charts**, **chartW_dbeta22**,
  **tip_ray_second_ramp** (smoothness of the slope is a conclusion).
- U5: **rampChartC_of_box : TR.RampChartC (−σ_tip) D B τ**, **coreChartT_of_box : SA.D1.CoreChartT S D B τ**
  (witness chartWcut: chartW where x < 60, w = 0 jet beyond), **shellChart_of_box** (conclusion = chart_master at
  σ = x + σ_tip for k ≤ 4 ∧ ShellBounds, the nine ChartNum.shell conjuncts). Integrability conjuncts proved by
  continuity of χ^add along the curve (CE.continuousOn_eval, continuousOn_Ek).
- RB (fork, LOG_RB.md): **rampBox_of_Lam (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
  (hL : Lam S w ≤ SA.peak²) : ∀ x ∈ [16.249, 34.25], RampBox (w x) (w′ x) (w″ x)** — a Lean proof; no RampSupNum premise,
  no hζ premise (zeta sliver facts proved from smooth7), |w″| ≤ wR2 (= sI2) on the sliver, sI2′ never used.
  Sharp joint sup via tangent AM-GM + Lagrange multiplier with exact rational witnesses (W2A/tools/rb_*.py).

## Deviations from DESIGN_A5 (all deliberate)
1. CoreBox far zone |w₂| ≤ 0.6/31 (not 0.6/32), per coordinator: MemB2.s1 uses y = x − 2.2490776515, up to ~2e-11
   below σ; covered by the addendum's robustness variant (|α| ≤ 2.5e-4, 0.6/31). Weaker premise for producers.
2. U4 split into three files (ChartIdBase / ChartId / ChartId2); chartW_Y/chartW_dY take `hub` instead of "(…)".
3. ShellBounds is a named Prop for the design's bracketed "nine conjuncts"; shellChart_of_box writes the
   chart_master conclusion with B.vA τ / B.w D τ (definitionally the design's).
4. RampBoxDefs.lean holds wR0..2 and RampBox (imported by ChartNum); rampBox_of_Lam has fewer premises than the design.

## Open / not done
- Linking rampBox_of_Lam (box for w = B.w D τ in x) to rampChartC_of_box's hbox (box for wj at σ = x + σ_tip) and the
  bsCanon wrappers (τ ∈ [τ₁, σ′], ub := uC(τ, ·)) — design: belongs to the SAHypT producer (60–100 lines).
- Corollary wR1 ≤ SA.sI1, wR2 ≤ SA.M1ver/28 (design F-1, for SA_rampBoxT) — one norm_num line, not added.
- ChartNum itself stays an open fixed-number premise (certificates n1_chart + addendum + chart4_shell); addendum not pinned.
- Aggregator, lake build, statement review (Fable) of ChartNum/Canon, commit: not done.
- Nothing false found.
