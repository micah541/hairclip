# ZG report: zone III glue at bsCanon (B4 part of late_open_statement)

Dec 9, 2026. Repo /mnt/c/Users/micahw/hairclip (HEAD 8043db9). Three new untracked files in
lean/CWFlow/Hairclip/Zone3V2/, 387 lines. No existing file edited, nothing committed.
Each compiled with lq_hc.sh, rc=0; all #guard_msgs give [propext, Classical.choice, Quot.sound]; no forbidden tokens.
Hashes: SOURCES_SHA256.txt.

| file | content |
|---|---|
| ZGlue.lean | (1) `pathData_bsCanon`: PathData S γ θtip (bsCanon …) σ, every σ ≥ τ₁ (σ = τ₁ included), from BS(σ) + solution clause. (2) `stripReg_of_smooth` (generic: LemmaU.smooth_input + 0<λ≤λ₁ + λ₁>0 ⇒ StripReg) and `stripReg_bsCanon` (via Glue.smooth_input_bsOfMod = U1P.f_smoothV_of_modulation for σ>τ₁, hand-off slice for σ=τ₁). Helpers vexp_contDiffOn, strip_ranges, int_range. |
| ZGlueB4.lean | (3) `b4Open_bsCanon`: ∀ᶠ τ in 𝓝[≥] σ, MemB4 γ (bsCanon …) τ, from `b4Open_v2c_of_far Cone.h6GeomFar_v2_holds` with every premise produced except U-fine. Named obligations `UFineObl`, `F1OpenObl`, `B3UaOpenObl`; `late_open_bsCanon_of_parts`: late_open_statement at bsCanon from these three + HandOffFar + the standard premises. |
| ZGlueF1.lean | (4, partial) `memF1_eventually_of_window` (generic): F1 eventually in 𝓝[≥] σ from F1 at σ, the window bound without factor 2 on [τ₁,σ] (k = 1, 2), C0_k > 0, C1_k ≥ 0, integrability of g_k on [τ₁,ρ] and g_k ≤ M on [σ,ρ]. |

## How the premises of b4Open_v2c are produced (at bsCanon)
- PathData σ: pathData_bsCanon. λ>0 from P τ ∈ OMod (A3.lam_pos_win); FrameLaw from frameLaw_bsOfMod_of; F2 and MemReg are members of BS(σ); theta1 from handOffId_bsCanon (B.ϑ₁ = ϑ = B.ϑ(τ₁,·) on all of ℝ).
- hϑc: hϑc_bsCanon. The window [t₁, t(ρ)] ⊆ I: tWindow_bsOfMod. λ>0 and FrameLaw on [σ,ρ]: solution clause (ρ < τmod). MemReg on [σ,ρ]: late_open's own premise.
- From the hand-off: |α₁| ≤ alpha1 (H.h1_alpha), H5 (h5_of_handOff), θend = θ₀±π (H.far_end.1), AxisAngles (axisAngles_τ₁).
- MemB4 at σ: member of BS(σ). hfar: `HandOffFar ϑ θend`, the hand-off hypothesis (author decision).
- StripReg σ: stripReg_bsCanon. The windows lie in (ln 145λ₁/λ, ln 253λ₁/λ) and the integration range is [ln 28, ln 379.5λ₁/λ]; both are inside (ln 14, ln 700λ₁/λ) because 0 < λ ≤ λ₁ (A3.lam_le_win, from F2).
- UFine B Bf σ: explicit premise (UFineObl, for every σ ∈ [τ₁,τmod) with BS σ). Lemma U, open.

Premises of b4Open_bsCanon: Num.TipS, SigmaTipBox, IsCDF, SymAbout, HandOffWith + toFP(P τ₁)=P₁ + P₁.t ∈ I, the modulation solution clause, HandOffFar ϑ θend, and UFine at σ. Nothing false was found.

## What else late_open_statement needs (LateMem = F1 ∧ B3U(a) ∧ B4)
1. **F1OpenObl (F1 open).** It reduces, by memF1_eventually_of_window, to:
   (a) the window bound without the factor 2 on [τ₁,σ] for k = 1, 2 (sDer 3, sDer 4). This is Theorem A (b) (SA.D1.SA_theorem_holdsT under SAHypT, all k : Fin 3). Note: LemmaU.saData_input exports only k = 0, 1 (sDer 2, 3), so it does NOT cover F1's k = 2. A separate k=1,2 export from SA (b) is needed (or a widened saData_input; new file).
   (b) integrability of g_k on [τ₁,ρ] and an upper bound on [σ,ρ]: joint continuity of sDer(k+2)(vA τ')(s) on [τ₁,ρ']×[ln 28, ln 350] for some ρ' > σ. Route: smooth_input on [τ₁,ρ'] needs a ≤ ¼ on [τ₁,ρ']. F2 gives it only on [τ₁,σ]; past σ use continuity of a (a_continuousOn_bsOfMod, as LateClosedInst does), plus continuity of α and smoothness of Uprof. Estimate 150–300 lines. Not done.
   (c) C0_k > 0, C1_k ≥ 0: numbers.
2. **B3UaOpenObl (B3U(a) open).** U14 per LU_SCOPE (LemmaU.memB3Ua_eventually_of_uCrude + uCrude_statement + energyCont_input from energyU_contOn_of_U1dV; the a ≤ ¼ variant on (σ,σ']). Estimate 300–500 lines. Not done.
3. **UFineObl.** Lemma U track (U11).

With these three, `late_open_bsCanon_of_parts` gives late_open_statement at bsCanon, the form consumed by bootstrapHyp_bsCanon' and EndgameCanon5.

## Records
- ZGlue*.lean are not in an aggregator (All*). Add them with Z6Open/Far* when those files are committed.
- No new numeric literals.
