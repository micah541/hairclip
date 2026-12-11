# LO report: late_open_statement at bsCanon (Dec 9, 2026)

**Status: DONE. Nothing false was found.** Repo C:\Users\micahw\hairclip (HEAD 8043db9). Four new untracked files in
lean/CWFlow/Hairclip/Zone3V2/, 682 lines. No existing file was edited and nothing was committed. Each file compiled
with lq_hc.sh: rc=0, no messages (logs/). 9 #guard_msgs, all [propext, Classical.choice, Quot.sound]. Token scan clean.
Hashes in SOURCES_SHA256.txt, copies in snap/. No new numeric literal (the leaf numbers reused are those of
SA_leaf_holdsR2 / hairK).

| file | content |
|---|---|
| LOF1.lean | `gF1_contOn_of_U1dV` (generic: τ ↦ gF1 B k τ continuous on [τ₁,τ′] from U1dVConcl; ∂ₛʲv_A = pxk j Ĝ − c_U α pʲ e^{ps} on (ln14, ln700), then contOn_param); `gF1_contOn_bsOfMod` (premises of contOn_ray_bsOfMod) |
| LOF1b.lean | `xA_eq_gF1` (SA.XA = ZG.gF1, rfl); `f1Window_of_SAHypT` (Theorem A (b), SA_theorem_holdsT, k=1,2, no factor 2; leaf block 1 for k=1, block 2 + N2supR2 ≤ 4N2ref for k=2); `a_le_quarter_ext` (a<¼ on [τ₁,σ] from F2, continuity of a ⇒ a≤¼ on [τ₁,ρ′], ρ′∈(σ,ρ]); **`f1Open_bsCanon : ZG.F1OpenObl`** |
| LOB3.lean | `lam_antitoneOn_q`, `memB3Ua_eventually_of_le_q` (LemmaU.memB3Ua_eventually_of_le with a≤¼ instead of modAB_input on [τ₁,σ′], and energy continuity on [τ₁,σ′]×[c,∞) for c>0 instead of energyCont_input); **`b3UaOpen_bsCanon : ZG.B3UaOpenObl`** |
| LOMain.lean | **`late_open_bsCanon`**: late_open_statement at bsCanon, K = bsConsts A15 τ₁ hairK, via ZG.late_open_bsCanon_of_parts; hairK numerics discharged |

## Task (1) F1OpenObl at bsCanon
- (i) Window bound k=1,2 on [τ₁,σ]: SAHypT at σ from `A4.saHypT_bsCanon_wired` (so no widening of saData_input was
  needed), then SA_theorem_holdsT conjunct (b) at k : Fin 3 = 1, 2. The k=2 constants come from the leaf's second
  block (116.3593, 0.2605999 = hairK.C0 2, hairK.C1 2).
- (ii) Past σ: a(σ) < ¼ by F2, continuity of a gives a ≤ ¼ on [τ₁,ρ′]; then U1dV on [τ₁,ρ′] gives gF1 continuous
  there, hence integrable on [τ₁,ρ′] and bounded on [σ,ρ′]. Then ZG.memF1_eventually_of_window with ρ′.
- Premises: those of saHypT_bsCanon_wired + numeric hKF on K₀ (C0_1, C0_2, C1_1, C1_2).

## Task (2) B3UaOpenObl at bsCanon
- U-crude at σ from `hUc : uCrude_statement NumU …` + `hNum`, with UInputs from `A3.uInputs_bsCanon` (SAHypT from
  saHypT_bsCanon_wired; hZ3, hRN premises).
- FrameLaw and λ>0 on [τ₁,ρ′] from the solution clause; a ≤ ¼ from a_le_quarter_ext; energy continuity from
  `Glue.energyU_contOn_bsOfMod` on [τ₁,ρ′] (MemReg on [τ₁,ρ] is late_open's own premise).
- Note: the original `memB3Ua_eventually_of_le` needs modAB_input (|a|,|b| ≤ ā) on [τ₁,σ′], which is not available
  past σ; only antitonicity of λ is used, so the `_q` variant with a ≤ ¼ is equivalent in use.

## Task (3) late_open_bsCanon — remaining premises, named plainly
- Lemma U (OPEN): `hUF : ZG.UFineObl …`; `hUc : uCrude_statement NumU …` + `hNum : NumU`.
- D5a (OPEN): `hD5 : SAGapsD5a`, `hZ3 : zoneIIIBox_input`, `hRN : rampNorms_input` (each ∀σ ≥ τ₁ with BS σ).
- Lemma N (OPEN): `hO : OuterAt … N2supR2`.
- Trajectory: `hJB : TrajObligationJB … hairK … A15 totS`.
- Hand-off: `hF : HandOffFar ϑ θend` (author decision), `H : HandOffWith …`, `hP`, `ht`.
- Certificates: Num.TipS, ArmRampS, ArmCoreS, TipEncl, NumEIW, ChartNum, DProfFactsC(−σ_tip), DProfFacts, NumD1,
  NumD1L2, E02Num, NumSpectral, ModHairNum2, HJWCert.
- Standard: IsCDF, SymAbout, hτm, hsol. (SigmaTipBox derived from TipEncl.)
This is the same premise list as A4.improve_bsCanon_hair plus HandOffFar, UFineObl and ht.

## Records / owed
- LO*.lean not in an aggregator; not lake-built; not reviewed. Add with ZGlue*/Z6*/Far* when committed.
