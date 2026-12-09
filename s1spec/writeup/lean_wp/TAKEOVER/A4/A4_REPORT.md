# A4 report: hjw wired into improve; assembled improve_statement (Dec 9 2026)

**Status: DONE. Nothing false was found.** Repo C:\Users\micahw\hairclip, HEAD 2e66bc2. Uncommitted, and no tracked file
was edited. Per-file `lq_hc.sh`, all rc=0 with no messages. Every guard gives [propext, Classical.choice, Quot.sound].
Token scan is clean. Not lake-built.

## Files
| file | change | sha256 (post) |
|---|---|---|
| Glue/A4Wire.lean (new, 425 lines) | F-1, F-6, DProfFactsC @cert record | aa4ed347... |
| HJW/Defs.lean (untracked, edited) | F-2, F-3 docstrings; F-4 `aT_eq_an_astar`, `aT_eq_tail_astar` (rfl) | fa0f1153... (pre ec93fff2...) |
| HJW/Bridge.lean (untracked, edited) | F-5 docstring (interp producer); F-1 pointer for Be0 | 47eb11d6... (pre 0f329936...) |
- Pre copies and hashes are in pre/, post copies in snap/, and the full hash list in SOURCES_SHA256.txt.
- Recompiled dependants: HJW/Phi, Num, Window, Bridge, All (logs/HJW_*.log). No other module imports HJW/*.
- Erratum appended to HJW_L/HJW_L_REPORT.md: F-3 floors wording, F-5 interp is no longer open.

## F-1 (Glue/A4Wire.lean)
- `saHypT_bsCanon_wired`: under BS(σ) with K = bsConsts A15 τ₁ K₀ and K₀.Eh = Ê^disp, this gives SAHypT at σ (N2supR)
  for every σ ≥ τ₁ below τ_mod.
- It uses a nested first touch on q = beQ over [τ₁, σ]:
  - **Improvement step.** If q ≤ 1 on [τ₁,t], we have MemOthers (from BS), `Jet810` (`jet810_bsCanon`: B1(b) +
    LbarPeak + `jet810_of_peak`) and Be0. Then `HJW.hjw_bsCanon` (TrajObligationJB + HJWCert, interp m=1 from
    `A3.interp_bsCanon`, B1(a,b) from BS) gives hjw_int and hjw at t, hence SAHypT at t. Next, `b2_of_SAHypT_bsCanon`
    gives .b2core ≤ 0.6 on [τ₁,t], and `be0_window_bsOfMod` gives q ≤ 0.601.
  - **Base.** At τ₁ use `hjw_int_degenerate`/`hjw_degenerate`.
  - **Continuity.** `contOn_beQ_bsOfMod`; then `first_touch_real`.
- hjw and hjw_int are no longer premises. What remains of the SAHypT gaps:
  - `SAGapsD5a` (seg3 zone III + box_out), for every σ ≥ τ₁ with BS(σ);
  - `OuterAt … N2supR` (Lemma N), same quantifier.
- Non-circular: the proof uses TrajObligationJB only, never improve, TrajObligation or TrajObligationJ.

## F-6
- `improve_b2_bsCanon_A15` and `improve_b3bc_bsCanon_A15` are generic in K₀, with numeric premises Eh, C0/C1, B̂.
  - `.b3bc` goes through `A3.improve_b3bc_bsCanon`, with `uInputs_bsCanon` fed by `saHypT_bsCanon_wired`.
- **`improve_bsCanon_hair`** proves `improve_statement S D γ θtip (bsCanon …) (bsConsts A15 τ₁ hairK) (toWithTop τm)`.
  This is exactly the antecedent form of endgame_handOff''' (EndgameCanon4:51-52). It works by cases on the index;
  the hairK numerics are discharged by `hairK_Eh_eq`, `hairK_Bh` and the C0/C1 literals (le_rfl).
- Remaining premises, named plainly:
  - `hUc : uCrude_statement NumU …` + `hNum : NumU` (Prop. U);
  - `hZ3 : zoneIIIBox_input`, `hRN : rampNorms_input` (D5a);
  - `hD5 : SAGapsD5a` (D5a);
  - `hO : OuterAt … N2supR` (Lemma N; stated verbatim as the `SAHypT.outer` field; LN files untouched);
  - `hJB : TrajObligationJB … hairK … A15 totS`;
  - certificates `HJWCert`, `NumD1`, `NumD1L2`, `DProfFacts`, `DProfFactsC (−σ_tip)`, plus the existing endgame-list
    ones (TipS, ArmRampS, ArmCoreS, TipEncl, NumEIW, ChartNum, E02Num, NumSpectral, ModHairNum2);
  - flow and hand-off data.
- **DProfFactsC @cert record.** `A4.dProfFactsC_lits` (dRamp/dCore/dWram = literals, rfl) carries one tag with 20
  clauses: b0_dprof sup_14_28, sup_28_60, W_ramp, and n1_chart dB0_slivers sup/W.
  - numerics_table run on copies: 20 OK, all pinned.
  - Sliver ends checked in the true reading: n1_chart `dsliver` uses X = S − σ_tip, and the weight X0 is the union
    of both readings; b0_dprof is the same.
- F-4: `aT_eq_an_astar`, `aT_eq_tail_astar` (rfl). They fail to compile if the table literal is edited alone.

## Notes
- **numerics_table.** The HJW tags are OK but unpinned (6). The run showed one FAIL, from a stale scratchpad copy of
  HairConsts.lean (the W1D trial Bh tag of Dec 8). That is not an A4 file.
- **Owed.**
  - Aggregator + lake build for A1-A4/HJW files.
  - Pinning of hjw_export.json, hjw_stage.py, tail_cert_log/tail_cert.py.
  - Independent totS evaluator covering the full HJWCert region (F-2).
- No review of A4Wire yet.
