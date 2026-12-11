# EC5 report: composed endgame `Glue.endgame_handOff''''` (Dec 9 2026)

**Status: DONE.** New file `lean/CWFlow/Hairclip/Glue/EndgameCanon5.lean` (165 lines, sha256 9a2a0a1d…). Per-file compile via
lq_hc.sh gives rc=0 with no messages. 2 guards, both `[propext, Classical.choice, Quot.sound]`. No tracked file was edited and nothing was committed. It is not aggregated and not lake-built.

## Content
- `ZoneIIIData B σ` (structure) holds the five D5a-type premises verbatim:
  - `seg3` and `box_out` are `A4.SAGapsD5a`; `ZoneIIIData.d5a` gives that projection;
  - `boxIII` is `LemmaU.zoneIIIBox_input`;
  - `ramp` is `LemmaU.rampNorms_input`;
  - `intIII` is the `hZ3` of `LN.outer_bsCanon`, i.e. `∫_{LN.cIII B τ}^{ln 700} sDer k (B.vA τ)² ≤ LN.nIIIneed k` on `Icc B.τ₁ σ`.
- `ModPath …` is the conjunction of the `hP`, `hlt`, `hsol` of `endgame_handOff'''`, verbatim.
- `endgame_handOff''''`:
  - follows the R_A4 §3 sketch;
  - `hJB` = `trajObligationJB_bsCanon (fluxObligation_bsCanon …)`;
  - `hO` = `LN.outer_bsCanon`, at `K = bsConsts A15 τ₁ hairK`, with `lbarPeakK_bsConsts lbarPeak_A15`, `abar_A15_le_alpha1`, `hairK_Bh`, and the zone-III integral from `ZoneIIIData.intIII`;
  - `improve` = `A4.improve_bsCanon_hair`.
  - The conclusion is that of `endgame_handOff'''` with the `improve_statement` antecedent removed. What remains is `launch_statement → late_open_statement → ∃ T' p*, EndgameConclusionL … ∧ T' − t1 ≤ 2.1e-17`.

## Remaining premises
- **Analysis (open):**
  - `hZ : ∀ τm P, ModPath → ∀ σ, σ < τ_mod → τ₁ ≤ σ → BS(σ) → ZoneIIIData (bsCanon …) σ`. This is the single zone-III premise.
  - `hUc : ∀ τm P, ModPath → uCrude_statement NumU …`, together with `hNum : NumU` (Prop. U).
- **Flow:** `MaxCDF Tmax γ` and `hsymT`.
- **Hand-off:** `HandOffWith`, `P₁.lam ≤ 6.75e-5`, `0 ≤ t₀`, `t₀ < P₁.t`, `ofReal P₁.t < Tmax`.
- **Certificates:**
  - Num.TipS, ArmEndS, ArmRampS, ArmCoreS;
  - DProfFacts, DProfFactsC(−σ_tip);
  - CellsCert totS A15, NumEIW, ModNum, E02Num, ModHairNum2, GS2Cells, GS2Sups;
  - TipEncl, ChartNum, ShellProfNum, FluxShellNumW;
  - HJWCert, NumD1, NumD1L2.
- **Antecedents in the conclusion:** `launch_statement`, `late_open_statement`.

## Notes
- `fluxObligation_bsCanon` is evaluated twice: inside `endgame_handOff'''` and for `hJB`. This is R_A4 F-5 and is harmless.
- `ZoneIIIData` has no Lean producer yet; the D5a design is "from B4 + (H5)". The `intIII` budget room against the certified n^III is 2.9e-8 / 1.4e-7 / 2.1e-6 abs (N2PAD G5).
- Owed:
  - a review of the statement;
  - an aggregator entry and lake build;
  - a commit, which needs Micah's OK.
