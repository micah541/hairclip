# R_M11: adversarial read-only review of unit M11 (PropUCanon + EndgameCanon6)

Reviewer: Claude Code subagent (Opus), 2026-12-12. Read-only: nothing was compiled, no repo file was edited apart from
this one, and there were no git writes.

## Files reviewed
| file | sha256 (prefix) | git | verdict |
|---|---|---|---|
| lean/CWFlow/Hairclip/Glue/PropUCanon.lean | 001ddec01f3b | untracked | **OK** |
| lean/CWFlow/Hairclip/Glue/EndgameCanon6.lean | d1da22033074 | untracked | **OK WITH FIXES** (records/build F-1; docs N-1..N-3) |

The hashes match LU_M11/LOG.md. The consumers EndgameCanon5.lean, Zone3V2/LOMain.lean and LemmaU/Spec.lean are
unchanged against HEAD (`git diff --stat HEAD` is empty).

**Nothing is BLOCKING.** No statement is weakened, false or vacuous, I found no circularity, and no discharged
obligation comes back in through a premise or a structure field.

## 1. Conclusion: identical to endgame_handOff'''' minus the antecedents
I made a scripted token diff of the two conclusions (from the text after the last `) :` up to `:= by`). The only
difference is that EC6 deletes `(LemmaU.launch_statement NumU (bsCanon …) (bsConsts A15 τ₁ hairK) →
late_open_statement … (toWithTop τm) → …)` together with its closing parenthesis. Everything else matches token for
token:
- `∃ τm P`, the `ModPath` conjuncts, and `(bsCanon …).t1 = P₁.t`;
- `∃ T' pstar, EndgameConclusionL Tmax (physEnd …) γ t1 (lamP …) (pP …) (hairclipConsts 0.52 (0.0036/P₁.lam)) T' pstar ∧
  T' − t1 ≤ 2.1e-17`.

EC6's conclusion is therefore unconditional. `EndgameConclusionL` (EndgameCore.lean:94) is the blow-up package the
main theorem wants:
- Tmax = ofReal T is finite, and the frame reaches Tmax;
- T − t₁ ≤ λ₁⁴/(1−4ā), with self-similar scale bounds and λ → 0;
- p⋆ lies on the axis, with p → p⋆;
- the curvature rate is ≥ c(T−t)^{-1/4}, with tip energy, and ∫κ² → ∞;
- the curvature is bounded off p⋆ and unbounded near it.

In the proof, `hrest` (EC5) is applied to `M11.launch_bsCanonC _ τ₁` and to `hLO`. `NumU` is instantiated as
`NumUCanonOC` through `hNum`. `hUc` is discharged as `fun τm P _ => uCrude_bsCanonC …`, which is uniform in the path,
as `hUc`'s ∀-form requires.

## 2. Premise list (read off the signature)
I extracted the binders by script and diffed them against endgame_handOff''''. The only differences are:
- **removed:** `{NumU : Prop}`, `(hNum : NumU)` and `hUc`;
- **added:** `(hNum : LemmaU.PU.NumUCanonOC)` and `(hF : Zone3V2.HandOffFar ϑ θend)`.

There are 40 vs 41 binders. `hZ` is identical, token for token. Beyond the data arguments
(S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend, implicit P₁ and Bf), the full classification is:

| class | premises |
|---|---|
| open analysis | `hZ : ∀ τm P, ModPath → ∀ σ, σ<τm → τ₁≤σ → BS σ → ZoneIIIData (bsCanon …) σ` (only one) |
| flow | `hγM : MaxCDF Tmax γ`, `hsymT : ∀ T'∈(0,Tmax), SymAbout (Ioo 0 T') γ θtip` |
| step-4 hand-off | `ht₀`, `h01`, `h1`, `H : HandOffWith …`, `hl1 : P₁.lam ≤ 6.75e-5`, `hF : HandOffFar ϑ θend` |
| certificate | TipS, ArmEndS, ArmRampS, ArmCoreS, DProfFacts, DProfFactsC(−σ_tip), CellsCert totS A15, NumEIW eiC, ModNum, E02Num e02C, ModHairNum2, GS2Cells, GS2Sups, TipEncl, ChartNum, ShellProfNum, FluxShellNumW, HJWCert, NumD1, NumD1L2, NumUCanonOC (21) |

The REPORT's list is complete and correct. Its count is 21 + 2 + 6 + 1 = 30 hypotheses, and it matches the signature
exactly.

Nothing sneaks back in:
- `UFineObl`, `F1OpenObl`, `B3UaOpenObl`, `improve_statement`, `late_open_statement`, `launch_statement`,
  `uCrude/uFine_statement`, `TrajObligation*`, `OuterAt`, `SAGaps*`, `zoneIIIBox_input` and `rampNorms_input` occur in
  none of the defining files of the 21 certificate types or of MaxCDF:
  - grep over M1Tip, RegOpenField, TipRayCompare, SA/Hyp, SAD1/ChartTrue, Cells/Statement, EIS/NumW, ModM/ContSetM,
    E02S/Statement, ModM/E02Block2, GS2Boot, TipRay/ChartNum, FluxM/Num, Flux3/Window, HJW/Defs, NumD1, NumD1L2,
    PUQLinkC, QLinkOuter, NumUHair and MaxCDF.
  - The only `BS`-quantified defs in RegOpenField are `RegOpenA5`, `RegOpenA7a` and `RegOpenGS2`. They are not
    premises here, and `ArmEndS`/`ArmRampS` are pure shrinker facts (RegOpenField:68, 444).
- Inside the proof, `hJB`, `hO`, `hD5`, `hZ3` and `hRN` are produced exactly as in EC5. `hUF` comes from
  `uFineObl_bsCanon`, and `hLO` from `late_open_bsCanon`. Every input to these is a premise listed above or a value
  derived from one.
- `rampNorms_input` (and so Lemma R's ramp k=3, per D5A) and `zoneIIIBox_input` remain only as fields of `ZoneIIIData`.

## 3. Satisfiability, non-vacuity, consistency
- `HandOffFar ϑ θend := ϑ 700 ∈ uIcc (ϑ farR0) θend`, with farR0 = 490 (FarHandOff:21, Defs2Families:71, 164).
  - It is consistent with `HandOffWith`. `far_end` only fixes θend = θ₀ ± π and the direction of the arm, and
    `charts : IsCharts … 700 … ϑ` provides the ray chart up to 700.
  - It is true for the hand-off curve if the arm reaches ray 700 before θend, which hfar_assert (manifest_v40, ×488)
    checks in arclength. The Lean parameter↔arclength link is still hand C-1, as recorded.
  - It does not conflict with `h5`/`H5` (farCentres is the same set), and it is not derivable from them.
- `hsymT` has the same range as in EC5. It is compatible with `H.h6` (symmetric at t₁) and with `h1` (t₁ < Tmax), and
  it is vacuous only above Tmax, which is intended.
- `hl1`, `ht₀`, `h01` and `h1` are mutually consistent. They involve t₀ only, and the conclusion forces Tmax finite,
  which does not clash with `h1`.
- `NumUCanonOC` is equivalent to `NumUCanonO` (R_W7LU §2). It is satisfiable by the certified u_export / uexport_outer
  values, modulo the [C] B&B certificates. The 24 route-[L] fields were rechecked true with mpmath in R_W7LU.
- `hZ` is quantified over every ModPath (R_A4 F-1 design). It is used only on the path that endgame_handOff'''
  produces, so it is not vacuous. Its strength (a universal over paths) is the accepted design.
- I found no pair of contradictory premises.

## 4. Bridges
- `hairKEq_bsConsts` is `⟨fun _ => rfl ×4⟩`. It is genuine, because `bsConsts` overrides only alphaBar/Lbar/twoC
  (R_W7LU §1). It closes R_W7LU F-2 (first half).
- `launch_bsCanonC := fun h => launch_of_canonO B (hairKEq_bsConsts _ τ₁) (numUCanonO_of_C h)`. Its type is
  `launch_statement NumUCanonOC …`, at the same `NumU` as `hUc`, which closes R_W7LU F-2 (second half).
  `numUCanonO_of_C` (PUQLinkC:327) is `⟨⟨h.1.1, h.1.2.toQLink⟩, h.2⟩`, which is genuine and guarded.
- `BhFine_eq_Bf`: `LemmaU.BhFine` (Spec:51) and `Zone3V2.Bf` (Lit:52) are the same three-case pattern definition
  (4.87165e-6, 2.62614e-4, 0.02582), proved by funext + cases + rfl. It is genuine, and it is used only to `rw`
  `UFine B BhFine σ` into `UFine B Bf σ` (the `Bf` in ZGlueB4:30).
- `uFineObl_bsCanon`:
  - The binder order (σ, τ₁≤σ, σ<τm, BS) matches the `UFineObl` def (ZGlueB4:26-30).
  - `UInputs` comes from `A3.uInputs_bsCanon` with `SAHypT` from `A4.saHypT_bsCanon_wired`, the latter applied to
    exactly the EC5-produced `hJB`/`hD5`/`hO`.
  - It closes R_W7LU F-3.
  - The duplicate defs (`LemmaU.Bfine`, Closure:37) are still there; that cleanup is optional.

## 5. Tokens, guards, oleans
- `sorry`, `admit`, `native_decide`, `implemented_by`, `maxHeartbeats`, `set_option`, `opaque` and `unsafe` are all
  absent from both files. `axiom` appears only in `#print axioms`.
- There are 6 `#guard_msgs in #print axioms` guards (5 in PropUCanon, 1 in EC6), all
  `[propext, Classical.choice, Quot.sound]`. They cover the transitive closure, so no sorryAx is possible.
- Both oleans exist and are newer than their sources:
  - PropUCanon: src 09:32:24, olean 09:33:23;
  - EC6: src 09:34:03, olean 09:34:34.
  These are consistent with the compile logs (55 s and 30 s, rc=0).
- I ran a closure check over the import closure of EC6 (806 CWFlow modules; each olean must be newer than its source
  and its imported oleans). It found no missing olean and only the same **3 stale edges** that R_W7LU §6 reported:
  - PUBaseScal < PUBaseDag (an LF-only rewrite);
  - PUBaseWt < PUInner (a rebuild from unchanged source);
  - PUBaseAlg < PUAJets (a rebuild from unchanged source).
  There are no new stale edges.

## Findings
- **F-1 (records/build; do this before calling the endgame "composed" or committing).** No aggregator contains PropU,
  PropUCanon or EndgameCanon6: the latest is All11, and there is no All12. R_W7LU F-1 is therefore still open and now
  covers M11 too. Add All12 with the PropU closure, PropUCanon and EndgameCanon6, and run one `lake build`; that
  removes the 3 stale edges. I expect no failure.
- **N-1 (classification).** `NumUCanonOC` is listed as a "certificate". It still carries the 24 route-[L] closed-form
  scalar fields (R_W7LU N-2), which are Lean-provable facts, not B&B certificates. Either prove them or label them in the
  premise ledger. `HJWCert` also still folds structural content (R_A F-2), and the ledger should keep that caveat.
- **N-2 (docs).** The EC6 docstring lists `hZ` as `∀ σ ≥ τ₁, σ < τ_mod`, while the binder order is `σ < τm → τ₁ ≤ σ`.
  This is harmless. The EC5 module docstring still says that `hUc`/`hNum` are open analysis premises. That is true of
  EC5 itself, but the top-level ledger should now point to EC6.
- **N-3 (main theorem).** EC6 is the endgame from the hand-off. HairclipMain still has to compose it with step 4
  (Γ0 → `HandOffWith`, `hl1`, `hF`, and `MaxCDF`/`hsymT` from the Lean flow plus C-1), and with a producer for `hZ`
  (D5A units plus Lemma R for `ramp`).

**Verdicts:** PropUCanon **OK**; EndgameCanon6 **OK WITH FIXES** (F-1 build/records; N-1..N-3 non-blocking).
R_W7LU F-2 and F-3 are **closed** by PropUCanon.
