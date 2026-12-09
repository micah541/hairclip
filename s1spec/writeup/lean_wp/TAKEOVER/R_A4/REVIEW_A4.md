# Review R_A4: `Glue/A4Wire.lean` (nested first touch for `hjw`; assembled `improve_statement`) — Dec 9 2026

**Verdict: OK WITH FIXES. No blocking item. No logical circle.**

Scope and method: read-only, nothing compiled, no repo file touched. Repo `C:\Users\micahw\hairclip`, HEAD 2e66bc2.
Reviewed file `lean/CWFlow/Hairclip/Glue/A4Wire.lean`, sha256 aa4ed3476766c512… (equals
`A4/SOURCES_SHA256.txt` and `A4/snap/`). Compile status is taken from `A4/logs/A4Wire_2.log` (rc=0, no messages);
I did not rerun it. Not lake-built, not aggregated. Because the file is kernel-checked, "soundness" below means:
the statements say what the reports claim, premises are not vacuous or secretly circular, and the planned producers
of the open premises do not need the conclusion.

Files read for the chain: `Glue/A4Wire.lean`, `Glue/EndgameCanon3.lean`, `EndgameCanon3B.lean`, `EndgameCanon4.lean`,
`Traj/BeBoxInduction.lean`, `Traj/TrajCanon.lean`, `Traj/JetInduction.lean:99-138`, `FluxM/Canon.lean`,
`HJW/Defs.lean`, `HJW/Bridge.lean:147-285`, `Glue/A3Improve.lean`, `Glue/A3Seg.lean:84-127`, `Glue/A3Base.lean:292`,
`Glue/LemmaNCanon.lean`, `LemmaU/Spec.lean:60-176`, `Glue/BootstrapInst.lean:141-146, 308-310`.

## (1) `saHypT_bsCanon_wired` (A4Wire:185-255): the nested first touch is sound

- **Quantity and levels.** `q = beQ D B` on `[τ₁, σ]`, `a = 0.601`, `b = 1`. `first_touch_real`
  (`Traj/JetInduction.lean:99-102`) has the right shape: `a < b`, `ContinuousOn q (Icc τ₁ σ)`, strict base `q τ₁ < b`,
  and `∀ t ∈ [τ₁,σ], (q ≤ b on [τ₁,t]) → (q ≤ a on [τ₁,t])`. Its proof (lines 103-138) is the standard closed-set
  argument (inf of `{q ≥ b}`, `q ≤ a` on `[τ₁, t₀)`, closure). Nothing unusual.
- **Improvement step** (A4Wire:236-244 then 231-234, combined at 253-254). From `q ≤ 1` on `[τ₁,t]`:
  `MemOthers` (from `BS(t)`, the restriction of `BS(σ)`, line 216), `Jet810` (`jet810_bsCanon`, from B1(b) + barrier
  peak, no trajectory obligation), `Be0` (`beQw_le_one_iff`) feed `HJW.hjw_bsCanon` at `t` with `hJB`. That gives
  `hjw_int`, `hjw` at `t`; with `hD5 t`, `hO t` (premises, each asked only under `BS(t)`) this is `SAHypT` at `t`
  (`hHt`, lines 219-229). Then `b2_of_SAHypT_bsCanon` gives `.b2core ≤ 0.6` on `[τ₁,t]`, and
  `be0_window_bsOfMod` gives `|w′| ≤ 0.6·0.0153 + 1.1e-5 = 0.009191 ≤ 0.601·0.0153 = 0.0091953` (line 178; room
  4.3e-6, checked by hand). Correct, and the same level `r + 10⁻³` as `Traj.trajObligationJ_of_be`.
- **Base** (245-249). `q(τ₁) ≤ 1` is not known a priori, so the base cannot go through `hjwT`. It goes through the
  degenerate fields `hjw_int_degenerate`, `hjw_degenerate` (`HJW/Bridge.lean:150-165`: zero-length windows, true
  for any data) and the same tail. Correct, and necessary. `0.601 < 1` gives the strict base.
- **Continuity** (250-252). `contOn_beQ_bsOfMod` needs the solution clause on the window and `MemGS` on `[τ₁,σ]`;
  both come from `hsol` and `BS(σ)`. Correct.
- **What it uses.** `hJB` (TrajObligationJB), `HJWCert`, members of `BS`, hand-off, certificates. It never mentions
  `improve_statement`, `TrajObligation` or `TrajObligationJ`. `grep` over `HJW/*.lean` confirms no use of those
  either (one docstring mention).
- Not vacuous: the antecedent of `hJB` used at `t` is exactly `MemOthers ∧ Jet810 ∧ Be0` at
  `bsConsts A15 τ₁ K₀` (HJW/Bridge:257-261 = BeBoxInduction:91-93), which is what was just derived.

## (2) `improve_bsCanon_hair` concludes exactly the improve antecedent of `endgame_handOff'''`

A4Wire:387-388:
`improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm)`
EndgameCanon4:51-52: the same term, token for token. Variable types agree (`D : SlowData6`, `τm : EReal`,
`u θ h ϑ : ℝ → ℝ`, `I` free, instantiated to `Iend t₀ (Tmax : EReal)`). All five indices of `BSIdx` are covered
(393-406). Levels are those of `bsC'` (`BootstrapInst.lean:141-146`: 0.9, 0.5, 0.6, `K.Eh j`, 0.52).

## (3) Whole-chain circularity: none

### The dependency picture
```
FluxObligation        <= fluxObligation_bsCanon        (FluxM/Canon:91; members on the window + certs; no improve)
TrajObligationJB      <= trajObligationJB_bsCanon      (Traj/TrajCanon:62; FluxObligation + hand-off + certs; no improve)
improve_statement     <= improve_bsCanon_hair          (A4Wire:358; TrajObligationJB + BS(σ) + open premises below)
TrajObligationJ       <= trajObligationJ_bsCanon_of_be (BeBoxInduction:286; TrajObligationJB + improve_statement)
TrajObligation        <= trajObligation_bsCanon_of_jet (TrajObligationJ)
endgame conclusion    <= endgame_handOff' (TrajObligation, launch, improve, late_open)
```
`TrajObligationJB` sits strictly below `improve`: `trajObligationJB_bsCanon` has no `improve_statement` argument, and
`fluxObligation_bsCanon` uses only window members (`MemOthers`, `Jet810`, `Be0`), the U-1 chart, and the certificates
`TipS`, `ArmRampS`, `TipEncl`, `ChartNum`, `ShellProfNum`, `FluxShellNumW`. `improve` is consumed twice downstream
(BeBox induction, and the bootstrap inside `endgame_handOff'`), never upstream. As Lean terms there is nothing to
check here; the only place a circle could hide is in the producers of the still-open premises:

| premise of `improve_bsCanon_hair` | stated under | planned producer | needs improve / TrajObligation? |
|---|---|---|---|
| `hJB` | — | `trajObligationJB_bsCanon ∘ fluxObligation_bsCanon` (exists, compiled per logs) | no |
| `hO : OuterAt … N2supR` | `BS(σ)` | `LN.outer_bsCanon` (`Glue/LemmaNCanon.lean:112`, exists): members B3U(a), F2, frame, hand-off, + zone-III integral `hZ3 ≤ nIIIneed` (D5a) | no |
| `hD5 : SAGapsD5a` (seg3 zone III, box_out) | `BS(σ)` | D5a from member B4 + (H5); no Lean producer | no by design (B4 is a `LateMem` of `BS`); unverified |
| `hZ3 : zoneIIIBox_input` | `BS(σ)` | D5a, same (LemmaU/Spec.lean:119-123, "OPEN: P-f, M15") | same |
| `hRN : rampNorms_input` | `BS(σ)` | D5a/M15, same | same |
| `hUc : uCrude_statement NumU …` + `hNum` | `BS(σ)` + `UInputs` | Lemma U modules (open) | no: the statement's own antecedents are `NumU`, `BS(σ)`, `UInputs`; `UInputs` is built by `A3.uInputs_bsCanon` from `BS`, `SAHypT` (= `saHypT_bsCanon_wired`), `hZ3`, `hRN` |

All five open premises are quantified "for every `σ` with `BS(σ)`", so any producer gets the members at bootstrap
level and nothing else from the bootstrap. None of them can consume `improve`, `TrajObligation` or `Be0` unless a
future producer adds such a premise, which would then not fit the A4 statement. So: **no circle today; the D5a
rows are unverifiable until D5a has a Lean statement with a producer.**

Side remark, not about A4: `uCrude_statement` has no `σ < τ_mod`. That is harmless because `UInputs` carries the
frame law, smoothness and slope equation on `[τ₁, σ]` itself (A3Improve:389-399).

### The final composition (to be written; one new file, e.g. `Glue/EndgameCanon5.lean`)
`endgame_handOff'''` returns `∃ τm P, hP ∧ hlt ∧ hsol ∧ ht1 ∧ (launch → improve → late_open → concl)`. The improve
antecedent is discharged after the `obtain`:

```lean
obtain ⟨τm, P, hP, hlt, hsol, ht1, hrest⟩ :=
  endgame_handOff''' S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hN hA hR hCore hDP hC hNum hNE hMod hE02 hMH hGC hGP
    hTE hCN hSP hSW hγM hsymT ht₀ h01 h1 H hl1
obtain ⟨hγ, hsym, -⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE          -- or hMod.tip
have hJB := Traj.trajObligationJB_bsCanon hγ hsym htip hlt hsol hNE hMod.numT hE02 hMod.spec hMH hP H
  (FluxM.fluxObligation_bsCanon hγ hsym hlt hsol hN hR hTE hCN hSP hSW)        -- K₀ := hairK
have hIm := Glue.A4.improve_bsCanon_hair hlt hsol hγ hsym hN hR hCore hTE hNE hCN hDPC hDP hND1 hND2 hE02
  hMod.spec hMH hP H hHJW hJB (hD5 τm P hP hlt hsol) (hO τm P hP hlt hsol)
  (hUc τm P hP hlt hsol) hNum (hZ3 τm P hP hlt hsol) (hRN τm P hP hlt hsol)
exact ⟨τm, P, hP, hlt, hsol, ht1, fun hL hLO => hrest hL hIm hLO⟩
```
Types match: `hJB` comes out at `K₀ = hairK`, table `A15`, `Cells.totS`, `toWithTop τm`, which is the form
A4Wire:366-367 asks for; `NumEIT` and `NumSpectral` are `hMod.numT`, `hMod.spec` as in EndgameCanon3B:77.

**What remains assumed after this composition** (i.e. the premise list of the would-be `endgame_handOff''''`):
1. Everything `endgame_handOff'''` already assumes: `Num.TipS`, `ArmEndS`, `ArmRampS`, `ArmCoreS`, `DProfFacts`,
   `CellsCert totS A15`, `NumEIW`, `ModNum`, `E02Num`, `ModHairNum2`, `GS2Cells`, `GS2Sups`, `TipEncl`, `ChartNum`,
   `ShellProfNum`, `FluxShellNumW`; flow `MaxCDF`, symmetry `hsymT`; hand-off `HandOffWith`, `P₁.lam ≤ 6.75e-5`,
   times.
2. New certificates: `HJW.HJWCert`, `SA.D1.NumD1.NumD1`, `SA.D1.NumD1L2.NumD1L2`, `DProfFactsC (−σ_tip) D`.
3. New analysis premises, which must be stated **for every `(τm, P)` satisfying `hP`, `hlt`, `hsol`** because
   `τm`, `P` are produced existentially (finding F-1): `hD5`, `hO`, `hZ3`, `hRN` (each: every `σ ≥ τ₁`,
   `σ < τ_mod`, `BS(σ)`), and `hUc : uCrude_statement NumU …` with `hNum : NumU`.
4. The two antecedents still inside the conclusion: `LemmaU.launch_statement NumU …` and `late_open_statement …`.

Gone: `FluxObligation`, `TrajObligation(J/JB)`, `improve_statement`, `hjw_int`, `hjw`.

## (4) Certificate premises that are really analysis facts

- **`hUc` + `hNum` (Prop. U).** `NumU` is a free `Prop` and `uCrude_statement NumU …` is an implication from it.
  Together they are simply "Prop. U holds for this trajectory": a trajectory-level analysis fact, not a
  certificate. A4 names it as such (docstring lines 33, 356), so this is honest, but in any summary it must be
  listed with the analysis premises. The same `NumU` appears in `launch_statement`.
- **`hD5`, `hO`, `hZ3`, `hRN`.** Trajectory-level analysis facts (D5a, Lemma N). Named plainly as such. `hO` already
  has a Lean producer modulo D5a (`LN.outer_bsCanon`); A4 keeps it as a premise verbatim.
- **`HJWCert`** (`HJW/Defs.lean:91-93, 138-140`). Fixed-function statement (no trajectory), so formally a
  certificate, but `HJWCellBound` quantifies over all `x ≥ 0` with `0 ≤ lyap ≤ hi`: it includes the below-shell
  scaling (mode `s`) and the radial lemma for unbounded `D4`, `V4`, which are structural facts about the code, not
  numbers. This is R_A F-2, documented in the module docstring, still owed: independent evaluator on the full
  region, pinning of `hjw_export.json`, `hjw_stage.py`, `tail_cert.py`/log.
- **`DProfFacts D` and `DProfFactsC (−σ_tip) D` together.** Both are fixed-function facts with the same literals
  (`dProfFactsC_lits`, A4Wire:92-97, is only an `rfl` record of the literals, not a proof of either premise). Both
  readings are needed: `.b2core`/`qB2core` is defined with `dProf` (shift `yShift`), the chart with `dProfC` at
  `−σ_tip`. Coverage check: `b0_dprof.py:30-32, 49, 60` evaluates `d` at `X = Y − STIP` and the weight at
  `X0 = 2.2490776515 ∪ (−STIP)`; the Lean enclosure `[2.2490776505754, 2.2490776515195]` contains
  `yShift = 2.2490776515`, so if `s1chart.SIG_TIP` is that enclosure the sup rows cover both readings. I did not
  open `s1chart.py` to confirm the ball; one line in the pin stage should assert `−yShift ∈ STIP`.
- `NumD1`, `NumD1L2`, `TipEncl`, `ChartNum`, `ShellProfNum`, `FluxShellNumW`: fixed-function facts (quantified over
  `α` and box variables only). No analysis content found.
- Nothing in A4Wire introduces a new fixed-number fact; the only arithmetic is the `linarith` at line 178.

## Findings

**F-1 (should do next; not a defect of A4Wire).** The final composition does not exist in Lean. Write it (sketch in
§3). The open premises `hD5`, `hO`, `hUc`, `hZ3`, `hRN` mention `bsCanon … τ₁ P …` and `toWithTop τm`, so in the
composed theorem they have to be universally quantified over `(τm, P)` under `hP`, `hlt`, `hsol` (as
`hsymT` is over `T'`). Until that file compiles, "improve is discharged in the endgame" is a paper claim.

**F-2 (design, carried from LN).** Four D5a-type premises now float with no Lean statement tying them to B4:
`SAGapsD5a.seg3`, `SAGapsD5a.box_out` (A4Wire:62-65), `zoneIIIBox_input`, `rampNorms_input`
(`LemmaU/Spec.lean:121-133`), plus the fifth inside `hO`'s producer (`LN.outer_bsCanon` `hZ3`, budget `nIIIneed`,
room ≈ 1e-18 absolute; `LN_REPORT.md`, decision pending). Suggested: after the `N2supR` re-pad decision, a follow-up
wrapper that replaces `hO` by `LN.outer_bsCanon` + its `hZ3`, and one D5a statement that produces all five from
`BS(σ)`. The no-circle claim for these rows (§3 table) rests on the design "D5a from B4 + (H5)", not on Lean.

**F-3 (wording in summaries).** List `hUc` + `hNum` with the analysis premises, not with certificates (§4).
A4_REPORT.md does this correctly; CLAUDE.md / STATUS-type summaries should too.

**F-4 (records).**
- A4_REPORT.md says "A4Wire.lean (new, 425 lines)"; the file with the recorded hash has 436 lines.
- `LOG.md` plan names the theorem `improve_bsCanon_A15`; the file has `improve_bsCanon_hair`.
- Owed as already listed in the report: aggregator + lake build for A1-A4/HJW/LN/FluxM, pins for the HJW stage.
- `HJWCert` evaluator/pins (R_A F-2) still open.

**F-5 (cosmetic).** In the composition `fluxObligation_bsCanon` is evaluated twice (inside `endgame_handOff'''` and
for `hJB`), and `Be0` is obtained by two separate first touches on the same `beQ` (BeBox induction for
`TrajObligationJ`; A4's inner one for `hjw`). Both are logically fine. A single route would need `Be0` as a member
of `BS`, which is a design change and not recommended now.

## Not checked
- No compile, no `#print axioms` rerun (taken from logs: 8 guards standard).
- The A3/B1cPeak/ModSharp theorems called by A4 (`improve_b1c_bsCanon_A15`, `improve_f2_bsCanon_A15`,
  `coreChartT_bsCanon_all`, `saHypT_bsCanon`, `uInputs_bsCanon`, …) were read only at signature level; they were
  the subject of R_A.
- D5a and Lemma U producers do not exist, so their independence from `improve` is by statement shape and design
  documents only.
- `s1chart.py` STIP ball (see §4).
