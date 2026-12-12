# R_W7LU: adversarial read-only review of LU_M9 (Prop. U assembly)

Reviewer: Claude Code subagent (Opus), 2026-12-12. Read-only: no Lean was compiled, no repo file was edited (apart from
this one), and nothing was written to git.

## Files reviewed (sha256 at review time)
| file | sha256 | verdict |
|---|---|---|
| LemmaU/PUQLinkC.lean (generated) | 878e361f… | **OK** |
| LemmaU/PUM9Core.lean | 93559a5f… | **OK** (nit N-1) |
| LemmaU/PUM9Cells.lean (generated) | 38e41c50… | **OK** |
| LemmaU/PropU.lean | df268ae8… | **OK WITH FIXES** (records/build F-1; downstream glue F-2/F-3) |

**Nothing is BLOCKING.** No statement is false, vacuous or weakened, no definitional trick was found, and there is no
circularity. The fixes are a build/records item and the downstream glue that is still owed (M11).

## 1. Target statements unchanged; consumers
- `git diff --quiet HEAD` on PUAssembly.lean, Spec.lean, QHLink.lean, PUSpec.lean and PUForm.lean: all unchanged.
  `uCrudeHolds`/`uFineHolds` (PUAssembly:427-434), `uCrude_statement`/`uFine_statement` (Spec:180-189) and `HairKEq`
  (PUAssembly:422) are the committed definitions.
- `uCrude_holds : uCrudeHolds` and `uFine_holds : uFineHolds` are stated with exactly those constants (PropU:49,69). The
  compile output (hc_tools/out_112336.txt, 09:28) prints `uCrude_holds : uCrudeHolds`, `uFine_holds : uFineHolds`, and
  `uCrude_holdsC : ∀ S Ds γ θ₀ B K, HairKEq K → uCrude_statement NumUCanonOC S Ds γ θ₀ B K`.
- Consumers, token by token:
  - **EndgameCanon5** `hUc : ∀ τm P, ModPath … → uCrude_statement NumU S D.toSlowData γ θtip (bsCanon …)
    (Cells.bsConsts A15.table τ₁ hairK)`, with `hNum : NumU`. This is instantiated by `NumU := NumUCanonO` (or `…OC`) and
    `fun _ _ _ => uCrude_holds _ _ _ _ _ _ hK`. `HairKEq (bsConsts T τ₁ hairK)` holds by `⟨fun _ => rfl, …⟩` because
    `bsConsts` only overrides alphaBar/Lbar/twoC (Cells/BSBridge:44). That lemma is not yet stated anywhere (F-2).
  - **improve .b3bc** (`b3bc_improve_of_uCrude`, Spec:302): it takes `uCrude_statement NumU …`, `uFine_statement NumU …`
    and `hNum` at the same `NumU`, plus `hBh` (K.Bh ≤ re-tune literals). These follow from HairKEq and the hairK
    values. Shapes match.
  - **ZG `UFineObl`** (ZGlueB4:26): `∀ σ, τ₁ ≤ σ → σ < τm → BS σ → UFine (bsCanon …) Bf σ`. This is **not** the shape of
    `uFine_statement`, which also needs `NumU` and `UInputs B K σ` and concludes `UFine B BhFine σ`. Discharging it needs
    (a) `UInputs` at bsCanon from BS plus ZoneIIIData (uInputs_bsCanon is 11/13; zoneIIIBox/rampNorms come from `hZ`),
    and (b) `Zone3V2.Bf = BhFine`. Three separate defs carry identical literals: `Zone3V2.Bf`, `LemmaU.Bfine`
    (Closure:37) and `LemmaU.BhFine` (Spec:51); the equality is a funext + cases one-liner. This is M11 glue, expected,
    and not a defect of M9 (F-3).

## 2. QLinkC / NumUCanonOC
- Regeneration: `gen_qlinkc.py QHLink.lean <scratch>` ("100 fields; 98 in QLinkC") followed by `cmp` against the
  on-disk file: **byte-identical**. The parser aborts on any unparsed line, and `QLinkC.toQLink` is a `where` instance
  that must name every QLink field, so the compile guarantees completeness. Every field except the two is `:= h.<n>`.
  `R_ratio := R_ratio_of_L_max h.L_max` (PURRatio:91, guarded) and `qD_summable := qD_summable_holds` (PUQLinkR:33,
  guarded, unconditional).
- `NumUCanonOC := (NumUHair QHair ∧ QLinkC QHair) ∧ QLinkOuter QoHair`, and `numUCanonO_of_C` proves `OC → O`. So OC is
  **equivalent** to NumUCanonO (the converse is projection), neither weaker nor stronger. The `_holdsC` theorems are
  one-line corollaries.
- Satisfiability (non-vacuity) of the remaining 98 fields:
  - 71 fields are route [C] (B&B certificate premises). Their literals are the u_export / uexport_outer values pinned in
    manifest_v40 (U12_gen byte-equal NumUHair*). Domain faithfulness was established in R_QH/R_QHO and not redone here.
  - 26 fields are route [L] (Lean-provable, not yet proved). Of these, `R_ratio` is now dropped and 24 **remain as
    premises** (see N-2): D28phi28, phi28, ell1_lo, Fa_0_base/ramp, deltaU_0..2, exp_0p6, U1_84, 14 U1_c*, pU1_3795.
    I rechecked all 24 independently with mpmath at 50 digits against the QHair literals. All hold, with rooms
    between 2.0e-8 (ell1_lo, a lower bound) and 4.8e-6 (deltaU_1); every U1 cell has room ≥ 3.5e-10. Fa_0 is trivial
    (sup |(1+f²)^-2| = 1 ≤ 1.000000049).
  - So NumUCanonOC is satisfiable by the certified values, modulo the [C] certificates.

## 3. propU_cell (PUM9Core:79)
- Hypotheses: BS, UInputs, NumUHair QHair, QLink QHair, QLinkOuter QoHair, HairKEq, |cθ| ≤ 1 with SlopeOn, CellGood U a,
  τ₁ ≤ τρ ≤ σ, 0 < ρ, a ≤ ρ/λ(τρ), launch persistence, LaunchSpec, and `centreB U j ≤ Bb j`. All are supplied at the call
  sites in PropU from the Spec premises, the dispatcher and the cell lemmas. None is `False`-like, and no hypothesis
  survives into the final theorems.
- Every spec handed to `propU_of_specs` is produced by a named proved unit:
  - UReg: `Reg.uReg_of_inputs`.
  - ConvSpec: `CellGood.conv` → `ConvU.convSpec_<c>`.
  - CubicSpec: `cubicSpec_of` + `cubicHyp_of_inputs`.
  - CoupSpec: `coupSpec_holds`.
  - OuterSpec: `outerSpec_oPU` + `outerTimeHyp_of_uInputs`.
  - ForcSpec: `forcSpec_of` + `PhiOf_anti` + `CellGood.phi`.
  - PointSpec: `pointSpec_of_parts` with energyIdSpec_EdSide (rfl by construction of the side record `sdM`, as reviewed
    in R_PUT), transportSpec_puTerms, baseSpec_of_inputs, innerSpec_puTerms + innerHyps_of_inputs, outerPtSpec_puTerms
    with outerPtHyp_of_inputs, outerCoefPt_of_box and outerBox_of_inputs, and forcPairSpec_of.
- The conclusion goes through `energyU_le_of_propULevel` (PUAssembly:410). `PropULevel` bounds
  `EU B ρ j τ = energyU B.lam1 (B.lam τ) ρ (B.v τ) j` (PUSpec:66,165), plus nonnegative damping/absorption terms, by
  `centreB U j`. So the bound is on the real Lemma U energy of the trajectory, not a junk or side object. `Sd` enters
  only through `UReg.E_deriv` (HasDerivAt of the true `EU`), so the side record cannot trivialise the energy.
- The universal statement `ConvProd U a` (∀ B ρ τρ σ …) inside `CellGood` is strong, not weak. It is produced by the
  ConvU cell theorems, using `le_trans (by norm_num) hyc` to pass from the cell end `a` to the theorem literal
  (168.67 vs 16867/100 handled by an explicit `rw`).

## 4. Cell assignment
- **Crude.**
  - The dispatcher `LD.launch_dispatch` (PULaunchDispatch:295, reviewed in R_W6LU) covers every launched centre. When
    ρ ≥ 56λ₁, `launchSpec_presentCell` returns a member of `presentCells` with ρ/λ₁ ∈ [a,b] and τρ = τ₁. Otherwise the
    centre is late: τρ comes from `Launched`, ρ = 56λ(τρ), U = uLit_late.
  - Late: `cellGood_late : CellGood uLit_late 56`; `hyc : 56 ≤ ρ/λ(τρ)` is computed exactly from `he` (PropU:62).
  - Present: `cellGood_present` case-splits all 18 members of `LD.presentCells`. The rcases needs exactly that list
    length and order, so a mismatch would not compile. Each gives `cellGood_<c>` and `centreB_<c>` from PUArith
    `centreB_le_Bh_<c>` (K2).
  - `rw [hK.2.1 j]` turns `K.Bh j` into `hairK.Bh j`, so HairKEq is used for Bh exactly as F-1 of LU_PLAN demands.
- **Fine.**
  - From ρ ∈ [150λ₁, 168.67λ₁]: `hlo : 150 ≤ ρ/λ₁` and `hhi : ρ/λ₁ ≤ 16867/100`.
  - Split `le_or_gt (ρ/λ₁) 159`: [150,159] → c150_159 with `launchSpec_c150_159 ⟨hlo,hb⟩`; (159,168.67] →
    c159_16867_100 with `⟨hb.le,hhi⟩`. Both endpoints, and 159 itself, are covered.
  - The conversion lower ends 150 and 159 are ≤ ρ/λ₁ = ρ/λ(τ₁).
  - The bounds come from `centreB_le_BhFine_all` (both cells, all three levels; the goal `≤ BhFine i` reduces by defeq
    of the pattern-matching def).
  - Persistence uses `Launched.of_present` (56λ₁ ≤ 150λ₁ ≤ ρ ≤ 168.67λ₁ ≤ rChi·λ₁).
  - Bypassing the dispatcher here is correct, because at 150 or 168.67 it could return a neighbouring cell that only
    has (K2), not the BhFine bounds.
- Regeneration: `gen_cells.py <scratch>` followed by `cmp`: **byte-identical**.

## 5. Axioms / forbidden tokens
- Guards (`#guard_msgs in #print axioms`) are present in all four files, each `[propext, Classical.choice, Quot.sound]`:
  - PropU: uCrude_holds, uFine_holds, uCrude_holdsC, uFine_holdsC, launch_dispatch_in.
  - PUM9Core: propU_cell.
  - PUM9Cells: cellGood_late, cellGood_c150_159, cellGood_c159_16867_100, cellGood_present.
  - PUQLinkC: toQLink, numUCanonO_of_C.
  Since sorryAx would appear in the axiom list, these guards cover the entire transitive closure.
- Token scan of the full import closure of PropU (539 modules):
  - The tokens sorry, admit, axiom, native_decide, implemented_by, maxHeartbeats, opaque, unsafe, extern,
    Classical.arbitrary/ofNonempty, Inhabited.default and `partial def` occur only inside docstrings ("No
    sorry/admit/axiom/native_decide", "axiom checks").
  - Code-level `set_option`s: pp.parens; linters; `hygiene false in` (PUBaseAlg:31, a macro, harmless); the known
    `maxRecDepth 100000` in ConvSweepLink/ConvSweepData (committed, R_W2LU nit).
  - None in the four M9 files beyond pp.parens.

## 6. Were the compiles real? (olean timestamps)
- Each M9 olean is newer than its source:
  - PUQLinkC: src 09:22:49, olean 09:25:31 (~160 s, matching LOG "155 s").
  - PUM9Core: src 09:22:07, olean 09:26:02.
  - PUM9Cells: src 09:26:18, olean 09:26:51.
  - PropU: src 09:28:09, olean 09:28:32.
- The hc_tools output files at 09:22/09:25/09:26 are empty (all guards silent). The 09:28 one contains only the three
  `#check` lines. That is consistent with genuine `lean -o` runs that succeeded, and the short times are plausible
  because every import was already an olean.
- A closure check (script: each module's olean newer than its source and than each imported olean) over the 539
  modules finds **3 stale edges**:
  1. PUBaseScal (olean 08:12) < PUBaseDag (olean 09:06). PUBaseDag was rewritten at 09:05 by a CRLF→LF normalisation
     only (R_W5LU B-4, R_W6LU O-1: byte-identical after stripping \r). Substance is unaffected.
  2. PUBaseWt (olean 00:16) < PUInner (olean 07:25). PUInner was rebuilt at 07:25 (All11 build) from a source unchanged
     since 23:41.
  3. PUBaseAlg (olean 23:50) < PUAJets (olean 07:23). Same reason: source unchanged since 23:04.
- Raw `lean` does not re-check imported oleans for consistency, so the end-to-end claim is formally established only
  by one `lake build` of an aggregator containing PropU (F-1).

## Findings
- **F-1 (PropU, build/records; must do before calling Prop. U "proved" or committing).** Add the aggregator (All12)
  containing PropU and run one `lake build`. This closes R_W6LU O-1 and the 3 stale edges above. REPORT.md already
  lists it as owed. I expect no failure, since the stale edges are LF-only or unchanged-source rebuilds.
- **F-2 (glue, M11).** State `hairKEq_bsConsts : HairKEq (Cells.bsConsts T τ₁ Glue.hairK)` (rfl). If the top-level
  premise is to be `NumUCanonOC`, add the matching `launch_statement NumUCanonOC` wrapper (only `launch_of_canonO` at
  NumUCanonO exists, PUBridge:139). EndgameCanon5 needs hUc and the launch antecedent at the *same* `NumU`.
- **F-3 (glue, M11).** `UFineObl` requires deriving `UInputs` at bsCanon (needs hZ / ZoneIIIData for zoneIIIBox and
  rampNorms, and σ < τm via ModPath) and proving `Zone3V2.Bf = BhFine`. Consider retiring the three duplicate
  BhFine/Bfine/Bf defs in a later cleanup.
- **N-1 (PUM9Core, doc nit).** The CellGood docstring says "`Ê, C0, C1` of hairK", but the structure has only the `Eh`
  field. C0/C1 enter through the concrete `uLit_<c>` (checked by `upos_lit`'s anonymous-constructor type). Reword.
- **N-2 (records).** NumUCanonOC still carries 24 route-[L] QLink fields (closed-form scalars; listed in §2) as
  premises. They are true (mpmath recheck here) and are not B&B certificates. Either prove them in Lean (cheap: `exp`
  and `log` bounds plus rpow) or record them in the ledger as "[L], premise until proved", so that the HairclipMain
  certificate list does not mislabel them as certified.
- **N-3 (records).** REPORT says "No internal hypothesis survives"; I confirm this. Its sentence that
  `HairKEq K (rfl at bsConsts …)` is "rfl" is true but not yet a stated lemma (F-2).

## Bottom line
`uCrude_holds`/`uFine_holds` prove the committed Prop. U targets at `NumUCanonO` from the reviewed units, with no hidden
premise and a correct, complete cell assignment (crude: late plus 18 present cells via the dispatcher; fine: [150,159]
∪ (159,168.67]). They are conditional only on the certificate structure (71 [C] fields, 24 true [L] scalar fields, and
QLinkOuter), BS, UInputs and HairKEq. What remains is one lake build (F-1) and the M11 glue (F-2, F-3).
