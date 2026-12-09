# Review R_A: Track A (improve) and the H-J-W unit (Dec 9 2026)

**Verdict: OK WITH FIXES, nothing blocking, nothing false found.**
The five improve indices are stated exactly as `improve_statement` wants them and their proofs are not circular.
One wiring step is larger than the reports say (F-1): `hjw` cannot be fed into improve by plain glue, it needs a
second nested first touch. `HJWCert` is a genuine fixed-number certificate and is faithful to the stage.

Scope and limits of this review:
- Read-only; no Lean compile, no repo edit. Repo `C:\Users\micahw\hairclip`, HEAD 2e66bc2, files untracked.
- Source hashes of the 5 A3 files and 6 HJW files equal `A3/SOURCES_SHA256.txt`, `HJW_L/SOURCES_SHA256.txt`;
  the A1/A2 hashes equal the report prefixes.
- Read in full: ModSharpNum, ModSharp, B1cPeakCanon, ModHypRep, A3Base, A3SAHyp, A3Improve, A3Seg, HJW/Defs, HJW/Num.
- Read statements and headers only (proof bodies not read): B1cPeak:60-252, ModSharpCanon bodies, A3Slope body,
  HJW/Phi:120-458, HJW/Window:210-342, HJW/Bridge:75-146. For these I rely on the recorded rc=0.
- "Compiled" below means the per-file `lq_hc.sh` logs (A3/logs, HJW_L/out). A1 and A2 keep no compile log, only
  LOG.md lines. No lake build yet.
- Exact checks [cert, exact rationals]: `R_A/chk_exact.py` (rerunnable, reads only `hjw_export.json`); gates
  `A3/gate/a3_gate.py`, `seg_gate.py` rerun into a scratch dir, ALL PASS. `a2_gate.py` and `lean_arith.py` were not
  rerun (they write into their own record dirs).

## Per-file verdicts

| file | verdict | note |
|---|---|---|
| Glue/ModSharpNum.lean | OK | witnesses closed by `norm_num`; coefficients tied to `eiC`/`modC` by `rfl` in ModSharp:63-68, 78-83 |
| Glue/ModSharp.lean | OK | `deriv_law` (:207) correctly turns the one-sided law into `deriv` at interior points |
| Glue/ModSharpCanon.lean | OK | the two `example`s (:43-48) are real type checks of `SAHypT.ab`, `SAHypT.alpha_mod` |
| Glue/B1cPeak.lean | OK | `peak_norms` (:41) carries `B ≤ 1.679e-5` as stated |
| Glue/B1cPeakCanon.lean | OK | `.b1c`, every σ incl. τ₁, level-1 members only |
| Glue/ModHypRep.lean | OK | `.f2`, every σ incl. τ₁; `_A15` forms for `.b1c`, `.f2` |
| Glue/A3Base.lean | OK | σ = τ₁ cases done by hand (:132-136, :153-161) |
| Glue/A3Slope.lean | OK | statement only read |
| Glue/A3SAHyp.lean | OK | the structure literal at :139-161 is the real `SAHypT` type check |
| Glue/A3Improve.lean | OK WITH FIXES | F-1, F-6 |
| Glue/A3Seg.lean | OK | thin rows as gated |
| HJW/Defs.lean | OK WITH FIXES | F-2, F-3 (docstring wording), F-4 |
| HJW/Phi.lean | OK | first 120 lines + statements |
| HJW/Num.lean | OK | F-4 note |
| HJW/Window.lean | OK | |
| HJW/Bridge.lean | OK WITH FIXES | F-1 (hypothesis `Be0`), F-5 (stale docstring) |
| HJW/All.lean | OK | |

## Check (1): the improve indices

`improve_statement` (Glue/BootstrapInst.lean:308) is
`∀ σ, (σ : WithTop ℝ) < τmod → BS … K σ → ∀ i, ∀ τ ∈ Icc B.τ₁ σ, bsQ S Ds B i τ ≤ bsC' K i`, and the endgame uses it
at `bsCanon`, `K = bsConsts A15.table τ₁ hairK`, `τmod = toWithTop τm` (Glue/EndgameCanon4.lean:51-52).

| index | theorem | conclusion form | σ = τ₁ | at production K |
|---|---|---|---|---|
| `.b1c` | `improve_b1c_bsCanon_A15` (ModHypRep:220) | exact | yes | yes, any K₀ |
| `.f2` | `improve_f2_bsCanon_A15` (ModHypRep:237) | exact | yes | yes, any K₀ |
| `.b2E j`, `.b2core` | `improve_b2_bsCanon` (A3Improve:255), `_Z3` (A3Seg:136) | exact, as a conjunction per τ | yes | generic K; `hKE` by `hairK_Eh_eq`, `hLP`, `hAB` as in A2 |
| `.b3bc` | `improve_b3bc_bsCanon` (A3Improve:296), `_of_uCrude` (:376) | exact | yes | generic K; `hBh` holds with equality for `hairK` |

- All five quantify `σ < toWithTop τm`, take `BS … K σ`, and range over `Icc (bsCanon …).τ₁ σ`. No `τ₁ < σ` is assumed.
- `bsConsts` only overwrites `alphaBar`, `Lbar`, `twoC` (Cells/BSBridge.lean:44), so `Eh`, `Bh`, `C0`, `C1` of `hairK`
  survive. `hK0` of `uInputs_bsCanon` holds with equality at `hairK` (HairConsts.lean:60-67).
- **Not circular.** Each index uses members at level 1 only, plus the solution clause and hand-off data:
  - `.b1c`: `be0_window_bsOfMod` at r = 1 from member `s0` (B1cPeakCanon:58-64). It does not use `Be0`.
  - `.f2`: `ModHyp2` at a representative, `MemOthers`, Λ ≤ peak², |α| ≤ α₁.
  - `.b2*`: `SAHypT` at σ from `BS(σ)` + gaps, Theorem A; `(c)`-chart via member `s1` at level 1 (A3Improve:249).
  - `.b3bc`: `uCrude_statement` at σ with `UInputs` at σ.
  None of them calls `improve_statement`, `TrajObligation*` or the BeBox induction. But see F-1 for what the
  open `hjw` premise will need.
- Owed (small): `_A15` wrappers for `.b2*`, `.b3bc`, and one theorem assembling the five into
  `improve_statement …` by cases on `i` (F-6).

## Check (2): the premises left open

Genuine remaining units, each named plainly as a premise:
- `uCrude_statement NumU …` + `hNum : NumU` (A3Improve:381-382). Prop. U, track U. `NumU` is still a free `Prop`.
- `zoneIIIBox_input`, `rampNorms_input` (A3Improve:351-352). D5a.
- `SAGapsZ3.seg3`, `.box_out` (D5a), `.outer` (Lemma N) (A3Seg:91-95).
- `SAGapsZ3.hjw_int`, `.hjw`: produced by `HJW.hjw_bsCanon`, not yet wired (F-1).

Pure fixed-number certificates (statements about fixed functions and literals, no trajectory):
- `HJWCert` (HJW/Defs.lean:113). See check (3).
- `DProfFactsC (−σ_tip) D` (SAD1/ChartTrue.lean:84): bounds for all |α| ≤ α₁ on fixed y-ranges. The cert
  `step4/p2/v33/b0_dprof.py:32` uses `X0 = X0V.union(-STIP)`, so the true reading is covered on [14, 28] and the
  core. I did not check the sliver ends `[14 − ws19, 28 + ws19]` in the true reading; there is no `@cert` tag.
- `NumD1`, `NumD1L2`: unchanged, pinned in manifest v39.
- Already on the endgame list (not new): `Num.TipS`, `ArmRampS`, `ArmCoreS`, `NumEIW`, `E02Num`, `NumSpectral`,
  `ModHairNum2`, `TipEncl`, `ChartNum`, `DProfFacts`, `SigmaTipBox`.

**No certificate premise turned out to be a trajectory or analysis fact.** The one borderline case is F-2: `HJWCert`
contains two structural facts beyond the B&B number.

## Check (3): HJWCert

- **Faithful to the stage.** `hjw_stage.py:83-88` runs one `bb.bound_cell(0, α_U, L_U, L_U)` with θ = 0.05, δ = 0.2,
  `L` dropped; `closure.py` builds `NEG·(1−δ)` with the θ-reduced V-coefficients (`rhs_iv.py:40, 306-308`). This is
  Lean's `hPart = H − (1−δ)(NEG − θ·NEGV)` (Defs.lean:58). The tail anchor is `[L*, 1.01 L*]` at `a*`, `r₁* < 0`.
- **Literal directions** [cert]: `aU ≤ double(0.00016)`, `LU ≤` raw, `aT ≤` raw `a*`, `LT ≤` raw anchor top,
  `r1U ≥` raw, `r1T ≥` raw, `PhiU`/`PhiT ≥` the exact Φ, and the exact Φ is evaluated at α ≥ the Lean literal.
- **floors=True vs Lean floors-off (D-6): acceptable, and in fact no difference at all here.** The `floors` flag only
  adds terms to `L` (`rhs_iv.py:228, 340-358`); in drop-L mode `L` is multiplied by 0 (`rhs_iv.py:308`). So the
  certified `H` and `NEG` are the same expressions with either flag. The docstring and report should say this
  instead of "same convention as CellsCert" (F-3).
- **κ²N ≤ a*²: OK.** It is an exact rational inequality decided in the kernel (Num.lean:86), relative room
  1.03e-24. It is not a float comparison, and the same inequality is already part of the committed `tableCheck`
  (Cells/Defs.lean:208). It breaks only if the table's κ, N or `a*` literal is edited (F-4).
- Other table facts used [cert]: `N + 2C′ ≤ L_T`, `N + 2C′ ≤ L_U` (ratio 0.99629), `peak² ≥ L_U` (×1 + 5.2e-7).

## Check (4): thin rows

| row | value [cert] | carried as |
|---|---|---|
| seg Z1: `0.52 + p·c_U·α₁·350·1.202 ≤ 0.61` | ratio 0.99085 | `SAHypT.box_seg` literal 61/100 (A3Seg:80-87) |
| seg Z0: `0.16 + 1.46343e-8·350·1.202 ≤ 0.161` | ratio 0.99383 | literal 161/1000 (A3Seg:73-77) |
| `B ≤ 1.679e-5` on the ellipse | `peak²/ε` over `(1.679e-5)²` = 0.99964 | `peak_norms`; consumers use 1.679e-5 only |
| (a,b) row ≤ ā | ×1.055 (report; kernel `norm_num`) | `SA.abar = 2.140390000000001e-7`, the `SAHypT.ab` literal |
| H-J-W slopes `X_s ≤ θ n_m s_m` | ×(1 + 1.6e-5 … 2.2e-5) (report) | `hjw_num024`, `hjw_num1` (kernel) |

All are closed by the kernel against the literals the consumers use. The seg rows are thin only because the member
bounds (0.52, 0.16) sit close to the `SAHypT` box literals; `1.202³² ≥ 350` and `p − 1 ≤ 1/32` hold.

## Check (5): SAHypT type checks

Real. `saHypT_bsCanon` (A3SAHyp:139-161) builds the structure field by field, and `HJW/Bridge.lean:298-303` updates
`hjw` in an arbitrary `SAHypT`. Both elaborate against the committed `SAD1/HypT.lean:32-59`. The Bridge `example`
takes an `SAHypT` as input, so it checks the type of `hjw_of_trajHyp` only, not that the field is produced.

## Findings

**F-1 (should fix before `.b2*`/`.b3bc` count as closed modulo units). Wiring `hjw` needs a nested first touch.**
- `improve_b2_bsCanon` asks for `hgap : ∀ σ, τ₁ ≤ σ → BS σ → SAGaps … σ` (A3Improve:268-271). `uInputs_bsCanon`
  asks for `SAHypT` at σ (A3Improve:348), so `.b3bc` inherits the same need.
- `hjw_bsCanon` needs `Be0` (`|w′| ≤ 0.0153` on [34.25, 60]) on the whole window (HJW/Bridge.lean:253-257), because
  `TrajObligationJB` has it in its antecedent.
- `BS(σ)` alone gives only `0.0153 + 1.1e-5` (B1cPeakCanon:58-64), so `Be0` does not follow directly.
- It closes by the same pattern as `Traj.trajObligationJ_of_be`: if `beQ ≤ 1` on [τ₁, t] then `TrajHyp` on [τ₁, t],
  `hjw` at t, `SAHypT` at t, `.b2core ≤ 0.6` on [τ₁, t], hence `beQ ≤ 0.601`; base t = τ₁ by `hjw_degenerate`;
  continuity by `contOn_beQ_bsOfMod`. The pieces exist and are pointwise in σ (`saHypT_bsCanon_gaps`,
  `improve_b2_of_SAHypT`). The other gap fields at t must come from `BS(t)` only, which D5a and Lemma N allow.
- No logical circle: improve ⇐ `TrajObligationJB`; `TrajObligationJ` ⇐ `TrajObligationJB` + improve.
- A3_REPORT's "glue only" understates it. My estimate: 150-300 lines [est].

**F-2 (wording, and scope of the owed evaluator). `HJWCert` holds two facts besides the B&B number.**
- `HJWCellBound` (Defs.lean:83) drops `lo ≤ lyap` and bounds by `max(r1, 0)·hi`. Below the certified shell this is
  `tail_cert` mode s (`H/s²` nondecreasing), which `CellsCert` keeps as the separate premise `JointScaling`.
  The stage reran mode s in θ/δ/drop-L mode (`hjw_stage.py:103-108`); that log and `tail_cert.py` are unpinned.
- It quantifies over unbounded `D4`, `V4`. That is the radial lemma (`bb.py` `find_qstar`/`qcut`, with
  `radial_factor = (1−δ)(1−θ)`); mode `radial` was not rerun in θ/δ mode. Degrees do not depend on θ, δ.
- States with `lyap = 0` and `D4, V4 > 0` are reached only as a limit, so continuity of `hPart` is used.
- These are fixed-function facts, so the premise is still a certificate. The docstring should list them, and the
  independent evaluator must cover the full region, not one shell.

**F-3 (wording).** Replace the D-6 sentence in Defs.lean:17-21 and HJW_L_REPORT "Remaining hypotheses 1" by the
exact statement in check (3).

**F-4 (minor).** `HJW.aT` and `Cells.A15.an_astar` are the same literal typed twice (Defs.lean:100,
Cells/Table.lean:309). Define one from the other, or add an `rfl` lemma, so a table edit cannot desynchronise them.

**F-5 (stale text).** HJW/Bridge.lean:30 and HJW_L_REPORT item 2 say `interp` has no producer. `A3.interp_bsCanon`
(A3Base:296) now produces m = 1 and m = 3.

**F-6 (records).**
- Add `_A15` wrappers for `.b2*`, `.b3bc` and the assembled `improve_statement` theorem.
- A1 and A2 keep no compile logs. Aggregator + `lake build` owed for all 17 files (the per-file tool's
  `autoImplicit` setting is not recorded).
- Unpinned: `hjw_export.json` (3282c0f6…), `hjw_stage.py`, `tail_cert_log.txt`, `tail_cert.py`, the A2/A3/G_ELL gates.
- `DProfFactsC`: add a `@cert` tag and check the sliver ends in the true reading at pin time.

## Not checked
- Whether the Lean `Cells.totS_H` equals the verifier's `H` term by term (same status as `CellsCert`; evaluator owed).
- The B&B run itself (not rerun; 165 s per run, double run recorded by the stage).
- The (a,b) ×1.055 and slope ×1.00002 ratios were taken from the reports; their inequalities are kernel-checked.
