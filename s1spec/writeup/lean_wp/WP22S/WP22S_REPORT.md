# WP-22-S report: cells ⇒ B1, tail lemma, reflected integral (statements)

**Status: statement layer compiled; ready for independent review. No WP-22 proof of the first-touch lemmas started.**
28 Nov 2026. Repo `/mnt/c/Users/micahw/agents/lean/CWFlow`, new untracked files in `CWFlow/Hairclip/Cells/` only
(9 files, 1,397 lines, of which `Table.lean` 599 lines GENERATED). No existing file edited, no commit.
Every file compiled alone with `lq.sh <file> 4000`, in dependency order after the last edit
(`logs/compile_seq.txt`: all rc=0, 15–20 s each). No sorry/axiom/native_decide/implemented_by/maxHeartbeats.
`int_lint` 0 hits, `int_plus_lint` 0 hits (9 files). Guards: std axioms only (6 `#guard_msgs`).
`numerics_table.py --strict --lean-dir …/Cells`: **98 tags, 98 OK, 0 FAIL, 0 UNREADABLE**; 2 certificate files not
pinned (findings F-3, F-4). Hashes: `SHA256SUMS_lean.txt`. Log: `LOG.md`. Printed statements: `logs/print_Statement.txt`.

## Files

| file | content |
|---|---|
| `Cells/ExpQ.lean` | `expTQ/expUpQ/expLoQ` in ℚ (structural recursion); `exp_le_expUpQ`, `expLoQ_le_exp` **proved** from `Real.exp_bound` |
| `Cells/Defs.lean` | `VState`, `lyap`, `Rhs`, `AlphaEq` (`β`, `betaQ`, `nonnegB`), `Cell`, `Step`, `Tail`, `Table`; the Bool checks `stepCheck`, `marchCheck`, `tailCheck`, `startCheck`, `tableCheck`; barriers `LbarL/abarL`, `Lbar`, `abar`, `tailStart` |
| `Cells/Table.lean` | GENERATED (`tools/gen_cells.py --lean`, byte-identical on rerun): `AEq.*` (α-equation constants, `F0`, `twoC`), `A15.table`, `A125.table`; one `def` + certificate tag per certificate number |
| `Cells/TableCheck.lean` | `tableCheck_A15`, `tableCheck_A125 : …tableCheck = true` **proved** by `decide +kernel` (seconds) |
| `Cells/Statement.lean` | `MarchCellBound`, `AnchorBound`, `CellsCert`, `JointScaling`; `reflZ`, `reflected_integral_statement`, `reflected_Y_statement`; `Traj`, `TrajHyp`; `march_step_statement`, `ellTail`, `tail_statement`; **`cells_B1_statement`**; short facts (`reflZ_self`, `lyap_smul`, `lyap_nonneg`, …) proved |
| `Cells/BSBridge.lean` | `stateOf`, **`lyap_stateOf`** (`Lyap(norms w) = Lam S w`, proved), `bsConsts`, `trajOf`, `MemOthers`, `TrajObligation`, **`firstTouch_of_cells`** (proved from `cells_B1_statement`) |
| `Cells/Sanity.lean` | non-vacuity: toy `totS = −F₀ − Lyap` satisfies `CellsCert` + `JointScaling` for both tables; constant trajectory satisfies `TrajHyp` (proved) |
| `Cells/All.lean` | aggregator (not in any committed `All*.lean`) |

Records: `tools/gen_cells.py`, `tools/gen_lean.py` (exact `Fraction`, nice 19, 52 MB, 0.2 s), `out/cells_table.json`
(every value exact + provenance, sha256 of inputs, all 211 chain checks with margins).

## Statements (headline)

* `cells_B1_statement T`: `T.tableCheck = true → CellsCert totS T → JointScaling totS → TrajHyp T totS τ₁ σ s C′ S′ tr →
  ∀ τ ∈ [τ₁, σ], |α(τ)| ≤ T.abar τ₁ τ ∧ Λ(τ) ≤ T.Lbar τ₁ τ + 2C′`. No B1(a,b) assumed on `[τ₁, σ]`.
* `march_step_statement`, `tail_statement`: generic first-touch lemmas for one step / the tail, with the real-form
  conditions that `stepCheck` / `tailCheck` imply.
* `reflected_integral_statement` (Lemma `F:lem:Z`: `Z(τ₁)=0`, `0 ≤ Z ≤ 2C′`, `Z` continuous,
  `Z(t) − Z(t₀) ≥ 2∫(φ − s)`), `reflected_Y_statement` (`Y = Λ − Z` continuous, `Y ≤ Λ ≤ Y + 2C′`, `Y(t) − Y(t₀) ≤ 2∫G`).
* `firstTouch_of_cells` (proved): `cells_B1_statement T` + table check + certificates + `TrajObligation` ⇒ for every
  `σ < τ_mod`, members other than B1(a,b) on `[τ₁, σ]` ⇒ `MemNoGap` (B1(a,b) of `BSMembers.lean`) on `[τ₁, σ]`, with
  `BSConsts.alphaBar/Lbar/twoC := T.abar/T.Lbar/T.twoC`. This is WP-10's `BootstrapHyp.first_touch` in Step3 form.

## Cell family: count and sizes

Used for B1 (from `runs/P/rate_table_fin13v4c_a*.json`, `oracle_rows`): march cells (floors on) + 1 tail anchor
(floors off). Unused rows: the rejected tail attempts (floors off, `U > −0.002`) and the V1 row.

| table | march cells | Lean steps | anchor | B&B leaves (cells + anchor) | oracle rows (used/all) |
|---|---|---|---|---|---|
| α₁ = 1.5e-4 | 10 | 11 (10 + extension) | row 19 | 17,552 + 1,527 = 19,079 | 11 / 21 |
| α₁ = 1.25e-4 | 9 | 10 (9 + extension) | row 17 | 15,766 + 1,519 = 17,285 | 10 / 19 |

Cell sizes (α₁ = 1.5e-4): α box upper ends 1.6e-4, 1.5e-4, 1.3e-4, 1.1e-4, 1e-4, 8e-5, 7e-5, 6e-5, 6e-5, 5e-5;
Λ boxes `[Ly_lo, Ly_hi]` of relative width 5.2e-2 (cell 0) down to 5.0e-3 (cells 8, 9), all within
`[2.4975e-15, 2.8180e-15]`; `U` from +3.04e-2 down to +2.27e-4; `D` = 0.0813 then 0.6. Anchor: `a* = 3.6845925e-5`,
`Λ ∈ [2.80755e-15, 2.83563e-15]` (`η = 0.01`), `U_s = −2.679225e-3`; q* = 128 everywhere. α₁ = 1.25e-4: α 1.3e-4 → 5e-5,
widths 5.2e-2 → 2.4e-3, anchor `a* = 3.5805616e-5`, `U_s = −2.850927e-3` (full table in `LOG.md` run output and
`out/cells_table.json`).

Tightest Lean chain checks [exact rational, decided by the kernel] (α₁ = 1.5e-4 / 1.25e-4): `a_cell` (barrier `< aup`)
×1.0070 / ×1.0269; `L_hi` (C2, relative) ×1.00101 / ×1.00097; `L_lo` ×1.0010; anchor upper end (C4) ×1.00998 / ×1.00997;
anchor lower end (`L* ≤ N`) ×1.0000227 / ×1.0000306; tail start `aN ≤ κ√N` ×1.026 (squared); pad (C3) ×1547 / ×2236;
whole-tail α-condition (C5) ×1554.4 / ×1512.1 (cf. `flux2_cert.json` C5 ×1554.46 / ×1512.16). The Lean barrier
reproduces the verifier's: march-end `L` equals `L*` to 10 digits; `ρ`, `L_F` equal; `κ` lower by 1.1e-5 rel.

## DESIGN (for the reviewer)

**D-1. The verifier's right-hand side is a parameter `totS : Rhs = ℝ → VState → ℝ`.** It stands for
`rhs_pn(al, A, B, D4, V0, V2, V4, floors=False)` (`H + L − NEG`) of `fin13v4c` with the production environment
(`run_v4c.sh`), at coefficient level 2.5e-4 (`constants.v4_level(al.hi)`; every cell and the anchor have `α_hi ≤ 1.6e-4`,
so one function). The state is `x = (A, B, D₄, V₀, V₂, V₄) ∈ [0,∞)⁶`; `Λ = Lyap(x) = A² + εB² + μ(V₀² + ε_I V₂²)`.
`lyap_stateOf` proves that for the true norms this is WP-8's `Lam`. At WP-28, `totS` must be instantiated by a Lean
expression of `rhs_pn` (fidelity float check as WP-21-S did), and the energy obligation proved for it.
*Review:* is "one function at level 2.5e-4" right (the energy inequality then needs `|α| ≤ 2.5e-4`, a B1(c) member)?

**D-2. One hypothesis family for the certificates** (`CellsCert totS T`, kind `b`): for each step's cell
(`aup, lo, hi, U` = tagged literals) `∀ a ∈ [0, aup], ∀ x ≥ 0, Lyap x ∈ [lo, hi] → totS a x + F₀ ≤ U·Lyap x`, and for the
anchor `totS a x ≤ U_s Lyap x` (floors off). Literals are the certificate doubles rounded to 17 digits **on the safe
side** (box shrunk, `U` raised): `aup, hi, a*` dir=down, `lo, U, U_s` dir=up. Plus the structural hypothesis
`JointScaling totS` (`tail_cert.py`, row "joint, floors=False"; no number, cited, not tagged). The B&B claim itself
(`TAIL_LEMMA.tex` §6) is not checked in Lean (19,079 + 17,285 leaves of interval arithmetic on the verifier's code).
*Review:* is the floors split right: `tot(floors=True) = totS + μ(FLUX0 + ε_I FLUX2)` exactly in the production path
(`rhs_iv.py:229`; the `L` built before `L = Lv4` at `:305` is discarded with `K.NEW`; `ac0w V0` is under QUAD in `I0p`,
not a floor)? I read it so.

**D-3. Checkable table (rational, kernel-decided) with an extension step.** `tableCheck` is a `Bool` over ℚ; `exp`
enters only through `expLoQ ≤ exp ≤ expUpQ` (8 Taylor terms + Mathlib remainder, `|x| ≤ 1`), `√` through rational
`s` with `s² ≥ ·` (upper) or `s² ≤ ·` (lower). The Lean barrier is **not** byte-for-byte the verifier's:
(i) the α fixed point uses the cell level `aup` (the verifier used its sharper `a_up`, not recorded), `bb ≥ β(aup, hi)`;
(ii) step-end values are rounded up to 20 digits; (iii) `L₀ = Ly₁ = (5e-8)²` exactly (verifier `Ly₁(1 + 1e-12)`).
With (i)–(ii) the Lean march-end `α`-barrier is 3.6845983e-5 **above the anchor box `a* = 3.6845925e-5`** (rel 1.6e-6),
so the tail could not start (finding F-1). Fix: one **extension step** of length `1/20` on the last certified march
cell (still certified: `α ≤ 5e-5`, `Λ` stays in the cell by ×1.001) before the tail; the barrier then decays to
3.6377e-5 < a*. Consequence: the Lean tail starts at `τ_t = τ₁ + ΣD + 1/20` with normaliser `N` (the Lean march-end
`L`, `≥ L*` by ×1.0000227), `κ = a*/√N` rounded down. All other consumers of the barrier read the cell boxes
(`Ly_hi`), not the barrier values, so nothing downstream changes (`Lbar ≤ Ly_hi − 2C′` on each step by (C2)).
*Review:* acceptable that B1 is stated for the Lean barrier (`Table.Lbar/abar`) rather than the verifier's?

**D-4. B1(a) in the tail is `|α| ≤ κ√ℓ(τ)`** (= `a*·λ_s` with the *scaling* factor `λ_s = √(ℓ/N)`, not the frame
`λ(τ)`). `bootstrap_v44.tex:37` writes "`≤ a*λ` in the tail" (finding F-6).

**D-5. Integrated form, no a.e. derivatives.** `TrajHyp.energy` is
`Λ(t) − Λ(t₀) ≤ 2∫_{t₀}^t (totS(|α|, x) + F₀ − s + φ)` for all `τ₁ ≤ t₀ ≤ t ≤ σ` (from U-1's `C¹` and
(F:eq:star) by FTC); `Λ`, `α` continuous; `|α|` has a right derivative bounded by `−|λ̃||α| + β(|α|, Λ)` where `α ≠ 0`.
`reflZ` is the text's `Z` (`2 sup_σ ∫_σ^τ(φ − s)`); the reflected lemma gives `Z(t) − Z(t₀) ≥ 2∫(φ − s)` instead of
`Z′ ≥ 2(φ − s)` a.e. (precedent: WP-18b's comparison lemma).

**D-6. `F₀ = (1 − 10⁻¹²)·μ(FLUX0 + ε_I FLUX2)`.** The march certificates bound `totS + F₀^code` where `F₀^code` is the
double/interval product of the same numbers; lowering by 1e-12 rel makes `F₀ ≤ F₀^code` safe. The energy obligation
(flux lemma v2) must then give the degree-0 forcing `≤ F₀`; certified room ×4.8 (`FLUX2_IMPL_REPORT`).

**D-7. Trajectory hypotheses (`TrajHyp`) are the interface to the other packages**: `lyap_eq`, `x_nonneg` (bridge);
continuity, integrability (U-1); `φ ≥ 0`, window bound `∫φ ≤ C′ + S′(τ − σ)`, `S′ ≤ s`, `0 < s`, `2C′ ≤ 5.304e-26`
(flux lemma, (C0), (C1)); `energy` (E_I + E/E2/E0-additions + flux, Corollary `EI:cor`); `alpha_ode` (modulation
lemma; note its `β` contains `QBL·Λ`, i.e. the obligation includes `(A + W₁ + B)² ≤ qblSup·Λ`, finding F-3);
`init_L`, `init_al` ((H1)). `TrajObligation` states that the members other than B1(a,b) on `[τ₁, σ]` give `TrajHyp`
on `[τ₁, σ]` — the non-circular order of `bootstrap_v44.tex` Open Step 2. *Review:* field list complete? In
particular the box assertions of B1(c) are used only through `energy`/`alpha_ode` validity, not inside WP-22.

**D-8. Conditions (C2)–(C5) are inside `tableCheck`**, in the form the first-touch proof needs: (C2) strict
`max(L₀, L₀ē^x) + 2C′ < hi`; (C3) `max(U,0)·2C′ < (r′ − U)·lo`; (C4) as "the scaled state lies in the anchor cell",
`N(L_F + 2C′) < hi·L_F` and `lo ≤ N`; (C5) the whole-tail α-condition with the factor `1 + 2C′/L_F` and the monotone
split of `closure.py:181–186`. (C6), (C7) (integrals, other consumers) are not part of B1 and not here.

**D-9. Both production tables are encoded**; the bootstrap consumes one (`α₁ = 1.5e-4`, `bootstrap_v44.tex` B1 rows);
`cells_B1_statement` is generic in `T`.

**Not done (for WP-22 proper, est. 1.5–2.5k lines, 4–8 h):** proofs of `reflected_integral_statement`,
`reflected_Y_statement`, `march_step_statement`, `tail_statement`, the ℚ→ℝ transfer of `tableCheck` (casts,
`exp_le_expUpQ`), and `cells_B1_statement` for both tables by induction over the step list. Sanity check of the
statements' truth (by hand, `LOG.md`): each first-touch case uses only strict room that `tableCheck` provides
(α-touch: `β(aup, hi) < bb ≤ |λ̃|c`; Y-touch: (C2), (C3); tail: (C4) strict, (C5) strict, floor `ρL_F ≥ 2F₀` with
Gronwall).

## Findings

* **F-1 (Lean reproduction; not a verifier error).** The verifier's anchor box `α ≤ a* = fup(α_march-end)` has zero
  room; any reproduction that is coarser by one ulp in the α chain (here 1.6e-6 rel) cannot start the tail. Resolved by
  the extension step (D-3); note for anyone who re-derives the tail from the table.
* **F-2 (text, stale).** `TAIL_LEMMA.tex` is byte-identical in all verifier versions v3.1…v4c (sha c4ba1739): its
  "Data of the two production cases" table is the v3.1 data (α₁ = 1e-3, √Λ₁ = 3.5e-7, ρ = 0.00204), and the floor
  paragraph cites `lemmaS_cflux.json` "placeholder until Lemma S" (now FLUX0/FLUX2 from the flux lemma v2). The lemma
  statements themselves are what WP-22 uses.
* **F-3 (records).** `QBL = q_β · qbl_sup()`: `qbl_sup = 102637.09877316578` is recomputed in-run (`unc.qbl_sup`, 4000
  angle boxes) and stored in no pinned output; `qblSup` is tagged against `WP22S/out/cells_table.json` (recomputed by
  the same code, unpinned). Recommend exporting it in a pinned stage.
* **F-4 (records).** `v4bcert/out/r2_strip_ibp.json` (`STRIP_BETA_R2`) is not pinned directly in manifest_v38; only
  through the rate table's `args.inputs` (sha 0daa73c4…, matches). `numerics_table` reports it unpinned.
* **F-5 (statement form).** (C2) of `flux2_lemma_v44.tex:165` is "≤"; the first-touch argument needs "<" (holds with
  room ×5e7 in `(hi − L)/2C′`, ×1.001 relative). Wording only.
* **F-6 (text).** `bootstrap_v44.tex:37` "B1(a) … `≤ a*λ` in the tail": `λ` is the scaling factor `√(ℓ/L*)`, not the
  frame `λ(τ)` (also R3 review N-item). Suggest `|α| ≤ κ√ℓ(τ)`, `κ = a*/√L*`.
* **F-7 (interface).** The α-equation constants (`LAMT`, `BETA0 + BETA0_dlead`, `BETA1`, `BETAF`, `FN0`, `FN1`, `C3`,
  `QB`, `STRIP_BETA_R2`) enter WP-22 only as the constants of `TrajHyp.alpha_ode`; their certification is the modulation
  package's (WP-19/20). `LAMT = −0.2561532` is a typed literal (`constants.py:14`), tagged `dir=down` on `|λ̃|`.

## Open items

Independent review (fidelity of D-1, D-2, D-7 against `closure.py`, `rhs_iv.py`, `flux2_lemma_v44.tex`); then the
proofs listed above; `Cells/` into an `All*.lean`, `lake build`, commit (Micah). Pinning of F-3/F-4 inputs.


---

# Addendum (28 Nov 2026, after review R_WP22S: GO WITH FIXES)

Pre-copies of the WP-22-S state: `pre_R1/` (all `Cells/*.lean`, `cells_table.json`, SHA256SUMS),
`tools/gen_cells_pre_R1.py`, `tools/gen_lean_pre_R1.py`. Current hashes: `SHA256SUMS_lean_R1.txt` (12 files, 1,998 lines).

**R-1 done.** No extension step. `Step.au` is the level of the α fixed point (`max(a₀, c) ≤ au ≤ aup`,
`betaQ au sqhi hi < bb`); `au = a₀`, `bb = β(au)(1 + 1e-12)`. `rp` is the verifier's double `rr`, and `D` is the
verifier's double (exact). `nexp = 12`, digits 24, `N = max(L_end, anchor lo)`, which comes out as the anchor lo.
- Checks: 152 for A15 and 138 for A125, all pass.
- Every step-end value is ≤ the verifier's `alpha_next` / `sqrtL_next²`.
- `a_end/a* − 1` = −1.166e-12 (A15) and −1.156e-12 (A125); `N/L* − 1` = −2.63e-16 and −2.78e-16.
- The tail starts at the verifier's τ_t (5.481316940282387 and 4.881316940282386). This matches the reviewer's
  `noext_variant.out`.
- `stepCheck`, `Step` and `march_step_statement` were changed accordingly. `Table.lean` is byte-identical when regenerated.

**R-5 done.** `decide (0 < s.L0)` is now in `stepCheck`.

**R-3 done.**
- `AEq.lamtRes` is the exact double −0.2561532224577463, tagged to `v4bcert/out/e2_consts.json`
  `a_LAMT.lamt_residual_double` with dir=exact.
- `lamtRes_le : lamtRes ≤ −lamtAbs` is proved.
- `alpha_ode_of_modulation` (proved): from `α′ = λ̃α + β`, `λ̃ ≤ −lamtAbs` (the link `D.lamt ≤ −lamtAbs`) and
  `|β| ≤ bnd`, the field `alpha_ode` follows.
- (H1) source: `handoffAlpha = 1.1739e-4` and `handoffSqrtL = 2.29e-8`, tagged to step-4 `p2/out/h1slab/summary.json`
  (base values; the Ȳ correction is in `STEP4_RESULT.md:31–32`). `handoff_fits` (proved) shows both fit both tables.

**Proofs done.**
- `reflected_integral : reflected_integral_statement` and `reflected_Y : reflected_Y_statement` (`Cells/Reflected.lean`).
- `march_step : march_step_statement` (`Cells/MarchStep.lean`, by continuous induction).
- Tools in `Cells/Compare.lean`.
- All axiom guards show the standard three.
- `numerics_table --strict`: 101 OK, 0 FAIL. The 3 unpinned files are `r2_strip_ibp.json`, `e2_consts.json` and the
  own `cells_table.json`.

**STOPPED: `tail_statement` is unprovable as written.**
- It assumes `κ²N ≤ a*²` but not `0 ≤ a*`.
- If `a* < 0`, `AnchorBound` is vacuous (it needs `0 ≤ a ≤ a*`), and no other hypothesis bounds `totS`. So the
  conclusion fails, for example for a large positive `totS`.
- `tailCheck` has the same gap, so the generic `cells_B1_statement T` is false for such a `T`. For A15 and A125
  (`a* > 0`) it remains provable.
- Proposed fix, which needs an OK because it changes a reviewed statement: add `0 ≤ tl.astar` to `tail_statement`
  and `decide (0 ≤ t.astar)` to `tailCheck`. Both tables pass it.
- Still open: the tail proof, the ℚ→ℝ transfer of `tableCheck`, and `cells_B1_statement` for A15 and A125.
  Estimate: 600–900 lines, 3–5 h. Plan: `LOG.md`; the tail argument uses ℓ(s) − ℓ(t) ≤ ρ∫ℓ and the scaled anchor state.

**R-4 (records only; no text edited).**
- F-2: `TAIL_LEMMA.tex` is stale. Its production-data table and its F₀ placeholder date from v3.1, and the lemma's
  `β` lacks `QBL·Λ` and `STRIP`. `tail_statement` is the form actually used.
- F-3: `qbl_sup` is not pinned.
- F-4: `r2_strip_ibp.json` and `runs/P/tail_cert_log.txt` (the only record of `JointScaling`) are not pinned in
  manifest_v38.
- F-8 (new): `e2_consts.json` (source of `lamtRes`) is not pinned in manifest_v38.
- F-5, F-6: wording.
- The `closure.py` line references in `flux2_lemma_v44.tex` (and in the earlier Lean docstrings, now corrected in
  `Cells/`) are 2 lines low for the v4c file: cell call :131, pad :132, anchor box :164, anchor call :167,
  whole-tail condition :187, V1 point cell :224.
- R-2: `JointScaling` stays a hypothesis until WP-28; `tail_cert_log.txt` should be pinned.

## Addendum 2 (28 Nov 2026): `a* ≥ 0` fix and completion of the WP-22 proofs

**Statement change (approved by the coordinator; for the next review).** `tail_statement` gains the hypothesis
`0 ≤ (tl.astar : ℝ)`, and `tailCheck` gains `decide (0 ≤ t.astar)`.
- Reason: without them `AnchorBound` is vacuous when `a* < 0`, so `tail_statement` and the generic
  `cells_B1_statement T` are false.
- The concrete A15 and A125 results are unchanged in strength, since both tables pass (`a* = 3.68e-5`, `3.58e-5`).
- Pre-copies: `pre_astar/Defs.lean`, `pre_astar/Statement.lean`.

**Proved (axiom guards: the standard three):**
- `tail_lemma : tail_statement` (`Cells/Tail.lean`).
- The ℚ→ℝ transfer of `tableCheck` (`Cells/Transfer.lean`: `stepCheck_real`, `tailCheck_real`, `whole_tail_real`,
  `startCheck_real`).
- `cells_B1 : ∀ T, cells_B1_statement T`, with `cells_B1_A15`, `cells_B1_A125`, and `B1_of_cells_A15/A125`, where the
  table check is discharged by `tableCheck_A15/A125` (`Cells/CellsB1.lean`).
- So for both production tables, B1(a,b) on `[τ₁, σ]` follows from `CellsCert`, `JointScaling` (still a hypothesis,
  R-2) and `TrajHyp`.

**Checks.**
- 14 files, 2,737 lines, all compiled in dependency order with rc=0 (`logs/compile_seq_final.txt`).
- `int_lint` and `int_plus_lint`: 0 hits. No forbidden tokens.
- `numerics_table --strict`: 101 OK, 0 FAIL.
- Snapshot: `snap_final/SHA256SUMS`. No commit.

## Addendum 3 (28 Nov 2026): fixes from review R_WP22 (OK WITH FIXES)

Pre-copies: `pre_wp22rev/` (Table, BSBridge, Transfer, CellsB1 before this round; `Transfer_prelint.lean`;
`gen_cells.py`; `cells_table.json`).

- **F-1 (fixed).** `TrajObligation` now quantifies only over `σ` with `B.τ₁ ≤ σ`. Before, it required `TrajHyp` with
  `τ₁ ≤ σ` also for `σ < τ₁`, so it could not be satisfied. `firstTouch_of_cells` gets `τ₁ ≤ σ` from the point
  `τ ∈ Icc τ₁ σ`; the case `σ < τ₁` is vacuous. Its statement (WP-10 `first_touch` shape) is unchanged.
  No non-vacuity example was added: with a real `τ_mod` it needs the curve objects.
- **D-3 (fixed).** The generator now takes `max(own, eiC)` for the eight shared α-equation literals, reading them from
  `EIS/Const.lean`. `beta0dlead` and `qb` are raised to `7.100283929173144e-10` and `5.526373957889095`, so every literal
  is still at or above the certificate. `Table.lean` was regenerated and `tableCheck_A15/A125` were rerun.
  `Cells/E02SLink.lean` proves `eiC_le_AEq`: all eight `eiC ≤ AEq` hold, in fact with equality.
- **X-1 (done, easy as E02S stands).** `Cells/E02SLink.lean` proves:
  - `LAMTabs_eq`, by `rfl` on `E02S.e02C`;
  - `neg_LAMTabs_le : −LAMTabs ≤ −lamtAbs`, so `NumSpectral.lamt : D.lamt = −LAMTabs` gives the link of
    `alpha_ode_of_modulation`;
  - `lamtRes_near_LAMTabs : |lamtRes + LAMTabs| ≤ 10⁻¹⁸`.

  `E02S` was not edited. `E02SLink` is **not** in `Cells/All.lean`, because it depends on `E02S/Const.lean`, which is
  still being edited; recompile it whenever that file changes.
- **F-2 (done).** All 15 files compiled sequentially, with the source sha256 logged before each compile
  (`logs/compile_seq_final2.txt`). `Transfer.lean`'s 12 linter warnings are removed (9 no-op `push_cast`, 2 renamed
  unused variables; the log now shows 0 warnings).
- **F-3 (done).** Axiom guards added for `handoff_fits` and `lamtRes_le`, and for `eiC_le_AEq` and
  `lamtRes_near_LAMTabs`.

**Owed downstream (not WP-22):**
- **D-1 (WP-28).** `HandOffWith` states `|α(τ₁)| ≤ 1.5·10⁻⁴`, so the Lean hand-off feeds only the A15 table. A125 is a
  spare table and needs a hand-off field `≤ 1.25·10⁻⁴` (certified `1.1739·10⁻⁴`, `handoff_fits`). This is noted in the
  docstrings of `handoff_fits` and `cells_B1_A125`.
- **D-2 (WP-19/20, unit M).** The modulation package must export the β bound in the R-2 constant form that
  `closure.py:22` uses, under `ValidityBox`. Two lemmas are also needed: `A ≤ √Λ`, and `(A + W₁ + B)² ≤ qblSup·Λ`
  (room about 5e-5 relative, est.).
- **D-4 (WP-28).** The concrete `totS = rhs_pn` needs three things: measurability and local boundedness for `G_int`;
  monotonicity in the interpolated arguments `W₁, W₃, V₁, V₃` and in the sups; and `JointScaling` as a theorem (R-2).
- **D-5 (WP-24).** `TrajHyp.energy` uses `F0 = (1 − 10⁻¹²)·μ(FLUX0 + ε_I FLUX2)`, while `I3p` uses the exact value.
  WP-24 must export `S′ ≤ s − 1.3122·10⁻³³`; the certified `s = 1.039e-21`, `S′ = 1.055e-28` give large room. The
  alternative is to drop the factor, as in the reviewer's D-6.
- **Still open from earlier reviews:** pinning of `r2_strip_ibp.json`, `e2_consts.json`, `tail_cert_log.txt` and
  `qbl_sup`; the text items F-2, F-5, F-6.
