# REVIEW_L2 — Lean proof of (D1) level 2 (`PW2.M.SA_level_atT_2`)

Reviewer: Fable (independent), 28 Nov 2026. Read-only on the Lean repo and the proof tree; all my files are in
`lean_wp/R_L2/` (`tools/`, `out/`). No Lean was compiled (no lake, no lean.exe). Python only, nice 19, under 800 MB.

## Verdict: OK WITH FIXES — nothing blocking for the Lean result

`PW2.M.SA_level_atT_2 : NumD1.NumD1 → NumD1L2.NumD1L2 → SA_level_atT SAlit 2` is, as far as a review without
compiling can tell, a sound and non-vacuous theorem:

- its type is built only from committed, unmodified definitions (`SA_level_atT`, `SAlit`, `SAHypT`, `NumD1`);
- its only new hypothesis, `NumD1L2` (68 fields), is true: **I re-certified all 68 fields independently from the
  Lean text in arb** (0 failures);
- the compile records are consistent (61 files, last log of each: rc=0 with the current sha; oleans not stale).

It is **not** yet lake-built, aggregated or committed, and its exports are unpinned. Do not call (D1) level 2
"closed" before F-1 and F-2. Lemma S(A) as a chain/text still carries the errata in §6.

Labels: [cert] my arb/exact-rational computation; [read] read in the source; [log] taken from the provers' records.

## 1. What carries the trust (and what does not)

The final theorem has no hypotheses besides `NumD1`, `NumD1L2` (and, inside `SA_level_atT`, `SAHypT`). Every spec
(`PW2Spec` fork specs, `LevelBound2Spec`, `Forcing2Spec`, `CrossSpec2`, `Src2`, `PW2`, `Nums2`, `Reg2`) is a
*proved* intermediate statement, consumed by `pw2_of_specs` / `SA_level_atT_2_of_PW2` [read: PW2Final.lean,
Asm2Main.lean:64]. So, given a valid compile:

- a vacuous, junk-valued or wrongly stated fork spec cannot make the result false — it could only have made the
  proof impossible. "Specs together imply the chain's level-2 inequality" is exactly `pw2_of_specs` +
  `SA_level_atT_2_of_PW2`, kernel-checked;
- double spending of a right-hand-side piece is impossible in the kernel (item 3e below is a reading, for the record);
- every literal that is not in a hypothesis is derived by `norm_num`; only the 68 `NumD1L2` literals (and `NumD1`,
  `SAlit`) are trusted inputs.

The review therefore concentrated on: the hypotheses being true as stated in Lean, the target being the committed
statement, and the compile evidence.

## 2. Fidelity and non-vacuity

- **Target unchanged** [cert]. `git status`: no tracked Hairclip file modified (HEAD 85ddbf8; a489cee..HEAD touches
  no Hairclip file). `SA_level_atT` (SAD1/LevelAtT.lean:45), `SAlit` (SA/Consts.lean:338), `SAHypT`, `NumD1` are
  tracked and each defined once in the tree. The `#check` in the PW2Final log prints
  `NumD1.NumD1 → (NumD1L2.NumD1L2 → (SA_level_atT SAlit 2))`.
- **Import closure** [cert]: 177 CWFlow modules; 92 tracked (unmodified), 85 untracked = 61 level-2 files + 24
  level-1 files. All 24 level-1 files are byte-identical to `D1_L1/snap/`.
- **Level-2 sources = snapshots** [cert]: 49 files in `D1_L2/snap/` identical to the repo; the 12 statement-layer
  files match `WP23b_S/snap` (Asm2Stmt, Asm2Main, PW2Q, PW2W, DivAlg2, NumD1L2Link), `WP23b_R2/snap` (PW2Spec),
  `WP23b_X/snap` (PW2Cross, PW2CrossCore), `R_OUT2/lean/snap` (NumD1L2, NumD1L2Basis, NumD1L2Comps).
  `snap/PW2Coef_b1.lean` is a superseded intermediate copy (not in the repo; harmless).
- **Hypothesis `NumD1L2`**: each field is "∀ t ∈ [0,1] (or |p| ≤ M₀), explicit function ≤ literal", plus one
  integral (`Feps2_2`). No division by zero on the domains (`1+3t+6t²`, `10−15t+6t²` have negative discriminant;
  `yR, yO > 0`). `Feps2_2` is an interval integral of a smooth explicit function (if it were not integrable the
  hypothesis would only be weaker). The shape differs from the R_L2S-reviewed snapshot only by the F3 side-b term
  (`wBz`, `wB1z`, `gZ2`, R-2) and the new `T5comb` [cert: diff with numbers masked].
- **Non-vacuity**: `NumD1L2` is true (§3); `NumD1`, `SAHypT` were reviewed earlier (R_PW0, R_L1, R_CONV2) and are
  unchanged. The conclusion's witness is `𝔰 = src2 B` with nonnegativity, integrability, damped bound and window
  bound all proved (`Asm2.S.src2_Src2_all`), not assumed.
- One weaker-than-text hypothesis noted [read]: `RampChartC` bounds `|sDer 1 β22|` but gives no differentiability
  of `β22` (SA/Hyp.lean:87, ChartTrue.lean:109). Safe direction; see 4a.

## 3. Numerics

### 3.1 The 68 `NumD1L2` fields, re-certified from the Lean text [cert]

`tools/recert_fields.py` (+ `tools/feps2_check.py`): parses `NumD1L2.lean`, `NumD1L2Basis.lean`,
`NumD1L2Comps.lean` (basis polynomials, coefficient lists, literals); imports no chain or export code; arb prec 128,
slope (mean-value) forms with adaptive bisection; a field passes only if the upper bound on every cell is certainly
≤ the literal. Negative self-test: with the literals shrunk by 1e-3, `F1/O_a4` fails as it must.

| family | fields | result | smallest room of my bound |
|---|---|---|---|
| F1 `𝔞⁽ᵏ⁾, 𝔟⁽ᵏ⁾`, k = 4..6, four boxes | 24 | 24 PASS | 1.8e-7 |
| F2 ramp tables (`RampTab2/Q2/Young2/Plain2`) | 25 | 25 PASS | 3.0e-6 (`q_1_1`) |
| F2 `C_eta`, `infl_tab_2_1/2` | 3 | PASS | 4.3e-4 |
| F3 `Ycoef_250_350_lvl2` (5663.1530503167) | 1 | PASS | 2.8e-3 on [4/5,1], 8.3e-2 on [0,4/5] |
| F4 outer (T2 ×3, T3, env ×4, `HS`, `T5comb`, `sup_e1/e2/thetaQ/theta_pp`) | 14 | 14 PASS | 2.5e-8 |
| F6 `Feps2_2` (3.0854921048677e-16) | 1 | PASS | 9.3e-5 (N = 400000 cells) |

Results: `out/recert_fields.json` (67 fields, F3 in two pieces), `out/feps2_check.json`. `Feps2_2`: non-rigorous
value 3.08500e-16 (β = α² → 0 is the worst case), so the literal's true room is 1.6e-4; my rigorous upper bound is
3.085205e-16. All `|α| ≤ α₁` are covered (R = α·r(α², s), α² as one interval).

This closes, for level 2, the "single-certified export" caveat: the L2c fields (including the six that changed for
the 4^p route and the new `T5comb`) no longer rest on the export script alone.

### 3.2 Literals against the exports [cert, `tools/xcheck.py`, `out/xcheck.json`]

- 68/68 `@cert` tags: statement literal = tag literal ≥ export `raw` (exact rationals; equality occurs, e.g.
  `infl_tab_2_1`), tag `raw` = JSON value. `numerics_table.py --strict --lean-dir SAD1`: 149 OK / 0 FAIL / 0 UNREADABLE.
- Against L2b: 62 fields identical; changed `cls02/cls12/cls22 sup_w`, `cls222_K`, `cls23_K`; new `T5comb` — as logged.
- 33/33 comps lists: Lean coefficient ≥ export coefficient, same keys.
- The basis is what it claims [cert, sympy, derived independently]: `BR[m,q] = (∂_s−1)^q rem_m[S²]`,
  `BO[m,q] = (∂_s−1)^q rem_m[(1−S)²]` with `rem_m = (∂_s−1)^m η² − (−1)^m η²`; `BOE = BO/(t(1−t)⁴)`,
  `BO3 = BO/(1−t)³`, `BR3 = BR/t³`; `auxE1`, `auxTh2` as documented.

### 3.3 Tight nodes

All of these are `norm_num` theorems (kernel). What I recomputed myself is marked [cert]; the rest is [log]
(provers' exact pre-checks `out/m_precheck.json`, `d1_comps.json`, `d3_gen.json`, read, not rerun).

| node | value / room | status |
|---|---|---|
| outer k0 = 6.226823411952e-9 ≤ kap20 | ×0.999304264 | [cert] |
| outer k1 = 3.91118867114e-8 ≤ kap21 | ×0.999158845 | [cert] |
| outer k2 = 1.190776324362e-5; total with Ỹ_O·supRho + feet = 1.2213761e-5 ≤ kap22 | ×0.98378 | [cert] k2 and total vs addendum; [log] feet |
| reserve dl + 1/100 = 0.2495231476647 ≤ 1/4 | 4.8e-4 abs | [cert] |
| k0, k1 vs addendum certificate | Lean ≥ addendum by 2e-13 rel (outward-rounded literals) | [cert] |
| WsS ≤ 8.0014218296859 | room 3.5e-14 rel | [cert] |
| WsO − WsS ≤ 6.8055271469067 | room 1.5e-13 rel | [cert] |
| comps (ramp 25 lists; outer classes) | 2.28e-15; 2.5e-14 | [log] |
| q0, q1 (`YC0C`, `YC1C` ≤ field `Ghat` literals) | 3.3e-13, 3.9e-13 | [log] |
| footw (C1.fw + C2.fw ≤ footw2) | 4.2e-13 | [log] |
| Ỹ core 684.88806856386 (`YC` literal of `q_2_1/2`) | 2.7e-12 | [log]; the field with this literal is re-certified (§3.1) |
| couplings c0/c1 core | 1.0e-9 (= the RC1 pad) | [log] |
| Dsrc2, Ds2 | 0.72 pad, 1.49 pad | [log] |
| forcing `(p² r0F qI + qF2)² ≤ F2_2` | 1.0006e-9 | [log]; `Feps2_2` itself re-certified |

The addendum (`step3nl_v4c_outer2_addendum`) and the Lean route agree: with the addendum's parameters
(μ₀₂ 131/20, μ₁₂ 463/100, δ₂₄ 423/10000, μ 131/1000, δ_T5 93/10⁷) the Lean constants reproduce its κ₂₀, κ₂₁ and
its κ₂₂ total.

## 4. The provers' findings

a. **Φ lemma avoided** — confirmed [read]. The chain's Lemma Φ differentiates `β22` in `s`; `SAHypT` gives only a
   bound on `sDer 1 β22`, no differentiability. `cube_core` (PW2PhiCore.lean:67) uses `|β22| ≤ b22` only and takes
   the sup of `D²w′` in `ln σ`; `src2_Src2_all` has no extra hypothesis.
b. **Quadratic split fails, cube split needed** — reproduced [cert given the prover's script]: a redirected copy of
   `d2_tree_pre_cube.py` gives total D = 0.0552796 > Dsrc2 = 0.0552518 and slope 7.758e-6 > Ds2 = 6.050e-6
   (`out/d2_quadsplit_repro_d9.json`). A negative result; it does not bear on soundness.
c. **Point terms ≤ 0** — confirmed [read + cert]. At y = 28: `Bd2_l28_nonpos` (PW2CutFTC.lean:298),
   `Bd2(ln 28) = −K₀·A₂·(120/ln³2)·z₂²`, from `rr_one`; at y = 350: `Bdo_lo`, `cQ2_out_le` (PW2OutFTC.lean:298–310),
   `Bdo(ln 350) = +K₀·A₂·z₂²·120/ln³2 ≥ 0` at the lower limit. Basis values checked by sympy: BR10 = BR20 = BR11 = 0,
   BR30 = BR21 = 120/ln³2 at t = 1; BO10 = BO20 = BO11 = 0, BO30 = BO21 = −120/ln³2 at t = 0; all BR vanish at
   t = 0, all BO at t = 1. Sign needs only `A₂ = 𝔞(V) > 0`.
d. **F3 link literals** — confirmed [cert]: `C2.WsS_le`, `C2.dW_le` (PW2S33Defs.lean:87–88); the same two literals
   appear in `NumD1L2.wBz`, `wB1z`; rooms 3.5e-14 and 1.5e-13 rel.
e. **CrossSpec2 ramp pieces used once** — confirmed [read], and enforced by the kernel in any case. In
   `pw2_of_specs` (PW2Main2.lean:234, 277–282) the cross term is taken once by `crossSpec2_EA`: `(ā/14)·E^A_2` goes
   to the matching term of `PW2`'s right-hand side (budgeted in `gp2_arith`), and the two ramp pieces
   `KX2·IW[2,14,28]`, `KX1·IW[1,14,28]` go under `e28·Gh22·IW[2,14,28]`, `G21·e28·IW[1,14,28]`. The Ĝ22 and G21
   budgets of the other units are stated on [28,40]…[350,700] only (PW2Main2.lean:68–83); the ramp [14,28] of the
   base/Ỹ terms goes to the source `src2` through the q-tables (`Fq20/21/22`), not to these pieces.

## 5. Hygiene

- Axiom guards [cert]: 168 `#guard_msgs` / 168 `#print axioms` / 168 expected texts in the 61 files, every one
  exactly `[propext, Classical.choice, Quot.sound]`.
- Tokens [cert]: 0 hits for sorry, axiom, native_decide, implemented_by, maxHeartbeats, admit, unsafe, opaque,
  macro, elab, syntax, run_cmd, #eval, instance/attribute commands. `decide` is used 3 times (kernel `decide` on
  small ℕ facts). `set_option`: only `pp.parens`, linter options and `hygiene false` for local notations.
- No bare `import Mathlib`; 14558 lines in 61 files.
- Lints [cert]: `int_lint.py` 0 hits / 61 files; `int_plus_lint.py` 0 hits / 61 files.
- Compile evidence [cert on the records]: for each of the 61 files the last log has rc=0 and the sha of the
  current source; no "sorry" in any last log; warnings are linter-only. Every olean is at least as new as the
  oleans of its imports. Two sources (Asm2Lit, PW2CutNum) have an mtime later than their olean; their content
  hash equals the compiled one (byte-identical regeneration), so this is a record oddity only.

## 6. Items

### Fixes owed (none blocks the Lean statement)
- **F-1** Aggregator + `lake build` of the 24 level-1 and 61 level-2 files, then commit (Micah's go). Until then the
  evidence is per-file compiles (autoImplicit=false) with consistent hashes and oleans.
- **F-2** Pin in a manifest stage: `step3nl_v4c_d1export_L2c` (0d1b59a4), `step3nl_v4c_outer2_addendum`
  (e7f369c2), together with the still unpinned `d1_export`, `d1_export_L2b`, the sliver stage. numerics_table
  reports 147 unpinned files.
- **F-3** `NumD1` (level 0/1 export, 77 fields) is still only partly re-certified independently (R_L1: 7 fields;
  ramp1, rampAux, forc, sliver single-certified). `tools/recert_fields.py` can be extended to it in about an hour;
  recommended before (D1) is quoted as proved from "certified numerics".
- **F-4** Records: remove or mark `D1_L2/snap/PW2Coef_b1.lean`; LOG.md says "PW2Spec unchanged" — true since
  WP23b_R2, but the R_L2S-reviewed version (WP23b_S) differs by `wB/wB1/halfY3/halfU` (internal spec, proved; no
  re-review needed).
- **F-5** Linter warnings (unused simp args, unused variables, 18 "tactic never executed") — cosmetic clean-up
  before the lake build.

### Chain / text / erratum items (Lemma S(A) level 2; none changes an SAlit number)
- **T-1** `outer_L2.py:100` drops the Leibniz factor 4^p of ε = e^{−4s}; as coded, κ₂ is ×1.0788/×1.0790/×1.0025
  too small against SAlit [log, est]. Repaired by the addendum route (new μ, δ; κ₂ ≤ pinned). Erratum + Step 5
  text (`ERRATUM_LINE.md`, `STEP5_TEXT_FIX.md`); chain patch or assert.
- **T-2** `outer_L2.py:210`: T5 coded as a sum of sups; the lemma states the sup of the sum, and the combined form
  is *needed* (sum of sups would give κ₂₂ ×1.00219 of pinned).
- **T-3** `weights_t2.alloc` S33 products lose the arb radius (sympy Rational × arb → Float), level ≥ 2; and the
  chain's level-2 [250,350] zone certificate fails as coded (8814.16 or 14687.55 > 8036.307). Lean route: segment
  data + six halves + continuous side-b weight, F3 = 5663.1530503167 (×1.419), re-certified here.
- **T-4** SA:206 cross term: the text's AM–GM charges only the z₂² half; the z₁² half is absorbed on the ramp
  (Hardy step, `CrossSpec2`). Reword SA:206/228/265 + erratum.
- **T-5** Lemma Φ: state the route that needs no derivative of β22 (sup of D²w′ in ln σ, cube split), or add
  differentiability of β22 to the chart hypotheses; the quadratic split does not close (4b).
- **T-6** Lemma P(i): the chain remark "c, c′ vanish at t = 1" is false for the top pair; the net point terms are
  −g_c z₂(28)² and its analogue at 350, both with the good sign (4c).
- **T-7** Earlier, still open: Ỹ on [14,40] = YC_{j+1} (level 2: 684.88806856386), `weights_t2.py` outer-foot
  halves on [250,350] (levels 1, 2).

### Limits of this review
- No Lean compile; validity of the kernel check rests on the compile logs and olean consistency.
- §3.3 [log] rows were read, not recomputed (they are `norm_num` theorems).
- `SAHypT`, `NumD1`, `SAlit` vs the chain: not re-reviewed here (unchanged, earlier reviews).
- My `Feps2_2` and field checks use my own reading of the Lean definitions (`slopeG`, `Lop`, `Uprof`, `epsOmY`,
  `convY`, `yShift = 2.2490776515`); a misreading there would be mine, not the provers'.

## 7. Files
- `tools/recert_fields.py` (a70c2f4e…), `out/recert_fields.json`, `out/recert_fields.log`
- `tools/feps2_check.py` (b5c1a25c…), `out/feps2_check.json`
- `tools/xcheck.py` (f4ba5c0a…), `out/xcheck.json`
- `tools/d2_tree_pre_cube_copy.py` (prover's script, output path redirected), `out/d2_quadsplit_repro_d9.json`
