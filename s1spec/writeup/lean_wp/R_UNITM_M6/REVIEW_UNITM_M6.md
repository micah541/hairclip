# REVIEW_UNITM_M6 (RM3): unit M, M6 — the `NlPair` proofs

29 Nov 2026, Fable. Read-only review; own files only in this directory (`tools/rm3_checks.py`, `out/`).
Target: `UNITM_M6/snap/` (16 files, = live `ModM/NlPair*.lean`), `UNITM_M6_REPORT.md`, `LOG.md`,
`logs/c_NlPairM6All_2.log`, `logs/c_NlPairM6All_3.log`. No Lean was compiled.
Labels: [run] = run here, [read] = read against the source, [hand] = argument by hand.

## Verdict

**OK WITH FIXES. No blocking item.** Nothing here closes step 3.

- M6a (`nlPair_reduction`) and M6c (`qrAlg_hair`) are proved against statements that are faithful and non-vacuous.
- `nlPair_of` / `nlPair_of_modC` have exactly the advertised hypotheses; no hidden extra.
- `NumNl0` holds exactly the certificate's bounds.
- The M6b plan is sound. The boundary term at 0 does vanish, and the reflection symmetry of `Fgr` it needs is true
  (exact, [run]). The plan is incomplete in one place: the target `numNlInt_hair` as written is not provable (F-1).
- Still open, as the report says: `NlIBP` and `NumNlInt` are hypotheses. `NlPair` is conditional on them.

## 1. Statements

| statement | faithful | true | non-vacuous | provable | note |
|---|---|---|---|---|---|
| R-1: `0 ≤ C.mI2` in `nlPair_reduction_statement` | yes | yes | yes (`modC.mI2 = 4.48…`) | **proved** | Only change to an existing file: 2 lines of `NlPairStmt.lean` (diff against `pre/` [run]). It is the weaker of the two options of RM2 R-1. The proof gets `0 ≤ offab` from `off` at `α = 5·10⁻⁴` and needs no sign of `mI0`, `mI1` [read]. |
| `F3Reg D Bf` | yes | yes [hand] | yes (any smooth even `f₃`, `Bf = ∅`) | not a Lean goal: structural hypothesis | See §2. |
| `QRHyp`, `ABDiff`, `qc0/1/2`, `R1c/R2c`, `AF/BF` | yes | yes | yes | **proved** (`qrHyp_of`) | Intermediate only: `qrAlg_hair` concludes the unchanged, already reviewed `QRAlg`. Checked anyway, see §3. |
| `NumNl0` | yes | yes (given the certificate) | yes | certified hypothesis | Exactly the certificate's bounds, §4. |
| `NlIntPsi`, `NumNlInt` | yes | yes [hand] | yes | provable, **not from the plan's hypotheses** | F-1. |
| `Blin`, `DerivUpTo`, `lagrange_pt`, `lin_ibp_pt` | yes | yes | yes | **proved** | `Blin′ = Σ gᵢw⁽ⁱ⁾ − wΛ` rechecked by hand and at function level [run]. |
| `PhiY`, `Phi3`, `PhiA`, `PhiB`, `G1`, `G2` | yes | — | — | used only through proved equalities | `YD4_eq`, `AF_eq`, `BF_eq'`, `qc1_eq_G1`, `qc2_eq_G2`. No statement that survives depends on reading them correctly. |
| `qrAlg_hair` | yes | yes | yes | **proved** | `tip box → F3Reg → NumE0T → 6(1 − AG_MIN) < 1 → QRAlg`. |
| `N_jet` | yes | yes | yes | **proved** | Pure algebra at every `x`, no regularity hypothesis; uses `F` affine in `u₃, u₄` and `∂F(0) = L`. |
| `nlPair_of`, `nlPair_of_modC` | yes | yes | yes | **proved** | §5. |

## 2. `F3Reg`

- Content: (a) `f₃` even on `(−1, 1)`; (b) `C³` on `(−1, 61)`; (c) `C⁴` off a finite `Bf`, with `f₃⁗` bounded on
  `[0, 60]` off `Bf`.
- True for `f₃ = χF − aη₁ − bη₃` taken as the even extension [hand]:
  - `a = F′(0)`, `b = F‴(0) + 24a/L_B²` cancel the odd jets of order 1 and 3 (`lyap_copy.py:203`, triangular system).
    So the even extension is `C³` at 0 (in fact `C⁴`).
  - `χ = smooth7(·)` is `C³` with `χ⁗` jumping at `x_χ₀, x_χ₁`; the bumps are `C³` at their end (RM2 [run]).
    So `Bf ⊇ {x_χ₀, x_χ₁, bump end}` and (c) is the right shape.
- It is what M6b and M6c need, no more: `Ψ ∈ C³` (proved, `contDiffOn_PsiI`), `Ψ ∈ C⁴` off a finite set with a bounded
  4th derivative, and parity at the tip.
- Status: structural, not certifiable by a script; same standing as `SlowData.psi3_even`. It is a **new top-level
  hypothesis** of step 3 in Lean. It must go into `ModHyp` (which has only `f3c : Continuous D.f3`) and into the
  hypothesis ledger, with the one text sentence the report already lists as owed (F-3).

## 3. M6c algebra, rechecked independently [run]

`tools/rm3_checks.py`, coefficients parsed from `GraphOpDefs.lean`:

- `∂_{u₄}F = c₀₀₁ = −J⁻⁴` (`HJ`); `∂_{u₃}F = c₀₁₀ + c₁₁₀u₂` (`Phi3`).
- `BF = Θ(1) − Θ(0) = 6Ψu₁E⁻³` (`PhiB`), residual 0.
- Cubic cancellation `Ψc₃₀₀ − ½∂_{z₁}B = 0`, residual 0.
- `qc0/qc1/qc2`, `R1c`, `R2c` are the `z₂⁰, z₂¹, z₂²` coefficients of `ΨR_rest − P_ex` with `P = At + Bt²/2` [hand]:
  `R1c = c₁₀₀ + c₁₁₀a₃ + 2c₂₀₀a₂ + 3c₃₀₀a₂² − ∂₂F(a)`, `R2c = c₂₀₀ + 3c₃₀₀a₂`,
  `qc1 = ΨR1c − (A_y + z₁A_s)`, `qc2 = ΨR2c − (B_y + z₁B_s)/2 − A_r`. They match the Lean definitions.
- `PhiA` uses `C = ((Ψ, k, a₀, a₁), (Ψ′, m, a₁, a₂))`, the derivative of the first block; consistent with `cY`/`cYd`.

## 4. `NumNl0` against `NumNl`

- 19 fields in each, same names, same 61 `ModC` constants [run].
- 9 fields are textually identical (`gq*`, `mc*`, `sm*`). The other 10 (`lin*`, `off`, `sl*`, `sg*`) are the `NumNl`
  field with its integrability conjunct removed and nothing else changed [run + read]. `sg*` keeps the order
  `00, 01, 11, 02, 12, 22`.
- So `NumNl0` = the nodes of `ibp_run.py` that RM2 §2 checked, and no qualitative fact. `RemL1` keeps its majorant
  `K`, which is the certificate's step function.
- Direction is safe: a Lean integral of a non-integrable function is 0, so `NumNl ⇒ NumNl0`, and
  `numNl_of : NumNl0 → NumNlInt → NumNl` is proved.

## 5. `NlPair` and the `ku_bound` arithmetic

- `nlPair_of`: tip box, `0 ≤ C.mI2`, `NumNl0`, `NumNlInt`, `NlIBP`, `F3Reg`, `NumE0T`, `6(1 − AG_MIN) < 1` → `NlPair`.
  The body is one line: `nlPair_reduction` on `numNl_of` and `qrAlg_hair` [read]. `nlPair_of_modC` discharges the two
  arithmetic conditions (`norm_num [modC]`, `six_ag_lt`). Axioms std. **No hidden extra**; the only other inputs are
  the fields of `Shrinker` and `SlowData`.
- `ku_bound` [run, exact]:
  - `u₀(α) = (u₀(α/2) − u₀(−α/2)) + 2(u₀(α/2) + u₀(−α/2))`, so `|u₀(α)| ≤ 3(|u₀(α/2)| + |u₀(−α/2)|)`.
  - `drift` at `±α/2` (`|α/2| ≤ 2.5·10⁻⁴`): `|k||u₀(±α/2)| ≤ t − 0.02|k|`, `t = 1 − AG_MIN`.
  - Hence `|k|(|u₀(α)| + 1/40) ≤ 6t − (0.12 − 0.025)|k| ≤ 6t`; the slack coefficient is `19/200 ≥ 0`.
  - `6t = 37418081192349/200000000000000 = 0.187090405961745 < 1`. Correct.
  - `drift` is stated on `[0, x_χ₁]`, the same range as `QRAlg`.

## 6. The M6b plan (`LOG.md`, successor plan after session 2)

**Sound.** Checked at function level with the profile ODE and random rational jets [run]:

- `Ψ·N(w) = wΛ + QR + d/dx[B_lin + ΨD₄w‴ + P]`: residual exactly 0.
- Flux at 0 under parity (`m = q = 0`, odd jets of `u₀, Ψ, w` zero): exactly 0. Control with `Ψ′(0) ≠ 0`: non-zero.
- Flux at `x_χ₁` with `Ψ = Ψ′ = Ψ″ = Ψ‴ = 0`: exactly 0.
- The flux contains `Ψ` up to order 3, `u₀` up to 4, `w` up to 3; `Λ` contains `Ψ⁗` and `u₀⁽⁵⁾`. This is the
  regularity the plan assumes (steps 4, 5).

**The reflection symmetry is true.** `Fgr(k, −m, p, −q, U₀, −U₁, U₂, −U₃, U₄) = Fgr(k, m, p, q, U)`: residual 0 on
the Lean coefficients [run]. `c₀₀₀, c₀₀₁, c₁₀₀, c₂₀₀, c₃₀₀` are even, `c₀₁₀, c₁₁₀` odd; `J⁻¹` and `al` are invariant;
`Fquar` is invariant (`u₁q`). `c₀₁₀ = c₁₁₀ = 0` at `m = u₁ = 0`, so `D₃(0; s, 0, ·) = 0` as the plan says.

Items for the successor:

- **F-1 (target, real).** `numNlInt_hair : (tip box, F3Reg, NumE0T, 6(1−AG)<1) → NumNlInt S D` is not provable.
  `Λ` contains `u₀⁽⁵⁾`, and `SlowData` gives only `ψ̂₃, ĥ₂ ∈ C⁴`. The `C⁵`-off-a-finite-set data is `EIReg.s5/s5b`, a
  field of the state hypothesis `EIReg D B w`.
  - Fix: state `numNlInt_of` with the `s5/s5b` facts (or `EIReg D B w`) as a hypothesis. In the final theorem, introduce
    the state first, build `NumNlInt` from its `EIReg`, then apply `nlPair_of`. This type-checks because `NlPair` is
    `∀ α w …, EIReg D B w → …`, and it adds no top-level hypothesis.
  - Otherwise `NumNlInt` (or `SlowData5`) leaks into `ModHyp`.
- **F-2 (parity, small Lean pieces missing).**
  - Only `Shrinker.k_neg`, `T_neg`, `nu_neg` exist. Owed: `p` even, `q` odd, `m` odd, `ψ₂` even. All follow in a few
    lines (`p = ⟨Γ, ν⟩`, `q = ⟨Γ, T⟩`, `m = k′`, `ψ₂ = ⟨1, ν⟩`). The plan's "ψ₂: check" resolves to **even**. `ρ` is even.
  - `Ψ` and `w` are even only near 0: `χ ≡ 1` for `x ≤ x_χ₀`, `F3Reg.even` and `E02Tip` on `(−1, 1)`. Mathlib's
    `iteratedDeriv_comp_neg` alone is a global statement. Use the eventual form (`U1P/Slice.iteratedDeriv_odd_zero`
    exists for even germs); the analogue for odd germs (even-order derivatives of `g₁, g₃` vanish at 0) is new.
  - `dC_i` has global parity `(−1)ⁱ` (profile and `u₀` are globally even/odd), so only the `Ψ` factor is local.
- **Step 3**: `∂_tP = Θ` needs `Θ` affine in `z₂`; the plan notes it. Fine.
- **Step 5**: `K6.integral_eq_of_flux` wants `R(a) = R(b) = 0`, `R` continuous on `[0, x_χ₁]`, `HasDerivAt` off a
  finite set, and both integrands integrable [read]. The plan supplies each.
- **Step 7** is the largest piece (bound of `Λ` off the finite set). It is needed for `NlIBP` itself, not only for
  `NumNlInt`.
- **Step 1**: `|w| ≤ 0.02 < 1/40` on all of `[0, x_χ₁]` does follow from `NlBox` (core box + `StripSup`, `S₀ ≤ 0.02`)
  [read].

## 7. Hygiene

| check | result |
|---|---|
| snapshot = live | 16/16 `cmp` equal; `SHA256SUMS` OK [run]. No successor file in `ModM/` yet (newest mtime 13:20). |
| pre-existing ModM files | unchanged vs `pre/SHA256SUMS_ModM_start.txt`, except `NlPairStmt.lean` (R-1) [run] |
| axiom guards | 52 `#print axioms` in 16 files, 27 in `NlPairM6All`; all `[propext, Classical.choice, Quot.sound]` [read] |
| forbidden tokens | none (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `set_option`, `admit`, `unsafe`) [run] |
| `int_lint`, `int_plus_lint` | 0 hits / 16 files each [run]; logs in `out/` |
| compile logs | last log of each of the 16 files `rc=0`; each file's mtime precedes its last log [read] |
| `numerics_table --strict` on ModM | 148 OK, 0 FAIL, 0 UNREADABLE; 144 files not pinned [run]. No new literal. |
| linter warnings | `unusedSimpArgs` in `NlPairJet.lean:87` (3) and `NlPairQRA.lean:207, 223`. Harmless. |

## 8. Items

- **F-1** (before M6b's `NumNlInt` step): restate the target with `s5/s5b`; derive `NumNlInt` inside the state. §6.
- **F-2** (M6b): parity lemmas for `m, p, q, ψ₂`; local (eventual) parity for `Ψ, w`; odd-germ lemma. §6.
- **F-3** (before `NlPair` replaces `ModHyp.nl`): `F3Reg` is a new structural hypothesis. Add it to `ModHyp` and the
  hypothesis ledger, labelled [hand]; write the text sentence defining `f₃` on the line as the even extension. §2.
- **F-4** (records):
  - the report header says `snap/` has 11 files; it has 16;
  - `UNITM_M6/out/int_lint.log` and `int_plus_lint.log` are the 11-file runs; the 16-file runs were not saved
    (rerun here, 0 hits);
  - the docstring of `NlPairM6All.lean` lists the session-1 imports only;
  - `lam_gram2` exists but `NlPairRed` still calls `lam_gram`, so the unused-`hA` warning stays;
  - carried over from RM2 R-4: ModM untracked, per-file compiles only (no aggregator into `ModM/All.lean`, no lake
    build, no commit); G1 replay and `agent_mod/ibp/*` not in a manifest.
- **F-5** (wording, report): say that `NlPair` is still conditional on `NlIBP` and `NumNlInt` wherever
  `nlPair_of_modC` is quoted; it is stated correctly in the "Open" section.

## 9. Tools

- `tools/rm3_checks.py` → `out/rm3_checks.json`, `out/rm3_checks.log` (about 5 min, under 200 MB): (A) reflection
  symmetry and coefficient parities; (B) `BF`, cubic cancellation, `HJ`; (C) the pointwise identity and the flux at 0
  and at `x_χ₁`; (D) `ku_bound` arithmetic, exact; (E) `NumNl0` against `NumNl`, field by field.
- `out/int_lint.log`, `out/int_plus_lint.log`, `out/numerics_table_ModM.log`.
