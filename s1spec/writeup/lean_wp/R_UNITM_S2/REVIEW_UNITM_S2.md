# REVIEW_UNITM_S2 (RM2): unit M stage 2, the `NlPair` statements and first proofs

29 Nov 2026, Fable. Read-only review; own files only in this directory (`tools/rm2_checks.py`, `out/`).
Target: `UNITM_S2/snap/` (= live `ModM/NlPair*.lean`, checked), records `UNITM_S2_REPORT.md`, `LOG.md`, `tools/`, `out/`, `logs/`.
No Lean was compiled. Labels: [run] = rerun here, [read] = read against the source, [hand] = argument by hand, [cert] = certified arb.

## Verdict

**GO WITH FIXES for the M6 proofs.** No blocking item. Nothing here closes step 3.

- The definitions (`NlPairDefs`) are faithful to `ibp_sym.py` / `ibp_gen.py`. The "true `H`" design is sound.
- The 18 `NumNl` fields are what `ibp_run.py` computes, apart from the qualitative integrability conjuncts (R-3).
- G1 is reproduced: 61/61 nodes, identical to the writer's run, min rel. room 7.47e-17 [run].
- One statement must change before M6a-4: the reduction needs `0 ≤ C.mI2` (R-1).
- M6b/M6c need a new fixed-function hypothesis on `f₃` (structural, not numeric) and no new numeric field (R-2).

## 1. `NlPairDefs` against `ibp_sym.py` / `ibp_codegen.py`

All [read], term by term:

| Lean | certificate | result |
|---|---|---|
| `Rr` | `Rrest = D4·a4 + D3·a3 + Gf − Gb − Σ_{i≤2} ∂_iF(a)w_i` | equal, because `F = c₄u₄ + c₃u₃ + G` (`split`, asserted quasilinear) |
| `D4f` (slot 2 not shifted), `D3f` | `c4f − c4b`, `c3f − c3b` | equal; `c₄` has no `u₂` (`ibp_sym.py:63`) |
| `Th` | `Y0·D3 − Dx(Y0·D4)` | equal; `Dx = ∂_x + z₁∂_{z₀} + z₂∂_{z₁}` on a function of `(x, z₀, z₁)` |
| `Pq` | `th0·w2 + th1·w2²/2` | equal given `Θ` affine in `z₂` (`ibp_sym.py:95`); `Th(1) − Th(0) = th1` |
| `Pex` | `Dx(P) − Th·w3` | equal (`∂_{z₂}P = Θ`) |
| `QR`, `Q0..Q2`, `gam*`, `tq*` | `QR`, `Qj`, `c{kl}`, `t3_s, t2_s, t1_s` | equal; index conventions `(3−s, s)` etc. match `ibp_codegen.py:52–59` |
| `dCf`, `Lam` | `dC_i = ∂_iF_b − aL[i]`, `Lam = Σ(−1)ⁱDxⁱ(dC_iY0)` | equal; Lean subtracts `∂_iF(0)` instead of the `L` coefficients, and `Lop_eq_deriv_Fgr_zero` exists (`E02S/LopDeriv.lean:163`) |
| `PsiH`, `PsiI` | `Y = ρχf_j`, `Z_r = Σ_j H_ij ρ⁻¹(ρχf_j)^{(r)}` | equal; row 2 = `(H20, H21, ischur)`, as `Core.Psi2` and `ibp_consts.py:30` (`Ginv[2][2] = 1/s`) |

- `HDefs` block formulas = `ibp_consts.py:27–30` entry by entry (`H = (G⁻¹)ᵀ`) [read].
- `g1_defs.py` transcribes the Lean definitions correctly (I compared it with `NlPairDefs.lean` line by line), and its `Fgr` is the Lean `Fcurv + Fquar` with `Jinv = 1/√(al² + u₁²)` [read]. Its relative differences are exactly 0.0 because both sides round to the same 60-digit `mpf`; the two negative controls (min 0.40) show the comparison does discriminate.
- **True `H` (D2): sound.** Every node of `ibp_run.py` is evaluated with the arb `H` built from the Gram boxes, a superset of the true `H`. The fields are then statements about the true functions only. Their truth rests on the Gram certificates (true Gram ∈ boxes, RM1/RM1b) plus `ibp_run.py`. Using Lean's `kH` boxes instead would cost about an ulp and break the rooms; the writer's choice is right.

**Junk-value check** (matters because `GamPt` and `RemBox` are stated at *every* `x`):
- `QR`, `gam*`, `tq*` use `u₀` up to its 4th derivative and `Ψ` up to its 2nd, with nested `deriv`s in `x`. They are honest (no `deriv = 0` junk) at every `x` iff `u₀ ∈ C⁴` and `Ψ ∈ C²` near `x`.
- `u₀ ∈ C⁴`: `SlowData.psi3_contDiff`, `h2_contDiff` [read].
- `Ψ ∈ C²`: needs `f₃ ∈ C²`; the true `f₃ = χF − aη₁ − bη₃` is `C³` (bumps vanish to order 3 at `s = 1`, [run] sympy). Lean has only `Continuous f3` (`SlowData6`) and `C¹` near the strip (`FFields.f3c1`). See R-2.
- `Lam` literally contains `u₀⁽⁵⁾` and `Ψ⁗` (the `a₅` terms cancel only after expansion). So Lean's `Lam` equals the certificate's `Λ` off a finite set (breaks of `ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾, f₃⁗, χ⁗`) and is junk on it. `Lam` appears only under integrals, so this is harmless for the bounds; it is the reason the integrability conjuncts are not free (R-3).

## 2. `NumNl` against `ibp_run.py`

| field | certificate line | check |
|---|---|---|
| `lin i`: `∫_core Λ_i²/ρ ≤ (m_iα)²` | `sq_i += W·mag(κ_i)²`, `m_i = √` (`:45`, `:83`) | `κ = ∂_αΛ/ρ` (`Y → psih = Y/ρ`, `Λ` linear in `Y`), `W = dX·ρ`. `Λ(0) = 0` exactly in Lean too (`dCf` at `α = 0` is `0`). Mean value on `[0, α] ⊂` ball. `upper(√ball) ≥ √upper`. Correct [read, hand]. |
| `off` | `off_ab += W·mag(κ_a)·mag(κ_b)` (`:46`) | magnitude only, as B-1. Correct. |
| `sl i` | `L1k_i += W·mag(κ_i)` on strip boxes | `∫_strip|Λ| ≤ sl|α|`. Correct. |
| `gq i` (`c·ρ(x)`) | `core[i]['gam']`, sup of `|Σ_r Z_r c_r|` over all non-strip boxes | values are `γ/ρ`; `core` = all non-strip boxes (not `near`/`far`). Correct. |
| `mc i` (`RemBox`, `M·ρ(x)`) | `Mq` over `8×8` cells | cells cover `[−η, η]²` (radius `η/NC·(1+1e-12)`); `s`-ranges 4, 3, 2 = `s ≤ 3, 2, 1`. Correct. |
| `sg i` | `strip[i]['gam'] += W·gm` | `Σ dX·ρ·sup|γ/ρ| ≥ ∫|γ|`. Correct. |
| `sm i` (`∃ K`) | `strip[i][nm] += W·best` | `K(x) = ρ(x)·best_box` (max at shared endpoints) is a valid witness and `∫K ≤ Σ W_up·best`. Correct. |

- α-ball and η: `arb(0, 0.0005)` and the cells built from the double `0.02` both contain the exact reals `5·10⁻⁴`, `0.02` (the doubles are above them) [hand].
- Core/strip split: strip = `t ≤ 3` ⇔ `σ ≥ 29` ⇔ `x ≥ x_χ₀` exactly (`DefsCutoff.lean:155`). No sliver here.
- Grouping to `Core.Jq*`/`nlS*`: rechecked by hand from `qr_abs_le` and `ibp_final.forms_of` (`C = (M3/3, 2M3/3, M3/3, M2, M2, 2M1)`); strip coefficients `0.04·0.02/3`, `0.02·0.02`, `2·0.02·0.02` agree with `(S₀+S₁)³/6`, `S₂(S₀+S₁)²/2`, `S₂²(S₀+S₁)` under `S_r ≤ 0.02`.

**Integrability conjuncts: decision.** Accept them inside `NumNl` for M6a now; require a Lean discharge before `NumNl` is pinned as a certificate field. Details in R-3.

## 3. `NlIBP`, `QRAt`/`QRAlg`, `nlPair_reduction_statement`

- **`NlIBP`: true [hand], non-vacuous, provable.** `PsiPair i = ∫₀^{x_χ₁} Ψ_i·N(w)` by linearity (`ipRho`, `pNl = χ·NAt`). The two flux terms vanish:
  - at `x_χ₁`: `Ψ_i` has the factor `χ`, flat to order 3;
  - at `0`: by parity. I checked the less obvious one, `P(0) = 0`: `c₃` is odd in `(m, q, u₁)` so `D₃ = 0`; `Ψ′(0) = 0`; `∂_xD₄` is odd; `∂_{u₁}c₄ = 0` at `u₁ = 0`.
  - FTC needs `B_lin`, `ΨD₄w‴ + P` continuous and piecewise `C¹`: from `EIReg` (`w4, w5, w5b, s5, s5b`) plus `f₃` piecewise `C⁴` (R-2). `SlowData5` is **not** needed for `NlIBP` (the report lists it); `EIReg.s5/s5b` suffice.
- **`QRAt`/`QRAlg`: true [hand] under R-2, non-vacuous.** Shape for any `z₂` is right (degree 2, `ibp_codegen.py:45`). The four vanishing clauses are those asserted at `ibp_codegen.py:56`. The slice clauses are exactly what `taylor2_gen` consumes. Radius `1/40`: `al ≠ 0` there, see R-2(c).
- **Reduction: provable with one more hypothesis.** The tip box is *not* the only extra one: `0 ≤ C.mI2` is missing (R-1). Everything else the plan needs is derivable: `0 ≤ offab` from `off` at `α = 5·10⁻⁴`; `gq ≥ 0` from `GamPt` and `ρ > 0`; `Mc, K ≥ 0` (`remBox_nonneg`); `sg, sM ≥ 0` from `L1le`; integrability of `QR∘jet` from `NlIBP`; core norms `≤ A, W₁, B` from `EIReg`.

## 4. Proved lemmas

All state what the report claims [read]:
- `taylor_ball`: Lagrange bound `M|z|^{n+1}/(n+1)!` with `|f^{(n+1)}| ≤ M` on `|y| ≤ |z|`, `f ∈ C^{n+1}(−r, r)`, `|z| < r`.
- `taylor2_gen`: remainder `M·Σ_j |z₀|^{N−j}|z₁|^j/((N−j)!j!)` `= M(|z₀|+|z₁|)^N/N!`; hypothesis = all mixed partials of total order `N` on the box. `taylor3_van`, `taylor2_van`, `taylor1_val` are its three instances.
- `qr_taylor`, `qr_abs_le`: from `QRAt` + `RemBox` at one `x`, `|z₀|, |z₁| ≤ 0.02`, any `z₂`; coefficients are those of `Jq*`.
- `sq_integral_le`, `lam_gram` (needs `0 ≤ off`), `lam_one` (needs `0 ≤ m`): correct; `t = T/α²`, and `t = 0` when `α = 0`.

## 5. G1

- Rerun of `snap/g1_replay.py` here: `all_ok True`, reproduces the pinned floats, min rel. room 7.4709e-17 (`strip.b.M2`), max 3.0e-16; 258 s, 102 MB [run]. Node table identical to the writer's `out/run1`; input hashes identical (`tools/rm2_checks.py`).
- Rooms recomputed independently from the `Const.lean` decimals and the exact dyadic upper ends: all ≥ 0 [run].
- **Does anything downstream rely on more than 1 ulp? No.** M6a consumes the literals with exactly the certificate's coefficients (no loss step), and `ModArith` facts are kernel `norm_num` facts about the literals. The rooms would fail only if a field were restated as a different quantity: `H` boxes instead of the true `H`, another α-ball or η, or another core/strip split. Any such change needs an export stage, not a re-use of these literals.

## 6. Hygiene

| check | result |
|---|---|
| axiom guards | 14, all `[propext, Classical.choice, Quot.sound]` [read] |
| `int_lint`, `int_plus_lint` | 0 hits / 6 files [run] |
| forbidden tokens (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `set_option`) | none [run] |
| snapshot = live | 6/6 `cmp` equal; `SHA256SUMS` OK [run] |
| pre-existing ModM files | unchanged vs `pre/SHA256SUMS_ModM_start.txt` [run] |
| compile logs | last log of each of the 6 files `rc=0`; file mtimes precede their logs; 11 recompiles `rc=0` [read] |
| `numerics_table --strict` on ModM | 148 OK, 0 FAIL [run]; 144 files not pinned |
| linter | 1 warning: unused `hA` in `lam_gram` (`NlPairLin.lean:59`) |

## 7. Items

**R-1 (statement, before M6a-4).** `nlPair_reduction_statement` quantifies over every `C : ModC`, and `LinL2` only sees `(mI·α)²`, so it cannot give the sign of `C.mI2`. `NlPairV` needs `|λ₂| ≤ C.mI2·|α|A` and `lam_one` needs `0 ≤ m`. As stated the reduction is not provable (replace `mI2` by `−mI2`: `NumNl` is unchanged). Fix: add `0 ≤ C.mI2` to the statement (true at `modC`: 4.48…), or put `0 ≤ mI` into `LinL2`. The writer's plan ("by norm_num at modC") does not fit the generic-`C` statement.

**R-2 (new hypothesis, before M6b and M6c).** Add a fixed-function structure for `f₃`, e.g. `F3Reg`:
- (a) `f₃` even (at least on `(−1, 1)`);
- (b) `ContDiff ℝ 3 f₃` (at least near `[0, x_χ₁]`); `C²` is what `QRAlg` and the pointwise fields need at every `x`;
- (c) a finite set `B_f` with `ContDiffAt ℝ 4 f₃` off it and a bound on `f₃⁗` there (pattern of `EIReg.s5/s5b`).

Status of these:
- (a)–(c) are **structural, not certified and not certifiable by a script**: they hold by the definition `f₃ = χF − aη₁ − bη₃`, where `a, b` cancel `F′(0)`, `F‴(0)` exactly (`lyap_copy.py:203`; the 2×2 system is triangular, [run] sympy), the bumps are `C³` at their end [run], and `F` solves a linear ODE. Same status as `SlowData.psi3_even`. Owed: one sentence in the text defining `f₃` on the line as the even extension.
- The `|k|·|u₀|` bound needs **no new numeric field**. From `NumE0T.drift` (certified, `|α| ≤ 2.5·10⁻⁴`), applied at `±α/2`: `|k|(|u₀(α)| + 1/40) ≤ 6(1 − AG_MIN) = 0.1871 < 1` for `|α| ≤ 5·10⁻⁴` on `[0, x_χ₁]` [run, exact]. Alternative: `NumModFF.agC/agS` (`|α| ≤ 10⁻³`), but `agS` is still an owed record (RM1b F-2).
- Consequence: the M6b/M6c theorems will read `F3Reg → NumE0T → tip box → NlIBP` / `QRAlg`; `ModHyp` already carries `e0t`.

**R-3 (integrability conjuncts in `NumNl`).** They are true [hand] but not computed by arb. Accept them in the field for M6a; discharge before pinning:
- `lin`, `off`, `sl` (`Λ_i`): M6b must prove `Λ_i` integrable anyway (its conclusion contains `w·Λ_i` integrable). Export that as a lemma: off the finite break set `Λ_i` is continuous and bounded, hence `Λ_i`, `Λ_i²/ρ`, `Λ₀Λ₁/ρ` are interval integrable. Needs `F3Reg` and `SlowData5` (or an `s5/s5b`-type hypothesis on `ψ̂₃, ĥ₂`).
- `sg` (`γ_kl` on the strip): continuity of `γ_kl` in `x`, from the explicit form M6c produces.
- `sm` (`∃ K`): keep as is. The step function is exactly what the certificate provides.
- Then split: `NumNl₀` (bounds only, the certified part) and a theorem `NumNl₀ → F3Reg → SlowData5 → NumNl`. Until then label `NumNl` as "[cert] bounds + [hand] integrability".

**R-4 (records).** `agent_mod/ibp/*` and the G1 replay are not in `FINAL_manifest_v38` (pin stage, Micah's OK). No aggregator into `ModM/All.lean`, no lake build, no commit (ModM is untracked). Remove the unused `hA` in `lam_gram`.

**R-5 (report wording).** D4 M6b: replace "`f₃` piecewise `C⁴` and even, `SlowData5` pieces" by the list of R-2; `SlowData5` is needed only for R-3. D3: say that `GamPt`/`RemBox` at every `x` rely on `u₀ ∈ C⁴`, `Ψ ∈ C²`, and that `Lam` is the certificate's `Λ` only off a finite set.

## 8. Tools (this directory)

- `tools/rm2_checks.py` → `out/rm2_checks.json`: rerun vs writer's run, independent rooms, literal signs, the `6(1 − AG_MIN)` arithmetic, bump regularity.
- `out/g1_replay.json`, `out/g1_replay_rerun.log`: the rerun. `out/numerics_table_ModM.log`.
