# UNITM_M6: unit M, M6 (the `NlPair` proofs), session 1

29 Nov 2026, Opus. Lean: `CWFlow/Hairclip/ModM/` (uncommitted). Records: `LOG.md` (real times; successor plan at the end),
`logs/` (every compile), `tools/precheck_m6.py` → `out/precheck_m6.json`, `out/` (lints, numerics table), `pre/`
(start hashes of ModM and the pre-copy of the one edited file), `snap/` (11 files, `SHA256SUMS`, equal to live).

Hygiene:
- every file was compiled with `lq.sh … 4000`, one at a time, `autoImplicit` false, all `rc=0`;
- guards are std only (`[propext, Classical.choice, Quot.sound]`): 20 in `NlPairM6All.lean`;
- no sorry, axiom, native_decide, implemented_by, maxHeartbeats or set_option; no lake; no commit;
- `int_lint` and `int_plus_lint` give 0 hits in 11 files;
- `numerics_table --strict` on ModM: 148 OK, 0 FAIL. No new literal was added;
- E02S/, U1P/ and Cells/ were not touched.

Nothing here closes step 3.

## Changes to existing files

- **R-1** (`NlPairStmt.lean`, pre-copy `pre/NlPairStmt_pre_R1.lean`): `nlPair_reduction_statement` gets the hypothesis
  `0 ≤ C.mI2`.
  - The other option was `0 ≤ mI` inside `LinL2`. It would have put three sign conditions into `NumNl`, because `LinL2` is
    used for all three components, and `lam_gram` needs no sign of `mI0` or `mI1`. The chosen option is therefore the
    weakest added hypothesis, so the statement stays as strong as possible.
  - The hypothesis holds at `modC` (`mI2 = 4.48…`).
  - `NlPairStmt`, `NlPairPt`, `NlPairLin` and `NlPairAll` were recompiled, all `rc=0`.
- No other existing file was changed (checked against `pre/SHA256SUMS_ModM_start.txt`).

## Proved (new files)

| file | content |
|---|---|
| `NlPairRed` | **M6a, `nlPair_reduction : nlPair_reduction_statement`**. Core norms (`core_normsX`); core part (`core_qr_le`: `qr_abs_le` at `M·ρ`, `γ ≤ gρ`, then `int_qf_le` gives `Core.Jq_i`); strip part (`strip_qr_le` gives `Core.nlS*`, with `S_kS_l ≤ 0.02S_k`); linear strip part (`strip_lin_le`); `comp_bound`; `λ_i = ∫₀^{x_χ₀}wΛ_i` through `lam_gram`/`lam_one`, where `0 ≤ off` comes from the field at `α = 5·10⁻⁴`. |
| `NlPairF3` | **R-2.** Structure `F3Reg D Bf` (see below). `ku_bound`: `\|k\|(\|u₀(α)\| + 1/40) ≤ 6(1 − AG_MIN)` for `\|α\| ≤ 5·10⁻⁴`, from `NumE0T.drift` at `±α/2`. `six_ag_lt`: at `e02C` this is `0.18709 < 1`. `al_pos_of`: `al ≥ 1 − 6(1 − AG_MIN)` on the slice ball. No new numeric field. |
| `NlPairQRA` | M6c algebra. `J⁻² = E⁻¹` (so `F_curv` is rational). Slot derivatives `dF2/3/4`. `F(a + (z₀, z₁, t, 0, 0))` is cubic in `t`. `P = At + Bt²/2`, and `P_ex` is expanded given differentiability of `A` and `B`. `B = 6Ψu₁E⁻³`. **`cubic_cancel`**: `Ψc₃₀₀ − ½∂_{z₁}B = 0`, the `w″³` cancellation. |
| `NlPairQRB` | `QR_quad`: `QR` is quadratic in `z₂`. `Q₀ = qc₀` everywhere, and `Q₁, Q₂ = qc₁, qc₂` on the box. **`qrAt_of : QRHyp → QRAt`**: shape and `v0`–`v3` are proved, and smoothness is transferred. Also `qrAlg_of` and `qrHyp_al` (`QRHyp.al` from `NumE0T`). |
| `NlPairSmooth` | `F` is `C^∞` in `(u₀, u₁)` where `al ≠ 0` (`contDiffAt_Fgr01`). This discharges four `QRHyp` clauses: **`f0`, `f1`, `s0`, `s0j`**. |
| `NlPairParam` | Pure-Mathlib toolkit for parametric iterated derivatives and `y ↦ Φ(c(y), z)`. This route is feasible for the remaining `QRHyp` clauses. |
| `NlPairPsiReg` | `Ψ_i ∈ C³` on `(−1, 61)` under `F3Reg` (`contDiffOn_PsiI`). |
| `NlPairIBP1` | M6b, linear part, pointwise: `lagrange_pt` and **`lin_ibp_pt`**. These give `Σ dC_iΨ w⁽ⁱ⁾ = wΛ + B_lin′` at every point where `dC_iΨ ∈ C^i` and `w ∈ C⁴`. |
| `NlPairNum0` | **R-3.** `NumNl0` holds the certified bounds only; `NumNlInt` holds the qualitative integrability. `numNl_of : NumNl0 → NumNlInt → NumNl`. `RemL1` keeps its step-function majorant. |
| `NlPairM6All` | Aggregator: guards, plus `#print`/`#check` of every new statement, for review (`logs/c_NlPairM6All_2.log`). |

## Statements that need review

1. **R-1**: the new `nlPair_reduction_statement` (`0 ≤ C.mI2`).
2. **`F3Reg`**: (a) even on `(−1, 1)`; (b) `C³` on `(−1, 61)`; (c) `C⁴` off a finite set `Bf`, with `f₃⁗` bounded on `[0, 60]`
   off `Bf`.
   - Status: structural. It holds by `f₃ = χF − aη₁ − bη₃` (`lyap_copy.py:203`), with the same status as
     `SlowData.psi3_even`.
   - Owed: one text sentence saying that `f₃` is the even extension.
3. **`QRHyp`** (what `QRAt` still needs; analytic only) and `ABDiff`, `qc0`/`qc1`/`qc2`, `R1c`/`R2c`, `AF`/`BF`.
4. `NumNl0`, `NlIntPsi`, `NumNlInt`, and the claim that `NumNl0` contains exactly the certificate's bounds.
5. `Blin` (the bilinear concomitant), `DerivUpTo`.

## R-5 (wording)

- `GamPt`/`RemBox` are stated at every `x`, and they are honest only because `u₀ ∈ C⁴` and `Ψ ∈ C²` near `x`. The second
  of these is now proved, as `Ψ ∈ C³` under `F3Reg` (`contDiffOn_PsiI`).
- **Lean's `Lam` equals the certificate's `Λ` only off a finite set**: off the breaks of `ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾, f₃⁗, χ⁗`. On that
  set it is a junk value. `Lam` occurs only under integrals, which is why the integrability conjuncts (`NumNlInt`) are
  not free.
- For M6b, the inputs are those of R-2 plus `EIReg.s5/s5b`. `SlowData5` is needed only for R-3.

## Open (details and order in `LOG.md`, successor plan)

- **M6c**: four `QRHyp` clauses are left: `ab` (differentiability of `A` in `y, z₀, z₁` and of `B` in `y, z₀`), and the
  smooth slices `s1, s1j, s2, s2j` of `qc₁, qc₂`.
  - Route: the profile vector `C(y) = (Ψ, Ψ′, k, k′, m, a₀, a₁, a₂)`, with `AF = Φ_A(C(y), z)` near `x`, and `NlPairParam`.
  - After that, `qrAlg_of` gives `QRAlg` under `F3Reg + NumE0T + tip box`.
- **M6b (`NlIBP`)**: only the linear pointwise identity is done. Still to do:
  - `PsiPair = ∫Ψ_iN(w)`;
  - the jet identity `N = R_rest + D₄w⁗ + D₃w‴ + Σ dC_iw⁽ⁱ⁾`;
  - the quadratic chain rule (same `Φ` framework);
  - `DerivUpTo` of `dC_iΨ` off the finite set;
  - FTC (`K6.integral_eq_of_flux`);
  - the boundary terms (`χ` flat at `x_χ₁`; parity at `0`);
  - integrability of `wΛ_i` and `QR∘jet`.
- **R-3 discharge**: `NumNlInt` follows from regularity, via the same `Λ` export as M6b.
- **Records**:
  - `lam_gram`'s unused `hA` (R-4) is not removed;
  - ModM is untracked: there is no aggregator into `ModM/All.lean`, no lake build and no commit;
  - the G1 replay and `agent_mod/ibp` are not yet in a manifest (Micah's OK needed).

## Session 2 (coordinator items 1-4)

- **M6c closed**: `qrAlg_hair : tip box → F3Reg D Bf → NumE0T S D C → 6(1 − AG_MIN) < 1 → QRAlg S D` (`NlPairQRC`).
  Route: profile functions `Φ_Y, Φ₃, Φ_A, Φ_B` (`NlPairPhi`), jointly `C^∞` where `al ≠ 0`, with
  `AF = Φ_A(C(y), s, r)`, `BF = Φ_B(c_Y(y), s, r)` near `x`; `ABDiff` and the `qc₁, qc₂` slices follow
  (`abDiff_of`, `qrHyp_of`).
- **M6b**: only pointwise pieces so far: `N_jet` (jet identity, `NlPairJet`) and `lin_ibp_pt` (session 1).
  The remainder (PsiPair as an integral, quadratic chain rule, `DerivUpTo` of `dC_iΨ`, FTC, boundary terms, integrability) is
  **not done**; detailed plan at the end of `LOG.md`. `NumNlInt` not yet discharged.
- **NlPair (item 3), conditional**: `nlPair_of` / `nlPair_of_modC` (`NlPairFinal`): `NlPair S D modC B` from `NumNl0`,
  `NumNlInt`, `NlIBP`, `F3Reg`, `NumE0T`, tip box. `QRAlg` is no longer a hypothesis.
- **R-4**: `lam_gram2` in the new file `NlPairLin2` (no `hA`); `NlPairLin.lean` unchanged.
- Hygiene: 16 files `rc=0`, 27 std guards in `NlPairM6All`, lints 0, numerics_table 148 OK 0 FAIL, `snap/` = live.

Review owed (new statements): `PhiY`, `Phi3`, `PhiA`, `PhiB`, `G1`, `G2`, `qrAlg_hair`, `N_jet`, `nlPair_of`,
`nlPair_of_modC` (printed in `logs/c_NlPairM6All_3.log`).
