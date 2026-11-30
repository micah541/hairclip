# UNITM_S2: unit M stage 2 (M-S2, start of M6): the `NlPair` interface

29 Nov 2026, Opus. Lean: `CWFlow/Hairclip/ModM/` new files `NlPairDefs`, `NlPairStmt`, `NlPairTaylor`, `NlPairPt`,
`NlPairLin`, `NlPairAll` (no existing ModM file edited; start-of-round hashes in `pre/SHA256SUMS_ModM_start.txt`).
Records: `LOG.md` (real times), `tools/`, `out/`, `logs/`, `snap/` (+SHA256SUMS). All compiles `lq.sh … 4000`, one at a
time, autoImplicit false. No sorry/axiom/native_decide/implemented_by/maxHeartbeats/set_option, no lake, no commit.
E02S/, U1P/, Cells/ untouched. Nothing here says step 3 is closed.

Coordinator note (E02S/Hyp `0 ≤ C.IRW` conjunct): no use of `E02Arith` anywhere in ModM (grep). The 11 ModM files whose
import closure contains `E02S.Hyp` were recompiled in dependency order, all rc=0 (`logs/recompile_hyp.log`).

## Verdict of gate G1: PASS (no export stage needed)

**Part B, numeric replay** (`tools/g1_replay.py` → `out/run{1,2}/g1_replay.json`; double run byte-identical; 102 MB, 4.5 min).
It replays the `ibp_run.py` n8 box loop with the same imports, precision (100 after the import chain), boxes (3425, 300
strip), cells (8×8), α-ball 5e-4 and η 0.02. It keeps each node as an arb ball and compares its exact upper endpoint
(dyadic rational) with the `modC` decimal literal as an exact `Fraction`. **All 61 nodes close. Every node also reproduces
the pinned JSON float bit for bit** (`run_0.0005_0.02_n8.json`, `mod_ibp.json`).

| group | nodes | min rel. room | max rel. room |
|---|---|---|---|
| `mI*` (m_i) | 3 | 1.13e-16 | 1.98e-16 |
| `offab` | 1 | 1.27e-16 | 1.27e-16 |
| `gq*` (core γ) | 18 | 8.50e-17 | 2.97e-16 |
| `Mc*` (core M) | 9 | 9.82e-17 | 2.29e-16 |
| `sg*` (strip γ) | 18 | 7.67e-17 | 3.00e-16 |
| `sM*` (strip M) | 9 | **7.47e-17** (`strip.b.M2`) | 2.59e-16 |
| `sl*` (strip lin) | 3 | 1.14e-16 | 1.42e-16 |

The rooms are the literals' designed outward margin (1 ulp + 20 digits). They are not mathematical slack. Per-node
values are in the json.

**Part A, definitions** (`tools/g1_defs.py` → `out/run{1,2}/g1_defs.json`; double run byte-identical; 163 MB, 11 min).
The `NlPairDefs` objects are transcribed into sympy and built only from the Lean `Fgr` (parsed from `GraphOpDefs.lean`),
one-slot derivatives, and `diff` of applied functions in `x` with the Shrinker ODE. They are compared with `ibp_gen.py` on
6 random rational states (60 digits vs arb 300 bits):
- L0: Lean `Fgr` = `graph_struct.pkl` (7 coefficients, residual 0);
- L1: `dF_i(0)` = `Lop`;
- `a₅` is absent from `Λ`;
- `γ_kl`, the 9 remainder families, `QR`, `Λ`, `∂_αΛ` all agree (worst rel. diff 0 at 60 digits);
- `QR(0) = ∇QR(0) = Q₁(0) = 0`;
- both function-level IBP identities (`ΨLin − wΛ − B_lin′`, `ΨR − QR − (ΨD₄w‴ + P)′`) vanish;
- negative controls detected (min 0.40).

Attempt 0 (`out/attempt0/`) differed only in argv (the output name). The final runs use the same relative argv.

## DESIGN

### D1. The data through derivatives (`NlPairDefs.lean`)

Nothing is an expanded formula. Everything comes from the Lean graph operator `GraphOp.Fgr` (the `graph_struct.pkl`
polynomial, already in Lean), one-slot derivatives of it, and `deriv`/`iteratedDeriv` in `x`:

| Lean | meaning | `ibp_sym.py` |
|---|---|---|
| `FgrV`, `dF i U` | `F` on a jet vector; `∂_{u_i}F(U)` = `deriv` of the slice `t ↦ F(U + t eᵢ)` at 0 | `da`, `dw` |
| `aV α x` | jets `u₀^{(j)}(x)`, `j ≤ 4`, `u₀ = αψ̂₃ + α²ĥ₂` | `a0..a4` |
| `Rr` | `F(a+(z₀,z₁,z₂,0,0)) − F(a) − Σ_{i≤2} z_i∂_iF(a)` | `Rrest` |
| `D4f`, `D3f` | `∂_{u₄}F(a+z) − ∂_{u₄}F(a)`, same for `u₃` | `D4`, `D3` |
| `Th` | `ΨD₃ − D_x(ΨD₄)`, `D_x = ∂_x + z₁∂_{z₀} + z₂∂_{z₁}` (`∂_x` = `deriv` in `x` at fixed `z`) | `Th` |
| `Pq` | `Θ(0)z₂ + (Θ(1) − Θ(0))z₂²/2` (`= ∫₀^{z₂}Θ`, `Θ` affine) | `P` |
| `Pex` | `∂_xP + z₁∂_{z₀}P + z₂∂_{z₁}P` (`= D_xP − Θz₃`) | `Pex` |
| **`QR`** | `ΨR_rest − P_ex` | `QR` |
| `Q0, Q1, Q2` | `QR|_{z₂=0}`, `∂_{z₂}QR|_0`, `½∂²_{z₂}QR|_0` | `Qj[0..2]` |
| `gam00 … gam22` | Taylor coefficients at `z = 0` by slice derivatives (`pd2`) | `c{kl}` contracted with `Y_r` |
| `tq3 s, tq2 s, tq1 s` | `∂^{N−s}_{z₀}∂^s_{z₁}Q_{3−N}` | `t3_s, t2_s, t1_s` |
| `dCf i` | `∂_iF(a) − ∂_iF(0)` (`∂F(0) = L`) | `dC` |
| **`Lam`** | `Σ_{i≤4}(−1)ⁱ(dC_iΨ)^{(i)}` | `Lam` (`a₅` cancels) |
| `PsiH h`, `PsiI i` | `ρχ(h₀f₁+h₁f₂+h₂f₃)`; row `i` of the **true** `H` (`HDefs` at `gvOf S D 0`) | `Y = ρχf_j` and `Σ_j H_ij` |

`QR` is linear in `Ψ`, so the dual test function `Ψ_i = Σ_j H_ij ρχf_j` is put in directly: the certificate's
`Z_r = Σ_j H_ij ψ̂_j^{(r)}` is `ρ⁻¹Ψ_i^{(r)}`.

### D2. The true `H` (no `H` box in the fields)

The fields are stated with the true `H` (`PsiI`). The certificate (`ibp_consts.py`) evaluates `H = (G⁻¹)ᵀ` in arb from the
certified Gram boxes (`gram8_g1s4`, `psif3 + SP`, `psi3ip ± SP`, `pair` data), so every true `H` is inside the arb `H`
that every node was evaluated with (RM1, RM1b). Lean's own `kH` boxes (`ChainOut`) are not needed here. Using them
would widen `H` by about one ulp, and the one-ulp literals would then not be guaranteed.

### D3. Certified fields (`NumNl`, `NlPairStmt.lean`) ↔ certificate nodes

All are fixed-function statements about `S`, `D` and the true `H`, for every `|α| ≤ 5·10⁻⁴` (the certificate's α-ball).
The remainder families additionally range over the jet box `|z₀|, |z₁| ≤ 0.02`.

| field | statement | node (`ibp_run.py`) | why the certificate covers it |
|---|---|---|---|
| `lin i` (3) | `Λ_i`, `Λ_i²/ρ` integrable on `[0,x_χ₀]`, `∫Λ_i²/ρ ≤ (m_iα)²` | `m_i = √Σ_core W|κ_i|²` | `κ_i = ∂_αΛ_i/ρ` over the ball, so by the mean value theorem `|Λ_i(α)| ≤ |α|ρ sup|κ_i|` (`Λ(0) = 0`), and `W = dX·ρ` |
| `off` | `|∫_core Λ₀Λ₁/ρ| ≤ off·α²` (+ integrability) | `offdiag_ab = Σ W|κ_a||κ_b|` | same (B-1: only the magnitude) |
| `sl i` (3) | `∫_strip|Λ_i| ≤ sl_i|α|` | `L1k_strip_i` | same |
| `gq i` (3×6) | `|γ^i_kl(x)| ≤ gq^i_kl ρ(x)` on `[0,x_χ₀]` | `core.gam` (sup over boxes) | values are `/ρ` (`psih`) |
| `mc i` (3×3) | `RemBox`: `|t_s| ≤ M ρ(x)` on the jet box | `core.M1..M3` | `NC = 8` cells cover the jet box |
| `sg i` (3×6) | `∫_strip|γ_kl| ≤ sg_kl` (+ integrability) | `strip_L1.gam` | `Σ W·sup ≥ ∫` |
| `sm i` (3×3) | `∃ K₁,K₂,K₃`, `∫_strip K ≤ sM`, `RemBox` with `K(x)` | `strip_L1.M*` | `K` = the box step function `sup·ρ_up` |

These are the 61 literals `mI*`, `offab`, `gq*`, `Mc*`, `sg*`, `sM*`, `sl*` of `Const.lean`, already tagged. No new
literal and no new tag; `numerics_table --strict` on ModM: 148 OK / 0 FAIL.

Integrability conjuncts in `lin`, `off`, `sl`, `sg`, `sm` are qualitative. They are true (`Λ`, `γ` are piecewise
continuous) but are not literally what arb computes. They are flagged as owed discharges (from `EIReg`/`SlowData5`
pieces, `χ` piecewise smooth) in a later unit, or to be accepted as part of the field by review.

### D4. What Lean proves (M6)

* **M6a, reduction** (`nlPair_reduction_statement`: `NumNl ∧ NlIBP ∧ QRAlg ⇒ NlPair`, with the tip box). Taylor in two
  steps (only slice derivatives, never `fderiv`), Cauchy–Schwarz for the `α`-linear part (B-1 Gram form), integration of
  the quadratic form against the norms (`A, W₁, B` dominate the core norms), strip linearisation with
  `S_r ≤ 0.02`. The grouping is exactly `Core.Jq*`/`nlS*` (checked by hand against `ibp_final.forms_of`).
* **M6b, `NlIBP`**: `Ψ_i-pairing of N(w) = ∫wΛ_i + ∫QR_i(w, w′, w″)` on `[0, x_χ₁]`. This is the function-level
  identities `ΨLin − wΛ = (B_lin)′` and `ΨR − QR = (ΨD₄w‴ + P)′` (chain rule, quasilinearity `F = c₄u₄ + c₃u₃ + G`),
  plus vanishing boundary terms (tip parity, `χ` flat at `x_χ₁`). Both identities are checked by `g1_defs.py` (I).
  Fixed-function inputs it will need, beyond `NlPair`'s hypotheses: `f₃` piecewise `C⁴` and even,
  `|k|(|u₀| + 0.025) < 1` (so `al ≠ 0`), `SlowData5` pieces.
* **M6c, `QRAlg`**: `QR` quadratic in `z₂` (the `w″³` cancellation), `QR = O(|z|²)`, smooth slices on
  `(−1/40, 1/40)`. These are algebra and smoothness at `al ≠ 0`, done with sympy + `ring`/`field_simp`, as in
  E02S `NlJet`/`NlLine`.

### D5. Decision on an export stage

None needed: G1 closes every node with the existing literals (below). The certificate is the pinned
`run_0.0005_0.02_n8.json`/`mod_ibp.json`, reproduced bit for bit.

## Statements needing review (`#print`s in `logs/c_NlPairAll_1.log`)

1. All definitions of `NlPairDefs` (D1). Especially `Th`/`Pq`/`Pex` (total derivative at fixed jet variables) and
   `PsiI` (row 2 uses `ischur` = `H₂₂`, as `Core.Psi2`).
2. `NumNl` and its shapes `LinL2`, `GamPt`, `RemBox`, `GamL1`, `RemL1`, `L1le` (D3), including the ρ-scaling, the `α`
   inside `(m α)²`, and the qualitative integrability conjuncts.
3. `NlIBP` (hypotheses = those of `NlPair`; statement uses `PsiPair` = `Core.Psi0/1/2` at `msOf … w 0 0 0 0`).
4. `QRAt`/`QRAlg`: the radius 1/40 and the shape clause for `|z₀|,|z₁| ≤ 0.02`, any `z₂`.
5. `nlPair_reduction_statement` (tip box as the only extra hypothesis).

## Proved (guards std `[propext, Classical.choice, Quot.sound]`, `NlPairAll.lean`)

* `NlPairTaylor`: `taylor_ball` (sharp Lagrange bound on a ball, via Mathlib
  `taylor_mean_remainder_lagrange_iteratedDeriv`), `taylor2_gen` (two-step two-variable expansion of any order `N ≥ 1`,
  remainder `M Σ_j |z₀|^{N−j}|z₁|^j/((N−j)! j!)`).
* `NlPairPt`: `taylor3_van`, `taylor2_van`, `taylor1_val`; **`qr_taylor`** (`QR` minus its Taylor quadratic is bounded
  by `M₃(|z₀|+|z₁|)³/6 + |z₂|M₂(|z₀|+|z₁|)²/2 + z₂²M₁(|z₀|+|z₁|)`) and **`qr_abs_le`** (`|QR|` bounded by a quadratic form
  whose coefficients are exactly those of `Core.Jq*`, `|γ_kl| + 0.02·C_kl(M)`), both from `QRAt` + `RemBox` at one `x`.
* `NlPairLin`: `sq_integral_le` (weighted CS), **`lam_gram`** (the B-1 Gram clause from `lin`/`off`,
  `t = ∫Λ₀Λ₁/(ρα²)`; needs `0 ≤ off`), **`lam_one`** (`|∫wΛ| ≤ m|α|A`).

## Open (successor plan in `LOG.md`)

* M6a assembly: core and strip integration of `qr_abs_le`; norm lemmas (`∫_core ρ(w^{(k)})² ≤ N_k²`, generic from
  `EIReg`); the strip split of `∫wΛ`; the final `NlPairV` (5 conjuncts), then `nlPair_reduction`.
* M6c (`QRAlg`) and M6b (`NlIBP`) proofs.
* Discharge of the integrability conjuncts in `NumNl` (or accept them in review).
* `ModHyp.nl : NlPair` can be replaced by `NumNl` + the fixed-function side facts once M6a–c are done.
* Records: the G1 replay as a recorded check in the pin stage (Micah's OK); aggregator into `ModM/All.lean`,
  lake build, commit.
