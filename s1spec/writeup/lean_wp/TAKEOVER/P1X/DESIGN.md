# P1X: the early phase (P1) as a Lean theorem with a finite premise

Labels: [cert] interval arithmetic, outward; [float] double, no error control; [est] extrapolated; [Lean] compiled, all Lean statements below are compiled.
Target: `Cert4Split.EnclosureCert`. Lean files: `lean/CWFlow/Hairclip/P1X/`.

## 1. Choice of route

Old route (step 4 as run): sine coefficients, majorants of the propagator, first exit in weighted `l^1` balls, Duhamel, slab transfer.
New route (chosen): energy method for `z = θ - θ_c` on `[0, π]`, `θ_c` = an explicit centre per slab, two norms: `‖z‖`, `‖z⁽⁵⁾‖` in `L²(0,π)`.
It is the method of the late phase (P2NEW), but on the whole closed curve: `z⁽²ⁱ⁾ = 0` at both ends by parity, so no cut-off, no end terms, no
modulation, no moving end.

| | old (Fourier, first exit) | new (energy) |
|---|---|---|
| premise | "for every z in the box, the majorant of the mode sums is below …" per sub-interval; matrices | centre functions, 13 numbers per time piece, pointwise inequalities |
| Lean, analysis | 2.3-4.6k lines [est, P2PLAN] | 2.06k lines, done |
| growth over the run | box radii chosen by the run, floats with factors 1+1e-12, 1+1e-6 justified by hand | `exp ∑ μh`, §4 |
| rerun needed | yes (majorants, suprema of `L`, `th` not stored) | yes (new solver, new certificate) |
| b₂ | interval of width 1.7e-23 carried | localised to 7e-124 by two integrals |

A pure sup-norm (Fourier-free) argument is not possible for a fourth-order equation (no maximum principle).

## 2. Equation

`θ = -π/2 + α + th(α)`, `k = 1 + th'`, `w = th''`, `m = (1/π)∫₀^π w²`, `S(x) = ∫₀ˣ w² - x m`: `th_σ = -th'''' - k² w + k S =: R th`, `L_σ = -L m`.
[Lean] `Sol.lean: sol_eq` proves that this is `P1RHS` (uses the committed `antiZeroMean_eq_integral_of_even_zero_mean`).
With a centre `c`, residual `ρ = c_σ - R c`: `z_σ = -z'''' + F(c+z) - F(c) - ρ`.

## 3. Level 0

`level0_id` (exact, no smallness): `⟨z, -z''''+F(c+z)-F(c)⟩ = ∫ [-z''² - (k² z + 2 w Z) z'' + loc z²] + (cubic, quartic)`, `loc = w²/2 + k k'' + m/2`, `Z`
the mean-zero primitive of `k z`. Cubic and quartic terms: `≤ c²/(2ε)‖z‖² + ε‖z''‖²` if `|z| ≤ s₀`, `|z'| ≤ s₁`, `c = (K+s₁)s₁ + 2W s₀`,
`πK s₀ + s₀²/2 ≤ ε/2`. `ε = 1/1024`.

Rate. State `y = (z, z', Z, ∫₀Z)`, `v = z''`, `y' = (y₁, v, k y₀, y₂)`. A certificate is a `4×4` matrix function `P(x)` (`structure Rate`) with
`-(1-ε)v² - (k²y₀+2w y₂)v + (loc-μ)y₀² + y·P'y + 2 y·P y' ≤ 0` for all `(y,v) ∈ ℝ⁵` at each `x`, `P(0) ≤ 0`, `P(π) ≥ 0` on `{y₀ = y₃ = 0}`. Integration gives
`Q(z) ≤ μ‖z‖² - ε‖z''‖²` (`lin_le`). The state contains the non-local term, so nothing is lost: the best `μ` of this form is the top of the spectrum.
Earlier variant with a Hilbert-Schmidt bound for `Z`: exponent 121-134 against 48 (true) and 53 (Riccati) [float]; dropped.

So `‖z‖' ≤ (μ + c²/(2ε))‖z‖ + ‖ρ‖`.

## 4. Level 5 (only a barrier)

`level5`: if `‖z‖ ≤ A`, `‖z⁽⁵⁾‖ ≥ Q`, `L⁵A < Q`, `2‖ρ'''‖ ≤ L²Q`, `∑_{j≤5} cc_j L^j ≤ L⁷/4`, then `d/dσ ‖z⁽⁵⁾‖² < 0`. Proof: two integrations by parts,
`‖F(c+z)''' - F(c)'''‖ ≤ ∑ cc_j ‖z⁽ʲ⁾‖`, `‖z⁽ʲ⁾‖ ≤ L^{j-7}‖z⁽⁷⁾‖` by log-convexity. `cc_j` are explicit polynomials in `T_i = sup|k⁽ⁱ⁾|`, `V_i = T_i + s_{i+1}`.
The barrier replaces parabolic smoothing with weights `(σ-a)^p`; it loses nothing visible because `Q` only enters through `s_j² = 2Λ^{2j+1}A²`,
`Λ⁵ = Q/A`, i.e. as the power `Q^{j/5}`.

## 5. One time piece, 6. the chain

`piece`: start `‖z‖ ≤ A₀`, `‖z⁽⁵⁾‖ ≤ Q₀`; numbers satisfying `Arith` ⇒ `‖z‖ < A₁`, `‖z⁽⁵⁾‖ < Q₁` on the piece; first touch with the box
`|z⁽ʲ⁾| ≤ s_j` (`P2.close_box`), barrier `fence`. `piece_of`: the time derivatives of the two energies (Leibniz, commuting `∂_σ`, `∂_x`).
`Run`, `run_bound`, `run_sup`: finitely many pieces, centre jumps `‖c_i - c_{i+1}‖` added at the joints.

## 7. Closing parameter and length

`b2_loc`: `closureInt(β) ≤ e`, slope at `β ≥ 3/2` ⇒ the exact zero `b₂` of the box has `|b₂-β| ≤ e` (mean value). [cert] `e = 7.2e-124`, slope 1.997.
`L(σ) = L₀ exp(-∫₀^σ m)`; `|m(θ)-m(θ_c)| ≤ dm = Λ²A₁(2w+Λ²A₁)/π`, `w ≥ ‖θ_c''‖` (`L²`, not sup, norms). Premise: `∫ m(θ_c) dσ` and `w` per piece.
[cert] (scripts/len.py) `dm·h` = 9.7e-33, 3.4e-41, 1.5e-20 on slabs 47, 48, 95 (per-slab maximal values); the box of `L₉₆` has relative half-width 3.0e-17;
`∫ m(θ_c)` itself is enclosed to 1e-26 or better.

## 8. The premise `P1Data` (`Main.lean`)

Existential data: `n` time pieces, centres `c i` with `σ`-derivatives `cs i` (in practice polynomial × sine series, one per slab), numbers `N i`
(`a,b,μ,r0,r3,L,Λ,A0,A1,Q0,Q1,T₀..T₄,s₀..s₄`), Riccati matrices `P`. Fields:
1. `Run`: pieces consecutive from 0 to `σ₉₆`; `Arith` (13 scalar inequalities); centres smooth, odd, `2π`-periodic; `|k_c⁽ʲ⁾| ≤ T_j`; `‖ρ‖ ≤ r0`, `‖ρ'''‖ ≤ r3`; a
   Riccati matrix at each time; jumps.
2. `|closureInt β| ≤ e`, slope `≥ 3/2`, `β` in the certified box.
3. first centre against `Γ₀(β)` in the two norms; last centre against `thbar96` in five sup norms with `+ s_j ≤ e96_j`.
4. `‖θ_c''‖ ≤ w`, `∫ m(θ_c)` per piece and the two inequalities for `L₉₆`.
No unknown solution, no "for every z in the box". `∀ (y,v) ∈ ℝ⁵` in `Rate` is a `5×5` matrix inequality (checked by interval LDL).
`C`, `Lmin` are existential in `EnclosureCert`; Lean takes `C = ∑(T₀+s₁)`, `Lmin = L₀ exp(-W σ₉₆)`, `W = ∑(T₁+s₂)²`.

In Lean: everything except the truth of the inequalities 1-4. Outside: one program that builds the centres and checks 1-4 with outward rounding.
Size: centres `(degree+1) × M` dyadics per slab (0.9k × 8 … 6.2k × 10), 2-15 MB per slab as text, about 0.6 GB for the run [est]; numbers: 30 per piece, about 5000
pieces; `P` need not be stored (10 numbers × 3e4-2e5 cells per piece; recomputed by the checker).


## 9. Gate (`scripts/gate.py`, `out/gate_*.json`) [cert] unless marked

| slab | K, M | rate μh (whole slab) | residual `r0·h` | result | room | time, memory |
|---|---|---|---|---|---|---|
| first, from `Γ₀`, h=1e-13 | 60, 7800 | 4.5e-7 | 2.0e-55 | closes, start jump 2.8e-118 | allowance about 2e-53 [float] | 1352 s, 646 MB |
| 47 | 52, 1250 | 0.641 | small against A0 | closes | - | 237 s, 227 MB |
| 48, joined to 47 (jump 2.4e-56) | 52, 1250 | 0.643 | 4.9e-48 | A0=1e-43 gives A=1.9e-43 | allowance 2e-42 [float] | 229 MB |
| 95 (last) | 36, 3800 | 0.633 | 4.2e-26 | A0=2.7e-21 gives A=5.1e-21 | end errors against e96: ×1.6e4, ×980, ×87, ×9.8, **×1.38** (j=0..4) | 407 s, 262 MB |

Status of the numbers: each slab is certified for the stated start value A0. That the start values are met is certified only for the pairs Γ₀→first slab and 47→48;
for the chain in between it is a forecast: total exponent 72-75 [float] (true `L²` optimum about 48). At slab 95, A0=2.7e-21 is the value the forecast allows.
The tightest number, j=4, scales like `A^{1/5}` through `Λ`, so it is improved by a smaller `Q` or residual, not by a better rate.
Difference of the slab-95 centre to checkpoint 96: 2e-23 … 1.5e-9, small against e96.

## 10. The run (not started)

About 96 slabs plus 50-70 short slabs after `Γ₀` [est]. Measured: 4-7 min for a slab from the middle on, 23 min for the first (M=7800). Total **15-22 h** sequential [est],
one process, at most 650 MB [cert at the most expensive slab]. Resumable per slab: `C_i.pkl` (centre) and `gate_i.json`; slab i+1 needs only `C_i`.
Still to write (Python, about 150-250 lines): driver with the graded slab list, budget chain A₀→A₁ actually propagated, joint jumps for every pair, `len.py` for every slab,
final comparison. A second, independent checker reading only the stored centres is advisable; it does not exist.
The gate checks the inequalities of `Arith` and `Rate` in Python; there is no generated Lean term for the data. `P1Data` stays a certificate premise, like Cert1-3.

## 11. Gaps in the old proof (step 4, P1)

1. The premise is about unknown functions: suprema over all `z` in the box, per sub-interval; only results, not the majorants, are stored. No finite certificate can be read off.
2. Suprema of `L` and `th'` needed by `EnclosureCert` (`C`, `Lmin`) are not stored.
3. Floating point inflations 1+1e-12, 1+1e-6 are justified by hand, not by outward rounding.
4. `b₂` is carried as an interval of width 1.7e-23.
No mathematical error was found.
