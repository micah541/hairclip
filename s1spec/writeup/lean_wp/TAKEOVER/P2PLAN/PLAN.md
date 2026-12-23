# Plan: Theorem P2 (`Cert4P2 S D`) in Lean

Planning only. No Lean was compiled, nothing is proved. Labels: [cert] taken from a pinned certificate, [float] my own float run
(`scripts/`, not pinned, not reviewed), [est] judgement or hand arithmetic. R = this repo.

## 0. Recommendation

**Do not formalise the text of step 4. Replace the proof.** Use the tangent angle as unknown, not the normal graph.

Write the true curve and the base as angle functions of the rescaled arclength x measured from the tip. This is the gauge P1 already uses, and
`gaugeLink` already gives it in Lean from `IsCDF`. In it CDF is

    θ_τ = −θ'''' − c x θ' − θ'² θ'' + θ' ∫₀ˣ θ''²            (c = −λ_τ/λ,  dt = λ⁴ dτ)                     (T)

It is semilinear, and cubic. The difference u = θ − θ̃ needs no graph map, no quasilinear estimate and no translation parameter.
What the present proof uses, and what the new one needs:

| | present proof (v4 text) | angle route |
|---|---|---|
| unknown | normal graph e over the base, quasilinear, 55 nonlinear terms | u = θ − θ̃, about 8 monomials plus one integral |
| energies | A, B (tip), V0, V2 (arm), F0..F3 (far) with four weight families, cutoffs χ, ζ | two: level 0 and level m, one weight, no cutoff except one at 1.25 ℓ̃ |
| modulation | 3 constraints, matrix M+E, implicit function theorem, small denominator n ≥ 2.32e-4 | 1 parameter (scale), by feedback: c = c̃ − K⟨xκ̃,u⟩_w. No constraint, no inverse. Clock exact |
| coercive rate | min 0.0449 [cert] | 0.058 at dissipation reserve 0.1 [float] |
| initial error | raw 2.19e-14 becomes 6.2e-13 by the modulation [cert] | no modulation at the switch; at most about 1.2e-13 [est from the raw figure] |
| far end | symmetric end condition, bump correction, weight flattening, defect lemma | even extension across the far end; those four items go away |
| time of hand-off | good time in slab 180, H1 on 16 points and 32 time balls | one fixed time (end of slab 180) |
| Lean size | 20–50k [est, earlier] | **11–22k** [est], of which 5–11k is the hand-off transfer |

### Evidence (all [float], run by me)
1. **Equation checked.** The linearisation of (T) at S1 has even spectrum 1.0000000, −0.2561532, −0.6998896. These are step 2's values; the translation
   mode 1/4 is absent, as it must be. The derivative of (T) is the operator Φ_x used by the T6 residual engine (compared by hand).
   My first run had a typo in the zero-order terms; the wrong spectrum exposed it.
2. **One weight is enough** (`k1b.out`). One weight w, independent of τ (log-slope piecewise, tail x^−3.53), gives on {xκ̃}^⊥
   ⟨Lu,u⟩_w + 0.1‖u''‖²_w ≤ −0.058‖u‖²_w on all nine base slabs tried: 0, 2, 5, 10, 20, 40, 80, 120, 180. Rates lie between 0.058 and 0.082.
   A 1% change of κ̃ costs 0.0027 of the rate.
3. **Feedback replaces the constraint** (`k3.out`). The feedback contributes exactly −K⟨xκ̃,u⟩². With K‖xκ̃‖² = 16 the rate is ≥ 0.050, with 32 it is ≥ 0.054.
4. **One high level is enough** (`k2.out`). ‖u‖² + ε‖∂ᵐu‖² with weight w(1+(x/8)²)ᵐ, m = 3 or 4, stays coercive at rate ≥ 0.07 for each ε tried
   from 1e-3 to 1e-8 (slabs 2, 20, 180; reserves 0.05‖u''‖² and ½ε‖∂ᵐ⁺²u‖² kept).
5. **Residual** (`resid_th.out`; midpoints of the T6 engine, slabs 2, 20, 80, 180, stored base without the bump): primitive of the residual 3.7–4.7e-14,
   level 3 1.4–1.8e-10, level 4 2.0–2.5e-8. All of the high-level part comes from the tip mesh.

### Budget at the end [est, hand arithmetic; kill check K-B must confirm]
- Level 0 residual response about 1.0e-12, level m about 1e-12. Work with ‖u‖_w + √ε‖∂ᵐu‖ ≤ Ȳ = 2e-12.
- H3 windows, level 3 (threshold on √E₃ 3.16e-3, base 9.9e-4 [cert]): error about 1.7e-4 with m = 3, ε = 1e-6 (×12);
  about 1e-3 with m = 4, ε = 1e-10 (×2).
- Lemma O fifth-derivative datum needs ∂⁴u in L²: with m = 4, ε = 1e-10 about 0.016 against 0.15 (far) and 0.003 against 0.12 (cone).
- H1: √Λ base 2.28e-8 against 5e-8 [cert]; the error enters with a factor of order 1e2, about 2e-10.
- **The tension:** the level-4 residual forces a small ε, and a small ε weakens E₃. Three remedies: keep both m = 3 and m = 4 (the level lemma is the same);
  re-polish the base with a finer tip mesh; or take only m = 3 and a good time. I would take the first and hold the second in reserve.

## 1. Question 1: other simplifications, judged by numbers

| idea | verdict |
|---|---|
| cruder constants in the present proof | Rooms are real (4c terms ×10, level ×14.9), but they shorten the arithmetic, not the number of lemmas. N3′ fails already at ×5. Saves perhaps 10–20% [est] |
| fewer energies with the normal graph | Quasilinear: needs pointwise e', e'' and level ≥ 2 anyway; keeps graph map, three modes, far-end conditions. Not enough |
| **angle unknown, one weight, feedback** | **chosen** |
| interpolation against crude high-derivative bounds | Would need explicit curvature-derivative bounds for the true curve; (P3′) in Lean gives existence of constants only. Not needed now |
| hand over earlier | No. The window data scale like k^−5.9, and step 3 needs k ≈ 1.6–2.3e4 [text v4, base notes]; step 3 is already formalised with these thresholds |
| P1's Fourier method up to the hand-off | No. k grows by ×800 from slab 96, so about 2e6 modes against 2800 |
| start P2 earlier, to shorten P1 | No. Before the approach to S1 the tip is not S1-like, the weight w is not adapted, and ∫κ_max⁴dt is large |
| modulate at discrete times | Not needed; the feedback is simpler |
| first touch instead of continuation | **Yes.** `Cert4P2` allows the alternative "T ≤ ts + 8.075e-6 and bending energy bounded", so no continuation theorem is needed |
| base as exact solution with residual | yes, this is what the premise says |

## 2. Question 2: the three interfaces

Light files `Hairclip/P2/`. `Base` is a function pair, not data in Lean (see section 3). All names are new.

```lean
/-- A base: angle and scale rate on [τa, τf], extended to the whole line (odd about the tip, reflected at the far end). -/
structure P2Base where
  θb : ℝ × ℝ → ℝ      -- (τ, x) ↦ θ̃ + π/2, odd in x
  cb : ℝ → ℝ          -- c̃ = 1/4 − ã
  lb : ℝ → ℝ          -- λ̃
  Xc : ℝ → ℝ          -- cut-off abscissa, ≈ 1.25 ℓ̃
structure P2Base.Reg (B : P2Base) : Prop   -- continuous; C⁵ in x with bounded 6th derivative off finitely many curves; C¹ in τ on each slab
/-- the error energy at one time -/
def EP2 (B) (τ : ℝ) (u : ℝ → ℝ) : ℝ := ‖u‖²_{w·η} + ε₃‖u‴‖²_{w₃·η} + ε₄‖u⁗‖²_{w₄·η}      -- set integrals over 0..Xc τ
/-- true curve in the tip gauge at scale lam : θ(x) = angle at arclength lam·x from the parameter-π tip, normalised -/
def TipAngle (c : ℝ → ℂ) (lam : ℝ) (ϑ : ℝ → ℝ) : Prop

-- (a) switch
theorem p2_switch (hS : SwitchCert B) {c} (hc : P1End c) : ∃ ϑ, TipAngle c (B.lb τa) ϑ ∧ EP2 B τa (ϑ − B.θb (τa, ·)) ≤ Y0²

-- (b) energy theorem
theorem p2_energy (hR : B.Reg) (hN : BaseNum B) (hK : CoerCert B) (hE : ClosureNum) (hγ : IsCDF (Ioo 0 T) γ) (hsym : SymAbout (Ioo 0 T) γ 0)
    (h0 : start at ts with EP2 ≤ Y0²) :
    (∃ t₁ ∈ Ico ts T, ∃ lam ϑ, |lam / B.lb τf − 1| ≤ dlam ∧ TipAngle (γ(t₁,·)) lam ϑ ∧ EP2 B τf (ϑ − B.θb (τf,·)) ≤ Ybar²)
    ∨ (T ≤ ts + dtP2_q ∧ ∃ C, ∀ t ∈ Ico ts T, bendingEnergy (γ(t,·)) ≤ C)

-- (c) transfer, at the single time τf
theorem p2_handoff (hH : HandOffCert S D B) {c} (reg/closed/symmetric c) (hϑ : TipAngle c lam ϑ) (hlam) (hE : EP2 B τf (ϑ − θ̃) ≤ Ybar²) :
    ∃ ξ α u θ h ϑr θend, lam' ≤ 6.75e-5 ∧ HandOffFar ϑr θend ∧ HandOffWith … (as Step4HandOffPi)
```
`Cert4P2 S D` then follows from one premise `P2Cert S D := ∃ B, B.Reg ∧ SwitchCert B ∧ BaseNum B ∧ CoerCert B ∧ HandOffCert S D B`.

**Finite certificate data**
- `SwitchCert`: on x-cells, bounds d_j(x) ≥ |∂ʲ[thbar96 at arclength x] − ∂ʲθ̃(τa,·)|, j ≤ 4, and one inequality for Y0. The balls `e96` become,
  in x-units, 4.6e-15, 3.2e-15, 3.2e-15, 4.1e-15, 6.4e-15 (from e96 and s = 6.826e-3) [est]. The base starts inside slab 2, at t_c = 0.873.
- `BaseNum`: per (time piece, x-cell) boxes for κ̃, κ̃', κ̃'', κ̃''' ; ∫κ̃'²; the residual norms (S₁ at level 0, ρ' and ρ'' at the high levels); far-end defect;
  ∫λ̃⁴ and λ̃(τf). A few hundred cells, 25–40 time pieces [est].
- `CoerCert`: section 5. `ClosureNum`: about 30 closed rational inequalities, `norm_num`, inside Lean.
- `HandOffCert`: at τf only. It lists: numbers about the base's own chart functions over S1 (|x| ≤ 60) and over the ray ([14,700]); Λ, constraints up to a defect, α;
  shells, windows, slopes, jets on cells; far-end facts; and the 3×3 matrix with its approximate inverse for the frame correction.

**Fidelity points for the review of (c).** `HandOffWith` asks for the three constraints exactly, so the frame (λ₁, ξ₁, α) must be corrected by a small
contraction. Its H1 uses step 4's f₃, as already noted for `Cert4P2`. `HandOffWith.h5` asks for a fifth graph derivative in L².

## 3. Question 3: the base

- Stored: 181 slabs, 844–1201 degrees of freedom, 9 time nodes, together **1.68 million 128-bit numbers, about 70 MB as text** [counted].
  Too big for Lean source. κ̃ is, per element, a polynomial of degree ≤ 11 in x, C⁴ across elements, degree 8 in time.
- So Lean does not define the base. The premise says **"there is a base with these properties"**, exactly as S1 and f₃ are handled in the present theorem. The
  properties are regularity (true by construction: piecewise polynomial with matched jets) and finitely many inequalities on cells. This is a certified
  computation about an explicit function in a file; the file is outside the kernel.
- The angle route needs less of the base than the old one: no curve Γ̃, no p̃, q̃, ñ, no direction Ṽ/n, no bump. Only κ̃ (which is the stored unknown), its x-integral and c̃.
  Positions enter only in the hand-off, at one time.
- Option later: at the single time τf the base is about 1200 numbers, about 50 kB. That slice **can** be put into Lean, and then the hand-off certificate could be
  kernel-checked in the style of S1EX. Not part of this plan.
- "Clean up" worth doing: a base re-polished with more tip elements. It would cut the level-4 residual by orders and remove the ε tension.

## 4. Question 4: units

Hand-proof status: the present texts prove another argument, so **every analytic unit below needs a short new hand proof** (2–4 pages in all for part b). That is a cost,
and the text also changes for the better. Sizes are [est]; basis: the comparable modules named. Rate 1000–1400 lines per agent-hour.

### Part (b), 5–9k
| unit | statement | needs | basis / reuse | lines | risk |
|---|---|---|---|---|---|
| B1 tip gauge | from `Core`/`F_eq`/`Th_eq` (`Cert4Split/Gauge*.lean`): θ(τ,x) from tip π, solves (T), odd, all jets continuous | gaugeLink | GaugeLink 1.24k total; tip shift by oddness and periodicity | 500–900 | low |
| B2 scale ODE | λ_τ = −λ(c̃ − K⟨xκ̃,u⟩), t_τ = λ⁴ has a solution while u is in the box | B1 | `U1P/ODE.lean` `ode_local`, `ode_maximal` (generic) | 300–600 | low-med: base only C¹ per slab, restart at slab ends |
| B3 error equation | u_τ = Lu − (c−c̃)x(κ̃+u') + N(u) − ρ, N quadratic + cubic | B1 | `ring` | 200–400 | low |
| B4 level-0 identity | ½d/dτ‖u‖² = form + nonlinear − ∫(wu)'S₁; moving cut-off has the right sign | B3 | `Toolkit/CutoffIBP`, `EnergyV0`, `EI2` flux method | 400–800 | low |
| B5 coercivity lemma | matrix inequality on cells ⟹ form ≤ −ρ₀‖u‖² − θ‖u''‖² for every u | – | `ThetaL/{Alg,Core,Main}` (620 lines, state 5) | 700–1300 | medium |
| B6 far zone x ≥ 40 | same inequality from |κ̃| small and the tail weight, up to 1.25 ℓ̃ | B5 | elementary | 200–400 | low |
| B7 level-m identity | weak form ∫(w_m u_m)''∂^{m−2}(…) for m = 3, 4 | B3 | `Flux3/K2`, `EI2` | 600–1200 | medium |
| B8 level-m bound | ≤ −½‖u_{m+2}‖² + C(‖u‖²,‖u''‖²) by weighted interpolation | B7 | `Toolkit/Interp` is generic for two steps; chain it | 500–1000 | low-med |
| B9 nonlinear terms | |N-terms| ≤ δ·(dissipation) with δ ≤ 1e-3 from pointwise bounds; the ∫₀ˣθ''² transport is kept with the true θ (sign) | B4, B8 | `Toolkit/Sobolev`, `Toolkit2/WindowSobolev` | 500–900 | low |
| B10 closing | first touch, damped comparison, clock, both alternatives | all | `Toolkit2` `le_damped_of_deriv`, `cmp`, `rsup_bound` | 400–700 | low |
| B11 statements, numbers | `P2Base`, `BaseNum`, … | – | EIS pattern | 500–800 | fidelity |

### Part (a), 0.5–1.2k
A1 change of variable α = π − s x on `thbar96`, the balls `e96`, cell sums to Y0. No implicit function theorem. Low risk.

### Part (c), 5–11k (now the largest part)
| unit | statement | reuse | lines | risk |
|---|---|---|---|---|
| C1 position | Γ from θ: |Γ−Γ̃| ≤ ∫|u|; pointwise u, …, u‴ from EP2; far point and tangent | `Toolkit2` | 300–600 | low |
| C2 tip chart by ODE | graph over S1 as solution of x_σ = (1−ku)/cos d, u_σ = (1−ku) tan d, d = θ(x)−θ_{S1}(σ), started at the tip; gives `IsTipChart` with no foot-point theory | `U1P/ODE` | 600–1200 | medium |
| C3 comparison of charts | jets of u_true − u_base bounded by jets of u on cells; Λ, `gs_ku`, `gs_du` | `GraphOp*` (formulas, tied to `Shrinker`), `EIS` weights | 800–1800 | **medium-high** |
| C4 exact constraints | zero of a 3-parameter map near the certified one, by contraction | `U1P` frame path, `Gram` lemmas | 600–1200 | medium |
| C5 ray chart | graph over the ray on [14,700], `slopeOf`, H2, H2f, H3 with α correction, `link`, `dir`, `HandOffFar` | `Chart/IFT1D` (generic), `U1P` `rayChart_unique`, `TipRay` | 1000–2000 | medium |
| C6 cylinder arcs | H5 for all centres of both families, K₄; uniform in the centre | `Gauge/*`, `Zone3V2/{Z6Member,FarMk,ConeMk}`, `LemmaO/Defs` | 1200–2800 | medium-high |
| C7 assembly | `HandOffWith` + `Step4HandOffPi` | – | 400–800 | low |

Total 11–22k. Earlier line estimates in this project were right to a factor of about 1.5, hours were not; expect 15–25 agent-hours of proving plus about the
same for statements and reviews, and 15–30 hours for the new certificates.

**Reusable and generic (names checked, bodies not all read):** `Toolkit` (`interp_sq_le`, `sq_le_left/right_K`, `cutoff_ibp_*`, `wl2_*`), `Toolkit2` (`cmp`, `le_damped_of_deriv`,
`sq_le_of_energy`), `Chart/IFT1D`, `Chart/ArcStep` (`MonoArc.*`), `U1P/ODE`, `LemmaO/Smoothstep, CutoffL2`, `HJWN/Radial` (one-variable), `P3`.
**Tied to S1:** `GraphOp*`, `NormalChart*`, `Lift/JointChart` (`chart_family` has a `Shrinker`), `E02S`, `EI`, `EI2`, `ModM`, `SAD1`. Their methods carry over, their statements do not.

## 5. Question 5: coercivity

Yes, the Riccati method replaces the Galerkin block and its tail. Integrate by parts to
∫ℓ(a,b,V,c)dx with a = √w u, b = √w u', c = √w u'', **V = ∫₀ˣκ̃‴u** (the nonlocal term is one more state) and **G = ∫₀ˣ w xκ̃ u** (feedback −K G(∞)²).
State s = (a,b,V,G), control c. If a symmetric 4×4 function W(x), piecewise cubic, satisfies the pointwise inequality ℓ + (sᵀWs)' ≥ 0 and the end conditions
W_aa(0) ≥ 0, W(X) ≤ K e_G e_Gᵀ (outer zone by hand), the form is negative for every u. This is `ThetaL` with state 4 instead of 5 and different matrices.
- For such one-dimensional control forms a strict solution exists whenever the form is strictly coercive, so item 2 of section 0 is good evidence that it exists.
- Time dependence: κ̃ enters as a box per (time piece, cell). A 1% change of κ̃ costs 0.003; so pieces with κ̃ changing by up to 5–8% are possible. Estimate 10–25 tables
  of 300–1000 cells [est]. For comparison `ThetaL/Table.lean` is 1362 lines for one table.
- Level m needs **no** second spectral certificate: ε is tiny and interpolation suffices.
- The old certificates (26 Galerkin intervals, drift bounds, Gårding function, 6×6 closure) are not used.

## 6. Question 6: kill checks, order, first wave

**K-A (python, ½–1 day). Riccati tables in ball arithmetic** for slabs 2, 20, 80, 180 with states V, G, K‖xκ̃‖² ≤ 32, outer zone to 1.25 ℓ̃, and how long one table lasts in τ.
Fail if the rate with reserve 0.1 is below 0.03, or more than about 60 tables are needed. Fallback: also remove the slow mode by the clock (rate about 0.3 at S1 [float]).
**K-B (python, 1 day). The whole budget**, with the real constants of B8, B9 and the certified residual: Y0, Ȳ, then every hand-off item (H1, H2, H2f, H3, K₄, H5 up to the far end).
Fail if any item has room below ×1.5. Remedies in order: both levels 3 and 4; tail exponent nearer 3; finer tip mesh; good time.
**K-C (Lean, 1 day). The level-0 identity** from `P1Sol`-type data to B4 for an abstract base, including the ∫₀ˣθ''² term, the feedback and the moving cut-off. Fail if over 1500 lines.
A smaller fourth check, before part (c) proofs: **K-D (Lean, ½ day)**, C2 for one arc: does the ODE give `IsTipChart` with short proofs?

Order: K-A, K-B, K-C in parallel → written proof (4–6 pages) → statements B11 + (a) + (b) + (c) → adversarial review → proofs.
Parallel tracks: B1–B4+B10 (one agent), B5+B6 (one, after K-A), B7–B9 (one), A1 (one), C1–C3 and C5–C6 (two; they depend on statements only).

**First wave:** (1) K-A, python. (2) K-B, python, together with a certified residual stage in the angle norms (the T6 engine took 3–4 s per slab in my run).
(3) K-C, Lean, which is also unit B1–B4. (4) the hand proof of part (b), written so that (3) can be compared with it.

## 7. Question 7: first exit behind `EnclosureCert`

**Statement.** `P1Cert → EnclosureCert`, with `P1Cert := ∃ (slab data), P1Cert.Ok`, 96 slabs of ten sub-intervals. On a sub-interval the data are the centre ū (odd trigonometric
polynomial, coefficients polynomial in s), the matrix path P, widths w, bounds a_n, Y_n for n ≤ N_c, a tail constant T. `Ok` contains only suprema of explicit functions:
|z_n(0)| ≤ a_n; |f_n| ≤ F_n for every z in the box; a_n < Y_n and F_n/λ_n(1−e^{−λ_nΔ}) + e^{−λ_nΔ}a_n < Y_n; the same with n^{−6} for the tail; the end set lies in the next start set.
"For every z in the box" must be replaced by a finite majorant (coefficient sums over convolution); otherwise the premise is again analytic.
**Proof** (hand proof complete in `c1_v45`, Lemma lem:exit): smoothness gives |u_n| ≤ C n^{−7} on the compact time interval, so only finitely many modes can exit;
Duhamel gives strict improvement; induction over slabs. No Galerkin limit, no uniqueness theorem.
| piece | lines [est] |
|---|---|
| Fourier coefficients of a smooth odd function, decay, term-by-term equation (absolutely convergent convolutions, the ∂⁻¹ term, mean) | 900–1700 |
| majorant of f_n on the box, including tails of convolutions | 600–1300 |
| Duhamel, first exit, block coordinates P ρ + z, change of block | 500–1000 |
| slaved length, chaining 96 slabs, `End96` | 300–600 |
Total 2.3–4.6k, risk medium. The same angle equation as (T), so B1 and B3 share the algebra.
**Data.** The checkpoints hold per slab: centre, length, time, w, G, box at the **end** of the slab (2.0 million centre numbers over all slabs [counted as sum of M × 25]).
**Not stored:** the per-sub-interval bounds a_n, Y_n, F_n, T; suprema of P and of the defect over a slab; suprema of L and th over a slab (that is why `C`, `Lmin` are existential).
A rerun with an export (about 6.3 h [cert, cpu]) is needed. The centre stays outside Lean, as for the base.

## 8. Risks
1. **Part (c), C3 and C6.** Many conditions, about 5–11k lines, and thin design margins of the base itself (H1 frame, cone slope).
2. The numbers in section 0 are floats. In particular items 2–4 used 9, 5 and 3 slabs, clamped at x = 200–300; the outer zone and the cut-off at 1.25 ℓ̃ were argued, not computed.
3. The E₃ margin with m = 4 alone is only about ×2 [est].
4. The new argument has no independent review. Before Lean statements are frozen, an adversarial check of (T), of the even extension across the far end (transport defect about 1e-12 [cert, Lemma B]) and of the
   moving cut-off is needed.
5. New certificates replace pinned ones; step 4's text (P2 part) would have to be rewritten.

## 9. Not read, not done
- Read: `Cert4Split/Statements.lean`, `step4_proof_v4.tex` l. 246–985 (P1, base, switch, P2, T9 up to the windows, Lemma O tables), P2_INDEP, R_P2V43, STEP4_RECHECK, parts of GAUGEL, CERT4_SPLIT, R_CERT4S (S-1, S-2), LEDGER 3–5,
  `c1_v45` first-exit part and start of P2-a, `HandOff.lean`, headers of `ThetaL`, `Defs2Families`.
- **Not read, although the brief asked:** LEMMA_F.md, T7_REPORT.md, P2_REPAIR.tex (their content was read only as integrated in `step4_proof_v4.tex`), the rest of `c1_v45`, and most constant-producing scripts
  (`cert7`, `c2r3`, `nlterms7`, `n3far`, `camp`, `h1`, `clam`). They belong to the argument this plan replaces; the hand-off scripts (`t9*`, `h1`, `win`) must be read before `HandOffCert` is written.
- Of the Lean modules listed for reuse I read names and headers, not proofs. Nothing was compiled.
- The proof tree was only read. Scripts and outputs: `scripts/{s1prof,k1,base_prof,k1b,k2,k3,resid_th}.py`, `*.out`; intermediate profiles are in the session scratchpad and are rebuilt by `s1prof.py`, `base_prof.py`.
