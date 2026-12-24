# Verdict, sizes, first Lean units

**GO**, on the condition that C1-C7 (PROOF section 8) are certified. Reason: the analytic part becomes one weighted L2 estimate, two triangular higher levels and one ODE for the scale. It drops the frame p~,q~, the clock modulation,
the implicit function theorem, the V4 dissipation argument and the slab bookkeeping of the present proof. All u-dependent rooms are >= x3.4 at twice the computed norms.
Hard part now: (c), the charts and the uniform cylinder families, which any proof of `Cert4P2` has to pay.

| part | P2PLAN | revised lines [est] | why |
|---|---|---|---|
| (a) switch | 0.5-1.2k | 0.4-0.8k | same scale, no shift |
| (b) energy theorem | 5-9k | 5-8k | minus: no eps_3, eps_4, no jumps; plus: reflection and cut-off (0.6-1k), saturated weights |
| (c) hand-off | 5-11k | 5-10k | only at one time; charts by ODE |
| together | 10.5-21k | 10.4-19k | certificates in Python separately, about 2-3k |

## First Lean units (Lean-like, names new)

```lean
/-- weight data: C^{1,1}, positive, w' 0 = 0 -/
structure Wgt (w w1 w2 : ℝ → ℝ) : Prop  -- HasDerivAt w w1, w1 Lipschitz with a.e. derivative w2, 0 < w, w1 0 = 0

-- KC1 [ring]  the error equation
theorem errEq (hθ : SolvesT θ c) (hb : SolvesTres θb cb ρ) :
  uτ x = Lop k Qb cb u x - (c - cb) * x * (k x + deriv u x) + Nop k u x - ρ x

-- KC2  level-0 energy identity on [0, X], ζ(X) = ζ'(X) = 0  (the K-C kill check)
theorem level0_identity (hw : Wgt w w1 w2) (hu : ContDiffOn ℝ 4 u (Icc 0 X)) (odd : u 0 = 0 ∧ deriv^[2] u 0 = 0) (hk : ContDiffOn ℝ 3 k (Icc 0 X)) :
  ∫ x in 0..X, W x * u x * Lop k Q c u x = Fform W k Q c u            -- W = w ζ²
theorem residual_pairing : ∫ x in 0..X, W x * u x * ρ x = - ∫ x in 0..X, S₁ x * deriv (fun y => W y * u y) x
theorem nonlin_pairing : ∫ x in 0..X, W x * u x * Nop k u x
  = ∫ x in 0..X, deriv (fun y => W y * u y) x * (k x * (deriv u x)^2 + (deriv u x)^3/3) + W x * u x * (deriv u x * (R x + S x) + k x * S x)

-- KC3  the time derivative, with moving cut-off
theorem hasDerivAt_N0 : HasDerivAt (fun τ => ∫ x in 0..X τ, w x * ζ (x / ℓ τ)^2 * u τ x ^ 2) (2 * (Fform … - K * g τ ^ 2 + …)) τ
theorem cutoff_sign (h : ∀ x ∈ Icc (1.02*ℓ) (1.9*ℓ), Q x + x*|D|/ℓ ≤ Q ℓ * x / ℓ) : movingTerm ≤ 0

-- KC4  coercivity lemma (Riccati tables ⟹ form), state (u, u', V, G)
theorem coer_of_tables (hT : RiccatiCert tab k c) : Fform w k Q c u + θ₀ * ‖u''‖² + r₀ * ‖u‖² ≤ K * (∫ x, w x * x * k x * u x)^2

-- KC5  scale ODE
theorem scale_ode (hg : gC1 in (t,lam)) : ∃ τs ≤ τf, ∃ lam t, solves (S) on [τa, τs) ∧ (τs = τf ∨ Tendsto t (𝓝[<] τs) (𝓝 T))

-- KC6  triangular closing (real numbers only)
theorem level0_close  (h : ∀ τ, y' τ ≤ -0.08*y τ - 0.05*b τ + 2*Φ) : y τ + 0.05 * ∫ s in τa..τ, exp(-0.08*(τ-s)) * b s ≤ y τa + Φ/0.04
theorem levelm_close  (h : ∀ τ, z' τ ≤ -0.08*z τ + 2*C*(y τ + b τ) + 2*Φm) : z τ ≤ z τa + 2*C*Y0²*(1/0.08 + 1/0.05) + Φm/0.04
```
Order: KC1, KC2 (kill check: 300-500 lines), KC6, KC4, KC3, KC5, then levels 3, 4.
