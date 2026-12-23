import CWFlow.Hairclip.Main.StatementPi
import CWFlow.Hairclip.C1.GaugePDE
import CWFlow.Hairclip.Cert4Split.End96Data

/-!
# Splitting the step-4 premise: P1 enclosure and P2 a-priori statement (unit CERT4S)

`Cert4_Step4HandoffPi` (`HairclipMainPi.lean`) is one premise about the maximal flow from `Γ₀`. Here it is cut at the end of
P1 (`σ₉₆`, checkpoint `slab_00096`). Records: `TAKEOVER/CERT4S/REPORT.md` (source of every clause).

* `EnclosureCert` (P1): about solutions `(th, L)` of step 4's gauge equations only. No curve, no flow.
* `Cert4P2 S D` (P2): about any smooth symmetric CDF flow whose curve at one time `ts` lies in the P1 end set `P1End`.
  No `Γ₀`, no `b₂`, no maximality, no absolute time.

**Conventions.** Clock `dσ = (2π/L)⁴ dt`. `α = 2π s / L`, `s` = arclength from the axis point with parameter `0`, which is the
FAR point of the clip; the tip that shrinks is at `α = π`. Tangent angle `θ = -π/2 + α + th(α)`, so the tangent is `-i` at
`α = 0` and `+i` at `α = π` (`th` odd and periodic). `κ = (2π/L)(1 + th')`.

**What is left out, and why.** The slaved time `t(σ)` and axis point `X₀(σ)` are not in the P1 end set: P2 is about an autonomous
equation that is invariant under translation along the axis, and `Main.Step4HandOffPi` asks only `0 < P₁.t < T` and some centre.
-/

open Set Real Function
open scoped ContDiff ENNReal

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1 U1 U1P

/-! ## P1 -/

/-- Centre of the P1 enclosure of `th` at `σ₉₆`: the exact sine series `∑ (m 2^e) sin(nα)` of `slab_00096.json`, key `xbar`. -/
def thbar96 : ℝ → ℝ := sinSum modes96

/-- Radii `e_j ≥ ∑ n^j |δu_n|` (`j = 0,…,4`) of the P1 enclosure at `σ₉₆`. P1 (`slab_00096.npz`: `|G| w + box`, tail `T n⁻⁶`)
gives values below these; the balls used by P2 (`p2/out/switch_s2.json`, key `raw.meta.ball`) are above these. -/
def e96 : Fin 5 → ℚ := ![4.5754046918e-15, 4.6775304378e-13, 6.8620782601e-11, 1.2812898986e-8, 2.9634409772e-6]

/-- The P1 end set in the gauge: length `L` and angle fluctuation `th`. -/
structure End96 (L : ℝ) (th : ℝ → ℝ) : Prop where
  len : L ∈ Icc (L96_lo_q : ℝ) (L96_hi_q : ℝ)
  ball : ∀ j : Fin 5, ∀ α : ℝ, |iteratedDeriv (j : ℕ) (fun β => th β - thbar96 β) α| ≤ (e96 j : ℝ)

/-- A smooth solution on `[0, s]` (clock `σ`) of step 4's P1 gauge equations with the data of `Γ₀(b₂)`:
`th_σ = P1RHS th`, `L_σ = -L ⟨(th'')²⟩` on `0 < σ < s`. Every slice `th(σ,·)`, `0 ≤ σ ≤ s`, is smooth, odd and `2π`-periodic, and
every `α`-derivative of `th` is jointly continuous up to `σ = 0` and `σ = s` (no `σ`-derivative is asked at the ends). -/
structure P1Sol (b2 s : ℝ) (th : ℝ × ℝ → ℝ) (L : ℝ → ℝ) : Prop where
  s_pos : 0 < s
  slice_smooth : ∀ σ ∈ Icc 0 s, ContDiff ℝ ∞ (fun α => th (σ, α))
  jets_cont : ∀ k : ℕ, ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv k (fun β => th (q.1, β)) q.2) (Icc 0 s ×ˢ univ)
  odd : ∀ σ ∈ Icc 0 s, ∀ α, th (σ, -α) = -th (σ, α)
  periodic : ∀ σ ∈ Icc 0 s, ∀ α, th (σ, α + 2 * π) = th (σ, α)
  init : ∀ α, th (0, α) = th0 b2 α
  eq : ∀ σ ∈ Ioo 0 s, ∀ α, HasDerivAt (fun x => th (x, α)) (P1RHS (fun β => th (σ, β)) α) σ
  L_pos : ∀ σ ∈ Icc 0 s, 0 < L σ
  L_cont : ContinuousOn L (Icc 0 s)
  L_init : L 0 = (L0_q : ℝ)
  L_eq : ∀ σ ∈ Ioo 0 s, HasDerivAt L (-(L σ * meanPer (fun α => iteratedDeriv 2 (fun β => th (σ, β)) α ^ 2))) σ

/-- **Premise P1.** Every smooth odd periodic solution of the P1 gauge equations from the data of `Γ₀(b₂)`, `b₂` in the certified
closing interval with `closureInt b₂ = 0`, satisfies, as long as it exists: up to `σ₉₆` a bound `|1 + th'| ≤ C` and `L ≥ Lmin > 0`
with `C`, `Lmin` independent of the solution (and of `b₂`); and if it exists up to `σ₉₆` it is then in `End96`.
It does not assert that a solution exists. `C` and `Lmin` are existential because the P1 run stores no supremum over a slab. -/
def EnclosureCert : Prop :=
  ∃ C Lmin : ℝ, 0 < Lmin ∧
    ∀ b2 ∈ Icc (b2_lo_q : ℝ) (b2_hi_q : ℝ), closureInt b2 = 0 →
      ∀ (s : ℝ) (th : ℝ × ℝ → ℝ) (L : ℝ → ℝ), P1Sol b2 s th L →
        (∀ σ ∈ Icc 0 s, σ ≤ (sigma96_q : ℝ) →
          (∀ α, |1 + deriv (fun β => th (σ, β)) α| ≤ C) ∧ Lmin ≤ L σ) ∧
        ((sigma96_q : ℝ) ≤ s → End96 (L (sigma96_q : ℝ)) (fun α => th ((sigma96_q : ℝ), α)))

/-! ## The gauge of a curve -/

/-- `c` is the curve with length `L` and angle fluctuation `th`, up to translation, read through the normalised arclength
`α = a(θ)`: `c'(θ) = (L/2π) a'(θ) exp(i(-π/2 + a(θ) + th(a(θ))))`. `a` is an increasing odd lift of a circle diffeomorphism, so
`a(0) = 0` and `a(π) = π`: the two axis parameters, in particular the tip `π`, are kept, and so is the orientation. -/
structure P1Gauge (c : ℝ → ℂ) (L : ℝ) (th a : ℝ → ℝ) : Prop where
  L_pos : 0 < L
  a_smooth : ContDiff ℝ ∞ a
  a_pos : ∀ θ, 0 < deriv a θ
  a_odd : ∀ θ, a (-θ) = -a θ
  a_period : ∀ θ, a (θ + 2 * π) = a θ + 2 * π
  th_smooth : ContDiff ℝ ∞ th
  th_odd : ∀ α, th (-α) = -th α
  th_periodic : ∀ α, th (α + 2 * π) = th α
  tangent : ∀ θ, HasDerivAt c
    (((L / (2 * π) * deriv a θ : ℝ) : ℂ) * Complex.exp (((-(π / 2) + (a θ + th (a θ)) : ℝ) : ℂ) * Complex.I)) θ

/-- **The P1 end set for parametrised curves**: `c` is, up to translation and an axis-preserving reparametrisation, a curve
with `(L, th)` in `End96`. -/
def P1End (c : ℝ → ℂ) : Prop := ∃ (L : ℝ) (th a : ℝ → ℝ), P1Gauge c L th a ∧ End96 L th

theorem P1Gauge.a_pi {c : ℝ → ℂ} {L : ℝ} {th a : ℝ → ℝ} (h : P1Gauge c L th a) : a 0 = 0 ∧ a π = π := by
  have h0 := h.a_odd 0
  rw [neg_zero] at h0
  have h1 := h.a_period (-π)
  rw [show -π + 2 * π = π by ring, h.a_odd π] at h1
  constructor <;> linarith

/-! ## P2 -/

/-- Upper bound of `t(27.15) - t₉₆`, the physical length of P2's label range.
Source: `s1spec/step4/p2/out/t1clock.json`, key `dt_true[1] = 8.074902293765666e-06`, rounded up. -/
def dtP2_q : ℚ := 8.075e-6

/-- **Premise P2** (a-priori form). Let `γ` be a smooth curve diffusion flow on `(0, T)`, symmetric about the axis with the
parameter `0` on it, and let the curve at some time `ts ∈ (0, T)` be in the P1 end set. Then either the step-4 hand-off at tip
parameter `π` holds at a time `P₁.t ∈ (0, T)`, or the flow is given only for a time `≤ dtP2_q` after `ts` and `∫ κ² ds` stays bounded up
to `T`. Existence up to the hand-off time is therefore NOT asserted; it is deduced from maximality (`handOff_of_P2`).

**Only for the real data.** `S` and `D` are free variables here, but the premise is meant, and claimed true, only for the real
shrinker `S₁` and the slow data `D` of step 4: it depends on step 4's `f₃` (through the constraints of the hand-off frame). For
arbitrary `S`, `D` it is false. -/
def Cert4P2 (S : Shrinker) (D : SlowData6) : Prop :=
  ∀ (T : ℝ) (γ : ℝ × ℝ → ℂ), IsCDF (Ioo 0 T) γ → U1.SymAbout (Ioo 0 T) γ 0 →
    ∀ ts ∈ Ioo 0 T, P1End (fun θ => γ (ts, θ)) →
      Main.Step4HandOffPi S D (ENNReal.ofReal T) γ ∨
      (T ≤ ts + (dtP2_q : ℝ) ∧ ∃ C : ℝ, ∀ t ∈ Ico ts T, bendingEnergy (fun θ => γ (t, θ)) ≤ C)

/-! ## The link A2 (hand proof, open in Lean) -/

/-- A smooth symmetric curve diffusion flow on the closed interval `[0, T]`, including the initial time. -/
structure SymFlow (T : ℝ) (γ : ℝ × ℝ → ℂ) : Prop where
  T_pos : 0 < T
  smooth : ContDiffOn ℝ ∞ γ (Icc 0 T ×ˢ univ)
  reg : ∀ t ∈ Icc 0 T, ∀ θ, deriv (fun θ' => γ (t, θ')) θ ≠ 0
  cdf : IsCDF (Ioo 0 T) γ
  sym : U1.SymAbout (Icc 0 T) γ 0

/-- **Link A2** (`C1:lem:gauge`, hand proof plus the identities Y1-Y10 of `C1_sym.py`): a smooth symmetric flow from `Γ₀(b₂)`, read
in its own normalised arclength from the parameter `0` and in the clock `S(t) = ∫₀ᵗ (2π/L)⁴`, solves the P1 gauge equations.
This is differential geometry of an arbitrary such flow; it contains no certificate and no number of step 4 except `Γ₀`. -/
def GaugeLink : Prop :=
  ∀ (b2 : ℝ), closureInt b2 = 0 → ∀ (T : ℝ) (γ : ℝ × ℝ → ℂ), SymFlow T γ → (∀ θ, γ (0, θ) = X0Curve b2 θ) →
    ∃ (th : ℝ × ℝ → ℝ) (L S : ℝ → ℝ) (a : ℝ × ℝ → ℝ),
      S 0 = 0 ∧ ContinuousOn S (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, HasDerivAt S ((2 * π / L (S t)) ^ 4) t) ∧
      P1Sol b2 (S T) th L ∧
      ∀ t ∈ Icc 0 T, P1Gauge (fun θ => γ (t, θ)) (L (S t)) (fun α => th (S t, α)) (fun θ => a (t, θ))

/-- info: 'CWFlow.Hairclip.Cert4Split.P1Gauge.a_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P1Gauge.a_pi

end CWFlow.Hairclip.Cert4Split
