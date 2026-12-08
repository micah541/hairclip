import CWFlow.Curve.Periodic2Circle
import CWFlow.Curve.MaxShift
import CWFlow.HairclipGlue.OfFlow
import CWFlow.HairclipGlue.SymInst
import CWFlow.Hairclip.C1.Gamma0
import CWFlow.Hairclip.C1.Uniqueness

/-!
# C-1 §5: Heavy bridge from `Γ₀` to `Circle`, maximal symmetric CDF, `(H6)` at `t₁`, and Step-3 hand-off
(`C1_identification_v44.tex`, Lemma `C1:lem:max` & Theorem `C1:thm`)

HEAVY module (imports the `IsFlow` closure via `CWFlow.Curve.*` and `CWFlow.HairclipGlue.*`). Proves:

1. **`isLagImmersion_F0` & `F0_sym` (`C1:lem:G0` on `Circle`)**: for any root `b₂` of `closureInt b₂ = 0`, the map
   `F0 b₂ hcl : Circle → ℂ` defined by `circleOfPeriodic` has `lift F0 = X0Curve b₂`, `IsLagImmersion E1 Jc F0`, and
   `∀ p : Circle, conj (F0 p⁻¹) = F0 p`;
2. **`exists_maximal_from_gamma0` (`C1:lem:max`)**: there exist `Tstar > 0` and `Φ : ℝ → Circle → ℂ` starting at
   `F0 b₂ hcl` with `IsMaximalCDF Tstar Φ`, reflection symmetry `conj (Φ t p⁻¹) = Φ t p` on `[0, Tstar)`, light
   `MaxCDF Tstar γ` for `γ(t, θ) = Φ t (e^{iθ})`, and `U1.SymAbout (Ioo 0 T) γ 0` on every `(0, T) ⊂ (0, Tstar)`;
3. **`H6_at_time_of_maximal` (`C1:thm`(i,iv))**: for every `0 < t₁` with `ENNReal.ofReal t₁ < Tstar`, `γ(t₁, ·)`
   automatically satisfies `Step3.H6 (fun θ => γ (t₁, θ)) 0` (smooth, `2π`-periodic, immersed, reflection-symmetric),
   discharging `(H6)` in Lean with zero external `(H6)` assumption;
4. **`shifted_maximalCDF` (`C1:thm`(v))**: for `0 ≤ t₁` with `ENNReal.ofReal t₁ < Tstar`, `t ↦ Φ (t₁ + t)` is an
   `IsMaximalCDF (Tstar − ENNReal.ofReal t₁)` starting at `Φ t₁`.
-/

open Set Function Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.HairclipGlue

open CWFlow CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1

/-- The initial immersion `F₀ : Circle → ℂ` lifted from the explicit curve `X⁰(b₂, ·)` when `closureInt b₂ = 0`. -/
def F0 (b2 : ℝ) (hcl : closureInt b2 = 0) : Circle → ℂ :=
  circleOfPeriodic (X0Curve_periodic hcl)

theorem F0_exp {b2 : ℝ} (hcl : closureInt b2 = 0) (α : ℝ) :
    F0 b2 hcl (Circle.exp α) = X0Curve b2 α :=
  circleOfPeriodic_exp (X0Curve_periodic hcl) α

theorem lift_F0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    lift (F0 b2 hcl) = X0Curve b2 :=
  funext (F0_exp hcl)

/-- **C-1 Lemma 1.1 (`C1:lem:G0`, immersion clause)**: `F₀` is a smooth immersion on `Circle`. -/
theorem isLagImmersion_F0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    IsLagImmersion E1 Jc (F0 b2 hcl) := by
  obtain ⟨F, hlift, hlag⟩ := exists_isLagImmersion_of_periodic
    (contDiff_X0Curve b2) (X0Curve_periodic hcl) (deriv_X0Curve_ne_zero b2)
  have heq : F = F0 b2 hcl := lift_injective (hlift.trans (lift_F0 hcl).symm)
  rwa [← heq]

/-- **C-1 Lemma 1.1 (`C1:lem:G0`, symmetry clause)**: `conj (F₀ p⁻¹) = F₀ p` for all `p : Circle`. -/
theorem F0_sym {b2 : ℝ} (hcl : closureInt b2 = 0) (p : Circle) :
    conj (F0 b2 hcl p⁻¹) = F0 b2 hcl p := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective p
  rw [← Circle.exp_neg, F0_exp hcl (-α), F0_exp hcl α, X0Curve_symm, Complex.conj_conj]

/-- **C-1 Lemma 2.1 (`C1:lem:max`)**: existence, maximality, and reflection symmetry of the smooth curve diffusion
flow starting from `F₀`. -/
theorem exists_maximal_from_gamma0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    ∃ Tstar : ℝ≥0∞, 0 < Tstar ∧ ∃ Φ : ℝ → Circle → ℂ,
      Φ 0 = F0 b2 hcl ∧
      IsMaximalCDF Tstar Φ ∧
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
      MaxCDF Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar →
        U1.SymAbout (Ioo 0 T) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0) := by
  obtain ⟨Tstar, hpos, Φ, h0, hmax⟩ := cdf_exists_maximalCDF (isLagImmersion_F0 hcl)
  have hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p := by
    intro p; rw [h0]; exact F0_sym hcl p
  refine ⟨Tstar, hpos, Φ, h0, hmax, ?_, maxCDF_of_isMaximalCDF hmax, ?_⟩
  · intro t ht htT p
    obtain ⟨r, htr, hrT⟩ := exists_real_btwn_of_ofReal_lt htT
    have hr0 : 0 < r := ht.trans_lt htr
    exact cdf_symmetric (hmax.flow r hr0 hrT) hsym0 t ⟨ht, htr.le⟩ p
  · intro T hT hTT
    exact symAbout_of_isFlow (hmax.flow T hT hTT) hsym0

/-- **C-1 Theorem 5.1(i,iv)**: at every positive time `t₁ < Tstar`, the lifted flow slice `θ ↦ Φ t₁ (e^{iθ})`
automatically satisfies `Step3.H6` at `θ₀ = 0`. -/
theorem H6_at_time_of_maximal {Tstar : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (hmax : IsMaximalCDF Tstar Φ)
    (hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : ENNReal.ofReal t₁ < Tstar) :
    Step3.H6 (fun θ => Φ t₁ (Circle.exp θ)) 0 := by
  have hmcdf := maxCDF_of_isMaximalCDF hmax
  obtain ⟨hsm, hreg, hper⟩ := hmcdf.slice ht₁ ht₁T
  obtain ⟨r, htr, hrT⟩ := exists_real_btwn_of_ofReal_lt ht₁T
  have hsym := cdf_symmetric (hmax.flow r (ht₁.trans htr) hrT) hsym0 t₁ ⟨ht₁.le, htr.le⟩
  refine ⟨hsm, hper, hreg, fun θ => ?_⟩
  simp only [mul_zero, zero_sub]
  have h1 := hsym (Circle.exp θ)
  rw [← Circle.exp_neg] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [Complex.conj_conj] at h2
  first | exact h2.symm | exact h2

/-- **C-1 Theorem 5.1(v) (`shifted_maximalCDF`)**: for `0 ≤ t₁ < Tstar`, the shifted flow `t ↦ Φ (t₁ + t)` is an
`IsMaximalCDF` on `[0, Tstar − ofReal t₁)` starting from `Φ t₁`. -/
theorem shifted_maximalCDF {Tstar : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (hmax : IsMaximalCDF Tstar Φ)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : ENNReal.ofReal t₁ < Tstar) :
    0 < Tstar - ENNReal.ofReal t₁ ∧ IsMaximalCDF (Tstar - ENNReal.ofReal t₁) (fun t => Φ (t₁ + t)) := by
  obtain ⟨hpos, hflow, hmax', -⟩ := cdf_maximal_shift hmax.flow hmax.maximal ht₁ ht₁T
  refine ⟨hpos, ⟨hflow, fun T Ψ hT hΨ hΨ0 => ?_⟩⟩
  exact hmax' T Ψ hT hΨ (by simpa [add_zero] using hΨ0)

/-! ## Axiom audit -/

/-- info: 'CWFlow.HairclipGlue.isLagImmersion_F0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isLagImmersion_F0
/-- info: 'CWFlow.HairclipGlue.F0_sym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms F0_sym
/-- info: 'CWFlow.HairclipGlue.exists_maximal_from_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_maximal_from_gamma0
/-- info: 'CWFlow.HairclipGlue.H6_at_time_of_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms H6_at_time_of_maximal
/-- info: 'CWFlow.HairclipGlue.shifted_maximalCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shifted_maximalCDF

end CWFlow.HairclipGlue
