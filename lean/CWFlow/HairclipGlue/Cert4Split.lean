import CWFlow.HairclipMainPi
import CWFlow.Hairclip.Cert4Split.Glue
import CWFlow.Hairclip.Cert4Split.LiftSmooth

/-!
# `Cert4_Step4HandoffPi` from the split premises (unit CERT4S, heavy)

* `Cert4PiOfSplit S D`: the target implication `ClosureSigns → EnclosureCert → Cert4P2 S D → Cert4_Step4HandoffPi S D` (a `Prop`).
* `symFlow_of_isMaximalCDF`: the lift of an `IsMaximalCDF` flow with symmetric initial map is a `SymFlow` on every `[0, T]`.
* `cert4Pi_of_links`: the target, given the one open link `GaugeLink` (A2). A4 and A5 are proved (`Cert4Split/Glue.lean`).
-/

open Set Real Function
open scoped Manifold ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.HairclipGlue

open CWFlow CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1 CWFlow.Hairclip.Cert4Split U1 U1P

/-- The target of the split. -/
def Cert4PiOfSplit (S : Shrinker) (D : SlowData6) : Prop :=
  Main.ClosureSigns → EnclosureCert → Cert4P2 S D → Cert4_Step4HandoffPi S D

/-- The lift of a flow is jointly smooth up to `t = 0`. -/
theorem contDiffOn_lift_of_isFlow {T : ℝ} {Φ : ℝ → Circle → ℂ} (h : IsFlow E1 Jc T Φ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) (Icc 0 T ×ˢ univ) :=
  contDiffOn_lift (F := fun q => Φ q.1 q.2) h.smooth

theorem symFlow_of_isMaximalCDF {Tstar : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (hmax : IsMaximalCDF Tstar Φ)
    (hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p)
    (hreg0 : ∀ θ, deriv (fun θ' => Φ 0 (Circle.exp θ')) θ ≠ 0) {T : ℝ} (hT : 0 < T) (hlt : ENNReal.ofReal T < Tstar) :
    SymFlow T (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) where
  T_pos := hT
  smooth := contDiffOn_lift_of_isFlow (hmax.flow T hT hlt)
  reg t ht θ := by
    rcases ht.1.lt_or_eq with h | h
    · exact ((maxCDF_of_isMaximalCDF hmax).slice h ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt)).2.1 θ
    · rw [← h]; exact hreg0 θ
  cdf := (maxCDF_of_isMaximalCDF hmax).cdf T hT hlt.le
  sym t ht θ := by
    have h := cdf_symmetric (hmax.flow T hT hlt) hsym0 t ht (Circle.exp (0 + θ))
    rw [← Circle.exp_neg] at h
    show Φ t (Circle.exp (0 - θ)) = conj (Φ t (Circle.exp (0 + θ)))
    rw [← h, Complex.conj_conj, show (0 : ℝ) - θ = -(0 + θ) by ring]

/-- **The split.** `Cert4_Step4HandoffPi` from the closing signs, the P1 premise, the P2 premise and the gauge link A2. -/
theorem cert4Pi_of_links {S : Shrinker} {D : SlowData6} (hG : GaugeLink) : Cert4PiOfSplit S D := by
  intro hsig hE hP2
  refine ⟨hsig, fun b2 hb2 hcl Tstar Φ h0 hmax => ?_⟩
  have hinit : ∀ θ, Φ 0 (Circle.exp θ) = X0Curve b2 θ := fun θ => by rw [h0]; exact F0_exp hcl θ
  have hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p := fun p => by rw [h0]; exact F0_sym hcl p
  have hreg0 : ∀ θ, deriv (fun θ' => Φ 0 (Circle.exp θ')) θ ≠ 0 := fun θ => by
    rw [show (fun θ' => Φ 0 (Circle.exp θ')) = X0Curve b2 from funext hinit]
    exact deriv_X0Curve_ne_zero b2 θ
  have hpos : 0 < Tstar := by
    obtain ⟨T', hT', Ψ, hΨ0, hΨ, -⟩ := cdf_exists_maximalCDF (isLagImmersion_F0 hcl)
    obtain ⟨r, hr, hrT⟩ := exists_real_btwn_of_ofReal_lt (t₁ := 0) (Tmax := T') (by simpa using hT')
    exact bot_le.trans_lt (hmax.maximal r Ψ hr (hΨ r hr hrT) (hΨ0.trans h0.symm)).1
  have hmc := maxCDF_of_isMaximalCDF hmax
  have hsf : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tstar → SymFlow T (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) :=
    fun T hT hlt => symFlow_of_isMaximalCDF hmax hsym0 hreg0 hT hlt
  obtain ⟨ts, hts, htsT, hend⟩ := reach96 hE hG hb2 hcl hpos hmc hsf hinit
  exact handOff_of_P2 hP2 hmc (fun T hT hlt s hs θ => (hsf T hT hlt).sym s (Ioo_subset_Icc_self hs) θ) hts htsT hend

/-- info: 'CWFlow.HairclipGlue.contDiffOn_lift_of_isFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiffOn_lift_of_isFlow

/-- info: 'CWFlow.HairclipGlue.cert4Pi_of_links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert4Pi_of_links

end CWFlow.HairclipGlue
