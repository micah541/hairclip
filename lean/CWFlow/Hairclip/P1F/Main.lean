import CWFlow.Hairclip.P2W3.Main
import CWFlow.Hairclip.P1F.Cert

/-!
# P1F 8: the main theorem with `P1F.P1CertF` in place of `P1X.P1Cert`

All other premises and the conclusion are copied from `hairclip_blowup_finiteD` (`P2W3/Main.lean`).
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

/-- **`P1CertF → P1X.P1Cert`.** -/
theorem P1F.p1Cert_of_F (h : P1F.P1CertF) : P1X.P1Cert := P1F.p1Data_of_F h

/-- info: 'CWFlow.Hairclip.P1F.p1Cert_of_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms P1F.p1Cert_of_F

/-- **`Main.ClosureSigns` as two inequalities between finite sums** (rectangle rule, `P1F/Trap.lean`). -/
def P1F.SignsF : Prop := ∃ (N : ℕ) (τ : ℚ), 0 < N ∧ 0 ≤ τ ∧
  P1F.rerr C1.b2_lo_q τ N ≤ Real.pi / N * ∑ j ∈ Finset.range N, Real.cos (C1.phi0 C1.b2_lo_q (Real.pi / N + 2 * Real.pi * j / N)) ∧
  Real.pi / N * ∑ j ∈ Finset.range N, Real.cos (C1.phi0 C1.b2_hi_q (Real.pi / N + 2 * Real.pi * j / N)) ≤ -P1F.rerr C1.b2_hi_q τ N

theorem P1F.signs_of_F (h : P1F.SignsF) : Main.ClosureSigns := by
  obtain ⟨N, τ, hN, hτ, h1, h2⟩ := h
  have t0 : (0 : ℝ) ≤ τ := by exact_mod_cast hτ
  have a := abs_le.1 (P1F.closure_rule (β := C1.b2_lo_q) t0 hN (Real.pi / N))
  have b := abs_le.1 (P1F.closure_rule (β := C1.b2_hi_q) t0 hN (Real.pi / N))
  exact Or.inr ⟨by linarith [b.1], by linarith [a.2]⟩

/-- `hairclip_blowup_finite` with both phases from finite data. -/
theorem hairclip_blowup_finiteF
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2FS)
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3)
    (hP1 : P1F.P1CertF)
    (hP2 : P2W3.BaseCertD)
    (hSigns : Main.ClosureSigns) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar :=
  hairclip_blowup_finiteD hC1 hC2 hC3 (P1F.p1Cert_of_F hP1) hP2 hSigns

/-- info: 'CWFlow.Hairclip.hairclip_blowup_finiteF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup_finiteF

/-- The same with `ClosureSigns` by finite sums too. -/
theorem hairclip_blowup_finiteFS
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2FS)
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3)
    (hP1 : P1F.P1CertF)
    (hP2 : P2W3.BaseCertD)
    (hSigns : P1F.SignsF) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar :=
  hairclip_blowup_finiteF hC1 hC2 hC3 hP1 hP2 (P1F.signs_of_F hSigns)

/-- info: 'CWFlow.Hairclip.hairclip_blowup_finiteFS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup_finiteFS

end CWFlow.Hairclip
