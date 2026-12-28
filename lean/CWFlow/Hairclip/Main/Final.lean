import CWFlow.Hairclip.ThetaL.R7Final
import CWFlow.Hairclip.P1X.Main
import CWFlow.Hairclip.P2A.Assembly

/-!
# Main theorem with finite early-phase (`P1X.P1Data`) and late-phase (`P2A.BaseCert`) premises

Replaces the two analytic hand-off premises `Cert4Split.EnclosureCert` and `Cert4Split.Cert4P2 S1Ex.S1 Main.DF3`
of `hairclip_blowupF3S` (`ThetaL/R7Final.lean`) by the finite certificate structures `P1X.P1Data` (`P1X/Main.lean`)
and `P2A.BaseCert` (`P2A/BaseCert.lean`), via `P1X.enclosure_of_data` and `P2A.cert4P2_of_base`.
All other premises and the conclusion match `hairclip_blowupF3S` token for token.
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P1X

/-- Existentially packaged early-phase finite certificate (`P1Data`). -/
def P1Cert : Prop :=
  ∃ (n : ℕ) (t : ℕ → ℝ) (c cs : ℕ → ℕ → ℝ → ℝ → ℝ) (N : ℕ → Nums) (β e : ℝ) (w lo hi : ℕ → ℝ),
    P1Data n t c cs N β e w lo hi

theorem enclosure_of_cert (h : P1Cert) : Cert4Split.EnclosureCert := by
  obtain ⟨n, t, c, cs, N, β, e, w, lo, hi, hD⟩ := h
  exact enclosure_of_data hD

end CWFlow.Hairclip.P1X

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

theorem hairclip_blowupF3SP
    {n : ℕ} {t : ℕ → ℝ} {c cs : ℕ → ℕ → ℝ → ℝ → ℝ} {N : ℕ → P1X.Nums} {β e : ℝ} {w lo hi : ℕ → ℝ}
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2FS)
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3)
    (hP1 : P1X.P1Data n t c cs N β e w lo hi)
    (hP2 : P2A.BaseCert)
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
  hairclip_blowupF3S hC1 hC2 hC3 (P1X.enclosure_of_data hP1) (P2A.cert4P2_of_base hP2) hSigns

theorem hairclip_blowup_finite
    (hC1 : Main.Cert1F Main.DF3)
    (hC2 : Main.Cert2FS)
    (hC3 : Main.Cert3_PointwiseTablesLM S1Ex.S1 Main.DF3)
    (hP1 : P1X.P1Cert)
    (hP2 : P2A.BaseCert)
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
  hairclip_blowupF3S hC1 hC2 hC3 (P1X.enclosure_of_cert hP1) (P2A.cert4P2_of_base hP2) hSigns

/-- info: 'CWFlow.Hairclip.hairclip_blowupF3SP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupF3SP

/-- info: 'CWFlow.Hairclip.hairclip_blowup_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup_finite

end CWFlow.Hairclip
