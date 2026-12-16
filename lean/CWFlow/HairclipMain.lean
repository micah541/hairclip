import CWFlow.Hairclip.Main.Statement
import CWFlow.HairclipGlue.FlowIend

/-!
# M-H (heavy): Top-level Hairclip finite-time blow-up theorem (`hairclip_blowup`)

Composes the initial curve `Γ₀` (`C1.exists_b2_closure_zero`), the maximal symmetric curve-diffusion
flow (`HairclipGlue.exists_maximal_from_gamma0`), automatic `(H6)` at the hand-off slice
(`HairclipGlue.H6_at_time_of_maximal`), the completed Step-3 endgame (`Main.endgame_of_certs`, via
`Glue.endgame_handOff₈`), and the heavy-side conclusion upgrade (`HairclipGlue.endgameConclusion_of_L`).
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

private lemma endgameConclusion_cast {Tmax Tf Tf' : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ t₁' : ℝ}
    {lam : ℝ → ℝ} {p : ℝ → ℂ} {k : EndgameConsts} {T : ℝ} {pstar : ℂ}
    (hTf : Tf = Tf') (ht₁ : t₁ = t₁')
    (h : EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar) :
    EndgameConclusion Tmax Tf' Φ t₁' lam p k T pstar := by
  subst hTf; subst ht₁; exact h

/-- **Main Theorem (`hairclip_blowup`)**: given a valid shrinker/slow-data certificate bundle
`Main.Certs`, the `Γ₀` closure sign condition `Main.ClosureSigns`, and the step-4 hand-off
`Main.Step4HandOff` on maximal curve-diffusion flows starting from `F0 b2 hcl`, there exists a
closed initial curve `F0 b2 hcl` with `b2 ∈ [b2_lo_q, b2_hi_q]` whose maximal symmetric curve
diffusion flow `Φ` blows up in finite time `T` (`T − t₁ ≤ 2.1e-17`) with full `EndgameConclusion`. -/
theorem hairclip_blowup (S : Shrinker) (D : SlowData6) {Bf : Finset ℝ}
    (hCerts : Certs S D Bf) (hSign : ClosureSigns)
    (hStep4 : ∀ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∀ hcl : C1.closureInt b2 = 0,
      ∀ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl → IsMaximalCDF Tstar Φ →
        Step4HandOff S D Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar := by
  obtain ⟨b2, hb2, hcl⟩ := C1.exists_b2_closure_zero hSign
  obtain ⟨Tstar, _hpos, Φ, h0, hmax, hsymP, hmc, hsymT⟩ := exists_maximal_from_gamma0 hcl
  obtain ⟨P₁, u, θ, h, ϑ, θend, h01, h1, hl1, hF, hHO_imp⟩ := hStep4 b2 hb2 hcl Tstar Φ h0 hmax
  have hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p := fun p => by rw [h0]; exact F0_sym hcl p
  have H := hHO_imp (H6_at_time_of_maximal hmax hsym0 h01 h1)
  obtain ⟨τm, P, _hP, _hlt, _hsol, ht1, T', pstar, hEC_L, hT'_le⟩ :=
    Main.endgame_of_certs S D 0 Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0 0 u θ h ϑ θend
      hCerts hmc hsymT le_rfl h01 h1 H hl1 hF
  have hEC0 := endgameConclusion_of_L hmax hEC_L
  have hEC := endgameConclusion_cast hEC0.Tf_eq ht1 hEC0
  rw [ht1] at hT'_le
  exact ⟨b2, hb2, hcl, Tstar, Φ, h0, hmax, hsymP, P₁.t, P₁.lam, _, _, T', pstar,
    h01, H.lam_pos, hl1, hEC.t₁_lt_T, hT'_le, hEC⟩

/-- Existential-witness form of `hairclip_blowup`. -/
theorem hairclip_blowup_exists (hSign : ClosureSigns)
    (hEx : ∃ (S : Shrinker) (D : SlowData6) (Bf : Finset ℝ), Certs S D Bf ∧
      ∀ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∀ hcl : C1.closureInt b2 = 0,
        ∀ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
          Φ 0 = F0 b2 hcl → IsMaximalCDF Tstar Φ →
          Step4HandOff S D Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar := by
  obtain ⟨S, D, Bf, hCerts, hStep4⟩ := hEx
  exact hairclip_blowup S D hCerts hSign hStep4

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.hairclip_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup

/-- info: 'CWFlow.Hairclip.hairclip_blowup_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup_exists

end CWFlow.Hairclip
