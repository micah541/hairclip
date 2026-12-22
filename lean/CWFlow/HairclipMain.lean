import CWFlow.Hairclip.Main.Statement
import CWFlow.HairclipGlue.FlowIend

/-!
# M-H (heavy): Top-level Hairclip finite-time blow-up theorem (`hairclip_blowup`)

Composes the initial curve `Γ₀` (`C1.exists_b2_closure_zero`), the maximal symmetric curve-diffusion
flow (`HairclipGlue.exists_maximal_from_gamma0`), automatic `(H6)` at the hand-off slice
(`HairclipGlue.H6_at_time_of_maximal`), the completed Step-3 endgame (`Main.endgame_of_cert123`, via
`Glue.endgame_handOff₈`), and the heavy-side conclusion upgrade (`HairclipGlue.endgameConclusion_of_L`).

**WARNING (tip parameter).** `Cert4_Step4Handoff` / `Main.Step4HandOff` put the tip at parameter `0`. That is FALSE for the real clip, whose tip is at `θ = π`. Use `hairclip_blowupPi` (`CWFlow/HairclipMainPi.lean`, `Main/StatementPi.lean`), which has the hand-off at the true tip `π`.

The external trust boundary matches Theorem 1.1 (`paper/hairclip.tex`) through the four
explicit certificate records (the paper's list of what is outside Lean adds the hand steps of the Lean-external claims):
* `Cert1_ShrinkerS1`
* `Cert2_LinearCoercivity`
* `Cert3_PointwiseTables`
* `Cert4_Step4Handoff`
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

/-- Top-level alias for `Main.Cert1_ShrinkerS1` (Theorem 1.1, `paper/hairclip.tex`). -/
abbrev Cert1_ShrinkerS1 := Main.Cert1_ShrinkerS1

/-- Top-level alias for `Main.Cert2_LinearCoercivity` (Theorem 1.1, `paper/hairclip.tex`). -/
abbrev Cert2_LinearCoercivity := Main.Cert2_LinearCoercivity

/-- Top-level alias for `Main.Cert3_PointwiseTables` (Theorem 1.1, `paper/hairclip.tex`). -/
abbrev Cert3_PointwiseTables := Main.Cert3_PointwiseTables

/-- **Cert 4 (`Cert4_Step4Handoff`)**: opposite-sign closure bracket on `[b2_lo_q, b2_hi_q]` for `Γ₀`
together with the validated Step-4 hand-off at `t₁ ∈ (0, Tstar)` on any maximal curve-diffusion flow
starting from `F0 b2 hcl` (Theorem 1.1, `paper/hairclip.tex`). Note `(H6)` at `t₁` is proved
automatically inside Lean by `HairclipGlue.H6_at_time_of_maximal`. -/
structure Cert4_Step4Handoff (S : Shrinker) (D : SlowData6) : Prop where
  /-- Opposite-sign IVT bracket `closureInt` on `[b2_lo_q, b2_hi_q]`. -/
  signs : Main.ClosureSigns
  /-- Step-4 validated trajectory hand-off `(H1)`–`(H5)`, `(H2f)`, `(GS)`, `λ₁ ≤ 6.75e-5`, and `HandOffFar`. -/
  handoff : ∀ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∀ hcl : C1.closureInt b2 = 0,
    ∀ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
      Φ 0 = F0 b2 hcl → IsMaximalCDF Tstar Φ →
      Main.Step4HandOff S D Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))

private lemma endgameConclusion_cast {Tmax Tf Tf' : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ t₁' : ℝ}
    {lam : ℝ → ℝ} {p : ℝ → ℂ} {k : EndgameConsts} {T : ℝ} {pstar : ℂ}
    (hTf : Tf = Tf') (ht₁ : t₁ = t₁')
    (h : EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar) :
    EndgameConclusion Tmax Tf' Φ t₁' lam p k T pstar := by
  subst hTf; subst ht₁; exact h

/-- **Main Theorem (`hairclip_blowup`)**: given the four external computer-assisted certificates
`Cert1_ShrinkerS1`, `Cert2_LinearCoercivity`, `Cert3_PointwiseTables`, and `Cert4_Step4Handoff`,
there exists a closed initial hair-clip curve `F0 b2 hcl` with `b2 ∈ [b2_lo_q, b2_hi_q]` whose
maximal reflection-symmetric curve diffusion flow `Φ` blows up in finite time `T`
(`T − t₁ ≤ 2.1e-17`) with full `EndgameConclusion`. -/
theorem hairclip_blowup (S : Shrinker) (D : SlowData6) {Bf : Finset ℝ}
    (hC1 : Cert1_ShrinkerS1 S D Bf)
    (hC2 : Cert2_LinearCoercivity S D)
    (hC3 : Cert3_PointwiseTables S D)
    (hC4 : Cert4_Step4Handoff S D) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar := by
  obtain ⟨b2, hb2, hcl⟩ := C1.exists_b2_closure_zero hC4.signs
  obtain ⟨Tstar, _hpos, Φ, h0, hmax, hsymP, hmc, hsymT⟩ := exists_maximal_from_gamma0 hcl
  obtain ⟨P₁, u, θ, h, ϑ, θend, h01, h1, hl1, hF, hHO_imp⟩ := hC4.handoff b2 hb2 hcl Tstar Φ h0 hmax
  have hsym0 : ∀ p : Circle, conj (Φ 0 p⁻¹) = Φ 0 p := fun p => by rw [h0]; exact F0_sym hcl p
  have H := hHO_imp (H6_at_time_of_maximal hmax hsym0 h01 h1)
  obtain ⟨τm, P, _hP, _hlt, _hsol, ht1, T', pstar, hEC_L, hT'_le⟩ :=
    Main.endgame_of_cert123 S D 0 Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0 0 u θ h ϑ θend
      hC1 hC2 hC3 hmc hsymT le_rfl h01 h1 H hl1 hF
  have hEC0 := endgameConclusion_of_L hmax hEC_L
  have hEC := endgameConclusion_cast hEC0.Tf_eq ht1 hEC0
  rw [ht1] at hT'_le
  exact ⟨b2, hb2, hcl, Tstar, Φ, h0, hmax, hsymP, P₁.t, P₁.lam, _, _, T', pstar,
    h01, H.lam_pos, hl1, hEC.t₁_lt_T, hT'_le, hEC⟩

/-- Existential-witness form of `hairclip_blowup`. -/
theorem hairclip_blowup_exists
    (hEx : ∃ (S : Shrinker) (D : SlowData6) (Bf : Finset ℝ),
      Cert1_ShrinkerS1 S D Bf ∧ Cert2_LinearCoercivity S D ∧
      Cert3_PointwiseTables S D ∧ Cert4_Step4Handoff S D) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar := by
  obtain ⟨S, D, Bf, hC1, hC2, hC3, hC4⟩ := hEx
  exact hairclip_blowup S D hC1 hC2 hC3 hC4

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.hairclip_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup

/-- info: 'CWFlow.Hairclip.hairclip_blowup_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowup_exists

end CWFlow.Hairclip
