import CWFlow.HairclipMainC
import CWFlow.Hairclip.Main.StatementPi

/-!
# `hairclip_blowupPi`: the main theorem with the step-4 hand-off at the true tip `θ = π` (unit TIPPI)

**Why this file exists.** `Cert4_Step4Handoff` (`HairclipMain.lean`) states the hand-off for `γ(t, θ) = Φ t (e^{iθ})` at
tip parameter `0`. The tip of the clip that shrinks to `S₁` is at `θ = π` (step 4: `α = π - s x`); `θ = 0` is the far end,
where the curvature stays of order one. Hence `Cert4_Step4Handoff` is FALSE for the real clip, and `hairclip_blowup`,
`hairclip_blowup_exists`, `hairclip_blowupL`, `hairclip_blowupC`, though correct implications, have a hypothesis that the
real clip does not satisfy: they say nothing about it. (That falsity is a hand argument from the step-4 enclosures,
`TAKEOVER/C1_AUDIT/C1_AUDIT.md` §2, not a Lean theorem.) Use `hairclip_blowupPi`.

**What changed.** Only `0 ↦ π` in the tip parameter of `(H6)` and `HandOffWith` (`Main.Step4HandOffPi`). The certificates
1-3 and the conclusion are those of `hairclip_blowupC`, token for token. The endgame (`Main.endgame_of_cert123`) is generic in
the tip parameter `θtip` and is applied at `θtip = π`; its symmetry premise at `π` comes from the symmetry at `0` and
`2π`-periodicity (`Main.SymAbout.zero_to_pi`, `Main.H6.zero_to_pi`). `EndgameConclusion` does not mention the tip parameter.
`Cert4_Step4HandoffPi` remains a premise (step-4 validated integration and its identification with the flow `Φ`).
-/

open Set Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip

open CWFlow CWFlow.Curve CWFlow.Hairclip Step3 U1P CWFlow.Hairclip.C1 CWFlow.Hairclip.Main CWFlow.HairclipGlue

/-- **Cert 4 at the true tip**: `Cert4_Step4Handoff` with `Main.Step4HandOffPi` (tip parameter `π`) in place of
`Main.Step4HandOff` (tip parameter `0`). -/
structure Cert4_Step4HandoffPi (S : Shrinker) (D : SlowData6) : Prop where
  /-- Opposite-sign IVT bracket `closureInt` on `[b2_lo_q, b2_hi_q]`. -/
  signs : Main.ClosureSigns
  /-- Step-4 validated trajectory hand-off `(H1)`–`(H5)`, `(H2f)`, `(GS)`, `λ₁ ≤ 6.75e-5`, and `HandOffFar`, at the tip
  `θ = π`. -/
  handoff : ∀ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∀ hcl : C1.closureInt b2 = 0,
    ∀ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
      Φ 0 = F0 b2 hcl → IsMaximalCDF Tstar Φ →
      Main.Step4HandOffPi S D Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2))

private lemma endgameConclusion_castPi {Tmax Tf Tf' : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ t₁' : ℝ}
    {lam : ℝ → ℝ} {p : ℝ → ℂ} {k : EndgameConsts} {T : ℝ} {pstar : ℂ}
    (hTf : Tf = Tf') (ht₁ : t₁ = t₁')
    (h : EndgameConclusion Tmax Tf Φ t₁ lam p k T pstar) :
    EndgameConclusion Tmax Tf' Φ t₁' lam p k T pstar := by
  subst hTf; subst ht₁; exact h

/-- `hairclip_blowup` (generic slow data, unreduced certificates 1-3) with `Cert4_Step4HandoffPi`. -/
theorem hairclip_blowupPi_gen (S : Shrinker) (D : SlowData6) {Bf : Finset ℝ}
    (hC1 : Cert1_ShrinkerS1 S D Bf)
    (hC2 : Cert2_LinearCoercivity S D)
    (hC3 : Cert3_PointwiseTables S D)
    (hC4 : Cert4_Step4HandoffPi S D) :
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
  have H := hHO_imp (Main.H6.zero_to_pi (H6_at_time_of_maximal hmax hsym0 h01 h1))
  have hsymPi : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tstar →
      U1.SymAbout (Ioo 0 T') (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) Real.pi := fun T' hT' hTT =>
    Main.SymAbout.zero_to_pi (hsymT T' hT' hTT) fun s _ θ' => by
      show Φ s (Circle.exp (θ' + 2 * Real.pi)) = Φ s (Circle.exp θ')
      rw [Circle.periodic_exp θ']
  obtain ⟨τm, P, _hP, _hlt, _hsol, ht1, T', pstar, hEC_L, hT'_le⟩ :=
    Main.endgame_of_cert123 S D 0 Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) Real.pi 0 u θ h ϑ θend
      hC1 hC2 hC3 hmc hsymPi le_rfl h01 h1 H hl1 hF
  have hEC0 := endgameConclusion_of_L hmax hEC_L
  have hEC := endgameConclusion_castPi hEC0.Tf_eq ht1 hEC0
  rw [ht1] at hT'_le
  exact ⟨b2, hb2, hcl, Tstar, Φ, h0, hmax, hsymP, P₁.t, P₁.lam, _, _, T', pstar,
    h01, H.lam_pos, hl1, hEC.t₁_lt_T, hT'_le, hEC⟩

/-- **Main theorem, tip at `π`**: the premises of `hairclip_blowupC` with `Cert4_Step4Handoff` (tip `0`, false for the real
clip) replaced by `Cert4_Step4HandoffPi`; same conclusion. -/
theorem hairclip_blowupPi (S : Shrinker) (f3 : ℝ → ℝ)
    (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (hC1 : Main.Cert1_ShrinkerS1L S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC2 : Main.Cert2_LinearCoercivityL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC3 : Main.Cert3_PointwiseTablesL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (hC4 : Cert4_Step4HandoffPi S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) :
    ∃ b2 ∈ Icc (C1.b2_lo_q : ℝ) (C1.b2_hi_q : ℝ), ∃ hcl : C1.closureInt b2 = 0,
      ∃ (Tstar : ℝ≥0∞) (Φ : ℝ → Circle → ℂ),
        Φ 0 = F0 b2 hcl ∧
        IsMaximalCDF Tstar Φ ∧
        (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
        ∃ (t₁ lam₁ : ℝ) (lam : ℝ → ℝ) (p : ℝ → ℂ) (T : ℝ) (pstar : ℂ),
          0 < t₁ ∧ 0 < lam₁ ∧ lam₁ ≤ 6.75e-5 ∧ t₁ < T ∧ T - t₁ ≤ 2.1e-17 ∧
          EndgameConclusion Tstar Tstar Φ t₁ lam p
            (constsOfL (M1.hairclipConsts 0.52 (0.0036 / lam₁))) T pstar :=
  hairclip_blowupPi_gen S _ hC1.toCert1 hC2.toCert2 hC3.toCert3 hC4

/-- info: 'CWFlow.Hairclip.hairclip_blowupPi_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupPi_gen

/-- info: 'CWFlow.Hairclip.hairclip_blowupPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairclip_blowupPi

end CWFlow.Hairclip
