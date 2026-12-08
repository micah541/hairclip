import CWFlow.HairclipGlue.C1Main
import CWFlow.Hairclip.Glue.FlowIend

/-!
# G6a (heavy): flow-side premises for the maximal flow from `Γ₀`; `not_extendable`

`GAPS.md`, gap G6 (item G6a). HEAVY (imports `C1Main`).

**NOT COMPILED (2026-12-06):** the only build attempt (4741 MB available at start, ~4.0 GB during lake's replay
phase) was killed by the harness for low system memory before `lean` started on this file. Build alone with
≥ 8–11 GB free: `lake.exe build CWFlow.HairclipGlue.FlowIend`. The light half (`Glue/FlowIend.lean`) is compiled.

* `flowIend_of_gamma0`: for the maximal flow of `exists_maximal_from_gamma0` and `γ(t, θ) = Φ t (e^{iθ})`, with
  `Tend := (Tstar : EReal)` (so `Tend = ↑Tmax` with `Tmax = Tstar` is `rfl`): `IsCDF (Iend t₀ Tend) γ`,
  `SymAbout (Iend t₀ Tend) γ 0` for every `0 ≤ t₀`, and `t₁ ∈ Iend t₀ Tend` from `t₀ < t₁`, `ofReal t₁ < Tstar`.
  These are the flow-side (G6) premises of `Glue.exists_bsOfMod`, `p2cEnd_bsOfMod`, `exists_bsOfHandOff`,
  `mem_OMod_of_handOff`, `smooth_input_bsOfMod` and the `*_flow` lemmas of `Glue.ChartReg`.
* `endgameConclusion_of_L`: `EndgameConclusionL` (what `M1.endgame_of_BS` / `endgame_core` give) for the lift of an
  `IsMaximalCDF` flow upgrades to the full `CWFlow.Curve.EndgameConclusion`, `not_extendable` derived from
  `IsMaximalCDF.maximal` and `T_eq` as in `OfFlow.lean:79–82`.
-/

open Set Function Filter
open scoped Manifold Topology ContDiff ENNReal ComplexConjugate

noncomputable section

namespace CWFlow.HairclipGlue

open CWFlow CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1

/-- **G6a, packaged.** The maximal symmetric flow from `F₀`, with the flow-side premises on `Iend t₀ ↑Tstar`. -/
theorem flowIend_of_gamma0 {b2 : ℝ} (hcl : closureInt b2 = 0) :
    ∃ Tstar : ℝ≥0∞, 0 < Tstar ∧ ∃ Φ : ℝ → Circle → ℂ,
      Φ 0 = F0 b2 hcl ∧
      IsMaximalCDF Tstar Φ ∧
      (∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < Tstar → ∀ p : Circle, conj (Φ t p⁻¹) = Φ t p) ∧
      MaxCDF Tstar (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ →
        IsCDF (U1P.Iend t₀ (Tstar : EReal)) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) ∧
        U1.SymAbout (U1P.Iend t₀ (Tstar : EReal)) (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) 0 ∧
        (∀ t₁ : ℝ, t₀ < t₁ → ENNReal.ofReal t₁ < Tstar → t₁ ∈ U1P.Iend t₀ (Tstar : EReal)) := by
  obtain ⟨Tstar, hpos, Φ, h0, hmax, hsymP, hmc, hsym⟩ := exists_maximal_from_gamma0 hcl
  exact ⟨Tstar, hpos, Φ, h0, hmax, hsymP, hmc, fun t₀ ht₀ =>
    CWFlow.Hairclip.Glue.flowIend_of_maxCDF hmc hpos hsym ht₀ rfl⟩

/-- The endgame constants back from the light ones, field by field (inverse of `constsL`). -/
def constsOfL (k : Hairclip.EndgameConstsL) : EndgameConsts :=
  ⟨k.abar, k.Cp, k.Θ, k.ℓ, k.ρtip, k.R, k.Cfar, k.Kfar⟩

/-- **`not_extendable`** from maximality and `Tmax = ofReal T` (`OfFlow.lean:79–82`). -/
theorem not_extendable_of_maximal {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {T : ℝ} (hΦ : IsMaximalCDF Tmax Φ)
    (hT : Tmax = ENNReal.ofReal T) :
    ∀ (T' : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T' → IsFlow E1 Jc T' Ψ → Ψ 0 = Φ 0 → T' < T := by
  intro T' Ψ hT' hΨ hΨ0
  have h := (hΦ.maximal T' Ψ hT' hΨ hΨ0).1
  rw [hT] at h
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1

/-- **Light endgame conclusion ⟹ full conclusion** for the lift of an `IsMaximalCDF` flow. -/
theorem endgameConclusion_of_L {Tmax Tf : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} {t₁ : ℝ} {lam : ℝ → ℝ} {p : ℝ → ℂ}
    {k : Hairclip.EndgameConstsL} {T : ℝ} {pstar : ℂ} (hΦ : IsMaximalCDF Tmax Φ)
    (hC : Hairclip.EndgameConclusionL Tmax Tf (fun q : ℝ × ℝ => Φ q.1 (Circle.exp q.2)) t₁ lam p k T pstar) :
    EndgameConclusion Tmax Tf Φ t₁ lam p (constsOfL k) T pstar where
  T_eq := hC.T_eq
  Tf_eq := hC.Tf_eq
  t₁_lt_T := hC.t₁_lt_T
  T_le := hC.T_le
  scale_bounds := hC.scale_bounds
  lam_tendsto := hC.lam_tendsto
  not_extendable := not_extendable_of_maximal hΦ hC.T_eq
  pstar_axis := hC.pstar_axis
  centre_bound := hC.centre_bound
  centre_tendsto := hC.centre_tendsto
  rate := hC.rate
  tip_energy := hC.tip_energy
  energy_tendsto := hC.energy_tendsto
  bdd_off := hC.bdd_off
  unbdd_near := hC.unbdd_near

/-! ## Axiom audit -/

/-- info: 'CWFlow.HairclipGlue.flowIend_of_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowIend_of_gamma0

/-- info: 'CWFlow.HairclipGlue.not_extendable_of_maximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_extendable_of_maximal

/-- info: 'CWFlow.HairclipGlue.endgameConclusion_of_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgameConclusion_of_L

end CWFlow.HairclipGlue
