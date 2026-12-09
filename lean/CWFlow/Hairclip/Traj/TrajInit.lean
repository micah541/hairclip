import CWFlow.Hairclip.Cells.BSBridge
import CWFlow.Hairclip.Cells.Table
import CWFlow.Hairclip.Glue.ChartReg

/-!
# Traj: the case `σ = τ₁` of the trajectory obligation (TAKEOVER DESIGN1 §3.2, `Traj/TrajInit.lean`; wave 1D)

On the degenerate window `[τ₁, τ₁]` every field of `Cells.TrajHyp` is trivial except `lyap_eq`
(`Cells.lyap_stateOf`) and the hand-off data `init_L`, `init_al`. All integrals are over `[τ₁, τ₁]`
(`intervalIntegral.integral_same`), `Ico τ₁ τ₁ = ∅`, continuity on a subsingleton.

* `trajHyp_τ₁` — generic `BSData`, any table, any `s, C′, S′` with `0 < s`, `S′ ≤ s`, `0 ≤ C′`, `2C′ ≤ twoC`, flux
  remainder `φ = 0`; premises `Λ(τ₁) ≤ Ly₁`, `|α(τ₁)| ≤ α₁`.
* `init_of_handOffId`, `init_bsCanon` — the hand-off gives `Λ(τ₁) ≤ (5·10⁻⁸)² = A15.Ly₁` and `|α(τ₁)| ≤ 1.5·10⁻⁴
  = A15.α₁` (`HandOffWith.h1_Lam`, `h1_alpha`; the identification `handOffId_bsCanon`).
* `exists_trajHyp_τ₁_A15` — the premise `hinit` of `Traj.trajObligationJ_of_be` for `bsCanon` and the table `A15`.
* `hinitJet_bsCanon` — the premise `hinit` of `Traj.trajObligation_bsCanon_of_jet`:
  `Λ(τ₁) ≤ (5·10⁻⁸)² ≤ (5.3085·10⁻⁸)²`.
-/

open Set MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Hairclip Step3 U1 Glue

/-- **`TrajHyp` on the degenerate window `[τ₁, τ₁]`** (generic `BSData`, any table). -/
theorem trajHyp_τ₁ {S : Shrinker} {D : SlowData} {B : BSData} {T : Cells.Table} {totS : Cells.Rhs}
    {s Cp Sp : ℝ} (hσ : S.sigmaTip ≤ 32) (hs : 0 < s) (hSp : Sp ≤ s) (hCp0 : 0 ≤ Cp)
    (hCp : 2 * Cp ≤ (T.twoC : ℝ))
    (hL : LamOf S D (B.alpha B.τ₁) (B.uAt B.τ₁) ≤ (T.Ly1 : ℝ)) (hal : |B.alpha B.τ₁| ≤ (T.alpha1 : ℝ)) :
    Cells.TrajHyp T totS B.τ₁ B.τ₁ s Cp Sp (Cells.trajOf S D B fun _ => 0) := by
  have hsub : (Icc B.τ₁ B.τ₁).Subsingleton := fun a ha b hb => by
    rw [Icc_self] at ha hb; rw [ha, hb]
  refine
    { le := le_rfl
      lyap_eq := fun τ _ => Cells.lyap_stateOf S hσ (B.w D τ)
      x_nonneg := fun τ _ => Cells.stateOf_nonneg S (B.w D τ)
      Λ_cont := hsub.continuousOn _
      al_cont := hsub.continuousOn _
      G_int := IntervalIntegrable.refl
      φ_nonneg := fun _ _ => le_rfl
      φ_int := IntervalIntegrable.refl
      flux_win := ?_
      s_pos := hs
      Sp_le := hSp
      Cp_nonneg := hCp0
      Cp_le := hCp
      energy := ?_
      alpha_ode := ?_
      init_L := hL
      init_al := hal }
  · intro σ' τ h1 h2 h3
    have e1 : σ' = B.τ₁ := le_antisymm (h2.trans h3) h1
    have e2 : τ = B.τ₁ := le_antisymm h3 (h1.trans h2)
    subst e1; rw [e2, intervalIntegral.integral_same]
    simp only [sub_self, mul_zero, add_zero]
    exact hCp0
  · intro t₀ t h1 h2 h3
    have e1 : t₀ = B.τ₁ := le_antisymm (h2.trans h3) h1
    have e2 : t = B.τ₁ := le_antisymm h3 (h1.trans h2)
    rw [e1, e2, intervalIntegral.integral_same, sub_self, mul_zero]
  · intro τ hτ
    exact absurd hτ (by simp)

/-- **The hand-off data at `τ₁`** for bootstrap data identified with the hand-off (`HandOffId`):
`Λ(τ₁) ≤ (5·10⁻⁸)²` and `|α(τ₁)| ≤ 1.5·10⁻⁴`. -/
theorem init_of_handOffId {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {P₁ : FramePt}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hId : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    LamOf S D (B.alpha B.τ₁) (B.uAt B.τ₁) ≤ (5e-8 : ℝ) ^ 2 ∧ |B.alpha B.τ₁| ≤ 1.5e-4 := by
  have ha : B.alpha B.τ₁ = P₁.alpha := by show (B.P B.τ₁).alpha = _; rw [hId.1]
  have hu : B.uAt B.τ₁ = u := funext fun x => hId.2.1 x
  rw [ha, hu]
  refine ⟨?_, ?_⟩
  · have := H.h1_Lam
    rwa [sqrtLam1_eq] at this
  · have := H.h1_alpha
    rwa [alpha1_eq] at this

/-- **`init_bsCanon`**: the hand-off bounds at `τ₁` for `bsCanon`, in the form of the table `A15`
(`Ly₁ = (5·10⁻⁸)²`, `α₁ = 1.5·10⁻⁴`). -/
theorem init_bsCanon {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt} (hP : toFP (P τ₁) = P₁)
    (H : HandOffWith S D γ θtip P₁ u θ h ϑ θend) :
    LamOf S D ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).alpha τ₁) ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).uAt τ₁)
        ≤ (Cells.A15.table.Ly1 : ℝ) ∧
      |(bsCanon S D γ θtip τ₁ P u θ h ϑ θend).alpha τ₁| ≤ (Cells.A15.table.alpha1 : ℝ) := by
  obtain ⟨h1, h2⟩ := init_of_handOffId (handOffId_bsCanon (S := S) (D := D) (γ := γ) (θ₀ := θtip)
    (τ₁ := τ₁) (P := P) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP) H
  refine ⟨h1.trans_eq ?_, h2.trans_eq ?_⟩
  · simp only [Cells.A15.table, Cells.A15.ly1sqrt]; push_cast; norm_num
  · simp only [Cells.A15.table, Cells.A15.alpha1]; push_cast; norm_num

/-- **The premise `hinit` of `trajObligationJ_of_be`** for `bsCanon` at the table `A15` (any `totS`): a
`TrajHyp` on `[τ₁, τ₁]` (with `φ = 0`, `s = 1`, `C′ = S′ = 0`). -/
theorem exists_trajHyp_τ₁_A15 {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt} (htip : SigmaTipBox S) (hP : toFP (P τ₁) = P₁)
    (H : HandOffWith S D γ θtip P₁ u θ h ϑ θend) (totS : Cells.Rhs) :
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp Cells.A15.table totS
      (bsCanon S D γ θtip τ₁ P u θ h ϑ θend).τ₁ (bsCanon S D γ θtip τ₁ P u θ h ϑ θend).τ₁ s Cp Sp
      (Cells.trajOf S D (bsCanon S D γ θtip τ₁ P u θ h ϑ θend) φ) := by
  obtain ⟨hL, hal⟩ := init_bsCanon hP H
  refine ⟨fun _ => 0, 1, 0, 0, trajHyp_τ₁ (by linarith [htip.2]) one_pos zero_le_one le_rfl ?_ hL hal⟩
  simp only [mul_zero, Cells.A15.table, Cells.AEq.twoC]; norm_num

/-- **The premise `hinit` of `trajObligation_bsCanon_of_jet`**: `Λ(τ₁) ≤ (5·10⁻⁸)² ≤ (5.3085·10⁻⁸)²`. -/
theorem hinitJet_bsCanon {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt} (hP : toFP (P τ₁) = P₁)
    (H : HandOffWith S D γ θtip P₁ u θ h ϑ θend) :
    LamOf S D ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).alpha τ₁) ((bsCanon S D γ θtip τ₁ P u θ h ϑ θend).uAt τ₁)
      ≤ (5.3085e-8 : ℝ) ^ 2 := by
  obtain ⟨h1, -⟩ := init_of_handOffId (handOffId_bsCanon (S := S) (D := D) (γ := γ) (θ₀ := θtip)
    (τ₁ := τ₁) (P := P) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP) H
  exact h1.trans (by norm_num)

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.trajHyp_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajHyp_τ₁

/-- info: 'CWFlow.Hairclip.Traj.init_of_handOffId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_of_handOffId

/-- info: 'CWFlow.Hairclip.Traj.init_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_bsCanon

/-- info: 'CWFlow.Hairclip.Traj.exists_trajHyp_τ₁_A15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_trajHyp_τ₁_A15

/-- info: 'CWFlow.Hairclip.Traj.hinitJet_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hinitJet_bsCanon

end CWFlow.Hairclip.Traj
