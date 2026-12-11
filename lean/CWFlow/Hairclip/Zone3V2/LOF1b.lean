import CWFlow.Hairclip.Zone3V2.LOF1

/-!
# LO (part 2): `ZG.F1OpenObl` at `bsCanon`

* `xA_eq_gF1`: `SA.XA B k = ZG.gF1 B k` (the dissipation integrand of Theorem A is the (F1) integrand).
* `f1Window_of_SAHypT` (generic): Theorem A (b) (`SA.D1.SA_theorem_holdsT`, true reading) under `SAHypT` at `σ`
  (`N2 = N2supR2`) gives, for `k = 1, 2` and every window `[τa, τa + T] ⊆ [τ₁, σ]`,
  `∫ gF1 B k ≤ C0_k + C1_k T` (no factor 2), for any `K` with `C0_1 ≥ 1.6626e-4`, `C0_2 ≥ 116.3593`,
  `C1_1 ≥ 5.52694e-8`, `C1_2 ≥ 0.2605999` (leaf `SA.SA_leaf_holdsR2`: first block for `k = 1`; second block,
  valid for `N2 ≤ 4 N2ref`, for `k = 2`, with `N2supR2 ≤ 4 N2ref` from the third block).
* `f1Open_bsCanon`: `ZG.F1OpenObl` at `bsCanon`, constants `bsConsts A15 τ₁ K₀`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.LO

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj Glue.A3 Glue.A4

/-- The dissipation integrand of Theorem A is the (F1) integrand. -/
theorem xA_eq_gF1 (B : BSData) (k : ℕ) (hk : k < 3) (τ : ℝ) : SA.XA B ⟨k, hk⟩ τ = ZG.gF1 B k τ := rfl

/-- **The (F1) window bound without the factor 2, `k = 1, 2`**, from Theorem A (b) under `SAHypT` at `σ`. -/
theorem f1Window_of_SAHypT (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2) {S : Shrinker}
    {Ds : SlowData} {B : BSData} {σ : ℝ} (hH : SA.D1.SAHypT S Ds B σ SA.N2supR2)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j) {K : BSConsts}
    (hK : 1.6626e-4 ≤ K.C0 1 ∧ 116.3593 ≤ K.C0 2 ∧ 5.52694e-8 ≤ K.C1 1 ∧ 0.2605999 ≤ K.C1 2) :
    ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      ∫ τ' in τa..(τa + T), ZG.gF1 B k τ' ≤ K.C0 k + K.C1 k * T := by
  obtain ⟨-, hb, -, -⟩ := SA.D1.SA_theorem_holdsT hND1 hND2 S Ds B σ SA.N2supR2 hH h14 h60
  obtain ⟨hL1, hL2, hL3, -⟩ := SA.SA_leaf_holdsR2
  rintro k (rfl | rfl) τa T h1 h2 h3
  · have hw := (hb 1).2 τa T ⟨h1, h2, h3⟩
    obtain ⟨-, -, c01, -, c11⟩ := hL1 SA.N2supR2 SA.N2supR2_nonneg fun _ => le_rfl
    have hT := mul_le_mul_of_nonneg_right (c11.trans hK.2.2.1) h2
    have hw' : ∫ τ' in τa..(τa + T), ZG.gF1 B 1 τ' ≤
        SA.SAlit.C0of SA.N2supR2 SA.HOdat 1 + SA.SAlit.C1of SA.N2supR2 SA.HOdat 1 * T := hw
    linarith [c01.trans hK.1]
  · have hw := (hb 2).2 τa T ⟨h1, h2, h3⟩
    obtain ⟨c02, c12⟩ := hL2 SA.N2supR2 SA.N2supR2_nonneg hL3
    have hT := mul_le_mul_of_nonneg_right (c12.trans hK.2.2.2) h2
    have hw' : ∫ τ' in τa..(τa + T), ZG.gF1 B 2 τ' ≤
        SA.SAlit.C0of SA.N2supR2 SA.HOdat 2 + SA.SAlit.C1of SA.N2supR2 SA.HOdat 2 * T := hw
    linarith [c02.trans hK.2.1]

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`a ≤ ¼` on a right extension `[τ₁, ρ′]` of `[τ₁, σ]`**, `ρ′ ∈ (σ, ρ]`: (F2) in `BS σ` gives `a < ¼` on
`[τ₁, σ]`, continuity of `a` on `[τ₁, ρ]` (`a_continuousOn_bsOfMod`) extends it past `σ`. -/
theorem a_le_quarter_ext (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) {K : BSConsts}
    {σ ρ : ℝ} (hle : τ₁ ≤ σ) (hσρ : σ < ρ) (hρ : (ρ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∃ ρ', σ < ρ' ∧ ρ' ≤ ρ ∧
      ∀ τ ∈ Icc τ₁ ρ', (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ ≤ 1 / 4 := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hsw := hsol_window (D := D) hτm hsol hρ
  have hac : ContinuousOn B.a (Icc τ₁ ρ) := a_continuousOn_bsOfMod S D I γ θtip hγ hsym htip τ₁ ρ P hsw
  have ha : ∀ τ ∈ Icc τ₁ σ, B.a τ < 1 / 4 := fun τ hτ => a_lt_quarter_of_F2 (hBS τ hτ).2.1.2.1
  have hσ : σ ∈ Icc τ₁ ρ := ⟨hle, hσρ.le⟩
  have hev : B.a ⁻¹' Iio (1 / 4) ∈ 𝓝[Icc τ₁ ρ] σ := hac σ hσ (Iio_mem_nhds (ha σ ⟨hle, le_rfl⟩))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min ρ (σ + ε / 2), lt_min hσρ (by linarith), min_le_left _ _, fun τ hτ => ?_⟩
  rcases le_or_gt τ σ with h' | h'
  · exact (ha τ ⟨hτ.1, h'⟩).le
  · have hρ'ε : min ρ (σ + ε / 2) ≤ σ + ε / 2 := min_le_right _ _
    have hm : τ ∈ Metric.ball σ ε ∩ Icc τ₁ ρ := by
      refine ⟨?_, hτ.1, hτ.2.trans (min_le_left _ _)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.2]
    exact (show B.a τ < 1 / 4 from hball hm).le

include hτm hsol in
/-- **(F1) open at `bsCanon`** (`ZG.F1OpenObl`), constants `K = bsConsts A15 τ₁ K₀` with `K₀.Eh = Ê^disp` and the
four leaf numbers below `K₀.C0 1, K₀.C0 2, K₀.C1 1, K₀.C1 2`. The remaining premises are exactly those of
`A4.saHypT_bsCanon_wired` (certificates, `HJWCert`, `TrajObligationJB`, the D5a gap `hD5`, Lemma N `hO`), plus
the flow/hand-off data. -/
theorem f1Open_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert) {K₀ : BSConsts} (hKE : ∀ j : Fin 3, K₀.Eh j = SA.EhdispR j)
    (hKF : 1.6626e-4 ≤ K₀.C0 1 ∧ 116.3593 ≤ K₀.C0 2 ∧ 5.52694e-8 ≤ K₀.C1 1 ∧ 0.2605999 ≤ K₀.C1 2)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2) :
    ZG.F1OpenObl S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) := by
  intro σ ρ hle hσρ hρ hBS hRg
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  set K := Cells.bsConsts Cells.A15.table τ₁ K₀ with hKdef
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hσ : (σ : WithTop ℝ) < toWithTop τm := lt_trans (WithTop.coe_lt_coe.2 hσρ) hρ
  -- (i) the window bound on `[τ₁, σ]` (Theorem A (b) under `SAHypT` at `σ`)
  have hH := saHypT_bsCanon_wired hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H
    hC hKE hJB hD5 hO σ hσ hle hBS
  obtain ⟨h14, h60⟩ := h2_h2f_bsCanon (S := S) (D := D) (γ := γ) (θtip := θtip) (τ₁ := τ₁) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP H
  have hKF' : 1.6626e-4 ≤ K.C0 1 ∧ 116.3593 ≤ K.C0 2 ∧ 5.52694e-8 ≤ K.C1 1 ∧ 0.2605999 ≤ K.C1 2 := hKF
  have hwin := f1Window_of_SAHypT hND1 hND2 hH h14 h60 hKF'
  -- (ii) continuity of the integrand on `[τ₁, ρ′]`
  obtain ⟨ρ', hσρ', hρ'ρ, ha'⟩ := a_le_quarter_ext hτm hsol hγ hsym htip hle hσρ hρ hBS
  have hsw := hsol_window (D := D) hτm hsol hρ
  have hlt : τ₁ < ρ' := lt_of_le_of_lt hle hσρ'
  have hc : ∀ k, ContinuousOn (ZG.gF1 B k) (Icc τ₁ ρ') := fun k =>
    gF1_contOn_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ ρ' P hlt
      (fun τ hτ => hsw τ ⟨hτ.1, hτ.2.trans hρ'ρ⟩) ha' (fun τ hτ => hRg τ ⟨hτ.1, hτ.2.trans hρ'ρ⟩) k
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 1)
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc 2)
  have hM : ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τ' ∈ Icc σ ρ', ZG.gF1 B k τ' ≤ max M1 M2 := by
    rintro k (rfl | rfl) τ' hτ'
    · have := hM1 τ' ⟨hle.trans hτ'.1, hτ'.2⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    · have := hM2 τ' ⟨hle.trans hτ'.1, hτ'.2⟩
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  have hint : ∀ k : ℕ, k = 1 ∨ k = 2 → IntervalIntegrable (ZG.gF1 B k) volume B.τ₁ ρ' := fun k _ =>
    (hc k).intervalIntegrable_of_Icc hlt.le
  have hC0 : ∀ k : ℕ, k = 1 ∨ k = 2 → 0 < K.C0 k := by
    rintro k (rfl | rfl)
    · exact lt_of_lt_of_le (by norm_num) hKF'.1
    · exact lt_of_lt_of_le (by norm_num) hKF'.2.1
  have hC1 : ∀ k : ℕ, k = 1 ∨ k = 2 → 0 ≤ K.C1 k := by
    rintro k (rfl | rfl)
    · exact le_trans (by norm_num) hKF'.2.2.1
    · exact le_trans (by norm_num) hKF'.2.2.2
  exact ZG.memF1_eventually_of_window hσρ' hle hC0 hC1 (hBS σ ⟨hle, le_rfl⟩).2.2.1.1 hwin hint hM

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.f1Window_of_SAHypT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f1Window_of_SAHypT

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.a_le_quarter_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a_le_quarter_ext

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.f1Open_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f1Open_bsCanon

end CWFlow.Hairclip.Zone3V2.LO
