import CWFlow.Hairclip.Zone3V2.LOF1b

/-!
# LO (part 3): `ZG.B3UaOpenObl` at `bsCanon` (U14), with U-crude as a premise

* `lam_antitoneOn_q`, `lam_le_lam1_q`: `λ` nonincreasing on `[τ₁, σ′]` from FrameLaw, `λ > 0` and `a ≤ ¼` (the only
  use of `modAB_input` in `LemmaU.lam_antitoneOn`).
* `memB3Ua_eventually_of_le_q`: `LemmaU.memB3Ua_eventually_of_le` with `a ≤ ¼` on `[τ₁, σ′]` instead of
  `modAB_input B σ′` (`|a| ≤ ā` is not available past `σ`), and joint continuity of the energies on
  `[τ₁, σ′] × [c, ∞)` for every `c > 0` instead of `energyCont_input` (the proof only uses compact rectangles
  `[σ, σ′] × [56λ(σ′), r_χλ₁]`). The proof is that of `memB3Ua_eventually_of_le`, verbatim otherwise.
* `b3UaOpen_bsCanon`: `ZG.B3UaOpenObl` at `bsCanon`, constants `bsConsts A15 τ₁ K₀`. U-crude at `σ` from the
  premise `uCrude_statement NumU …` + `NumU` (Prop. U, OPEN) with `UInputs` at `σ` from `A3.uInputs_bsCanon`
  (`SAHypT` at `σ` from `A4.saHypT_bsCanon_wired`; zone-III inputs `hZ3`, `hRN` premises, D5a); FrameLaw, `λ > 0` on
  `[τ₁, ρ′]` from the solution clause; `a ≤ ¼` on `[τ₁, ρ′]` from `a_le_quarter_ext`; energy continuity on
  `[τ₁, ρ′]` from `Glue.energyU_contOn_bsOfMod`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.LO

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj Glue.A3 Glue.A4 LemmaU

/-! ### 1. The generic open step with `a ≤ ¼` -/

section generic

variable {B : BSData} {σ : ℝ}

/-- `λ` is nonincreasing on `[τ₁, σ]` given FrameLaw, `λ > 0` and `a ≤ ¼` there. -/
theorem lam_antitoneOn_q (hF : frame_input B σ) (hpos : lamPos_input B σ)
    (ha : ∀ τ ∈ Icc B.τ₁ σ, B.a τ ≤ 1 / 4) : AntitoneOn B.lam (Icc B.τ₁ σ) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (lam_continuousOn hF) ?_ ?_
  · intro τ hτ
    rw [interior_Icc] at hτ
    exact (hF τ (Ioo_subset_Icc_self hτ)).lam_deriv.differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hτ' := Ioo_subset_Icc_self hτ
    rw [(hF τ hτ').lam_deriv.deriv]
    nlinarith [mul_nonneg (sub_nonneg.2 (ha τ hτ')) (hpos τ hτ').le]

theorem lam_le_lam1_q (hF : frame_input B σ) (hpos : lamPos_input B σ)
    (ha : ∀ τ ∈ Icc B.τ₁ σ, B.a τ ≤ 1 / 4) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) : B.lam τ ≤ B.lam1 :=
  lam_antitoneOn_q hF hpos ha ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1

/-- **B3U(a) on a right neighbourhood of `σ`** from the U-crude bound at `σ` (`𝔈 ≤ B̂` for centres launched by
`σ`), `B̂ > 0`, FrameLaw, `λ > 0`, `a ≤ ¼` on `[τ₁, σ′]` and joint continuity of the energies on
`[τ₁, σ′] × [c, ∞)`, `c > 0`. -/
theorem memB3Ua_eventually_of_le_q {K : BSConsts} {σ σ' : ℝ} (hσ1 : B.τ₁ ≤ σ) (hσσ' : σ < σ')
    (hF : frame_input B σ') (hpos : lamPos_input B σ') (ha : ∀ τ ∈ Icc B.τ₁ σ', B.a τ ≤ 1 / 4)
    (hC : ∀ j < 3, ∀ c : ℝ, 0 < c →
      ContinuousOn (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) (Icc B.τ₁ σ' ×ˢ Ici c))
    (hBpos : ∀ j < 3, 0 < K.Bh j)
    (hU : ∀ ρ, Launched B.lam1 B.lam B.τ₁ σ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam σ) ρ (B.v σ) j ≤ K.Bh j) :
    ∀ᶠ τ in 𝓝[≥] σ, MemB3Ua B K τ := by
  have hσI : σ ∈ Icc B.τ₁ σ' := ⟨hσ1, hσσ'.le⟩
  have hσ'I : σ' ∈ Icc B.τ₁ σ' := ⟨hσ1.trans hσσ'.le, le_rfl⟩
  have hanti := lam_antitoneOn_q hF hpos ha
  have hl1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hσ1.trans hσσ'.le⟩
  set a := 56 * B.lam σ' with ha'
  have ha0 : 0 < a := by have := hpos σ' hσ'I; positivity
  have hlow : ∀ τ ∈ Icc B.τ₁ σ', ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → a ≤ ρ := by
    rintro τ hτ ρ ⟨-, -, hp | ⟨τρ, hτρ, rfl⟩⟩
    · have := lam_le_lam1_q hF hpos ha hσ'I; linarith
    · have := hanti ⟨hτρ.1, hτρ.2.trans hτ.2⟩ hσ'I (hτρ.2.trans hτ.2); linarith
  set C : Set (ℝ × ℝ) := Icc σ σ' ×ˢ Icc a (rChi * B.lam1) with hCdef
  have hmemC : ∀ τ ∈ Icc σ σ', ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → (τ, ρ) ∈ C := fun τ hτ ρ hL =>
    ⟨hτ, hlow τ ⟨hσ1.trans hτ.1, hτ.2⟩ ρ hL, hL.2.1⟩
  have hj : ∀ j ∈ Finset.range 3, ∀ᶠ τ in 𝓝[≥] σ, ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ →
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j := by
    intro j hj3
    have hj3' : j < 3 := Finset.mem_range.1 hj3
    have hcont : ContinuousOn (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) C :=
      (hC j hj3' a ha0).mono fun p hp => ⟨⟨hσ1.trans hp.1.1, hp.1.2⟩, hp.2.1⟩
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) (K.Bh j) (hBpos j hj3')
    obtain ⟨δ', hδ', hlam⟩ := Metric.continuousAt_iff.1 (hF σ hσI).lam_deriv.continuousAt (δ / 56)
      (by positivity)
    set m := min δ (min δ' (σ' - σ)) with hm
    have hm0 : 0 < m := lt_min hδ (lt_min hδ' (by linarith))
    filter_upwards [Ico_mem_nhdsGE (show σ < σ + m by linarith)] with τ hτ ρ hL
    have hτσ : τ - σ < m := by linarith [hτ.2]
    have hτC : τ ∈ Icc σ σ' := ⟨hτ.1, by linarith [min_le_right δ' (σ' - σ), min_le_right δ (min δ' (σ' - σ))]⟩
    have hmδ : m ≤ δ := min_le_left _ _
    have hmδ' : m ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
    have key : ∃ ρ0, Launched B.lam1 B.lam B.τ₁ σ ρ0 ∧ (σ, ρ0) ∈ C ∧ dist (τ, ρ) (σ, ρ0) < δ := by
      have hdist : ∀ ρ0, |ρ - ρ0| < δ → dist (τ, ρ) (σ, ρ0) < δ := fun ρ0 h => by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
        exact max_lt (by linarith) h
      have hsame : Launched B.lam1 B.lam B.τ₁ σ ρ → ∃ ρ0, Launched B.lam1 B.lam B.τ₁ σ ρ0 ∧ (σ, ρ0) ∈ C ∧
          dist (τ, ρ) (σ, ρ0) < δ := fun hLσ =>
        ⟨ρ, hLσ, hmemC σ ⟨le_rfl, hσσ'.le⟩ ρ hLσ, hdist ρ (by simpa using hδ)⟩
      obtain ⟨h0, h1, hp | ⟨τρ, hτρ, rfl⟩⟩ := hL
      · exact hsame ⟨h0, h1, Or.inl hp⟩
      by_cases hle : τρ ≤ σ
      · exact hsame ⟨h0, h1, Or.inr ⟨τρ, ⟨hτρ.1, hle⟩, rfl⟩⟩
      replace hle := lt_of_not_ge hle
      have hLσ : Launched B.lam1 B.lam B.τ₁ σ (56 * B.lam σ) := by
        refine ⟨by have := hpos σ hσI; positivity, ?_, Or.inr ⟨σ, ⟨hσ1, le_rfl⟩, rfl⟩⟩
        have := lam_le_lam1_q hF hpos ha hσI; unfold rChi; linarith
      refine ⟨_, hLσ, hmemC σ ⟨le_rfl, hσσ'.le⟩ _ hLσ, hdist _ ?_⟩
      have hd : dist τρ σ < δ' := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hτρ.2]
      have := hlam hd
      rw [Real.dist_eq] at this
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 56)]
      linarith
    obtain ⟨ρ0, hL0, hC0, hd⟩ := key
    have hE := hunif (τ, ρ) (hmemC τ hτC ρ hL) (σ, ρ0) hC0 hd
    rw [Real.dist_eq] at hE
    have := hU ρ0 hL0 j hj3'
    simp only at hE
    linarith [(abs_lt.1 hE).2]
  filter_upwards [(Filter.eventually_all_finset (Finset.range 3)).2 hj] with τ hτ ρ hL j hj3
  exact hτ j (Finset.mem_range.2 hj3) ρ hL

end generic

/-! ### 2. `bsCanon` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **B3U(a) open at `bsCanon`** (`ZG.B3UaOpenObl`), constants `K = bsConsts A15 τ₁ K₀` (`K₀.Eh = Ê^disp`, the four
`k = 0, 1` leaf numbers below `K₀.C0`, `K₀.C1`, `B̂ > 0`). Premises: those of `A4.saHypT_bsCanon_wired`, the
zone-III Lemma U inputs `hZ3`, `hRN` (D5a), and **Prop. U** `hUc : uCrude_statement NumU …` with `hNum : NumU`
(OPEN; track U). -/
theorem b3UaOpen_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hC : HJW.HJWCert) {K₀ : BSConsts} (hKE : ∀ j : Fin 3, K₀.Eh j = SA.EhdispR j)
    (hK0 : 1.1328e-6 ≤ K₀.C0 0 ∧ 1.6626e-4 ≤ K₀.C0 1 ∧ 1.5226e-9 ≤ K₀.C1 0 ∧ 5.52694e-8 ≤ K₀.C1 1)
    (hBpos : ∀ j < 3, 0 < K₀.Bh j)
    (hJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS)
    (hD5 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      SAGapsD5a (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hO : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      OuterAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2)
    {NumU : Prop}
    (hUc : LemmaU.uCrude_statement NumU S D.toSlowData γ θtip
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (Cells.bsConsts Cells.A15.table τ₁ K₀)) (hNum : NumU)
    (hZ3 : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      LemmaU.zoneIIIBox_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hRN : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      LemmaU.rampNorms_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    ZG.B3UaOpenObl S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) := by
  intro σ ρ hle hσρ hρ hBS hRg
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  set K := Cells.bsConsts Cells.A15.table τ₁ K₀ with hKdef
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hσ : (σ : WithTop ℝ) < toWithTop τm := lt_trans (WithTop.coe_lt_coe.2 hσρ) hρ
  have hLP : LbarPeakK K τ₁ := lbarPeakK_bsConsts lbarPeak_A15 τ₁ K₀
  have hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1 := fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ
  -- U-crude at `σ`
  have hH := saHypT_bsCanon_wired hτm hsol hγ hsym hN hR hCo hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H
    hC hKE hJB hD5 hO σ hσ hle hBS
  have hIn := uInputs_bsCanon hτm hsol hγ hsym hN htip hW hE02 hSpec hMH hP H hND1 hND2 hLP hAB
    (fun j => (hKE j).ge) hK0 hle hσ hBS hH (hZ3 σ hσ hle hBS) (hRN σ hσ hle hBS)
  have hU := hUc hNum σ hBS hIn σ ⟨hle, le_rfl⟩
  -- the window `[τ₁, ρ′]`
  obtain ⟨ρ', hσρ', hρ'ρ, ha'⟩ := a_le_quarter_ext hτm hsol hγ hsym htip hle hσρ hρ hBS
  have hsw := hsol_window (D := D) hτm hsol hρ
  have hlt : τ₁ < ρ' := lt_of_le_of_lt hle hσρ'
  have hsw' : ∀ τ ∈ Icc τ₁ ρ', P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ :=
    fun τ hτ => hsw τ ⟨hτ.1, hτ.2.trans hρ'ρ⟩
  have hF : frame_input B ρ' := fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hsw' τ hτ).2
  have hpos : lamPos_input B ρ' := fun τ hτ =>
    lam_pos_win (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hτm hsol hρ ⟨hτ.1, hτ.2.trans hρ'ρ⟩
  have hCE : ∀ j < 3, ∀ c : ℝ, 0 < c →
      ContinuousOn (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) (Icc B.τ₁ ρ' ×ˢ Ici c) :=
    fun j _ c hc => energyU_contOn_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ ρ' P hlt hsw' ha'
      (fun τ hτ => hRg τ ⟨hτ.1, hτ.2.trans hρ'ρ⟩) hc j
  exact memB3Ua_eventually_of_le_q (K := K) hle hσρ' hF hpos ha' hCE hBpos hU

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.lam_antitoneOn_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_antitoneOn_q

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.memB3Ua_eventually_of_le_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB3Ua_eventually_of_le_q

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.b3UaOpen_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b3UaOpen_bsCanon

end CWFlow.Hairclip.Zone3V2.LO
