import CWFlow.Hairclip.Glue.PhysEnd
import CWFlow.Hairclip.LemmaU.Spec
import CWFlow.Hairclip.M1Assemble

/-!
# G4a / G5: the bootstrap frame path from the modulation output

`GAPS.md`, gaps G4 (item G4a) and G5. `U1P.modulation_bc` (`U1P/ContSetMod.lean:95`) returns `τm : EReal` and a
path `P : ℝ → P4` solving `P′ = modField(P)` as a derivative **within `Ici τ₁`** on `{τ₁ ≤ τ < τm}`, while
`Step3.FrameLaw` (`BSMembers.lean:124`) asks for **two-sided** `HasDerivAt` of `t`, `λ`, `ξ`.

**Construction.** `extPath τ₁ F P` equals `P` on `[τ₁, ∞)` and the affine continuation
`P(τ₁) + (τ − τ₁) F(P(τ₁))` below `τ₁`; at `τ₁` the left derivative of the affine piece is `F(P(τ₁))`, the right
derivative is the one of `modulation_bc`, so the derivative is two-sided (`hasDerivAt_extPath`). For `τ > τ₁` the
within-derivative is already two-sided (`Ici τ₁ ∈ 𝓝 τ`).

**What `FrameLaw` constrains.** Only the first derivatives of the three components `t, λ, ξ`, with coefficients
`B.a, B.b`; it says nothing about `α` nor about higher derivatives. With `F = modField`, whose components are
`(λ⁴, −(¼ − 𝒜₀(P))λ, −λ𝒜₁(P), λ̃α + 𝒜₂(P))` (`U1/ModStatement.lean:83`, `Lift/PathSmooth.lean:156`), the frame law
holds by definition once `B.a τ := 𝒜₀(P(τ))`, `B.b τ := 𝒜₁(P(τ))`, i.e. `(a, b) = 𝒜(P)` as in (P2′)(b).

**Which `BSData` fields come from the modulation.** `τ₁`, `P` (all four components `t, λ, ξ, α`), `a`, `b`.
The chart functions `u, θ, h, ϑ` and the Lemma O centre data `ϑ₁, θend` are *not* determined by the modulation
path; they are parameters of `bsOfMod` (to be supplied by the chart construction / hand-off, G6b, G1).

**Proved.** `frameLaw_bsOfMod` (FrameLaw on `modDom τ₁ (durOf τ₁ τm)`), `lam_pos_bsOfMod` (λ > 0 there, from
`P τ ∈ OMod`), `tOf_bsOfMod` (`tOf B τ = (P τ).1` for `τ ≥ τ₁`), `p2cEnd_bsOfMod` (`P2cEnd` from the end clause
of `modulation_bc`, given a `ContSet` containing the path, `Tend = ↑Tmax`, `0 ≤ t₀`), the Lemma U inputs
`frame_input` and `lamPos_input` (`frame_input_bsOfMod`, `lamPos_input_bsOfMod`), and the packaged
`exists_bsOfMod` directly from the premises of `modulation_bc`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### Component derivatives -/

section comp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_prod_fst {f : ℝ → E × F} {f' : E × F} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun σ => (f σ).1) f'.1 τ :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt τ hf

theorem hasDerivAt_prod_snd {f : ℝ → E × F} {f' : E × F} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun σ => (f σ).2) f'.2 τ :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt τ hf

end comp

/-! ### The extension below `τ₁` -/

open Classical in
/-- `P` on `[τ₁, ∞)`, the affine continuation `P(τ₁) + (τ − τ₁) F(P(τ₁))` on `(−∞, τ₁)`. -/
def extPath (τ₁ : ℝ) (F : P4 → P4) (P : ℝ → P4) (τ : ℝ) : P4 :=
  if τ₁ ≤ τ then P τ else P τ₁ + (τ - τ₁) • F (P τ₁)

theorem extPath_of_le {τ₁ τ : ℝ} {F : P4 → P4} {P : ℝ → P4} (h : τ₁ ≤ τ) : extPath τ₁ F P τ = P τ :=
  if_pos h

/-- **Two-sided derivative of the extension**, from the one-sided derivative within `Ici τ₁` at `τ ≥ τ₁`. -/
theorem hasDerivAt_extPath {τ₁ τ : ℝ} {F : P4 → P4} {P : ℝ → P4} (hτ : τ₁ ≤ τ)
    (hd : HasDerivWithinAt P (F (P τ)) (Ici τ₁) τ) :
    HasDerivAt (extPath τ₁ F P) (F (extPath τ₁ F P τ)) τ := by
  rw [extPath_of_le hτ]
  have hR : HasDerivWithinAt (extPath τ₁ F P) (F (P τ)) (Ici τ₁) τ :=
    hd.congr (fun _ hσ => extPath_of_le hσ) (extPath_of_le hτ)
  rcases hτ.lt_or_eq with hlt | heq
  · exact hR.hasDerivAt (Ici_mem_nhds hlt)
  · subst heq
    have haff : HasDerivAt (fun σ : ℝ => P τ₁ + (σ - τ₁) • F (P τ₁)) (F (P τ₁)) τ₁ := by
      have h0 := ((hasDerivAt_id' τ₁).sub_const τ₁).smul_const (F (P τ₁))
      simpa using h0.const_add (P τ₁)
    have hL : HasDerivWithinAt (extPath τ₁ F P) (F (P τ₁)) (Iic τ₁) τ₁ := by
      refine haff.hasDerivWithinAt.congr (fun σ hσ => ?_) ?_
      · rcases (show σ ≤ τ₁ from hσ).lt_or_eq with hlt | heq
        · simp [extPath, not_le.2 hlt]
        · subst heq; simp [extPath]
      · simp [extPath]
    have hU := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hU

/-! ### The bootstrap data -/

/-- **The bootstrap data of a modulation path.** Determined by the modulation: `τ₁`, `P = toFP ∘ extPath`,
`(a, b) = (𝒜₀, 𝒜₁)(P)`. Parameters (not determined by the modulation): the chart functions `u, θ, h, ϑ` and
the Lemma O centre data `ϑ₁, θend`. -/
def bsOfMod (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (P : ℝ → P4)
    (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) : BSData where
  τ₁ := τ₁
  P τ := toFP (extPath τ₁ (modField S D γ θtip) P τ)
  a τ := AMod S D γ θtip (extPath τ₁ (modField S D γ θtip) P τ) 0
  b τ := AMod S D γ θtip (extPath τ₁ (modField S D γ θtip) P τ) 1
  u := u
  θ := θ
  h := hy
  ϑ := ϑ
  ϑ₁ := ϑ₁
  θend := θend

section main

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}

theorem bsOfMod_τ₁ : (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).τ₁ = τ₁ := rfl

/-- `B.P τ₁ = P(τ₁)` (with `P(τ₁) = P₁` from `modulation_bc`). -/
theorem bsOfMod_P_τ₁ : (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ₁ = toFP (P τ₁) := by
  show toFP (extPath τ₁ _ P τ₁) = _
  rw [extPath_of_le le_rfl]

/-- **The identification `tOf B τ = (P τ).1`** for `τ ≥ τ₁`. -/
theorem tOf_bsOfMod {τ : ℝ} (hτ : τ₁ ≤ τ) :
    tOf (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ = (P τ).1 := by
  show (extPath τ₁ _ P τ).1 = _
  rw [extPath_of_le hτ]

/-- `λ(τ) = (P τ).2.1` for `τ ≥ τ₁`. -/
theorem lam_bsOfMod {τ : ℝ} (hτ : τ₁ ≤ τ) :
    (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam τ = (P τ).2.1 := by
  show (extPath τ₁ _ P τ).2.1 = _
  rw [extPath_of_le hτ]

/-- **FrameLaw at a single time** from the one-sided modulation ODE at that time. -/
theorem frameLaw_bsOfMod_of {τ : ℝ} (hτ : τ₁ ≤ τ)
    (hd : HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ) :
    FrameLaw (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ := by
  have he := hasDerivAt_extPath hτ hd
  have h2 := hasDerivAt_prod_snd he
  exact ⟨hasDerivAt_prod_fst he, hasDerivAt_prod_fst h2, hasDerivAt_prod_fst (hasDerivAt_prod_snd h2)⟩

/-- **G4a: FrameLaw on the modulation interval.** Premise: the solution clause of `U1P.modulation_bc`
(`U1P/ContSetMod.lean:100–102`; its first two conjuncts). -/
theorem frameLaw_bsOfMod (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), FrameLaw (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ := by
  intro τ hτ
  have h12 := (mem_modDom_durOf hτm τ).1 hτ
  exact frameLaw_bsOfMod_of h12.1 (hsol τ h12.1 h12.2).2

/-- **`λ > 0` on the modulation interval**, from `P τ ∈ OMod` (`OGS` contains `λ > 0`). -/
theorem lam_pos_bsOfMod (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), 0 < (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam τ := by
  intro τ hτ
  have h12 := (mem_modDom_durOf hτm τ).1 hτ
  rw [lam_bsOfMod h12.1]
  exact (hsol τ h12.1 h12.2).1.1.2.1

theorem Icc_sub_modDom {Dm : ℝ≥0∞} (hDm : 0 < Dm) {σ : ℝ} (hσ : σ ∈ modDom τ₁ Dm) :
    Icc τ₁ σ ⊆ modDom τ₁ Dm :=
  (modDom_ordConnected τ₁ Dm).out (self_mem_modDom hDm) hσ

/-- **Lemma U input `frame_input`** for `σ` in the modulation interval. -/
theorem frame_input_bsOfMod (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hσ : σ ∈ modDom τ₁ (durOf τ₁ τm)) :
    LemmaU.frame_input (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) σ := fun τ hτ =>
  frameLaw_bsOfMod hτm hsol τ (Icc_sub_modDom (durOf_pos hτm) hσ hτ)

/-- **Lemma U input `lamPos_input`** for `σ` in the modulation interval. -/
theorem lamPos_input_bsOfMod (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D I γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hσ : σ ∈ modDom τ₁ (durOf τ₁ τm)) :
    LemmaU.lamPos_input (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) σ := fun τ hτ =>
  lam_pos_bsOfMod hτm hsol τ (Icc_sub_modDom (durOf_pos hτm) hσ hτ)

/-- **G5: `P2cEnd` from the end clause of `modulation_bc`.** Premises beyond the `modulation_bc` output
(`hsol`, `hend`): a `ContSet` `𝔅` (`hC`) containing the path on the modulation interval (`hB`, OPEN: G5b/G1 —
the box never fails), `Tend = ↑Tmax` (`hT`, OPEN: G6, flow interval = maximal interval), and `0 ≤ t₀`. -/
theorem p2cEnd_bsOfMod {t₀ : ℝ} {Tend : EReal} {Tmax : ℝ≥0∞} {𝔅 : Set P4} {cbar αmax : ℝ}
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D (Iend t₀ Tend) γ θtip ∧ HasDerivWithinAt P (modField S D γ θtip (P τ)) (Ici τ₁) τ)
    (hend : ∀ (𝔅 : Set P4) (cbar αmax : ℝ), ContSet S D (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax →
      ∀ τr : ℝ, τm = (τr : EReal) → (∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅) →
        Tend ≠ ⊤ ∧ Tendsto (fun τ => ((P τ).1 : EReal)) (𝓝[<] τr) (𝓝 Tend))
    (hC : ContSet S D (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax)
    (hB : ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), P τ ∈ 𝔅) (hT : Tend = (Tmax : EReal)) (ht₀ : 0 ≤ t₀) :
    P2cEnd τ₁ (durOf τ₁ τm) (tOf (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend)) Tmax := by
  intro hD
  obtain ⟨τr, hlt, hr, hdur, hdom⟩ := exists_coe_of_durOf_ne_top hτm hD
  have hB' : ∀ τ ∈ Ico τ₁ τr, P τ ∈ 𝔅 := fun τ hτ => hB τ (hdom ▸ hτ)
  obtain ⟨-, hlim⟩ := hend 𝔅 cbar αmax hC τr hr hB'
  rw [hdur]
  refine physEnd_eq_of_tendsto hlt ?_ ?_
  · rw [← hT]
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with τ hτ
    rw [tOf_bsOfMod hτ.1.le]
  · intro τ hτ
    rw [← hdur] at hτ
    have h12 := (mem_modDom_durOf hτm τ).1 hτ
    have hI : (P τ).1 ∈ Iend t₀ Tend := (hsol τ h12.1 h12.2).1.1.1
    rw [hT] at hI
    rw [tOf_bsOfMod h12.1]
    exact ((mem_Iend_coe_ennreal_iff ht₀).1 hI).2

end main

/-! ### Packaged: directly from the premises of `modulation_bc` -/

/-- **G4a + G5 from `modulation_bc`.** For any chart data `u, θ, h, ϑ, ϑ₁, θend`, the modulation path gives
bootstrap data `B` with `B.τ₁ = τ₁`, `B.P τ₁ = P₁`, FrameLaw, `λ > 0` and `tOf B = t ∘ P` on
`J = modDom τ₁ (durOf τ₁ τm)`, and `P2cEnd` for every `ContSet` containing the path with `Tend = ↑Tmax`. -/
theorem exists_bsOfMod (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (P₁ : P4) (hP₁ : P₁ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip)
    (hc : ∀ j : Fin 3, cMod S D.toSlowData γ θtip j P₁ = 0)
    (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) :
    ∃ (τm : EReal) (P : ℝ → P4), (τ₁ : EReal) < τm ∧ P τ₁ = P₁ ∧
      (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ₁ = toFP P₁ ∧
      (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
        FrameLaw (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ ∧
        0 < (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam τ ∧
        tOf (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ = (P τ).1 ∧
        P τ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip) ∧
      ∀ (𝔅 : Set P4) (cbar αmax : ℝ) (Tmax : ℝ≥0∞),
        ContSet S D.toSlowData (Iend t₀ Tend) γ θtip t₀ Tend 𝔅 cbar αmax →
        (∀ τ ∈ modDom τ₁ (durOf τ₁ τm), P τ ∈ 𝔅) → Tend = (Tmax : EReal) → 0 ≤ t₀ →
        P2cEnd τ₁ (durOf τ₁ τm) (tOf (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend)) Tmax := by
  obtain ⟨τm, P, hlt, hP1, hsol, hend⟩ := modulation_bc S D t₀ Tend γ θtip hγ hsym htip τ₁ P₁ hP₁ hc
  have hsol' : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData (Iend t₀ Tend) γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ :=
    fun τ h1 h2 => ⟨(hsol τ h1 h2).1, (hsol τ h1 h2).2.1⟩
  refine ⟨τm, P, hlt, hP1, by rw [bsOfMod_P_τ₁, hP1], fun τ hτ => ?_,
    fun 𝔅 cbar αmax Tmax hC hB hT ht₀ => p2cEnd_bsOfMod hlt hsol' hend hC hB hT ht₀⟩
  have h12 := (mem_modDom_durOf hlt τ).1 hτ
  exact ⟨frameLaw_bsOfMod hlt hsol' τ hτ, lam_pos_bsOfMod hlt hsol' τ hτ, tOf_bsOfMod h12.1,
    (hsol' τ h12.1 h12.2).1⟩

/-- info: 'CWFlow.Hairclip.Glue.hasDerivAt_extPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_extPath

/-- info: 'CWFlow.Hairclip.Glue.frameLaw_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frameLaw_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.frame_input_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_input_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.lamPos_input_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lamPos_input_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.p2cEnd_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p2cEnd_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.exists_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_bsOfMod

end CWFlow.Hairclip.Glue
