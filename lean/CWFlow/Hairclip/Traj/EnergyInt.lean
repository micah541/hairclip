import CWFlow.Hairclip.Traj.EnergyRate
import CWFlow.Hairclip.Traj.BeBoxInduction
import CWFlow.Hairclip.Flux3.Traj

/-!
# Traj (iv′): the integration step `lamRate_le` ⇒ `TrajHyp.energy` (TAKEOVER wave 2B; R_W1D §2.2 last paragraph)

* `energy_of_rate` (generic): if `Λ` has, at every `τ ∈ [τ₁, σ]`, a derivative within `[τ₁, σ]` bounded by `2G(τ)`
  and `G` is interval integrable on `[τ₁, σ]`, then `Λ(t) − Λ(t₀) ≤ 2∫_{t₀}^{t} G` for `τ₁ ≤ t₀ ≤ t ≤ σ`
  (FTC inequality, Mathlib `sub_le_integral_of_hasDeriv_right_of_le`; interior points: the derivative within `Icc` is a
  two-sided derivative).
* `flux_pt_le` (pointwise): from `FluxTraj` (`k0_le`, `abs_k2_le_split_traj`) and `Flux2Arith`'s last conjunct,
  `μ(K₀^OR + ε_I K₂^OR) ≤ μ(FLUX0 + ε_I FLUX2) − s + μ ε_I φ₂`; with `μ(FLUX0 + ε_I FLUX2) ≤ F₀ + δ` this is
  `≤ F₀ − (s − δ) + φ`.
* `energy_window` (bsCanon): on a window `[τ₁, σ]`, `τ₁ < σ`, with the U-1 chart `(W, uC)`, `MemOthers ∧ Jet810 ∧ Be0`
  on the window, `FluxTraj` for the slice, `Flux2Arith FC`, `μ(FLUX0 + ε_I FLUX2) ≤ T.F0 + δ`, and the integrability of
  `totS` (`TrajCont.G_int_wSl`) and of `φ` (`Flux3.trajHyp_flux_fields_traj`): the field `TrajHyp.energy` for
  `trajOf S D B φ`, `φ τ = μ ε_I φ₂(wSl τ)`, slack `s′ = FC.s − δ`, at the verifier RHS `Cells.totS`.

No sorry/admit/axiom/native_decide; no new fixed-number fact.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **FTC inequality from a pointwise right-derivative bound** (within the closed window). -/
theorem energy_of_rate {Λ G : ℝ → ℝ} {τ₁ σ : ℝ}
    (hd : ∀ τ ∈ Icc τ₁ σ, ∃ L' : ℝ, HasDerivWithinAt Λ L' (Icc τ₁ σ) τ ∧ L' ≤ 2 * G τ)
    (hG : IntervalIntegrable G volume τ₁ σ) :
    ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ σ → Λ t - Λ t₀ ≤ 2 * ∫ u in t₀..t, G u := by
  intro t₀ t h0 h01 h1
  choose! g' hg' hle using hd
  have hcont : ContinuousOn Λ (Icc τ₁ σ) := fun x hx => (hg' x hx).continuousWithinAt
  have hsub : Icc t₀ t ⊆ Icc τ₁ σ := Icc_subset_Icc h0 h1
  have hGi : IntervalIntegrable G volume t₀ t :=
    hG.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le (h0.trans (h01.trans h1))]; exact hsub)
  have hGon : IntegrableOn (fun u => 2 * G u) (Icc t₀ t) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h01).1 hGi).const_mul 2
  have hmain := sub_le_integral_of_hasDeriv_right_of_le (g := Λ) (g' := g') (φ := fun u => 2 * G u) h01
    (hcont.mono hsub)
    (fun x hx => by
      have hxI : x ∈ Icc τ₁ σ := hsub (Ioo_subset_Icc_self hx)
      have hx1 : τ₁ < x := lt_of_le_of_lt h0 hx.1
      have hx2 : x < σ := lt_of_lt_of_le hx.2 h1
      exact ((hg' x hxI).hasDerivAt (Icc_mem_nhds hx1 hx2)).hasDerivWithinAt)
    hGon
    (fun x hx => hle x (hsub (Ioo_subset_Icc_self hx)))
  rw [intervalIntegral.integral_const_mul] at hmain
  exact hmain

/-- **Pointwise flux bound** from `FluxTraj` and `Flux2Arith`:
`μ(K₀^OR + ε_I K₂^OR) ≤ μ(FLUX0 + ε_I FLUX2) − s + μ ε_I φ₂`. -/
theorem flux_pt_le {S : Shrinker} {D : SlowData} {FC : Flux2.Flux2Consts} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hF : Flux3.FluxTraj S D FC τ₁ τ' α a b w) (hA : Flux2.Flux2Arith FC)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    muL * (EIS.K0OR S D (α τ) (a τ) (b τ) (w τ) + epsI * EIS.K2OR S D (α τ) (a τ) (b τ) (w τ)) ≤
      muL * (EIS.eiC.FLUX0 + epsI * EIS.eiC.FLUX2) - FC.s + muL * epsI * U1P.phi2 FC.toPhi2C (w τ) := by
  have hs := hA.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmu : (0 : ℝ) ≤ muL := by norm_num [muL]
  have heps : (0 : ℝ) ≤ epsI := by norm_num [epsI]
  have hk0 := mul_le_mul_of_nonneg_left (hF.k0_le τ hτ) hmu
  have hk2 := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (Flux3.abs_k2_le_split_traj hF hA hτ)) (mul_nonneg hmu heps)
  have e : muL * (EIS.K0OR S D (α τ) (a τ) (b τ) (w τ) + epsI * EIS.K2OR S D (α τ) (a τ) (b τ) (w τ)) =
      muL * EIS.K0OR S D (α τ) (a τ) (b τ) (w τ) + muL * epsI * EIS.K2OR S D (α τ) (a τ) (b τ) (w τ) := by ring
  rw [e]
  linarith

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`TrajHyp.energy` on a window** for `bsCanon` (slice of the window chart `uC`). Premises: those of
`lamRate_le` (with `MemOthers ∧ Jet810 ∧ Be0` on the whole window), `FluxTraj` and `Flux2Arith` for `FC`, the
forcing comparison `μ(FLUX0 + ε_I FLUX2) ≤ T.F0 + δ`, and the integrability of the two integrands. Slack
`s′ = FC.s − δ`, flux remainder `φ τ = μ ε_I φ₂(wSl τ)`. -/
theorem energy_window (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hNT : NumEIT S D.toSlowData (BU1 S) eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C) {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hlt : τ₁ < σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts}
    (hwin : ∀ τ ∈ Icc τ₁ σ,
      Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ ∧
        Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) ∧
        Be0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    {FC : Flux2.Flux2Consts} (hA : Flux2.Flux2Arith FC)
    (hF : Flux3.FluxTraj S D.toSlowData FC τ₁ σ (fun τ => (P τ).2.2.2)
      (fun τ => AMod S D.toSlowData γ θtip (P τ) 0) (fun τ => -(AMod S D.toSlowData γ θtip (P τ) 1))
      (fun τ => U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))
    {T : Cells.Table} {δ : ℝ} (hF0 : muL * (EIS.eiC.FLUX0 + epsI * EIS.eiC.FLUX2) ≤ (T.F0 : ℝ) + δ)
    (hGi : IntervalIntegrable (fun τ => Cells.totS |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ|
      (Cells.stateOf (EIS.normsOf S ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))))
      volume τ₁ σ)
    (hφi : IntervalIntegrable
      (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)) volume τ₁ σ) :
    ∀ t₀ t : ℝ, τ₁ ≤ t₀ → t₀ ≤ t → t ≤ σ →
      (Cells.trajOf S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))).Λ t -
        (Cells.trajOf S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))).Λ t₀ ≤
      2 * ∫ v in t₀..t,
        (Cells.totS
            |(Cells.trajOf S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
              (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))).al v|
            ((Cells.trajOf S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
              (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))).x v)
          + (T.F0 : ℝ) - (FC.s - δ) +
          (Cells.trajOf S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
            (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ))).φ v) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  set φ : ℝ → ℝ := fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)
    with hφdef
  set G : ℝ → ℝ := fun v => Cells.totS |B.alpha v| (Cells.stateOf (EIS.normsOf S (B.w D.toSlowData v)))
    + (T.F0 : ℝ) - (FC.s - δ) + φ v with hGdef
  have hGint : IntervalIntegrable G volume τ₁ σ :=
    ((hGi.add intervalIntegrable_const).sub intervalIntegrable_const).add hφi
  have hd : ∀ τ ∈ Icc τ₁ σ, ∃ L' : ℝ,
      HasDerivWithinAt (fun s => LamOf S D.toSlowData (B.alpha s) (B.uAt s)) L' (Icc τ₁ σ) τ ∧ L' ≤ 2 * G τ := by
    intro τ hτ
    obtain ⟨hM, hj, hbe⟩ := hwin τ hτ
    obtain ⟨L', hder, hL'⟩ := lamRate_le hγ hsym htip hτm hsol hNE hNT hE02 hSpec hMH hP H hlt hσ hU hu hα hτ hM
      hj hbe
    refine ⟨L', hder, hL'.trans ?_⟩
    have hpt := flux_pt_le hF hA hτ
    simp only [G, φ]
    linarith
  exact energy_of_rate hd hGint

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.energy_of_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_of_rate

/-- info: 'CWFlow.Hairclip.Traj.flux_pt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux_pt_le

/-- info: 'CWFlow.Hairclip.Traj.energy_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_window

end CWFlow.Hairclip.Traj
