import CWFlow.Hairclip.Traj.EnergyInt
import CWFlow.Hairclip.Traj.TrajCont
import CWFlow.Hairclip.Traj.AlphaODE
import CWFlow.Hairclip.Traj.TrajInit
import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.U1P.U1C

/-!
# Traj: `TrajCanon` — `TrajObligationJB` for `bsCanon` from the flux interface (TAKEOVER wave 2B; R_W1D §4.1–4.2)

* `FluxObligation` (new def, R_W1D §4.1 verbatim): on every window `[τ₁, σ]`, `τ₁ < σ < τ_mod`, with
  `MemOthers ∧ Jet810 ∧ Be0`, the per-trajectory flux data `Flux3.FluxTraj` hold for the slice of **every** U-1
  chart `(W, uC)` of the window identified with `B`. OPEN (units F3–F7, the sharp shell chart A6).
* `trajObligationJB_bsCanon`: `FluxObligation → TrajObligationJB` at the table `A15`, verifier RHS `Cells.totS`,
  any `K₀`. Witnesses for `σ > τ₁`: `φ τ = μ ε_I φ₂(wSl … uC τ)` (window chart from `pathChart_bsCanon`),
  `s′ = hairFlux.s − 1.32·10⁻³³`, `C′ = hairFlux.Cp`, `S′ = hairFlux.Sp`; `σ = τ₁`: `exists_trajHyp_τ₁_A15`.
  Field map (R_W1D §4.2): `lyap_eq`, `x_nonneg` (`lyap_stateOf`, `stateOf_nonneg`); `Λ_cont`, `al_cont`, `G_int`
  (`TrajCont`); flux fields (`Flux3.trajHyp_flux_fields_traj` with `Flux2.flux2Standing_of_U1c`: `U1P.U1c_holds`,
  `EIBox` from `stateBoxes_of_mem`, `|a|, |b| ≤ 10⁻⁶` from `MemF2`); `s_pos`, `Sp_le` (`hairFlux_sPrime_pos`,
  `hairFlux_Sp_le_sPrime`); `energy` (`energy_window`: `lamRate_le`, `FluxTraj`, `muFLUX_le_F0`, FTC);
  `alpha_ode` (`alphaODE_wSl`); `init_L`, `init_al` (`init_bsCanon`).
* `trajObligation_bsCanon_of_flux`: `FluxObligation → improve_statement → Cells.TrajObligation` (the R_W1D §3.1
  composition with `hJ := Cells.totS_jointScaling`).

No sorry/admit/axiom/native_decide; no new fixed-number fact.
-/

open Set Filter Topology MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- Interface to the flux producer (DESIGN1 D3; R_W1D §4.1): on every window with the members other than B1(a,b),
`Jet810` and `Be0`, the flux data hold for the slice of every U-1 chart of the window. OPEN until F3–F7. -/
def FluxObligation (S : Shrinker) (D : SlowData6) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (P : ℝ → P4) (B : BSData)
    (K : BSConsts) (τmod : WithTop ℝ) (FC : Flux2.Flux2Consts) : Prop :=
  ∀ σ : ℝ, τ₁ < σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc τ₁ σ, Cells.MemOthers S D.toSlowData γ θtip B K τ ∧ Jet810 (B.w D.toSlowData τ) ∧
      Be0 (B.w D.toSlowData τ)) →
    ∀ (W : Set (ℝ × ℝ)) (uC : ℝ × ℝ → ℝ),
      U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
        (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
        (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC →
      (∀ p ∈ U1.rect τ₁ σ, B.u p = uC p) →
      Flux3.FluxTraj S D.toSlowData FC τ₁ σ (fun τ => (P τ).2.2.2)
        (fun τ => AMod S D.toSlowData γ θtip (P τ) 0) (fun τ => -(AMod S D.toSlowData γ θtip (P τ) 1))
        (fun τ => U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ)

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`TrajObligationJB` for `bsCanon`** at the table `A15`, the verifier RHS `Cells.totS`, any `K₀`.
Slack `s′ = hairFlux.s − 1.32e-33`, `C′ = hairFlux.Cp`, `S′ = hairFlux.Sp`,
`φ τ = muL * epsI * U1P.phi2 hairFlux.toPhi2C (wSl … uC τ)` (window chart `uC`); `σ = τ₁` by `trajHyp_τ₁`. -/
theorem trajObligationJB_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hNT : NumEIT S D.toSlowData (BU1 S) eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C) {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K₀ : BSConsts}
    (hFl : FluxObligation S D γ θtip τ₁ P (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) hairFlux) :
    TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  intro σ h1σ hσ hwin
  have h1σ' : τ₁ ≤ σ := h1σ
  rcases h1σ'.eq_or_lt with heq | hlt
  · subst heq
    exact exists_trajHyp_τ₁_A15 htip hP H Cells.totS
  have hwin' : ∀ τ ∈ Icc τ₁ σ,
      Cells.MemOthers S D.toSlowData γ θtip B (Cells.bsConsts Cells.A15.table τ₁ K₀) τ ∧
        Jet810 (B.w D.toSlowData τ) ∧ Be0 (B.w D.toSlowData τ) := hwin
  have hGS : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip B τ := fun τ hτ => (hwin' τ hτ).1.1.1
  obtain ⟨W, uC, hU, hu, hα, hab⟩ := pathChart_bsCanon hγ hsym htip hτm hsol hlt hσ hGS
  -- the flux data and the standing hypotheses on the window
  have hF := hFl σ hlt hσ hwin' W uC hU hu
  have hc : U1P.U1cConcl D.toSlowData (fun τ => (P τ).2.2.2) τ₁ σ uC :=
    U1P.U1c_holds S D.toSlowData5 γ θtip _ _ _ _ _ _ _ τ₁ σ W uC hlt hU
  have hbox : ∀ τ ∈ Icc τ₁ σ,
      EIS.EIBox S ((P τ).2.2.2) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
    intro τ hτ
    have hSB := stateBoxes_of_mem htip.1 htip.2 (hwin' τ hτ).1 (hwin' τ hτ).2.1 (eiReg_of_U1ConclX hU hτ)
      (wSl_eqOn hu hα hτ)
    rw [hα τ hτ] at hSB
    exact hSB.1
  have hab' : ∀ τ ∈ Icc τ₁ σ, |AMod S D.toSlowData γ θtip (P τ) 0| ≤ 1e-6 ∧
      |-(AMod S D.toSlowData γ θtip (P τ) 1)| ≤ 1e-6 := by
    intro τ hτ
    have hF2 : MemF2 B τ := (hwin' τ hτ).1.2.1.2.1
    obtain ⟨ea, eb⟩ := hab τ hτ
    have h1 : |B.a τ| ≤ 1e-6 := hF2.1
    have h2 : |B.b τ| ≤ 1e-6 := hF2.2
    rw [ea] at h1; rw [eb] at h2
    exact ⟨h1, by rw [abs_neg]; exact h2⟩
  have hs : Flux2.Flux2Standing S D.toSlowData τ₁ σ (fun τ => (P τ).2.2.2)
      (fun τ => AMod S D.toSlowData γ θtip (P τ) 0) (fun τ => -(AMod S D.toSlowData γ θtip (P τ) 1))
      (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC) :=
    Flux2.flux2Standing_of_U1c hlt.le hc hbox hab'
  obtain ⟨hφnn, hφi, hφwin, -, -, hCpnn, hCple⟩ := Flux3.trajHyp_flux_fields_traj hF hairFlux_arith hs
  -- continuity and integrability (TrajCont)
  obtain ⟨hΛc, hαc⟩ := Lam_al_cont (B := B) hU htip hu hα
  have hGi := G_int_wSl (B := B) hU htip hu hα hlt.le
  -- energy
  have hE := energy_window hγ hsym htip hτm hsol hNE hNT hE02 hSpec hMH hP H hlt hσ hU hu hα hwin'
    hairFlux_arith hF (T := Cells.A15.table) (δ := 1.32e-33) muFLUX_le_F0 hGi hφi
  -- the α-equation
  have hAO := alphaODE_wSl hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hσ hU hu hα
    (fun τ hτ => ⟨(hwin' τ hτ).1, (hwin' τ hτ).2.1⟩)
  obtain ⟨hL1, hal1⟩ := init_bsCanon hP H
  refine ⟨fun τ => muL * epsI * U1P.phi2 hairFlux.toPhi2C (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ),
    hairFlux.s - 1.32e-33, hairFlux.Cp, hairFlux.Sp, ?_⟩
  exact
    { le := hlt.le
      lyap_eq := fun τ _ => Cells.lyap_stateOf S (by linarith [htip.2]) (B.w D.toSlowData τ)
      x_nonneg := fun τ _ => Cells.stateOf_nonneg S (B.w D.toSlowData τ)
      Λ_cont := hΛc
      al_cont := hαc
      G_int := hGi
      φ_nonneg := hφnn
      φ_int := hφi
      flux_win := hφwin
      s_pos := hairFlux_sPrime_pos
      Sp_le := hairFlux_Sp_le_sPrime
      Cp_nonneg := hCpnn
      Cp_le := hairFlux_twoC.1
      energy := hE
      alpha_ode := hAO
      init_L := hL1
      init_al := hal1 }

/-- **`TrajObligation` for `bsCanon`** from the flux interface and `improve` (BeBox + jet inductions). -/
theorem trajObligation_bsCanon_of_flux (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hNT : NumEIT S D.toSlowData (BU1 S) eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C) {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    (hC : Cells.CellsCert Cells.totS Cells.A15.table)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K₀ : BSConsts}
    (hFl : FluxObligation S D γ θtip τ₁ P (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm) hairFlux)
    (hIm : improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ K₀) (toWithTop τm)) :
    Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) Cells.A15.table Cells.totS :=
  trajObligation_bsCanon_of_jet hγ hsym htip hNE hτm hsol Cells.tableCheck_A15 hC Cells.totS_jointScaling
    lbarPeak_A15 (hinitJet_bsCanon hP H)
    (trajObligationJ_bsCanon_of_be hγ hsym htip hN hR hCo hτm hsol Cells.tableCheck_A15 hC Cells.totS_jointScaling
      (exists_trajHyp_τ₁_A15 htip hP H Cells.totS) hIm
      (trajObligationJB_bsCanon hγ hsym htip hτm hsol hNE hNT hE02 hSpec hMH hP H hFl))

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.trajObligationJB_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajObligationJB_bsCanon

/-- info: 'CWFlow.Hairclip.Traj.trajObligation_bsCanon_of_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajObligation_bsCanon_of_flux

end CWFlow.Hairclip.Traj
