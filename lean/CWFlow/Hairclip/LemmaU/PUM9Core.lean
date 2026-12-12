import CWFlow.Hairclip.LemmaU.PUBase
import CWFlow.Hairclip.LemmaU.PUReg
import CWFlow.Hairclip.LemmaU.PUCubic
import CWFlow.Hairclip.LemmaU.PUInner
import CWFlow.Hairclip.LemmaU.PUGlue1
import CWFlow.Hairclip.LemmaU.PUOuterCoef
import CWFlow.Hairclip.LemmaU.PUOuterPt
import CWFlow.Hairclip.LemmaU.PUOuterTime
import CWFlow.Hairclip.LemmaU.PUCoup
import CWFlow.Hairclip.LemmaU.PUTransport
import CWFlow.Hairclip.LemmaU.PUEnergyId
import CWFlow.Hairclip.LemmaU.PUBridge

/-!
# Lemma U, unit M9 (1/3): Prop. U at one centre from the proved fork units

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M9/`.

* `sdM`: the side record used everywhere (`Ed = EdPU`, `o = oPU`, `φ = phiPU`).
* `ConvProd U a`: the (uniform) argument list of the 19 cell theorems `ConvU.convSpec_c*` with cell left end `a`.
* `CellGood U a`: the per-cell facts besides the conversion: `U.P = puLit`, `Ê, C0, C1` of `hairK`, `UPos`,
  `Φ_j(a) ≤ U.c.Phi j`, and `ConvProd U a`.
* **`propU_cell`**: from `BS σ`, `UInputs`, the three certificate structures, `HairKEq`, the slope speed, a good cell
  with `a ≤ ρ/λ(τρ)`, the launch (`LaunchSpec`, persistence) and the cell's closed bound `centreB U j ≤ Bb j`:
  `𝔈^ρ_j(τ) ≤ Bb j` for every `τ ∈ [τρ, σ]`. All fork specs are produced from the proved units
  (M4a, M4b, M5, M6a, M6b, M7, M3, M8b) and assembled by `propU_of_specs`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.M9

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU NumUHair

/-- The side record of the assembly. -/
def sdM (B : BSData) (ρ cθ : ℝ) : USide := PUE.edSide puLit B ρ cθ (oPU B) (phiPU B ρ)

/-- The common argument list of the cell conversion theorems `ConvU.convSpec_c*` (left end `a`). -/
def ConvProd (U : UData) (a : ℝ) : Prop :=
  ∀ (B : BSData) (ρ τρ σ : ℝ), frame_input B σ → lamPos_input B σ → modAB_input B σ →
    alphaMod_input B σ → smooth_input B σ → B.τ₁ ≤ τρ → 0 < ρ → a ≤ ρ / B.lam τρ →
    (∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j) →
    (∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T) →
    (∀ j < 3, ContinuousOn (dInfl B ρ j) (Icc τρ σ)) →
    (∀ k < 4, ContinuousOn (dRamp B ρ k) (Icc τρ σ)) →
    ContinuousOn (dRs B ρ) (Icc τρ σ) → NumUHair QHair → QLink QHair → ConvSpec U B ρ τρ σ

/-- The per-cell facts (besides the closed bound `centreB U j ≤ ·`). -/
structure CellGood (U : UData) (a : ℝ) : Prop where
  apos : 0 < a
  P : U.P = puLit
  Eh : U.Eh = Glue.hairK.Eh
  pos : UPos U
  phi : ∀ j < 3, PhiOf puLit a j ≤ U.c.Phi j
  conv : ConvProd U a

section core

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {σ : ℝ}

theorem ioo_icc {τρ t : ℝ} (hτρ : B.τ₁ ≤ τρ) (ht : t ∈ Ioo τρ σ) : t ∈ Icc B.τ₁ σ :=
  ⟨hτρ.trans ht.1.le, ht.2.le⟩

theorem icc_icc {τρ t : ℝ} (hτρ : B.τ₁ ≤ τρ) (ht : t ∈ Icc τρ σ) : t ∈ Icc B.τ₁ σ :=
  ⟨hτρ.trans ht.1, ht.2⟩

/-- A launched centre sits at `ρ ≥ 56λ(t)`. -/
theorem ge56_of {ρ t : ℝ} (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (ht : t ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ t ρ) : 56 * B.lam t ≤ ρ :=
  WJ.rho_ge56_of_launched hL
    ((lam_antitoneOn hF hpos hab).mono (Icc_subset_Icc le_rfl ht.2)) (lam_le_lam1 hF hpos hab ht)

/-- **Prop. U at one centre** (unit M9): the energy bound from a good cell. -/
theorem propU_cell (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) (hN : NumUHair QHair)
    (hQ : QLink QHair) (hO : QLinkOuter QoHair) (hK : HairKEq K) {cθ : ℝ} (hcθ : |cθ| ≤ 1)
    (hsl : SlopeOn B σ cθ) {U : UData} {a : ℝ} (hG : CellGood U a) {ρ τρ : ℝ} (hτρ : B.τ₁ ≤ τρ)
    (hσ : τρ ≤ σ) (hρ : 0 < ρ) (hyc : a ≤ ρ / B.lam τρ)
    (hL : ∀ t, τρ ≤ t → Launched B.lam1 B.lam B.τ₁ t ρ) (hLS : LaunchSpec U B ρ τρ) {Bb : ℕ → ℝ}
    (hb : ∀ j < 3, centreB U j ≤ Bb j) :
    ∀ τ ∈ Icc τρ σ, ∀ j < 3, energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bb j := by
  obtain ⟨h1, hα1, _hH2, _hH3, hpos, hF, hab, hαm, hsm, _hslope, hsa, hZ, _hRN⟩ := hIn
  have hIn' : UInputs B K σ := ⟨h1, hα1, _hH2, _hH3, hpos, hF, hab, hαm, hsm, _hslope, hsa, hZ, _hRN⟩
  have hl1 : 0 < B.lam1 := h1
  -- per-time facts
  have hLioo : ∀ t ∈ Ioo τρ σ, Launched B.lam1 B.lam B.τ₁ t ρ := fun t ht => hL t ht.1.le
  have hlI : ∀ t ∈ Icc τρ σ, 0 < B.lam t := fun t ht => hpos t (icc_icc hτρ ht)
  have hleI : ∀ t ∈ Icc τρ σ, B.lam t ≤ B.lam1 := fun t ht => lam_le_lam1 hF hpos hab (icc_icc hτρ ht)
  have h56 : 56 * B.lam τρ ≤ ρ := ge56_of hF hpos hab ⟨hτρ, hσ⟩ (hL τρ le_rfl)
  have hs56 : ∀ t ∈ Ioo τρ σ, Real.log 56 ≤ Real.log (ρ / B.lam t) := by
    intro t ht
    have hlt := hpos t (ioo_icc hτρ ht)
    have := ge56_of hF hpos hab (ioo_icc hτρ ht) (hLioo t ht)
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hlt).2 this)
  -- (A) data at the `hairK` constants
  obtain ⟨hKE, _hKB, hKC0, hKC1⟩ := hK
  have hEhK : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j := by
    intro t ht j hj; rw [← hKE j]; exact hsa.1 t ht j hj
  have hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T := by
    intro k hk τa T h0 hT he
    rw [← hKC0 k, ← hKC1 k]
    exact hsa.2 k (by omega) τa T h0 hT he
  -- regularity
  have hR : UReg B ρ τρ σ (sdM B ρ cθ) := Reg.uReg_of_inputs hpos hF hab hsm hsl hQ hO hτρ hσ hρ puLit
  -- conversion (cell)
  have hC : ConvSpec U B ρ τρ σ :=
    hG.conv B ρ τρ σ hF hpos hab hαm hsm hτρ hρ hyc hEhK hXA hR.infl_cont hR.ramp_cont hR.rs_cont hN hQ
  -- cubic
  have hdU : T_deltaU 2 ≤ U.P.dU 2 := by rw [hG.P]; exact hQ.deltaU_2
  have hEh2 : ∀ t ∈ Icc B.τ₁ σ, energyA (B.vA t) 2 ≤ U.Eh 2 := by
    intro t ht; rw [hG.Eh]; exact hEhK t ht 2 (by norm_num)
  have hS : CubicSpec U B ρ τρ σ :=
    Cubic.cubicSpec_of hQ hG.P hR hC (Cubic.cubicHyp_of_inputs hF hpos hab hαm hsm hτρ h56 hEh2 hdU)
  -- coupling
  have hCp : CoupSpec B ρ τρ σ := coupSpec_holds hl1 hlI hleI
  -- outer (time integral)
  have hOS : OuterSpec U τρ σ (sdM B ρ cθ) :=
    outerSpec_oPU (Reg.outerTimeHyp_of_uInputs hIn' hτρ hσ) hQ hO (fun _ _ => rfl) (by rw [hG.P])
  -- forcing (time integral)
  have hFS : ForcSpec U τρ σ (sdM B ρ cθ) :=
    forcSpec_of hF hpos hab hτρ hρ (fun _ _ => rfl) fun j hj =>
      (PhiOf_anti puLit j (puLit_cprime_nonneg hj) puLit_intW_nonneg puLit_exp06_nonneg hG.apos hyc).trans
        (hG.phi j hj)
  -- pointwise master inequality
  have hP : ∀ j < 3, PointSpec U B ρ τρ σ (sdM B ρ cθ) j := by
    intro j hj
    refine pointSpec_of_parts (Tm := puTerms puLit B ρ cθ)
      (PUE.energyIdSpec_EdSide puLit ρ cθ (oPU B) (phiPU B ρ) τρ j) ?_
      (baseSpec_of_inputs hBS hIn' hQ (uBoxBh_of_hairKEq ⟨hKE, _hKB, hKC0, hKC1⟩) hτρ hLioo hj)
      (OC.innerSpec_puTerms hj hQ hN hG.P puLit (by rw [hG.P]) (OC.innerHyps_of_inputs hBS hIn' hτρ hLioo) cθ)
      ?_ (forcPairSpec_of hQ hl1 hα1 hpos hF hab hsm hτρ hρ hcθ (fun _ _ => rfl) hj)
    · exact transportSpec_puTerms hj hl1 hρ hcθ (gam1_of_qlink hQ) (fun t ht => hF t (ioo_icc hτρ ht))
        (fun t ht => hpos t (ioo_icc hτρ ht)) (fun t ht => lam_le_lam1 hF hpos hab (ioo_icc hτρ ht)) hs56
        (fun t ht => hab t (ioo_icc hτρ ht))
        (fun t ht => vexp_contDiffOn hsm (ioo_icc hτρ ht) hl1 (hpos t (ioo_icc hτρ ht)))
    · refine outerPtSpec_puTerms hj hQ hO (fun _ _ => rfl) (fun t ht => ⟨?_, ?_⟩) puLit cθ
      · exact Reg.outerPtHyp_of_inputs hIn' hQ (ioo_icc hτρ ht) (hLioo t ht)
      · have htI := ioo_icc hτρ ht
        exact OC.outerCoefPt_of_box hj hl1 (hpos t htI) (lam_le_lam1 hF hpos hab htI) hρ hQ hN
          (OC.outerBox_of_inputs hl1 (hpos t htI) (lam_le_lam1 hF hpos hab htI) hα1 hsm hZ htI)
  -- assembly
  have hlev := propU_of_specs hG.pos hR hP hC hS hCp hOS hFS hLS
  intro τ hτ j hj
  exact energyU_le_of_propULevel hR hj hτ (hlev τ hτ j hj) (hb j hj)

end core

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.M9.propU_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propU_cell

end CWFlow.Hairclip.Step3.LemmaU.PU.M9
