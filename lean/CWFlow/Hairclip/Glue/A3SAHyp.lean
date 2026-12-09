import CWFlow.Hairclip.Glue.A3Base
import CWFlow.Hairclip.Glue.A3Slope
import CWFlow.Hairclip.Sonnet.RampBoxProof
import CWFlow.Hairclip.SAD1.LevelAt
import CWFlow.Hairclip.SAProof.LeafR

/-!
# A3 (`SAHypT`): the hypotheses of Proposition A:prop:level for `bsCanon` under `BS(σ)`, modulo the named gaps

Track A3 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.5 (A5). Every `σ ≥ τ₁` with `σ < τ_mod`, including `σ = τ₁` (rule R1).

Produced here (on top of `Glue/A3Base.lean`, `Glue/A3Slope.lean`):
* `box_ramp` (`boxRamp_bsCanon`): Theorem (d) `SA_rampBoxT_holds` with the one-time chart and the ramp sups
  `TipRay.rampSups_of_Lam` at the smooth representative;
* `box_core` (`boxCore_bsCanon`): members B2′ `f0`, `f1`, `s0` and Lemma A:lem:z1 (`SA_coreSobolev_holds` with the
  B2′ energy member `E^A ≤ 2Ê`, `S^v_1(2Ê) ≤ 0.1466 ≤ 0.52`);
* `slope`: `slopeSA_bsOfMod`;
* `sigmaTip`, `tip`: from `TipEncl`.

**Explicit premises (the gaps, not produced in Lean):**
* `hseg`  = `SAHypT.box_seg` (`[60, 350]`; zones I/II are reduced to members in `Glue/A3Seg.lean`, the rest is
  zone III = D5a, cylinder → ray conversion of B4);
* `hout`  = `SAHypT.box_out` (`[350, 700]`, zone III = D5a);
* `houter` = `SAHypT.outer` (Lemma N, `outerL2 ≤ N2`);
* `hjwI`, `hjw` = `SAHypT.hjw_int`, `SAHypT.hjw` (H-J-W window integrals; track TAKEOVER/HJW_L);
* `hDPC : DProfFactsC (−σ_tip) D` — a fixed-number fact about `D` (and `σ_tip`), certified by
  `step4/p2/v33/b0_dprof.py` over the whole tip ball; **not derivable** from `DProfFacts D` (the yShift reading):
  `dProfC` at the shift `c` differs from `dProf` by `ψ̂₃′, ĥ₂′` at `y + c` vs `y + yShift`, and the `k = 3` row would
  need `ψ̂₃⁽⁵⁾`, `ĥ₂⁽⁵⁾`, which `SlowData` does not provide (only `C⁴`); and the `d` literals have no room. So it
  is one more outer certificate premise (LU_SCOPE §6, "decide in A5").

No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/A3/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.A3

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`SAReg`** for `bsCanon` under `BS(σ)`, every `σ ≥ τ₁`. -/
theorem saReg_bsCanon (hN : Hairclip.Num.TipS S) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (htip : SigmaTipBox S) {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    SA.D1.SAReg (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ :=
  ⟨hle, smoothSA_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS,
    alphaSmooth_bsCanon hτm hsol hγ hsym htip hle hσ hBS⟩

include hτm hsol in
/-- **`SAHypT.box_ramp`** for `bsCanon`, every `σ ≥ τ₁` (Theorem (d), `SA_rampBoxT_holds`). -/
theorem boxRamp_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ, ∀ y ∈ Icc (14 : ℝ) 28,
      SA.BoxAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (1 / 20) (52 / 100) (1 / 50) (52 / 100) τ y := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  intro τ hτ y hy
  obtain ⟨ub, -, heqU, hr, -⟩ := hrepU_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ.1 (hsol_window (D := D) hτm hsol hσ τ hτ).1 (hBS τ hτ).1.1
  have hL := lamPeak_bsCanon hLP hBS τ hτ
  have hsm := smoothSA_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS
  have hC2 : ContDiffOn ℝ 2 (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    ((hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨hτ, hs⟩)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hsups := TipRay.rampSups_of_Lam hW hTE heqU hr (TipRay.lam_rep_le hTE heqU hL)
  have hb := SA.D1.SA_rampBoxT_holds S D.toSlowData B τ hC2 (ymax_win hτm hsol hσ hBS hτ)
    (alphaLe_bsCanon hAB hBS τ hτ) hDPC (chart_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hLP hAB hσ hBS τ hτ)
    hsups y hy
  exact ⟨hb.1.le, hb.2.1.le, hb.2.2.1.le, hb.2.2.2.le⟩

/-- **`SAHypT.box_core`** for any data with `SAReg` and `BS(σ)` (members B2′ `f0`, `f1`, `s0` and Lemma
A:lem:z1 from the B2′ energy member: `|z^A_1| ≤ S^v_1(2Ê) ≤ 0.1466`). The constants: `K.Eh ≤ Ê^disp` (re-tune). -/
theorem boxCore_of_BS {Ds : SlowData} {γ' : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {σ : ℝ}
    (hKE : ∀ j : Fin 3, K.Eh j ≤ SA.EhdispR j) (hSR : SA.D1.SAReg B σ)
    (hBS : Step3.BS S Ds γ' θ₀ B K σ) :
    ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (28 : ℝ) 60, SA.BoxAt B (11 / 100) (52 / 100) (1 / 50) (52 / 100) τ y := by
  intro τ hτ y hy
  have hB2 : MemB2 Ds B K τ := (hBS τ hτ).2.1.2.2.1
  have hc := SA.SA_coreSobolev_holds (B.vA τ) (fun j => SA.EA B j τ) (SA.D1.core_contDiffOnR hSR hτ)
    (fun j => SA.D1.core_energy_leR hSR hτ j) y hy
  have hE : ∀ j : Fin 3, SA.EA B j τ ≤ (fun j : Fin 3 => 2 * SA.EhdispR j) j := fun j => by
    have h1 : energyA (B.vA τ) j ≤ 2 * K.Eh j := hB2.energy j j.2
    have h2 := hKE j
    show energyA (B.vA τ) j ≤ 2 * SA.EhdispR j
    linarith
  have h1 := hc.2.trans (SA.D1.S1core_mono (fun j => energyA_nonneg _ _) hE)
  have h2 := SA.S1_2EhdispR_le
  refine ⟨(hB2.f0 y hy).trans (by norm_num), (hB2.f1 y hy).trans (by norm_num), ?_, ?_⟩
  · have := hB2.s0 y hy y hy
    have := abs_nonneg (dProf Ds (B.alpha τ) y)
    linarith
  · linarith

include hτm hsol in
/-- **`SAHypT` for `bsCanon` under `BS(σ)`**, every `σ ∈ [τ₁, τ_mod)`, given the five gap fields (`box_seg`,
`box_out`, `outer`, `hjw_int`, `hjw`, as explicit premises in exactly the `SAHypT` form) and the outer certificate
premise `DProfFactsC (−σ_tip) D`. All other fields are produced. -/
theorem saHypT_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, K.Eh j ≤ SA.EhdispR j)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {N2 : Fin 3 → ℝ}
    (hseg : ∀ τ ∈ Icc τ₁ σ, ∀ y ∈ Icc (60 : ℝ) 350,
      SA.BoxAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y)
    (hout : ∀ τ ∈ Icc τ₁ σ, ∀ y ∈ Icc (350 : ℝ) 700,
      SA.BoxAt (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (1 / 2) 1 (331 / 500) (1166 / 1000) τ y)
    (houter : ∀ τ ∈ Icc τ₁ σ, ∀ k : Fin 3,
      SA.outerL2 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).vA τ) k ≤ N2 k)
    (hjwI : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ),
      IntervalIntegrable (fun τ => VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) m)
        MeasureTheory.volume τ₁ σ)
    (hjw : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window τ₁ σ τa T →
      ∫ τ in τa..τa + T, VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) m ≤
        SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T) :
    SA.D1.SAHypT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ N2 := by
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  have hSR := saReg_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS
  exact
    { le := hle
      smooth := hSR.smooth
      u_smooth := uSmooth_bsCanon hτm hsol hγ hsym htip hle hσ hBS
      alpha_smooth := hSR.alpha_smooth
      alpha_le := alphaLe_bsCanon hAB hBS
      alpha_mod := alphaMod_bsCanon hτm hsol hγ hsym htip hW hE02 hSpec hMH hP H hLP hAB hσ hBS
      ab := ab_bsCanon hτm hsol hγ hsym htip hW hE02 hSpec hMH hP H hLP hAB hσ hBS
      slope := slopeSA_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P (hsol_window (D := D) hτm hsol hσ)
        (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
      box_ramp := boxRamp_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hDPC hLP hAB hle hσ hBS
      box_core := boxCore_of_BS hKE hSR hBS
      box_seg := hseg
      box_out := hout
      outer := houter
      hjw_int := hjwI
      hjw := hjw
      sigmaTip := by linarith [htip.2]
      lam_peak := lamPeak_bsCanon hLP hBS
      interp := interp_bsCanon hτm hsol hγ hsym htip hW hσ hBS
      chart := chart_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hLP hAB hσ hBS
      dprof := hDPC
      tip := hTE }

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.A3.saReg_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saReg_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.boxRamp_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boxRamp_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.boxCore_of_BS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boxCore_of_BS

/-- info: 'CWFlow.Hairclip.Glue.A3.saHypT_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saHypT_bsCanon

end CWFlow.Hairclip.Glue.A3
