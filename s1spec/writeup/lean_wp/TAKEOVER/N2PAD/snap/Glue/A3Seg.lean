import CWFlow.Hairclip.Glue.A3Improve
import CWFlow.Hairclip.LemmaU.Profile

/-!
# A3 (seg): `SAHypT.box_seg` on zones I/II from the members; only the zone-III part stays open

`SAHypT.box_seg` asks for `|f| ≤ 0.15`, `|y f_y| ≤ 0.52`, `|v_A| ≤ 0.161`, `|z^A_1| ≤ 0.61` on `y ∈ [60, 350]`.
Where `λ(τ) y < r_χ λ₁` (zones I/II) this follows from member B3U(b,c) (`|f| ≤ 0.15`, `|y f_y| ≤ 0.52`,
`|v| ≤ 0.16`), Lemma dU (`|v_A − v| = |δU| ≤ 1.46343·10⁻⁸ y^p`, `LemmaU.lemma_dU_num`, `k = 0`) and
`z^A_1 = y f_y − p U(α, y)` (`fD_eq_vA`), with `y^p ≤ 350 · 1.202` (`rpow_pExp_le`, `1.202³² ≥ 350`); gate
`A3/gate/seg_gate.py` (`Z1` ratio 0.9908, `Z0` 0.9938). Where `λ(τ) y ≥ r_χ λ₁` (zone III, `y ≥ 253` and only while
`λ(τ) > 253λ₁/350`) the box is the D5a conversion of B4: premise `hZ3`.

* `boxSeg_of_members` (generic data), `boxSeg_bsCanon` (`bsCanon`, the four Lemma dU inputs produced);
* `SAGapsZ3`: the gap bundle with `box_seg` replaced by its zone-III part; `improve_b2_bsCanon_Z3`: `.b2E`,
  `.b2core` of `improve` modulo `SAGapsZ3`.

No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/A3/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.A3

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

/-- **`box_seg` from the members on zones I/II** (any data), given Lemma dU's inputs on `[τ₁, σ]`, the smooth slice,
`700 ≤ Ymax` and the zone-III part `hZ3`. -/
theorem boxSeg_of_members {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {σ : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ)
    (hF : LemmaU.frame_input B σ) (hpos : LemmaU.lamPos_input B σ) (hab : LemmaU.modAB_input B σ)
    (hαm : LemmaU.alphaMod_input B σ)
    (hY : ∀ τ ∈ Icc B.τ₁ σ, 700 ≤ B.Ymax τ)
    (hfs : ∀ τ ∈ Icc B.τ₁ σ,
      ContDiffOn ℝ ∞ (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)))
    (hZ3 : ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (60 : ℝ) 350, rChi * B.lam1 ≤ B.lam τ * y →
      SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y) :
    ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (60 : ℝ) 350, SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y := by
  intro τ hτ y hy
  by_cases hr : B.lam τ * y < rChi * B.lam1
  · obtain ⟨hf, hfD, hv⟩ := (hBS τ hτ).2.1.2.2.2.1 y (by linarith [hy.1]) hr
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    have hyp : y ^ pExp ≤ 350 * 1.202 :=
      LemmaU.rpow_pExp_le hy0.le hy.2 (by norm_num) (by norm_num) (by norm_num)
    have hyp0 : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0.le _
    -- `v_A = v + δU`, `|δU| ≤ 1.46343e-8 y^p`
    have hdU := LemmaU.lemma_dU_num hF hpos hab hαm hτ 0 hy0
    simp only [sDer_zero, Real.exp_log hy0, pow_zero, one_mul] at hdU
    have hvA : B.vA τ y = B.v τ y + LemmaU.deltaU B τ y := by
      have := LemmaU.vA_sub_v B τ y; linarith
    -- `z^A_1 = y f_y − p U(α, y)`
    have hα : |B.alpha τ| ≤ alpha1 := hαm.2.1 τ hτ
    have hU : |Uprof (B.alpha τ) y| ≤ cU * alpha1 * (350 * 1.202) := by
      have hc : (0 : ℝ) < cU := by norm_num [cU]
      have ha0 : 0 ≤ alpha1 := (abs_nonneg _).trans hα
      unfold Uprof
      rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hyp0]
      calc cU * |B.alpha τ| * y ^ pExp ≤ cU * alpha1 * y ^ pExp :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hc.le) hyp0
        _ ≤ cU * alpha1 * (350 * 1.202) := mul_le_mul_of_nonneg_left hyp (mul_nonneg hc.le ha0)
    have hyI : y ∈ Ioo (14 : ℝ) 700 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hfD' := fD_eq_vA (hY τ hτ) hyI (hfs τ hτ)
    have hp : (0 : ℝ) < pExp := by norm_num [pExp]
    refine ⟨hf.trans (by norm_num), hfD.trans (by norm_num), ?_, ?_⟩
    · rw [hvA]
      have h0 := abs_add_le (B.v τ y) (LemmaU.deltaU B τ y)
      have h1 : 1.46343e-8 * y ^ pExp ≤ 1.46343e-8 * (350 * 1.202) :=
        mul_le_mul_of_nonneg_left hyp (by norm_num)
      linarith
    · have e : sDer 1 (B.vA τ) (Real.log y) = B.fD τ y - pExp * Uprof (B.alpha τ) y := by
        rw [hfD']; ring
      rw [e]
      have h0 := abs_sub (B.fD τ y) (pExp * Uprof (B.alpha τ) y)
      rw [abs_mul, abs_of_pos hp] at h0
      have h1 := mul_le_mul_of_nonneg_left hU hp.le
      have h2 : pExp * (cU * alpha1 * (350 * 1.202)) ≤ 0.09 := by norm_num [pExp, cU, alpha1]
      linarith
  · exact hZ3 τ hτ y hy (not_lt.1 hr)

/-- The gap bundle of `SAHypT` with `box_seg` reduced to its **zone-III part** (D5a). -/
structure SAGapsZ3 (Ds : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) : Prop where
  seg3 : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (60 : ℝ) 350, rChi * B.lam1 ≤ B.lam τ * y →
    SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (350 : ℝ) 700, SA.BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y
  outer : ∀ τ ∈ Icc B.τ₁ τ', ∀ k : Fin 3, SA.outerL2 (B.vA τ) k ≤ N2 k
  hjw_int : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ),
    IntervalIntegrable (fun τ => VSq (B.w Ds τ) m) MeasureTheory.volume B.τ₁ τ'
  hjw : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window B.τ₁ τ' τa T →
    ∫ τ in τa..τa + T, VSq (B.w Ds τ) m ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`SAGaps` from `SAGapsZ3`** for `bsCanon` under `BS(σ)` (zones I/II of `box_seg` by `boxSeg_of_members`; the
Lemma dU inputs, `700 ≤ Ymax` and the slice smoothness produced as in `uInputs_bsCanon`). -/
theorem sAGaps_of_Z3 (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S) (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {N2 : Fin 3 → ℝ}
    (hG : SAGapsZ3 D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ N2) :
    SAGaps D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ N2 := by
  have hsw := hsol_window (D := D) hτm hsol hσ
  have hSR := saReg_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS
  refine ⟨boxSeg_of_members hBS (fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hsw τ hτ).2)
    (fun τ hτ => lam_pos_win hτm hsol hσ hτ)
    (ab_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS)
    ⟨hSR.alpha_smooth, alphaLe_bsCanon hAB hBS,
      alphaMod_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS⟩
    (fun τ hτ => ymax_win hτm hsol hσ hBS hτ)
    (fun τ hτ => hSR.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨hτ, hs⟩)
    hG.seg3, hG.box_out, hG.outer, hG.hjw_int, hG.hjw⟩

include hτm hsol in
/-- **Improve's `.b2E` and `.b2core` indices for `bsCanon` modulo `SAGapsZ3`** (zone III of `box_seg`, `box_out`,
`outer`, H-J-W), every `σ < τ_mod` incl. `σ = τ₁`. -/
theorem improve_b2_bsCanon_Z3 (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, K.Eh j = SA.EhdispR j)
    (hgap : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      SAGapsZ3 D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        (∀ j : Fin 3, bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (.b2E j) τ ≤
          bsC' K (.b2E j)) ∧
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b2core τ ≤ bsC' K .b2core :=
  improve_b2_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hDPC hDP hND1 hND2 hE02 hSpec hMH hP H hLP hAB hKE
    fun σ hσ hle hBS => sAGaps_of_Z3 hτm hsol hγ hsym hN (SA.D1.TR.tipEncl_bounds hTE) hW hE02 hSpec hMH hP H
      hLP hAB hle hσ hBS (hgap σ hσ hle hBS)

end canon

/-- info: 'CWFlow.Hairclip.Glue.A3.boxSeg_of_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boxSeg_of_members

/-- info: 'CWFlow.Hairclip.Glue.A3.sAGaps_of_Z3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sAGaps_of_Z3

/-- info: 'CWFlow.Hairclip.Glue.A3.improve_b2_bsCanon_Z3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b2_bsCanon_Z3

end CWFlow.Hairclip.Glue.A3
