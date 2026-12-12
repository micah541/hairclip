import CWFlow.Hairclip.Glue.A3Seg
import CWFlow.Hairclip.Zone3V2.AxisAngle

/-!
# LU_Z3D (1): the box fields `seg3`, `box_out` of `Glue.ZoneIIIData`, reduced to smaller zone-III inputs

* `z1A_abs_le`: `|z^A_1| = |∂_s v_A(τ, e^s)| ≤ |y f_y| + p|U(α(τ), y)|` at `s = ln y`, `y ∈ [14, Ymax(τ)]`, with
  **no smoothness premise** (if `f(τ, e^·)` is not differentiable at `ln y` then neither is `v_A(τ, e^·)`, and the
  derivative is `0`).
* `seg3_of_boxIII`: the field `seg3` (zone-III part of `SAHypT.box_seg`, `y ∈ [60, 350]`, `λy ≥ 253λ₁`) from
  `LemmaU.zoneIIIBox_input` (`|f| ≤ 0.10032`, `|y f_y| ≤ 0.42016`, `|v| ≤ 0.014306`), Lemma dU (`|δU| ≤ 1.46343·10⁻⁸ y^p`)
  and `λ ≤ λ₁`, `700 ≤ Ymax`.
* `boxOutIII_input` (new, smaller open input): `|f| ≤ 2/5`, `|y f_y| ≤ 9/10` on `y ∈ [350, 700]`, `λy ≥ 253λ₁`
  (the 700-box of the chain is `b0 0.2276`, `b1 0.5423`: rooms ×1.76 / ×1.66, D5A gate route R0).
* `boxOut_of_parts`: the field `box_out` from member B3U(b,c) (where `λy < 253λ₁`) and `boxOutIII_input`, with
  `v_A = f − U(α, y)` and `U(α₁, 700) ≤ c_U α₁ · 700 · 1.174869` (`Zone3V2.U700_le`). No Lemma dU needed.

Gate (exact, every literal): `writeup/lean_wp/TAKEOVER/LU_Z3D/gate/z3d_gate.py` (G1, all PASS).
No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/LU_Z3D/`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

/-- **`|z^A_1| ≤ |y f_y| + p|U|`** at `y ∈ [14, Ymax(τ)]`, no smoothness premise. -/
theorem z1A_abs_le {B : BSData} {τ y : ℝ} (hy0 : yG0 ≤ y) (hyY : y ≤ B.Ymax τ) (hY0 : yG0 < B.Ymax τ) :
    |sDer 1 (B.vA τ) (Real.log y)| ≤ |B.fD τ y| + pExp * |Uprof (B.alpha τ) y| := by
  have hy : 0 < y := by unfold yG0 at hy0; linarith
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  set g : ℝ → ℝ := fun s => B.f τ (Real.exp s) with hg
  have hU := hasDerivAt_Uexp (B.alpha τ) (Real.log y)
  rw [Real.exp_log hy] at hU
  by_cases hd : DifferentiableAt ℝ g (Real.log y)
  · have hv : HasDerivAt (fun s => B.vA τ (Real.exp s))
        (deriv g (Real.log y) - pExp * Uprof (B.alpha τ) y) (Real.log y) := hd.hasDerivAt.sub hU
    have hs1 : sDer 1 (B.vA τ) (Real.log y) = deriv g (Real.log y) - pExp * Uprof (B.alpha τ) y := by
      unfold sDer; rw [iteratedDeriv_one]; exact hv.deriv
    have hmem : y ∈ Icc yG0 (B.Ymax τ) := ⟨hy0, hyY⟩
    have h1 : HasDerivAt (fun z => g (Real.log z)) (deriv g (Real.log y) * y⁻¹) y :=
      hd.hasDerivAt.comp y (Real.hasDerivAt_log hy.ne')
    have hev : (fun z => g (Real.log z)) =ᶠ[𝓝 y] B.f τ := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp only [hg, Real.exp_log hz]
    have h2 : HasDerivAt (B.f τ) (deriv g (Real.log y) * y⁻¹) y := h1.congr_of_eventuallyEq hev.symm
    have hfd : B.fD τ y = y * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) y := rfl
    have hfD : B.fD τ y = deriv g (Real.log y) := by
      rw [hfd, h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hY0 y hmem)]
      field_simp
    rw [hs1, ← hfD]
    have h0 := abs_sub (B.fD τ y) (pExp * Uprof (B.alpha τ) y)
    rw [abs_mul, abs_of_pos hp] at h0
    exact h0
  · have hnd : ¬ DifferentiableAt ℝ (fun s => B.vA τ (Real.exp s)) (Real.log y) := by
      intro hv
      apply hd
      have e : g = fun s => B.vA τ (Real.exp s) + Uprof (B.alpha τ) (Real.exp s) := by
        funext s; simp only [hg, BSData.vA]; ring
      rw [e]; exact hv.add hU.differentiableAt
    have h0 : sDer 1 (B.vA τ) (Real.log y) = 0 := by
      unfold sDer; rw [iteratedDeriv_one]; exact deriv_zero_of_not_differentiableAt hnd
    rw [h0, abs_zero]; positivity

/-- **The field `seg3` from the zone-III box** (`LemmaU.zoneIIIBox_input`), Lemma dU's inputs, `λ ≤ λ₁` and
`700 ≤ Ymax` on `[τ₁, σ]`. -/
theorem seg3_of_boxIII {B : BSData} {σ : ℝ}
    (hF : LemmaU.frame_input B σ) (hpos : LemmaU.lamPos_input B σ) (hab : LemmaU.modAB_input B σ)
    (hαm : LemmaU.alphaMod_input B σ)
    (hlam : ∀ τ ∈ Icc B.τ₁ σ, B.lam τ ≤ B.lam1) (hY : ∀ τ ∈ Icc B.τ₁ σ, 700 ≤ B.Ymax τ)
    (hZ3 : LemmaU.zoneIIIBox_input B σ) :
    ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (60 : ℝ) 350, rChi * B.lam1 ≤ B.lam τ * y →
      SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y := by
  intro τ hτ y hy hr
  have hy0 : (0 : ℝ) < y := by linarith [hy.1]
  have hl := hpos τ hτ
  have hl1 := hlam τ hτ
  have hup : B.lam τ * y ≤ 379.5 * B.lam1 := by nlinarith [hy.2]
  obtain ⟨hf, hfD, hv⟩ := hZ3 τ hτ y hr hup
  have hyp : y ^ pExp ≤ 350 * 1.202 :=
    LemmaU.rpow_pExp_le hy0.le hy.2 (by norm_num) (by norm_num) (by norm_num)
  have hyp0 : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0.le _
  have hdU := LemmaU.lemma_dU_num hF hpos hab hαm hτ 0 hy0
  simp only [sDer_zero, Real.exp_log hy0, pow_zero, one_mul] at hdU
  have hvA : B.vA τ y = B.v τ y + LemmaU.deltaU B τ y := by
    have := LemmaU.vA_sub_v B τ y; linarith
  have hα : |B.alpha τ| ≤ alpha1 := hαm.2.1 τ hτ
  have hU : |Uprof (B.alpha τ) y| ≤ cU * alpha1 * (350 * 1.202) := by
    have hc : (0 : ℝ) < cU := by norm_num [cU]
    have ha0 : 0 ≤ alpha1 := (abs_nonneg _).trans hα
    unfold Uprof
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hyp0]
    calc cU * |B.alpha τ| * y ^ pExp ≤ cU * alpha1 * y ^ pExp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hc.le) hyp0
      _ ≤ cU * alpha1 * (350 * 1.202) := mul_le_mul_of_nonneg_left hyp (mul_nonneg hc.le ha0)
  have hYt := hY τ hτ
  have hZ1 := z1A_abs_le (B := B) (τ := τ) (y := y) (by unfold yG0; linarith [hy.1]) (by linarith [hy.2])
    (by unfold yG0; linarith)
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  refine ⟨hf.trans (by norm_num), hfD.trans (by norm_num), ?_, ?_⟩
  · rw [hvA]
    have h0 := abs_add_le (B.v τ y) (LemmaU.deltaU B τ y)
    have h1 : 1.46343e-8 * y ^ pExp ≤ 1.46343e-8 * (350 * 1.202) :=
      mul_le_mul_of_nonneg_left hyp (by norm_num)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hU hp.le
    have h2 : pExp * (cU * alpha1 * (350 * 1.202)) ≤ 0.09 := by norm_num [pExp, cU, alpha1]
    linarith

/-- **The zone-III part of `box_out`** (new open input, smaller than `box_out`): on `y ∈ [350, 700]` with
`λ(τ) y ≥ 253λ₁`, `|f| ≤ 2/5` and `|y f_y| ≤ 9/10` (the chain's 700-box: `0.2276`, `0.5423`). -/
def boxOutIII_input (B : BSData) (σ : ℝ) : Prop :=
  ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (350 : ℝ) 700, rChi * B.lam1 ≤ B.lam τ * y →
    |B.f τ y| ≤ 2 / 5 ∧ |B.fD τ y| ≤ 9 / 10

/-- `|U(α, y)| ≤ c_U α₁ · 700 · 1.174869` for `|α| ≤ α₁`, `0 < y ≤ 700`. -/
theorem abs_Uprof_le700 {α y : ℝ} (hα : |α| ≤ alpha1) (hy : 0 < y) (hy7 : y ≤ 700) :
    |Uprof α y| ≤ cU * alpha1 * (700 * ((11748690 : ℕ) / 10 ^ 7)) :=
  (Zone3V2.abs_Uprof_le hα hy hy7).trans Zone3V2.U700_le

/-- The `box_out` box from `|f| ≤ 2/5`, `|y f_y| ≤ 9/10` at one point `y ∈ [350, 700]`. -/
theorem boxOut_pt {B : BSData} {τ y : ℝ} (hα : |B.alpha τ| ≤ alpha1) (hy : y ∈ Icc (350 : ℝ) 700)
    (hY : 700 ≤ B.Ymax τ) (hf : |B.f τ y| ≤ 2 / 5) (hfD : |B.fD τ y| ≤ 9 / 10) :
    SA.BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y := by
  have hy0 : (0 : ℝ) < y := by linarith [hy.1]
  have hU := abs_Uprof_le700 hα hy0 hy.2
  have hZ1 := z1A_abs_le (B := B) (τ := τ) (y := y) (by unfold yG0; linarith [hy.1]) (by linarith [hy.2])
    (by unfold yG0; linarith)
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  have hnum : cU * alpha1 * (700 * ((11748690 : ℕ) / 10 ^ 7)) ≤ 0.1611 := by
    norm_num [cU, alpha1]
  refine ⟨hf.trans (by norm_num), hfD.trans (by norm_num), ?_, ?_⟩
  · have e : B.vA τ y = B.f τ y - Uprof (B.alpha τ) y := rfl
    rw [e]
    have h0 := abs_sub (B.f τ y) (Uprof (B.alpha τ) y)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hU.trans hnum) hp.le
    have h2 : pExp * 0.1611 ≤ 0.1651 := by norm_num [pExp]
    linarith

/-- **The field `box_out` from member B3U(b,c) and `boxOutIII_input`.** -/
theorem boxOut_of_parts {B : BSData} {σ : ℝ}
    (hB3 : ∀ τ ∈ Icc B.τ₁ σ, MemB3Ubc B τ) (hα : ∀ τ ∈ Icc B.τ₁ σ, |B.alpha τ| ≤ alpha1)
    (hY : ∀ τ ∈ Icc B.τ₁ σ, 700 ≤ B.Ymax τ) (hIII : boxOutIII_input B σ) :
    ∀ τ ∈ Icc B.τ₁ σ, ∀ y ∈ Icc (350 : ℝ) 700, SA.BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y := by
  intro τ hτ y hy
  by_cases hr : B.lam τ * y < rChi * B.lam1
  · obtain ⟨hf, hfD, -⟩ := hB3 τ hτ y (by linarith [hy.1]) hr
    exact boxOut_pt (hα τ hτ) hy (hY τ hτ) (hf.trans (by norm_num)) (hfD.trans (by norm_num))
  · obtain ⟨hf, hfD⟩ := hIII τ hτ y hy (not_lt.1 hr)
    exact boxOut_pt (hα τ hτ) hy (hY τ hτ) hf hfD

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.z1A_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms z1A_abs_le

/-- info: 'CWFlow.Hairclip.Glue.Z3D.seg3_of_boxIII' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg3_of_boxIII

/-- info: 'CWFlow.Hairclip.Glue.Z3D.boxOut_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms boxOut_of_parts

end CWFlow.Hairclip.Glue.Z3D
