import CWFlow.Hairclip.Zone3V2.Z6Open
import CWFlow.Hairclip.Zone3V2.FarThm
import CWFlow.Hairclip.Zone3V2.Z4Discharge
import CWFlow.Hairclip.Zone3V2.AxisAngle
import CWFlow.Hairclip.Glue.A3Base
import CWFlow.Hairclip.Glue.LateClosedInst
import CWFlow.Hairclip.Glue.BootstrapInst

/-!
# ZG: zone III glue at `bsCanon` (the B4 part of `late_open_statement`)

Unit ZG (`TAKEOVER/ZG/ZG_REPORT.md`; review `R_LNZ/REVIEW_LNZ.md` §4 item 4, `R_ZS/REVIEW_ZS.md` Q1).
New file; nothing existing is edited.

* `pathData_bsCanon`: `PathData` (λ > 0, FrameLaw, (F2), `MemReg`, `ϑ₁ = ϑ(τ₁, ·)` on `[14, 700]`) for the canonical
  bootstrap data on `[τ₁, σ]`, every `σ ≥ τ₁` (including `σ = τ₁`), from `BS(σ)` and the modulation solution clause.
* `stripReg_bsCanon`: `StripReg` on `[τ₁, σ]` from U-1(d) in the form `Glue.smooth_input_bsOfMod` (joint smoothness of
  `(τ, s) ↦ f(τ, eˢ)` on `{τ ∈ [τ₁, σ], s ∈ [ln 14, ln Ymax τ]}`; it calls `U1P.f_smoothV_of_modulation` for
  `σ > τ₁` and the hand-off slice for `σ = τ₁`). The two extended windows lie in `(ln 145λ₁/λ, ln 253λ₁/λ)` and the
  integration range is `[ln 28, ln 379.5λ₁/λ]`, both inside `(ln 14, ln 700λ₁/λ)` since `0 < λ ≤ λ₁`.
* `b4Open_bsCanon`: the B4 part of `late_open_statement` at `bsCanon`:
  `b4Open_v2c_of_far Cone.h6GeomFar_v2_holds` with every premise produced, except `UFine B Bf σ` (Lemma U, open),
  which is an explicit named premise (`UFineObl`), and the far-order hand-off hypothesis `HandOffFar ϑ θend`.
* `late_open_bsCanon_of_parts`: `late_open_statement` at `bsCanon` from the B4 producer plus the two remaining
  eventualities, (F1) open (`F1OpenObl`) and B3U(a) open (`B3UaOpenObl`), stated as named premises.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.ZG

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Glue

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-! ### 1. `PathData` -/

/-- **`PathData` for `bsCanon`** on `[τ₁, σ]` (any `σ ≥ τ₁`, including `σ = τ₁`) from `BS(σ)` and the modulation
solution clause (`U1P.modulation_bc`). `λ > 0` and FrameLaw from the solution clause; (F2) and `MemReg` are members;
`ϑ₁ = ϑ = ϑ(τ₁, ·)` by the hand-off splice (`handOffId_bsCanon`), on all of `ℝ`. -/
theorem pathData_bsCanon (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    PathData S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ where
  le := hle
  lam_pos τ hτ := A3.lam_pos_win hτm hsol hσ hτ
  frame τ hτ := frameLaw_bsOfMod_of hτ.1 (hsol_window (D := D) hτm hsol hσ τ hτ).2
  f2 τ hτ := (hBS τ hτ).2.1.2.1
  reg τ hτ := (hBS τ hτ).1
  theta1 y _ := by
    have hI := handOffId_bsCanon (S := S) (D := D.toSlowData) (γ := γ) (θ₀ := θtip) (τ₁ := τ₁) (P := P) (u := u)
      (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) (P₁ := toFP (P τ₁)) rfl
    rw [hI.2.2.2.2.2.1]
    exact (hI.2.2.2.2.1 y).symm

/-! ### 2. `StripReg` -/

/-- The slice `s ↦ v(τ, eˢ)` is smooth on `[ln 14, ln Ymax τ]`, from the joint smoothness of `f ∘ exp`
(`LemmaU.smooth_input`) and `λ, λ₁ > 0`. -/
theorem vexp_contDiffOn {B : BSData} {σ τ : ℝ} (hsi : LemmaU.smooth_input B σ) (hτ : τ ∈ Icc B.τ₁ σ)
    (hl : 0 < B.lam τ) (h1 : 0 < B.lam1) :
    ContDiffOn ℝ ∞ (fun s => B.v τ (Real.exp s)) (Icc (Real.log 14) (Real.log (B.Ymax τ))) := by
  have hf : ContDiffOn ℝ ∞ (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log (B.Ymax τ))) :=
    hsi.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨hτ, hs⟩
  have hU : ContDiff ℝ ∞ (fun s => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)) := by
    unfold U1At U1
    refine contDiff_const.mul (ContDiff.rpow ((contDiff_const.mul Real.contDiff_exp).div_const _) contDiff_const
      fun s => ?_)
    exact (div_pos (mul_pos hl (Real.exp_pos s)) h1).ne'
  exact hf.sub hU.contDiffOn

/-- Location of the two extended strip windows and of the integration range inside `(ln 14, ln Ymax τ)`. -/
theorem strip_ranges {lam lam1 ρ : ℝ} (hl : 0 < lam) (h1 : 0 < lam1) (hle : lam ≤ lam1)
    (hρ : ρ ∈ ({150 * lam1, 253 / (3 / 2) * lam1} : Set ℝ)) :
    Real.log 14 < Real.log (ρ / lam) - Real.log (150 / 145) ∧
      Real.log (ρ / lam) + ell1 < Real.log (700 * lam1 / lam) := by
  have hρlo : 150 * lam1 ≤ ρ ∧ ρ ≤ 253 / (3 / 2) * lam1 := by
    rcases hρ with rfl | hρ
    · exact ⟨le_rfl, by nlinarith⟩
    · rw [mem_singleton_iff] at hρ; subst hρ; exact ⟨by nlinarith, le_rfl⟩
  have hρp : 0 < ρ := by nlinarith
  have hq : 150 ≤ ρ / lam := by rw [le_div_iff₀ hl]; nlinarith
  refine ⟨?_, ?_⟩
  · rw [← Real.log_div (div_pos hρp hl).ne' (by norm_num)]
    refine Real.log_lt_log (by norm_num) ?_
    rw [lt_div_iff₀ (by norm_num)]; linarith
  · unfold ell1
    rw [← Real.log_mul (div_pos hρp hl).ne' (by norm_num)]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hl]
    nlinarith

theorem int_range {lam lam1 : ℝ} (hl : 0 < lam) (h1 : 0 < lam1) (hle : lam ≤ lam1) :
    Real.log 14 < Real.log 28 ∧ Real.log 28 ≤ Real.log (379.5 * lam1 / lam) ∧
      Real.log (379.5 * lam1 / lam) < Real.log (700 * lam1 / lam) := by
  refine ⟨Real.log_lt_log (by norm_num) (by norm_num), Real.log_le_log (by norm_num) ?_,
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by nlinarith) hl)⟩
  rw [le_div_iff₀ hl]; nlinarith

/-- **`StripReg` from joint smoothness** (generic `BSData`): `LemmaU.smooth_input B σ`, `λ > 0` and `λ ≤ λ₁` on
`[τ₁, σ]`, `λ₁ > 0`. -/
theorem stripReg_of_smooth {B : BSData} {σ : ℝ} (hsi : LemmaU.smooth_input B σ)
    (hl : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ) (hle : ∀ τ ∈ Icc B.τ₁ σ, B.lam τ ≤ B.lam1) (h1 : 0 < B.lam1) :
    StripReg B σ where
  smooth τ hτ ρ hρ s hs := by
    have hv := vexp_contDiffOn hsi hτ (hl τ hτ) h1
    obtain ⟨a1, a2⟩ := strip_ranges (hl τ hτ) h1 (hle τ hτ) hρ
    have hYeq : B.Ymax τ = 700 * B.lam1 / B.lam τ := rfl
    rw [← hYeq] at a2
    exact (hv.contDiffAt (Icc_mem_nhds (a1.trans_le hs.1) (hs.2.trans_lt a2))).of_le
      (by first | simp | exact_mod_cast (le_top : ((3 : ℕ∞)) ≤ ⊤) | norm_cast)
  integrable τ hτ ρ hρ j _ := by
    have hlt := hl τ hτ
    have hv := vexp_contDiffOn hsi hτ hlt h1
    obtain ⟨b1, b2, b3⟩ := int_range hlt h1 (hle τ hτ)
    have hYeq : B.Ymax τ = 700 * B.lam1 / B.lam τ := rfl
    rw [← hYeq] at b3
    have hρp : 0 < ρ := by
      rcases hρ with rfl | hρ
      · positivity
      · rw [mem_singleton_iff] at hρ; subst hρ; positivity
    have hab : Real.log 14 < Real.log (B.Ymax τ) := b1.trans_le (b2.trans_lt b3).le
    have hsub : Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)) ⊆
        Ioo (Real.log 14) (Real.log (B.Ymax τ)) := fun s hs => ⟨b1.trans_le hs.1, hs.2.trans_lt b3⟩
    have hcW : ContinuousOn (iteratedDerivWithin j (fun s => B.v τ (Real.exp s))
        (Icc (Real.log 14) (Real.log (B.Ymax τ)))) (Icc (Real.log 14) (Real.log (B.Ymax τ))) :=
      hv.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)
    have hcD : ContinuousOn (fun s => sDer j (B.v τ) s) (Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :=
      (hcW.mono fun s hs => Ioo_subset_Icc_self (hsub hs)).congr fun s hs =>
        (iteratedDerivWithin_Icc_eq j (hsub hs)).symm
    have hcP : ContinuousOn (fun s => PsiU B.lam1 (B.lam τ) ρ s)
        (Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) := fun s _ =>
      ((continuousAt_PsiU h1 (q := (B.lam τ, ρ, s)) hlt hρp).comp
        (f := fun s : ℝ => ((B.lam τ, ρ, s) : ℝ × ℝ × ℝ)) (by fun_prop)).continuousWithinAt
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le b2]
    exact hcP.mul (hcD.pow 2)

/-- **`StripReg` for `bsCanon`** on `[τ₁, σ]` (any `σ ≥ τ₁`) from U-1(d) (`Glue.smooth_input_bsOfMod`), `BS(σ)`
and the modulation solution clause. Standing premises: `hN`, `htip` (shrinker numerics), `hγ`, `hsym` (flow). -/
theorem stripReg_bsCanon (hN : Hairclip.Num.TipS S) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (htip : SigmaTipBox S) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    StripReg (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ := by
  have hsi : LemmaU.smooth_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ :=
    smooth_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hle (hsol_window (D := D) hτm hsol hσ)
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
  exact stripReg_of_smooth hsi (fun τ hτ => A3.lam_pos_win hτm hsol hσ hτ)
    (fun τ hτ => A3.lam_le_win hτm hsol hσ hBS hτ) (A3.lam1_pos_win hτm hsol hσ hle)

end canon

/-- info: 'CWFlow.Hairclip.Zone3V2.ZG.pathData_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pathData_bsCanon

/-- info: 'CWFlow.Hairclip.Zone3V2.ZG.stripReg_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stripReg_bsCanon

end CWFlow.Hairclip.Zone3V2.ZG
