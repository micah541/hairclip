import CWFlow.Hairclip.LemmaU.PUBaseAlg
import CWFlow.Hairclip.LemmaU.WJ.WeightBridge

/-!
# Lemma U, unit M5 (4/n): the pointwise base algebra on the trajectory, with the TRUE sups (`PUBasePt`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file. Instantiates `PUBaseAlg.baseAlg_j` at a point `s` of the
support at time `t`: `e = ε(s)`, `X = XBase` (the base weight jets `η²χ²(Θφ)^{(m)}`), `a = aJ` (coefficient jets), `z = zU`,
with the **true** sups `FaT k = sup_{|f| ≤ 3/20} |a^{(k)}(f)|`, `FbT k`, `GT m = sup_{WtDom} |(Θφ)^{(m)}/(Θφ)|`
(`supOn`, the inputs `xBaseO` of the outer DAG; valid by `le_csSup` with the `QLink QHair` bounds). This is what makes
the outer foot coefficients of `rOut` (`footwOut_j`, `W33Out = PE.eval xBaseO …`) reachable (`LU_M5/LOG.md`, pre-check).

Trajectory premises at the point (as in `PUOuterCoef.outerCoefPt_of_box`): an open `I ∋ s` with `Vsl` smooth on `I`,
the base box `|V| ≤ 3/20`, `|V′| ≤ 52/100`, `|U₁| ≤ 9/100`, the lows `|z₀| ≤ 4/25`, `|z₁| ≤ 267/500`, and the
weight domain `s ≥ ln 28`, `ρ ≥ 56 λ(t)`.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BA

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair
  CWFlow.Hairclip.Step3.LemmaU.PU WJ

/-- True base-box sups `sup_{|f| ≤ 3/20} |a^{(k)}(f)|`. -/
def FaT (k : ℕ) : ℝ := supOn (kFa k) (Icc (-(3 / 20)) (3 / 20))
/-- True base-box sups `sup_{|f| ≤ 3/20} |b^{(k)}(f)|`. -/
def FbT (k : ℕ) : ℝ := supOn (kFb k) (Icc (-(3 / 20)) (3 / 20))
/-- True weight constants `Γ_m(Θφ) = sup_{WtDom} |(Θφ)^{(m)}/(Θφ)|`. -/
def GT (m : ℕ) : ℝ := supOn (kGamThetaPhi m) WtDom

theorem FaT_nonneg (k : ℕ) : 0 ≤ FaT k :=
  Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact abs_nonneg _)
theorem FbT_nonneg (k : ℕ) : 0 ≤ FbT k :=
  Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact abs_nonneg _)
theorem GT_nonneg (m : ℕ) : 0 ≤ GT m :=
  Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact abs_nonneg _)

theorem pwLe_supOn {α : Type*} {k : α → ℝ} {D : Set α} {c : ℝ} (h : PwLe k D c) : PwLe k D (supOn k D) :=
  fun p hp => le_csSup ⟨c, by rintro _ ⟨q, hq, rfl⟩; exact h q hq⟩ (mem_image_of_mem k hp)

theorem pwLe_FaT (hQ : QLink QHair) {k : ℕ} (hk : k ≤ 4) : PwLe (kFa k) (Icc (-(3 / 20)) (3 / 20)) (FaT k) := by
  interval_cases k
  · exact pwLe_supOn hQ.Fa_0_base
  · exact pwLe_supOn hQ.Fa_1_base
  · exact pwLe_supOn hQ.Fa_2_base
  · exact pwLe_supOn hQ.Fa_3_base
  · exact pwLe_supOn hQ.Fa_4_base

theorem pwLe_FbT (hQ : QLink QHair) {k : ℕ} (hk : k ≤ 4) : PwLe (kFb k) (Icc (-(3 / 20)) (3 / 20)) (FbT k) := by
  interval_cases k
  · exact pwLe_supOn hQ.Fb_0_base
  · exact pwLe_supOn hQ.Fb_1_base
  · exact pwLe_supOn hQ.Fb_2_base
  · exact pwLe_supOn hQ.Fb_3_base
  · exact pwLe_supOn hQ.Fb_4_base

theorem pwLe_GT (hQ : QLink QHair) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 3) : PwLe (kGamThetaPhi m) WtDom (GT m) := by
  interval_cases m
  · exact pwLe_supOn hQ.G1_Theta_phi
  · exact pwLe_supOn hQ.G2_Theta_phi
  · exact pwLe_supOn hQ.G3_Theta_phi

/-- `a_min = (1 + (3/20)²)⁻² ≤ a(p)` on the base box. -/
theorem amin_le_coefA {p : ℝ} (hp : |p| ≤ 3 / 20) : (160000 / 167281 : ℝ) ≤ LemmaO.coefA p := by
  unfold LemmaO.coefA
  have h2 : p ^ 2 ≤ 9 / 400 := by
    have := pow_le_pow_left₀ (abs_nonneg p) hp 2
    rw [sq_abs] at this; linarith
  have h3 : (1 + p ^ 2) ^ 2 ≤ (409 / 400 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 := inv_anti₀ (by positivity) h3
  have e : ((409 / 400 : ℝ) ^ 2)⁻¹ = 160000 / 167281 := by norm_num
  linarith

/-- The base-box `AJetBox` with the true sups. -/
theorem baseAJetBoxT {B : BSData} {t s : ℝ} {I : Set ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hI : IsOpen I) (hsI : s ∈ I)
    (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I) (hQ : QLink QHair)
    (hV0 : |SA.D1.Vsl B t s| ≤ 3 / 20) (hV1 : |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100)
    (hU0 : |U1s B t s| ≤ 9 / 100) :
    AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaT FbT where
  h1 := h1
  hl := hl
  hI := hI
  hsI := hsI
  hV := hV
  hM0 := by norm_num
  hM1 := by norm_num
  hUm := by norm_num
  hUm_le_M0 := by norm_num
  hpUm_le_M1 := by norm_num [pExp]
  hFa := fun k hk => pwLe_FaT hQ hk
  hFb := fun k hk => pwLe_FbT hQ hk
  hV0 := hV0
  hV1 := hV1
  hU0 := hU0

/-- `|(Θφ)^{(m)}| ≤ Γ_m Θφ` on `WtDom` (`m = 1, 2, 3`), with the true `Γ_m`. -/
theorem thJ_le (hQ : QLink QHair) {sρ s : ℝ} (hW : (s, sρ) ∈ WtDom) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 3) :
    |thJ sρ m s| ≤ GT m * thJ sρ 0 s := by
  have hpos : 0 < ThPhi sρ s := ThPhi_pos sρ s
  have hk := pwLe_GT hQ hm1 hm (s, sρ) hW
  have e0 : thJ sρ 0 s = ThPhi sρ s := by simp [thJ, smoothJ]
  have em : thJ sρ m s = iteratedDeriv m (ThPhi sρ) s := rfl
  rw [e0, em]
  unfold kGamThetaPhi at hk
  rw [← ThPhi_eq_ThetaPhiW, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hk
  exact hk

/-- `XBase` jets: `|X_m| ≤ Γ_m X₀`, `X₀ ≥ 0`. -/
theorem XBase_le (hQ : QLink QHair) {B : BSData} {ρ t s : ℝ} (hW : (s, sRho B ρ t) ∈ WtDom) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ 3) : |XBase B ρ t m s| ≤ GT m * XBase B ρ t 0 s := by
  have hc : 0 ≤ etaSqJ 0 s * chiSqJ (vSh B t) 0 s := by
    show 0 ≤ etaJ 0 s * etaJ 0 s * (chiJ (vSh B t) 0 s * chiJ (vSh B t) 0 s)
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  unfold XBase
  rw [abs_mul, abs_of_nonneg hc]
  have := mul_le_mul_of_nonneg_left (thJ_le hQ hW hm1 hm) hc
  calc etaSqJ 0 s * chiSqJ (vSh B t) 0 s * |thJ (sRho B ρ t) m s|
      ≤ etaSqJ 0 s * chiSqJ (vSh B t) 0 s * (GT m * thJ (sRho B ρ t) 0 s) := this
    _ = GT m * (etaSqJ 0 s * chiSqJ (vSh B t) 0 s * thJ (sRho B ρ t) 0 s) := by ring

theorem XBase0_nonneg {B : BSData} {ρ t s : ℝ} : 0 ≤ XBase B ρ t 0 s := by
  have hc : 0 ≤ etaSqJ 0 s * chiSqJ (vSh B t) 0 s := by
    show 0 ≤ etaJ 0 s * etaJ 0 s * (chiJ (vSh B t) 0 s * chiJ (vSh B t) 0 s)
    exact mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have e0 : thJ (sRho B ρ t) 0 s = ThPhi (sRho B ρ t) s := by simp [thJ, smoothJ]
  unfold XBase; rw [e0]
  exact mul_nonneg hc (ThPhi_pos _ _).le

/-- Premises of the pointwise base algebra at a point of the support. -/
structure BasePtHyp (B : BSData) (ρ t s : ℝ) : Prop where
  h1 : 0 < B.lam1
  hl : 0 < B.lam t
  hs28 : Real.log 28 ≤ s
  hρ : 56 * B.lam t ≤ ρ
  hbox : ∃ I : Set ℝ, IsOpen I ∧ s ∈ I ∧ ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I
  hV0 : |SA.D1.Vsl B t s| ≤ 3 / 20
  hV1 : |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100
  hU0 : |U1s B t s| ≤ 9 / 100
  hz0 : |zU B 0 t s| ≤ 4 / 25
  hz1 : |zU B 1 t s| ≤ 267 / 500

theorem epsU_nonneg' (s : ℝ) : 0 ≤ epsU s := (Real.exp_pos _).le

/-- **The pointwise base algebra at a point of the support**, level 0, true sups. -/
theorem basePt_0 (hQ : QLink QHair) {B : BSData} {ρ t s : ℝ} (H : BasePtHyp B ρ t s) :
    czSum 0 (epsU s) (fun m => XBase B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
      ≤ epsU s * XBase B ρ t 0 s * rhsB_0 FaT FbT (GT 1) (GT 2) (GT 3) (fun k => zU B k t s) := by
  obtain ⟨I, hI, hsI, hV⟩ := H.hbox
  have HA := baseAJetBoxT H.h1 H.hl hI hsI hV hQ H.hV0 H.hV1 H.hU0
  have hW : (s, sRho B ρ t) ∈ WtDom := wtDom_of_ge56 H.hl H.hs28 H.hρ
  have hamin : (160000 / 167281 : ℝ) ≤ aJ B t 2 0 s := by
    simp only [aJ, AU, iteratedDeriv_zero, A2U]; exact amin_le_coefA H.hV0
  exact baseAlg_0 (epsU_nonneg' s) XBase0_nonneg (XBase_le hQ hW le_rfl (by norm_num))
    (XBase_le hQ hW (by norm_num) (by norm_num)) (XBase_le hQ hW (by norm_num) le_rfl) (aJ_0_0_le HA) (aJ_0_1_le HA) (aJ_0_2_le HA) (aJ_1_0_le HA) (aJ_1_1_le HA) (aJ_2_0_le HA) (aJ_2_1_le HA) hamin
    FaT_nonneg FbT_nonneg (GT_nonneg 1) (GT_nonneg 2) (GT_nonneg 3) H.hz0 H.hz1

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BA.basePt_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms basePt_0

/-- **The pointwise base algebra at a point of the support**, level 1, true sups. -/
theorem basePt_1 (hQ : QLink QHair) {B : BSData} {ρ t s : ℝ} (H : BasePtHyp B ρ t s) :
    czSum 1 (epsU s) (fun m => XBase B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
      ≤ epsU s * XBase B ρ t 0 s * rhsB_1 FaT FbT (GT 1) (GT 2) (GT 3) (fun k => zU B k t s) := by
  obtain ⟨I, hI, hsI, hV⟩ := H.hbox
  have HA := baseAJetBoxT H.h1 H.hl hI hsI hV hQ H.hV0 H.hV1 H.hU0
  have hW : (s, sRho B ρ t) ∈ WtDom := wtDom_of_ge56 H.hl H.hs28 H.hρ
  have hamin : (160000 / 167281 : ℝ) ≤ aJ B t 2 0 s := by
    simp only [aJ, AU, iteratedDeriv_zero, A2U]; exact amin_le_coefA H.hV0
  exact baseAlg_1 (epsU_nonneg' s) XBase0_nonneg (XBase_le hQ hW le_rfl (by norm_num))
    (XBase_le hQ hW (by norm_num) (by norm_num)) (XBase_le hQ hW (by norm_num) le_rfl) (aJ_0_0_le HA) (aJ_0_1_le HA) (aJ_0_2_le HA) (aJ_1_0_le HA) (aJ_1_1_le HA) (aJ_1_2_le HA) (aJ_2_0_le HA) (aJ_2_1_le HA) (aJ_2_2_le HA) hamin
    FaT_nonneg FbT_nonneg (GT_nonneg 1) (GT_nonneg 2) (GT_nonneg 3) H.hz0 H.hz1

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BA.basePt_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms basePt_1

/-- **The pointwise base algebra at a point of the support**, level 2, true sups. -/
theorem basePt_2 (hQ : QLink QHair) {B : BSData} {ρ t s : ℝ} (H : BasePtHyp B ρ t s) :
    czSum 2 (epsU s) (fun m => XBase B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
      ≤ epsU s * XBase B ρ t 0 s * rhsB_2 FaT FbT (GT 1) (GT 2) (GT 3) (fun k => zU B k t s) := by
  obtain ⟨I, hI, hsI, hV⟩ := H.hbox
  have HA := baseAJetBoxT H.h1 H.hl hI hsI hV hQ H.hV0 H.hV1 H.hU0
  have hW : (s, sRho B ρ t) ∈ WtDom := wtDom_of_ge56 H.hl H.hs28 H.hρ
  have hamin : (160000 / 167281 : ℝ) ≤ aJ B t 2 0 s := by
    simp only [aJ, AU, iteratedDeriv_zero, A2U]; exact amin_le_coefA H.hV0
  exact baseAlg_2 (epsU_nonneg' s) XBase0_nonneg (XBase_le hQ hW le_rfl (by norm_num))
    (XBase_le hQ hW (by norm_num) (by norm_num)) (XBase_le hQ hW (by norm_num) le_rfl) (aJ_0_0_le HA) (aJ_0_1_le HA) (aJ_0_2_le HA) (aJ_0_3_le HA) (aJ_1_0_le HA) (aJ_1_1_le HA) (aJ_1_2_le HA) (aJ_1_3_le HA) (aJ_2_0_le HA) (aJ_2_1_le HA) (aJ_2_2_le HA) (aJ_2_3_le HA) hamin
    FaT_nonneg FbT_nonneg (GT_nonneg 1) (GT_nonneg 2) (GT_nonneg 3) H.hz0 H.hz1

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BA.basePt_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms basePt_2

end CWFlow.Hairclip.Step3.LemmaU.PU.BA
