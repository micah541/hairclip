import CWFlow.Hairclip.LemmaU.PUBaseW33
import CWFlow.Hairclip.LemmaU.PUInner

/-!
# Lemma U, unit M5 (7/n): the weight `Ξ = εΨ_ρ` of the global identities, its jets and kernels (`PUBaseWt`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file. At scale `λ` (centre `ρ`, `v = ln(λ₁/λ)`,
`s_ρ = ln(ρ/λ)`):

* `x0 = εΘφ` (`= XiW s_ρ = XiIn (s_ρ − ln 56) gU = XiOut (ln(253λ₁/ρ)) gU v`), `x1 = x0′`, `x2 = x0″`;
* `ecJ` = jets of `η²χ²` (`mulJ etaSqJ (chiSqJ v)`), `xi = ecJ₀ x0` (`= εΨ_ρ`), `xi1 = xi′`, `xi2 = xi″`;
* the cutoff part of `xi′`: `fc = ecJ₁ x0`, `fcd = fc′`.

Kernels (`QHDefs`, `QLinkOuter`): on the open inner ramp `xi2 − ecJ₀x2 = 2x0 ρ̂_in`, `fcd = 2x0 c_η`; on the open outer
ramp the same with `ρ̂_out`, `c_ξ`; in between both vanish. Bounds: `|x1| ≤ κ̃ x0`, `x2 ≤ κ̃₂ x0` on the weight domain
(true sups `supOn kKapXi WtDom`, `supOn kKap2Xi WtDom`), `|η′| ≤ (15/8)/ln 2`, `|χ′| ≤ (15/8)/ℓ₁`, `0 ≤ η, χ ≤ 1`.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BW

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair CWFlow.Hairclip.Step3.LemmaU.PU WJ

/-! ### Square jets -/

theorem deriv_sq_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun x => f x ^ 2) s = 2 * f s * deriv f s := by
  have hd : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
  have h : HasDerivAt (fun x => f x ^ 2) (2 * f s * deriv f s) s := (hd.pow 2).congr_deriv (by push_cast; ring)
  exact h.deriv

theorem iteratedDeriv2_sq_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    iteratedDeriv 2 (fun x => f x ^ 2) s = 2 * (deriv f s ^ 2 + f s * iteratedDeriv 2 f s) := by
  have e1 : deriv (fun x => f x ^ 2) = fun x => 2 * f x * deriv f x := funext (deriv_sq_eq hf)
  have hdd : Differentiable ℝ (deriv f) := by
    have := hf.differentiable_iteratedDeriv 1 (by exact_mod_cast WithTop.coe_lt_top _)
    simpa [iteratedDeriv_one] using this
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1, iteratedDeriv_succ, iteratedDeriv_one]
  have hd : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) s) s := (hdd s).hasDerivAt
  have h : HasDerivAt (fun x => 2 * f x * deriv f x) (2 * (deriv f s ^ 2 + f s * deriv (deriv f) s)) s :=
    ((hd.const_mul 2).mul h2).congr_deriv (by ring)
  exact h.deriv

/-! ### The weight and its jets -/

/-- `εΘφ`. -/
def x0 (lam ρ : ℝ) (s : ℝ) : ℝ := epsU s * thJ (Real.log (ρ / lam)) 0 s
/-- `(εΘφ)′`. -/
def x1 (lam ρ : ℝ) (s : ℝ) : ℝ :=
  epsU s * (thJ (Real.log (ρ / lam)) 1 s - 4 * thJ (Real.log (ρ / lam)) 0 s)
/-- `(εΘφ)″`. -/
def x2 (lam ρ : ℝ) (s : ℝ) : ℝ :=
  epsU s * (thJ (Real.log (ρ / lam)) 2 s - 8 * thJ (Real.log (ρ / lam)) 1 s + 16 * thJ (Real.log (ρ / lam)) 0 s)
/-- Jets of `η²χ²`. -/
def ecJ (lam1 lam : ℝ) : ℕ → ℝ → ℝ := mulJ etaSqJ (chiSqJ (Real.log (lam1 / lam)))
/-- `Ξ = εη²χ²Θφ = εΨ_ρ`. -/
def xi (lam1 lam ρ : ℝ) (s : ℝ) : ℝ := ecJ lam1 lam 0 s * x0 lam ρ s
/-- `Ξ′`. -/
def xi1 (lam1 lam ρ : ℝ) (s : ℝ) : ℝ := ecJ lam1 lam 1 s * x0 lam ρ s + ecJ lam1 lam 0 s * x1 lam ρ s
/-- `Ξ″`. -/
def xi2 (lam1 lam ρ : ℝ) (s : ℝ) : ℝ :=
  ecJ lam1 lam 2 s * x0 lam ρ s + 2 * (ecJ lam1 lam 1 s * x1 lam ρ s) + ecJ lam1 lam 0 s * x2 lam ρ s
/-- The cutoff part of `Ξ′`. -/
def fc (lam1 lam ρ : ℝ) (s : ℝ) : ℝ := ecJ lam1 lam 1 s * x0 lam ρ s
/-- Its derivative. -/
def fcd (lam1 lam ρ : ℝ) (s : ℝ) : ℝ := ecJ lam1 lam 2 s * x0 lam ρ s + ecJ lam1 lam 1 s * x1 lam ρ s

section Jets

variable {lam1 lam ρ : ℝ}

theorem hasDerivAt_epsU (s : ℝ) : HasDerivAt epsU (-4 * epsU s) s := by
  have h : HasDerivAt (fun x : ℝ => -(4 * x)) (-4) s :=
    ((hasDerivAt_id' s).const_mul 4).neg.congr_deriv (by norm_num)
  have := h.exp
  unfold epsU; convert this using 1; ring

theorem continuous_epsU' : Continuous epsU := by unfold epsU; fun_prop

theorem isJ3_th (sρ : ℝ) : IsJ3 (thJ sρ) ∅ := IsJ3.smooth (contDiff_infty.1 (contDiff_ThPhi sρ) 3) ∅

theorem hasDerivAt_x0 (s : ℝ) : HasDerivAt (x0 lam ρ) (x1 lam ρ s) s := by
  have := (hasDerivAt_epsU s).mul ((isJ3_th (Real.log (ρ / lam))).d0 s)
  unfold x0 x1; refine this.congr_deriv ?_; ring

theorem hasDerivAt_x1 (s : ℝ) : HasDerivAt (x1 lam ρ) (x2 lam ρ s) s := by
  have h := (isJ3_th (Real.log (ρ / lam)))
  have hA : HasDerivAt (fun y => thJ (Real.log (ρ / lam)) 1 y - 4 * thJ (Real.log (ρ / lam)) 0 y)
      (thJ (Real.log (ρ / lam)) 2 s - 4 * thJ (Real.log (ρ / lam)) 1 s) s := (h.d1 s).sub ((h.d0 s).const_mul 4)
  have := (hasDerivAt_epsU s).mul hA
  unfold x1 x2; refine this.congr_deriv ?_; ring

theorem continuous_x0 : Continuous (x0 lam ρ) :=
  continuous_epsU'.mul (isJ3_th _).c0
theorem continuous_x1 : Continuous (x1 lam ρ) :=
  continuous_epsU'.mul ((isJ3_th _).c1.sub (continuous_const.mul (isJ3_th _).c0))
theorem continuous_x2 : Continuous (x2 lam ρ) :=
  continuous_epsU'.mul ((((isJ3_th _).c2.sub (continuous_const.mul (isJ3_th _).c1))).add
    (continuous_const.mul (isJ3_th _).c0))

theorem x0_pos (s : ℝ) : 0 < x0 lam ρ s := by
  unfold x0
  have : thJ (Real.log (ρ / lam)) 0 s = ThPhi (Real.log (ρ / lam)) s := by simp [thJ, smoothJ]
  rw [this]; exact mul_pos (Real.exp_pos _) (ThPhi_pos _ _)

theorem isJ3_ec (lam1 lam : ℝ) :
    IsJ3 (ecJ lam1 lam) ({Real.log 28, Real.log 56} ∪
      {Real.log 253 + Real.log (lam1 / lam), Real.log 253 + Real.log (lam1 / lam) + ell1}) :=
  ((isJ3_etaJ.mul isJ3_etaJ).mono Finset.subset_union_left).mul
    (((isJ3_chiJ _).mul (isJ3_chiJ _)).mono Finset.subset_union_right)

theorem hasDerivAt_xi (s : ℝ) : HasDerivAt (xi lam1 lam ρ) (xi1 lam1 lam ρ s) s := by
  have := ((isJ3_ec lam1 lam).d0 s).mul (hasDerivAt_x0 (lam := lam) (ρ := ρ) s)
  unfold xi xi1; exact this

theorem hasDerivAt_xi1 (s : ℝ) : HasDerivAt (xi1 lam1 lam ρ) (xi2 lam1 lam ρ s) s := by
  have h := isJ3_ec lam1 lam
  have := ((h.d1 s).mul (hasDerivAt_x0 (lam := lam) (ρ := ρ) s)).add ((h.d0 s).mul (hasDerivAt_x1 (lam := lam) (ρ := ρ) s))
  unfold xi1 xi2; refine this.congr_deriv ?_; ring

theorem hasDerivAt_fc (s : ℝ) : HasDerivAt (fc lam1 lam ρ) (fcd lam1 lam ρ s) s := by
  have := ((isJ3_ec lam1 lam).d1 s).mul (hasDerivAt_x0 (lam := lam) (ρ := ρ) s)
  unfold fc fcd; exact this

theorem continuous_xi : Continuous (xi lam1 lam ρ) := ((isJ3_ec lam1 lam).c0).mul continuous_x0
theorem continuous_xi1 : Continuous (xi1 lam1 lam ρ) :=
  ((isJ3_ec lam1 lam).c1.mul continuous_x0).add ((isJ3_ec lam1 lam).c0.mul continuous_x1)
theorem continuous_xi2 : Continuous (xi2 lam1 lam ρ) :=
  (((isJ3_ec lam1 lam).c2.mul continuous_x0).add (continuous_const.mul ((isJ3_ec lam1 lam).c1.mul continuous_x1))).add
    ((isJ3_ec lam1 lam).c0.mul continuous_x2)
theorem continuous_fc : Continuous (fc lam1 lam ρ) := (isJ3_ec lam1 lam).c1.mul continuous_x0
theorem continuous_fcd : Continuous (fcd lam1 lam ρ) :=
  ((isJ3_ec lam1 lam).c2.mul continuous_x0).add ((isJ3_ec lam1 lam).c1.mul continuous_x1)

/-! ### Values of the cutoff jets -/

theorem etaJ0_mem (s : ℝ) : 0 ≤ etaJ 0 s ∧ etaJ 0 s ≤ 1 := by
  simp only [etaJ, affineJ, sJ, pow_zero, div_one]
  exact ⟨LemmaO.sstep_nonneg _, LemmaO.sstep_le_one _⟩

theorem chiJ0_mem (v s : ℝ) : 0 ≤ chiJ v 0 s ∧ chiJ v 0 s ≤ 1 := by
  simp only [chiJ, oneSubJ, affineJ, sJ, pow_zero, div_one]
  have := LemmaO.sstep_nonneg ((s - (Real.log 253 + v)) / ell1)
  have := LemmaO.sstep_le_one ((s - (Real.log 253 + v)) / ell1)
  constructor <;> linarith

/-- `η′_max = (15/8)/ln 2`. -/
def etapT : ℝ := (15 / 8) / Real.log 2

theorem abs_etaJ1_le (s : ℝ) : |etaJ 1 s| ≤ etapT := by
  have hL := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  simp only [etaJ, affineJ, sJ, pow_one, etapT]
  rw [abs_div, abs_of_nonneg (LemmaO.sstep1_nonneg _), abs_of_pos hL]
  have h := LemmaO.sstep1_le ((s - Real.log 28) / Real.log 2)
  unfold LemmaO.S1 at h
  exact div_le_div_of_nonneg_right h hL.le

theorem abs_chiJ1_le (v s : ℝ) : |chiJ v 1 s| ≤ chipO := by
  simp only [chiJ, oneSubJ, affineJ, sJ, zero_add, pow_one, chipO]
  rw [abs_neg, abs_div, abs_of_nonneg (LemmaO.sstep1_nonneg _), abs_of_pos ell1_pos]
  have h := LemmaO.sstep1_le ((s - (Real.log 253 + v)) / ell1)
  unfold LemmaO.S1 at h
  exact div_le_div_of_nonneg_right h ell1_pos.le

theorem ecJ0_eq (s : ℝ) :
    ecJ lam1 lam 0 s = (etaJ 0 s * chiJ (Real.log (lam1 / lam)) 0 s) ^ 2 := by
  simp only [ecJ, mulJ, etaSqJ, chiSqJ]; ring

theorem ecJ0_nonneg (s : ℝ) : 0 ≤ ecJ lam1 lam 0 s := by rw [ecJ0_eq]; positivity

theorem xi_nonneg (s : ℝ) : 0 ≤ xi lam1 lam ρ s := mul_nonneg (ecJ0_nonneg s) (x0_pos s).le

/-- `Ξ = εΨ_ρ`. -/
theorem xi_eq_psi (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    xi lam1 lam ρ s = epsU s * PsiU lam1 lam ρ s := by
  rw [← psiJ_zero_eq ρ h1 hl s]
  simp only [xi, x0, ecJ, psiJ, mulJ]; ring

/-- `Ξ = ε · XBase₀`. -/
theorem xi_eq_XBase {B : BSData} {t : ℝ} (s : ℝ) :
    xi B.lam1 (B.lam t) ρ s = epsU s * XBase B ρ t 0 s := by
  simp only [xi, x0, ecJ, XBase, mulJ, vSh, sRho]; ring

/-! ### Vanishing at the ends of the support -/

theorem ecJ_at_lo (k : ℕ) : ecJ lam1 lam k (Real.log 28) = 0 :=
  mulJ_zero_left (fun k _ => mulJ_zero_left (fun k _ => etaJ_of_le le_rfl k) k) k

theorem ecJ_at_hi (h1 : 0 < lam1) (hl : 0 < lam) (k : ℕ) : ecJ lam1 lam k (Real.log (379.5 * lam1 / lam)) = 0 := by
  have hs : Real.log 253 + Real.log (lam1 / lam) + ell1 ≤ Real.log (379.5 * lam1 / lam) := (log_3795_eq h1 hl).ge
  exact mulJ_zero_right (fun k _ => mulJ_zero_left (fun k _ => chiJ_of_ge hs k) k) k

/-! ### Region analysis of `ecJ₁, ecJ₂` -/

theorem ecJ12_inner (_h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) :
    ecJ lam1 lam 0 s = etaSqJ 0 s ∧ ecJ lam1 lam 1 s = deriv etaSqP s ∧ ecJ lam1 lam 2 s = iteratedDeriv 2 etaSqP s := by
  have hv : 0 ≤ Real.log (lam1 / lam) := Real.log_nonneg (by rw [le_div_iff₀ hl]; linarith)
  have h56 : Real.log 56 ≤ Real.log 253 := Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨c0, ck⟩ := chiSqJ_of_le (v := Real.log (lam1 / lam)) (s := s) (by linarith [hs.2])
  have e1 := etaSqJ_eq_iteratedDeriv hs (l := 1) (by norm_num)
  have e2 := etaSqJ_eq_iteratedDeriv hs (l := 2) (by norm_num)
  rw [iteratedDeriv_one] at e1
  refine ⟨?_, ?_, ?_⟩
  · simp only [ecJ, mulJ, c0, mul_one]
  · simp only [ecJ, mulJ, c0, ck 1 le_rfl (by norm_num), mul_one, mul_zero, add_zero, e1]
  · simp only [ecJ, mulJ, c0, ck 1 le_rfl (by norm_num), ck 2 (by norm_num) (by norm_num), mul_one, mul_zero,
      add_zero, e2]

theorem ecJ12_mid (h1 : 0 < lam1) (hl : 0 < lam) {s : ℝ} (hs : s ∈ Icc (Real.log 56) (Real.log (253 * lam1 / lam))) :
    ecJ lam1 lam 1 s = 0 ∧ ecJ lam1 lam 2 s = 0 := by
  obtain ⟨e0, ek⟩ := etaSqJ_of_ge56 hs.1
  have hs2 : s ≤ Real.log 253 + Real.log (lam1 / lam) := by rw [← log_253_eq h1 hl]; exact hs.2
  obtain ⟨c0, ck⟩ := chiSqJ_of_le hs2
  refine ⟨?_, ?_⟩
  · simp only [ecJ, mulJ, ek 1 le_rfl (by norm_num), ck 1 le_rfl (by norm_num)]; ring
  · simp only [ecJ, mulJ, ek 1 le_rfl (by norm_num), ck 1 le_rfl (by norm_num), ek 2 (by norm_num) (by norm_num),
      ck 2 (by norm_num) (by norm_num)]; ring

theorem outer_arg {lam1 lam s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hs : s ∈ Ioo (Real.log (253 * lam1 / lam)) (Real.log (379.5 * lam1 / lam))) :
    0 < (s - Real.log 253 - Real.log (lam1 / lam)) / ell1 ∧ (s - Real.log 253 - Real.log (lam1 / lam)) / ell1 < 1 := by
  rw [log_253_eq h1 hl] at hs; rw [log_3795_eq h1 hl] at hs
  exact ⟨div_pos (by linarith [hs.1]) ell1_pos, (div_lt_one ell1_pos).2 (by linarith [hs.2])⟩

theorem ecJ12_outer (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) {s : ℝ}
    (hs : s ∈ Ioo (Real.log (253 * lam1 / lam)) (Real.log (379.5 * lam1 / lam))) :
    ecJ lam1 lam 0 s = chiSqJ (Real.log (lam1 / lam)) 0 s ∧
    ecJ lam1 lam 1 s = deriv (chiSqO (Real.log (lam1 / lam))) s ∧
    ecJ lam1 lam 2 s = iteratedDeriv 2 (chiSqO (Real.log (lam1 / lam))) s := by
  have h56 := log56_lt_253 h1 hl hle
  obtain ⟨e0, ek⟩ := etaSqJ_of_ge56 (s := s) (by linarith [hs.1])
  obtain ⟨a0, a1⟩ := outer_arg h1 hl hs
  have e1 := chiSqJ_eq_iteratedDeriv a0 a1 (l := 1) (by norm_num)
  have e2 := chiSqJ_eq_iteratedDeriv a0 a1 (l := 2) (by norm_num)
  rw [iteratedDeriv_one] at e1
  refine ⟨?_, ?_, ?_⟩
  · simp only [ecJ, mulJ, e0, one_mul]
  · simp only [ecJ, mulJ, e0, ek 1 le_rfl (by norm_num), one_mul, zero_mul, zero_add, e1]
  · simp only [ecJ, mulJ, e0, ek 1 le_rfl (by norm_num), ek 2 (by norm_num) (by norm_num), one_mul, zero_mul,
      zero_add, mul_zero, e2]

/-- `ecJ₁ = 2ηη′χ² + 2η²χχ′`. -/
theorem ecJ1_eq (s : ℝ) : ecJ lam1 lam 1 s =
    2 * (etaJ 0 s * etaJ 1 s) * chiJ (Real.log (lam1 / lam)) 0 s ^ 2
      + 2 * etaJ 0 s ^ 2 * (chiJ (Real.log (lam1 / lam)) 0 s * chiJ (Real.log (lam1 / lam)) 1 s) := by
  simp only [ecJ, mulJ, etaSqJ, chiSqJ]; ring

/-- `η′χ′ = 0` (disjoint ramps). -/
theorem etaJ1_chiJ1 (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) (s : ℝ) :
    etaJ 1 s * chiJ (Real.log (lam1 / lam)) 1 s = 0 := by
  have h56 := log56_lt_253 h1 hl hle
  rw [log_253_eq h1 hl] at h56
  rcases le_or_gt s (Real.log 56) with h | h
  · rw [(chiJ_of_le (v := Real.log (lam1 / lam)) (s := s) (by linarith)).2 1 le_rfl, mul_zero]
  · rw [(etaJ_of_ge56 h.le).2 1 le_rfl, zero_mul]

end Jets

/-! ### Kernel bridges -/

section Kernels

variable {lam1 lam ρ : ℝ}

theorem x0_eq_XiIn : x0 lam ρ = XiIn (Real.log (ρ / lam) - Real.log 56) gU := by
  funext s
  simp only [x0, XiIn, thJ, smoothJ, iteratedDeriv_zero, ThPhi_eq_ThPhiIn, epsU]

theorem LIn_eq (s : ℝ) : LIn (Real.log (ρ / lam) - Real.log 56) gU s = x1 lam ρ s / x0 lam ρ s := by
  unfold LIn
  rw [← x0_eq_XiIn, (hasDerivAt_x0 s).deriv]

theorem x0_eq_XiOut (h1 : 0 < lam1) (hl : 0 < lam) (hρ : 0 < ρ) :
    x0 lam ρ = XiOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) := by
  funext s
  simp only [x0, XiOut, thJ, smoothJ, iteratedDeriv_zero, ThPhi_eq_ThPhiOut h1 hl hρ, epsU]

theorem LOut_eq (h1 : 0 < lam1) (hl : 0 < lam) (hρ : 0 < ρ) (s : ℝ) :
    LOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) s = x1 lam ρ s / x0 lam ρ s := by
  unfold LOut
  rw [← x0_eq_XiOut h1 hl hρ, (hasDerivAt_x0 s).deriv]

theorem contDiff_chiO (v : ℝ) : ContDiff ℝ ∞ (chiO v) := by
  show ContDiff ℝ ∞ (fun s => 1 - uS ((s - Real.log 253 - v) / ell1)); unfold uS; fun_prop

/-- `(Lηη′ + η′² + ηη″) = ½(L(η²)′ + (η²)″)`. -/
theorem cetaIn_eq (w g s : ℝ) :
    cetaIn w g s = (LIn w g s * deriv etaSqP s + iteratedDeriv 2 etaSqP s) / 2 := by
  have e1 := deriv_sq_eq OC.contDiff_etaP s
  have e2 := iteratedDeriv2_sq_eq OC.contDiff_etaP s
  have : etaSqP = fun x => etaP x ^ 2 := rfl
  rw [this, e1, e2]; unfold cetaIn; ring

theorem cxiOut_eq (w g v s : ℝ) :
    cxiOut w g v s = (LOut w g v s * deriv (chiSqO v) s + iteratedDeriv 2 (chiSqO v) s) / 2 := by
  have e1 := deriv_sq_eq (contDiff_chiO v) s
  have e2 := iteratedDeriv2_sq_eq (contDiff_chiO v) s
  have : chiSqO v = fun x => chiO v x ^ 2 := rfl
  rw [this, e1, e2]; unfold cxiOut; ring

/-- Inner ramp: `Ξ″ − η²χ²x2 = 2x0 ρ̂_in`. -/
theorem xi2_inner (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) :
    xi2 lam1 lam ρ s - ecJ lam1 lam 0 s * x2 lam ρ s
      = 2 * x0 lam ρ s * rhoIn (Real.log (ρ / lam) - Real.log 56) gU s := by
  obtain ⟨-, e1, e2⟩ := ecJ12_inner h1 hl hle hs
  have hx := (x0_pos (lam := lam) (ρ := ρ) s).ne'
  unfold xi2 rhoIn; rw [e1, e2, LIn_eq]; field_simp; ring

/-- Inner ramp: `fc′ = 2x0 c_η`. -/
theorem fcd_inner (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) {s : ℝ}
    (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) :
    fcd lam1 lam ρ s = 2 * x0 lam ρ s * cetaIn (Real.log (ρ / lam) - Real.log 56) gU s := by
  obtain ⟨-, e1, e2⟩ := ecJ12_inner h1 hl hle hs
  have hx := (x0_pos (lam := lam) (ρ := ρ) s).ne'
  unfold fcd; rw [cetaIn_eq, e1, e2, LIn_eq]; field_simp; ring

/-- Outer ramp: `Ξ″ − η²χ²x2 = 2x0 ρ̂_out`. -/
theorem xi2_outer (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) (hρ : 0 < ρ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log (253 * lam1 / lam)) (Real.log (379.5 * lam1 / lam))) :
    xi2 lam1 lam ρ s - ecJ lam1 lam 0 s * x2 lam ρ s
      = 2 * x0 lam ρ s * rhoOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) s := by
  obtain ⟨-, e1, e2⟩ := ecJ12_outer h1 hl hle hs
  have hx := (x0_pos (lam := lam) (ρ := ρ) s).ne'
  unfold xi2 rhoOut; rw [e1, e2, LOut_eq h1 hl hρ]; field_simp; ring

/-- Outer ramp: `fc′ = 2x0 c_ξ`. -/
theorem fcd_outer (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) (hρ : 0 < ρ) {s : ℝ}
    (hs : s ∈ Ioo (Real.log (253 * lam1 / lam)) (Real.log (379.5 * lam1 / lam))) :
    fcd lam1 lam ρ s = 2 * x0 lam ρ s * cxiOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) s := by
  obtain ⟨-, e1, e2⟩ := ecJ12_outer h1 hl hle hs
  have hx := (x0_pos (lam := lam) (ρ := ρ) s).ne'
  unfold fcd; rw [cxiOut_eq, e1, e2, LOut_eq h1 hl hρ]; field_simp; ring

/-- In between: `Ξ″ = η²χ²x2`, `fc′ = 0`. -/
theorem mid_zero (h1 : 0 < lam1) (hl : 0 < lam) {s : ℝ} (hs : s ∈ Icc (Real.log 56) (Real.log (253 * lam1 / lam))) :
    xi2 lam1 lam ρ s - ecJ lam1 lam 0 s * x2 lam ρ s = 0 ∧ fcd lam1 lam ρ s = 0 := by
  obtain ⟨e1, e2⟩ := ecJ12_mid h1 hl hs
  unfold xi2 fcd; rw [e1, e2]; constructor <;> ring

/-! ### The weight constants -/

/-- True `κ̃ = sup_{WtDom} |Ξ₀′/Ξ₀|`. -/
def kapT : ℝ := supOn kKapXi WtDom
/-- True `κ̃₂ = sup_{WtDom} (Ξ₀″/Ξ₀)₊`. -/
def kap2T : ℝ := supOn kKap2Xi WtDom

theorem x0_eq_XiW : x0 lam ρ = XiW (Real.log (ρ / lam)) := by
  funext s; simp only [x0, XiW, thJ, smoothJ, iteratedDeriv_zero, ThPhi_eq_ThetaPhiW, epsU]

theorem kapT_nonneg : 0 ≤ kapT := Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact abs_nonneg _)
theorem kap2T_nonneg : 0 ≤ kap2T := Real.sSup_nonneg (by rintro _ ⟨p, -, rfl⟩; exact le_max_left _ _)

theorem abs_x1_le (hQ : QLink QHair) {s : ℝ} (hW : (s, Real.log (ρ / lam)) ∈ WtDom) :
    |x1 lam ρ s| ≤ kapT * x0 lam ρ s := by
  have hk := BA.pwLe_supOn hQ.kap_Theta_phi (s, Real.log (ρ / lam)) hW
  have hpos := x0_pos (lam := lam) (ρ := ρ) s
  unfold kKapXi at hk
  rw [← x0_eq_XiW, (hasDerivAt_x0 s).deriv, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hk
  exact hk

theorem x2_le (hQ : QLink QHair) {s : ℝ} (hW : (s, Real.log (ρ / lam)) ∈ WtDom) :
    x2 lam ρ s ≤ kap2T * x0 lam ρ s := by
  have hk := BA.pwLe_supOn hQ.kap2_Theta_phi (s, Real.log (ρ / lam)) hW
  have hpos := x0_pos (lam := lam) (ρ := ρ) s
  have hd1 : deriv (x0 lam ρ) = x1 lam ρ := funext fun s => (hasDerivAt_x0 s).deriv
  have hd2 : iteratedDeriv 2 (x0 lam ρ) s = x2 lam ρ s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (hasDerivAt_x1 s).deriv]
  unfold kKap2Xi at hk
  rw [← x0_eq_XiW, hd2] at hk
  have := (le_max_right _ _).trans hk
  rwa [div_le_iff₀ hpos] at this

end Kernels

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BW.fcd_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fcd_inner
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BW.xi2_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xi2_outer
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BW.x2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms x2_le

end CWFlow.Hairclip.Step3.LemmaU.PU.BW
