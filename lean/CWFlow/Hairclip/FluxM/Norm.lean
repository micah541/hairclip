import CWFlow.Hairclip.FluxM.Num
import CWFlow.Hairclip.Toolkit.WL2

/-!
# W3B (2): tools for `F:lem:data` — the shell norm `‖·‖_S`, smooth jets, `Dat` algebra, the window Cauchy–Schwarz

* `Wt c x = (x + c)⁻¹`, `Nn c f = ‖f‖_{L²([57,60]; dx/(x+c))}` (= `‖f‖_{L²(S; ds)}`, `σ = x + c`, `c = σ_tip`).
  Minkowski for finite sums of functions continuous on `[57, 60]` (`Nn_sum_le`), domination on the open interval
  (`Nn_le_of_abs_le_Ioo`), `‖1‖ ≤ rS` (`Nn_one_le`).
* `MOR_sq_le`: `M_l² ≤ K·‖H‖²` from a pointwise comparison.
* jets of a function `C^∞` on an open set (`hasDerivAt_iteratedDeriv_of_cdo`, `continuousOn_iteratedDeriv_of_cdo`).
* `Dat_add`, the inverse Stirling relations `(x+c)ˡ g⁽ˡ⁾ = Σ s(l, j) Dʲg` (`H_one` … `H_four`).
* `win_cs`: Cauchy–Schwarz with fixed weights `θ` (Sedrakyan), integrated over a window.

No sorry/admit/axiom/native_decide; no number.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.FluxM

open CWFlow.Hairclip Step3 TipRay K6

/-! ### The shell weight and norm -/

/-- `(x + c)⁻¹` (`dσ/σ` at `σ = x + c`). -/
def Wt (c : ℝ) (x : ℝ) : ℝ := (x + c)⁻¹

/-- `‖f‖_S = (∫_57^60 f²/(x + c))^{1/2}`. -/
def Nn (c : ℝ) (f : ℝ → ℝ) : ℝ := wl2 (Wt c) 57 60 f

/-- The tip bounds used throughout. -/
def CB (c : ℝ) : Prop := -2.25 ≤ c ∧ c ≤ -2.249

theorem h5760 : (57 : ℝ) ≤ 60 := by norm_num

section norm

variable {c : ℝ}

theorem sig_lo (hc : CB c) {x : ℝ} (hx : x ∈ Icc (57 : ℝ) 60) : smin ≤ x + c := by
  unfold smin; linarith [hc.1, hx.1]
theorem sig_hi (hc : CB c) {x : ℝ} (hx : x ∈ Icc (57 : ℝ) 60) : x + c ≤ smax := by
  unfold smax; linarith [hc.2, hx.2]
theorem sig_pos (hc : CB c) {x : ℝ} (hx : x ∈ Icc (57 : ℝ) 60) : 0 < x + c :=
  lt_of_lt_of_le (by norm_num [smin]) (sig_lo hc hx)

theorem Wt_pos (hc : CB c) {x : ℝ} (hx : x ∈ Icc (57 : ℝ) 60) : 0 < Wt c x := inv_pos.2 (sig_pos hc hx)
theorem Wt_nonneg (hc : CB c) : ∀ x ∈ Icc (57 : ℝ) 60, 0 ≤ Wt c x := fun x hx => (Wt_pos hc hx).le

theorem Wt_cont (hc : CB c) : ContinuousOn (Wt c) (Icc (57 : ℝ) 60) := by
  unfold Wt
  exact ((continuous_id.add continuous_const).continuousOn).inv₀ fun x hx => (sig_pos hc hx).ne'

theorem Wt_le (hc : CB c) {x : ℝ} (hx : x ∈ Icc (57 : ℝ) 60) : Wt c x ≤ 1 / smin := by
  unfold Wt; rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num [smin]) (sig_lo hc hx)

theorem one_le_smax_Wt (hc : CB c) {x : ℝ} (hx : x ∈ Icc (57 : ℝ) 60) : 1 ≤ smax * Wt c x := by
  unfold Wt
  rw [← div_eq_mul_inv, le_div_iff₀ (sig_pos hc hx), one_mul]; exact sig_hi hc hx

theorem ii_of_cont (hc : CB c) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (57 : ℝ) 60)) :
    IntervalIntegrable (fun x => Wt c x * f x ^ 2) volume 57 60 :=
  Toolkit.ii_W_sq_of_continuousOn h5760 (Wt_cont hc) hf

theorem Nn_nonneg (f : ℝ → ℝ) : 0 ≤ Nn c f := wl2_nonneg _ _ _ _

theorem Nn_sq (hc : CB c) (f : ℝ → ℝ) : Nn c f ^ 2 = ∫ x in (57 : ℝ)..60, Wt c x * f x ^ 2 :=
  wl2_sq h5760 (Wt_nonneg hc) f

theorem Nn_add (hc : CB c) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (57 : ℝ) 60))
    (hg : ContinuousOn g (Icc (57 : ℝ) 60)) : Nn c (fun x => f x + g x) ≤ Nn c f + Nn c g := by
  refine Toolkit.wl2_add_le h5760 (Wt_nonneg hc) (ii_of_cont hc hf) (ii_of_cont hc hg) ?_
  exact ContinuousOn.intervalIntegrable_of_Icc h5760 (((Wt_cont hc).mul hf).mul hg)

theorem Nn_zero : Nn c (fun _ => 0) = 0 := by
  simp [Nn, wl2]

theorem Nn_smul (a : ℝ) (f : ℝ → ℝ) : Nn c (fun x => a * f x) = |a| * Nn c f :=
  Toolkit.wl2_const_mul _ _ _ _ _

theorem Nn_abs (f : ℝ → ℝ) : Nn c (fun x => |f x|) = Nn c f := by
  simp [Nn, wl2, sq_abs]

/-- **Minkowski** for finite sums of continuous functions. -/
theorem Nn_finset_sum_le (hc : CB c) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc (57 : ℝ) 60)) :
    Nn c (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, Nn c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nn_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContinuousOn (f i) (Icc (57 : ℝ) 60) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hcs : ContinuousOn (fun x => ∑ i ∈ s, f i x) (Icc (57 : ℝ) 60) := continuousOn_finset_sum _ hfs
    exact (Nn_add hc hfa hcs).trans (add_le_add le_rfl (ih hfs))

/-- **Domination on the open interval.** -/
theorem Nn_le_of_abs_le_Ioo (hc : CB c) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (57 : ℝ) 60))
    (hg : ContinuousOn g (Icc (57 : ℝ) 60)) (h : ∀ x ∈ Ioo (57 : ℝ) 60, |f x| ≤ |g x|) : Nn c f ≤ Nn c g := by
  unfold Nn wl2
  refine Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on_of_le_Ioo h5760 (ii_of_cont hc hf)
    (ii_of_cont hc hg) fun x hx => ?_)
  have hx' : x ∈ Icc (57 : ℝ) 60 := Ioo_subset_Icc_self hx
  have h2 : f x ^ 2 ≤ g x ^ 2 := by
    rw [← sq_abs (f x), ← sq_abs (g x)]; exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
  exact mul_le_mul_of_nonneg_left h2 (Wt_nonneg hc x hx')

/-- **Domination by a nonnegative combination**: `|F| ≤ Σ aᵢ|fᵢ|` on `(57, 60)` gives `‖F‖ ≤ Σ aᵢ‖fᵢ‖`. -/
theorem Nn_le_sum (hc : CB c) {n : ℕ} {F : ℝ → ℝ} (f : Fin n → ℝ → ℝ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hF : ContinuousOn F (Icc (57 : ℝ) 60)) (hf : ∀ i, ContinuousOn (f i) (Icc (57 : ℝ) 60))
    (h : ∀ x ∈ Ioo (57 : ℝ) 60, |F x| ≤ ∑ i, a i * |f i x|) : Nn c F ≤ ∑ i, a i * Nn c (f i) := by
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin n)), ContinuousOn (fun x => a i * |f i x|) (Icc (57 : ℝ) 60) :=
    fun i _ => continuousOn_const.mul (hf i).abs
  have h1 : Nn c F ≤ Nn c (fun x => ∑ i, a i * |f i x|) := by
    refine Nn_le_of_abs_le_Ioo hc hF (continuousOn_finset_sum _ hg) fun x hx => ?_
    refine (h x hx).trans (le_abs_self _)
  refine h1.trans ((Nn_finset_sum_le hc Finset.univ (fun i x => a i * |f i x|) hg).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Nn_smul, Nn_abs, abs_of_nonneg (ha i)]

/-- `‖f‖ ≤ r` from `∫ f²/σ ≤ C ≤ r²`. -/
theorem Nn_le_of_int (hc : CB c) {f : ℝ → ℝ} {C r : ℝ} (hr : 0 ≤ r)
    (h : ∫ x in (57 : ℝ)..60, Wt c x * f x ^ 2 ≤ C) (hC : C ≤ r ^ 2) : Nn c f ≤ r :=
  Toolkit.wl2_le_of_sq_le hr (h.trans hC)

/-- `‖1‖_S ≤ rS` (`∫_57^60 dx/(x + c) ≤ 3/54.75 = 4/73 ≤ rS²`). -/
theorem Nn_one_le (hc : CB c) {rS : ℝ} (hr : 0 ≤ rS) (hS : Sds ≤ rS ^ 2) : Nn c (fun _ => 1) ≤ rS := by
  refine Nn_le_of_int hc hr (C := Sds) ?_ hS
  have hi : IntervalIntegrable (fun x => Wt c x * (1 : ℝ) ^ 2) volume 57 60 :=
    ii_of_cont hc continuousOn_const
  calc (∫ x in (57 : ℝ)..60, Wt c x * (1 : ℝ) ^ 2) ≤ ∫ _x in (57 : ℝ)..60, 1 / smin :=
        intervalIntegral.integral_mono_on h5760 hi intervalIntegrable_const fun x hx => by
          rw [one_pow, mul_one]; exact Wt_le hc hx
    _ = Sds := by simp [smin, Sds]; norm_num

/-- `M_l² ≤ K ‖H‖²` from `(g⁽ˡ⁾)² ≤ K·W·H²` on `[57, 60]`. -/
theorem MOR_sq_le (hc : CB c) {w H : ℝ → ℝ} {l : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hg : ContinuousOn (EIS.gj w l) (Icc (57 : ℝ) 60)) (hH : ContinuousOn H (Icc (57 : ℝ) 60))
    (h : ∀ x ∈ Icc (57 : ℝ) 60, EIS.gj w l x ^ 2 ≤ K * (Wt c x * H x ^ 2)) :
    U1P.MOR w l ^ 2 ≤ K * Nn c H ^ 2 := by
  have h0 : 0 ≤ ∫ x in (57 : ℝ)..60, EIS.gj w l x ^ 2 :=
    intervalIntegral.integral_nonneg h5760 fun x _ => sq_nonneg _
  have eM : U1P.MOR w l ^ 2 = ∫ x in (57 : ℝ)..60, EIS.gj w l x ^ 2 := by
    unfold U1P.MOR; simp only [xOR0, xOR1]; exact Real.sq_sqrt h0
  rw [eM, Nn_sq hc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on h5760 ((hg.pow 2).intervalIntegrable_of_Icc h5760)
    ((ii_of_cont hc hH).const_mul K) h

theorem MOR_nonneg (w : ℝ → ℝ) (l : ℕ) : 0 ≤ U1P.MOR w l := Real.sqrt_nonneg _

/-- `‖g⁽ˡ⁾‖_S² ≤ M_l²/σ_min`. -/
theorem Nn_gj_sq_le (hc : CB c) {w : ℝ → ℝ} {l : ℕ} (hg : ContinuousOn (EIS.gj w l) (Icc (57 : ℝ) 60)) :
    Nn c (EIS.gj w l) ^ 2 ≤ 1 / smin * U1P.MOR w l ^ 2 := by
  have h0 : 0 ≤ ∫ x in (57 : ℝ)..60, EIS.gj w l x ^ 2 :=
    intervalIntegral.integral_nonneg h5760 fun x _ => sq_nonneg _
  have eM : U1P.MOR w l ^ 2 = ∫ x in (57 : ℝ)..60, EIS.gj w l x ^ 2 := by
    unfold U1P.MOR; simp only [xOR0, xOR1]; exact Real.sq_sqrt h0
  rw [eM, Nn_sq hc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h5760 (ii_of_cont hc hg)
    (((hg.pow 2).intervalIntegrable_of_Icc h5760).const_mul _) fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (Wt_le hc hx) (sq_nonneg _)

/-- `‖g⁽ˡ⁾‖_S ≤ isq·M_l` for a witness `isq² σ_min ≥ 1`. -/
theorem Nn_gj_le (hc : CB c) {w : ℝ → ℝ} {l : ℕ} (hg : ContinuousOn (EIS.gj w l) (Icc (57 : ℝ) 60))
    {isq : ℝ} (hi0 : 0 ≤ isq) (hi : 1 ≤ isq ^ 2 * smin) : Nn c (EIS.gj w l) ≤ isq * U1P.MOR w l := by
  have h1 := Nn_gj_sq_le hc hg
  have hM := MOR_nonneg w l
  have hs : 1 / smin ≤ isq ^ 2 := by
    rw [div_le_iff₀ (by norm_num [smin])]; exact hi
  have h2 : Nn c (EIS.gj w l) ^ 2 ≤ (isq * U1P.MOR w l) ^ 2 := by
    rw [mul_pow]; exact h1.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ (Nn_nonneg _) (mul_nonneg hi0 hM) (by norm_num)).1 h2

end norm

/-! ### Jets of a function `C^∞` on an open set -/

theorem iteratedDeriv_eventuallyEq_within {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (n : ℕ) {x : ℝ}
    (hx : x ∈ O) : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDerivWithin n f O :=
  Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => (iteratedDerivWithin_of_isOpen hO hy).symm

theorem continuousOn_iteratedDeriv_of_cdo {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) : ContinuousOn (iteratedDeriv n f) O := by
  have h := hf.continuousOn_iteratedDerivWithin (m := n) (by exact_mod_cast le_top) hO.uniqueDiffOn
  exact h.congr fun y hy => (iteratedDerivWithin_of_isOpen hO hy).symm

theorem hasDerivAt_iteratedDeriv_of_cdo {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) {x : ℝ} (hx : x ∈ O) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDerivWithin n f O) x :=
    ((hf.differentiableOn_iteratedDerivWithin (m := n) (by exact_mod_cast WithTop.coe_lt_top _)
      hO.uniqueDiffOn) x hx).differentiableAt (hO.mem_nhds hx)
  have hd' : DifferentiableAt ℝ (iteratedDeriv n f) x :=
    hd.congr_of_eventuallyEq (iteratedDeriv_eventuallyEq_within hO n hx)
  rw [iteratedDeriv_succ]; exact hd'.hasDerivAt

/-! ### `Dat` algebra -/

theorem Dat_add (k : ℕ) (σ : ℝ) (a b : ℕ → ℝ) :
    ChartSys.Dat k σ (fun m => a m + b m) = ChartSys.Dat k σ a + ChartSys.Dat k σ b := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp [ChartSys.Dat] <;> ring

theorem Dat_congr (k : ℕ) (σ : ℝ) {a b : ℕ → ℝ} (h : ∀ m ≤ 4, a m = b m) :
    ChartSys.Dat k σ a = ChartSys.Dat k σ b := by
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp [ChartSys.Dat, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
      h 4 (by norm_num)]

section stirling

variable (σ : ℝ) (b : ℕ → ℝ)

theorem H_zero : ChartSys.Dat 0 σ b = b 0 := rfl
theorem H_one : σ * b 1 = ChartSys.Dat 1 σ b := rfl
theorem H_two : σ ^ 2 * b 2 = ChartSys.Dat 2 σ b - ChartSys.Dat 1 σ b := by simp [ChartSys.Dat]
theorem H_three : σ ^ 3 * b 3 = ChartSys.Dat 3 σ b - 3 * ChartSys.Dat 2 σ b + 2 * ChartSys.Dat 1 σ b := by
  simp [ChartSys.Dat]; ring
theorem H_four : σ ^ 4 * b 4 =
    ChartSys.Dat 4 σ b - 6 * ChartSys.Dat 3 σ b + 11 * ChartSys.Dat 2 σ b - 6 * ChartSys.Dat 1 σ b := by
  simp [ChartSys.Dat]; ring

end stirling

/-! ### Cauchy–Schwarz with fixed weights over a window -/

theorem sq_sum_le_sum_div {n : ℕ} (f th : Fin n → ℝ) (hth : ∀ i, 0 < th i) (hs : ∑ i, th i ≤ 1) :
    (∑ i, f i) ^ 2 ≤ ∑ i, f i ^ 2 / th i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : 0 < ∑ i, th i := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.sum_pos (fun i _ => hth i) Finset.univ_nonempty
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ f (g := th) fun i _ => hth i
  have h2 : (∑ i, f i) ^ 2 ≤ (∑ i, f i) ^ 2 / ∑ i, th i := by
    rw [le_div_iff₀ hpos]
    exact mul_le_of_le_one_right (sq_nonneg _) hs
  exact h2.trans h

theorem ii_finset_sum {ι : Type*} {a b : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Window Cauchy–Schwarz**: `0 ≤ M ≤ Σ cᵢ eᵢ` on the window and `∫ eᵢ² ≤ aᵢ + bᵢ T` give
`∫ M² ≤ Σ cᵢ²(aᵢ + bᵢ T)/θᵢ`. -/
theorem win_cs {n : ℕ} (cf a b th : Fin n → ℝ) (e : Fin n → ℝ → ℝ) (M : ℝ → ℝ) {σ τ : ℝ} (h : σ ≤ τ)
    (hth : ∀ i, 0 < th i) (hs : ∑ i, th i ≤ 1)
    (hM : ∀ u ∈ Icc σ τ, 0 ≤ M u ∧ M u ≤ ∑ i, cf i * e i u)
    (hMi : IntervalIntegrable (fun u => M u ^ 2) volume σ τ)
    (hei : ∀ i, IntervalIntegrable (fun u => e i u ^ 2) volume σ τ)
    (hw : ∀ i, ∫ u in σ..τ, e i u ^ 2 ≤ a i + b i * (τ - σ)) :
    ∫ u in σ..τ, M u ^ 2 ≤ ∑ i, cf i ^ 2 * (a i + b i * (τ - σ)) / th i := by
  have hsum : IntervalIntegrable (fun u => ∑ i, cf i ^ 2 / th i * e i u ^ 2) volume σ τ :=
    ii_finset_sum Finset.univ fun i _ => (hei i).const_mul _
  have hpt : ∀ u ∈ Icc σ τ, M u ^ 2 ≤ ∑ i, cf i ^ 2 / th i * e i u ^ 2 := by
    intro u hu
    obtain ⟨h0, h1⟩ := hM u hu
    have := sq_sum_le_sum_div (fun i => cf i * e i u) th hth hs
    calc M u ^ 2 ≤ (∑ i, cf i * e i u) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ _ := this
      _ = ∑ i, cf i ^ 2 / th i * e i u ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  refine (intervalIntegral.integral_mono_on h hMi hsum hpt).trans ?_
  rw [intervalIntegral.integral_finsetSum fun i _ => (hei i).const_mul _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hc : 0 ≤ cf i ^ 2 / th i := div_nonneg (sq_nonneg _) (hth i).le
  calc cf i ^ 2 / th i * ∫ u in σ..τ, e i u ^ 2 ≤ cf i ^ 2 / th i * (a i + b i * (τ - σ)) :=
        mul_le_mul_of_nonneg_left (hw i) hc
    _ = cf i ^ 2 * (a i + b i * (τ - σ)) / th i := by ring

/-- The window sum split into the constant and slope parts. -/
theorem win_split {n : ℕ} (w2 a b th : Fin n → ℝ) (T : ℝ) :
    ∑ i, w2 i * (a i + b i * T) / th i = ∑ i, w2 i * a i / th i + (∑ i, w2 i * b i / th i) * T := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.FluxM.Nn_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Nn_le_sum
/-- info: 'CWFlow.Hairclip.FluxM.win_cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms win_cs
/-- info: 'CWFlow.Hairclip.FluxM.hasDerivAt_iteratedDeriv_of_cdo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_iteratedDeriv_of_cdo

end CWFlow.Hairclip.FluxM
