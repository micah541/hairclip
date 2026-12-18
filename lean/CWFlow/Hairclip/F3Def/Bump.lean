import CWFlow.Hairclip.F3Def.EvenExt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Intervals

/-!
# F3DEF unit 2 (pure Mathlib): the tip bumps `η₁, η₃`

Records: `writeup/lean_wp/TAKEOVER/F3DEF/`. The verifier's bumps (`step3nl_v4c/agent_mod/lemma/lyap_copy.py:87–99`,
`agent_mod/ibp/ibp_boxes.py:25–31`): `ζ = (1 − s²)⁴`, `s = X/(c·LB)`, `η₁ = LB·s·ζ`, `η₃ = LB³ s³ ζ/6`, `LB = 4`,
supported on `0 ≤ s ≤ 1` (the bumps are added only on the `MC` rows with `X ≤ c·LB`). Here, with `L = c·LB`,
`bump q L x = q(x/L)·(max 0 (1 − (x/L)²))⁴`, which is `q(s)(1 − s²)⁴` for `|x| ≤ L` and `0` otherwise;
`η₁ = bump (4·)`, `η₃ = bump (32/3 ·³)` (`LB³/6 = 32/3`).

* `contDiff_pp4`: `t ↦ (max 0 t)⁴ ∈ C³`; hence `bump q L ∈ C³` (`contDiff_bump`);
* `contDiffAt_bump`: `C^n` off `±L`; `bump_jet_bound`: every jet bounded off `±L` (no value claimed);
* the jets at `0`: `η₁′(0) = 4/L`, `η₁‴(0) = −96/L³`, `η₃′(0) = 0`, `η₃‴(0) = 64/L³`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.F3Def

/-! ### `(max 0 t)^(n+2)` -/

theorem hasDerivAt_maxpow (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ (n + 1 + 1)) (((n : ℝ) + 2) * (max 0 t) ^ (n + 1)) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [max_eq_left h.le, zero_pow (Nat.succ_ne_zero n), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy), zero_pow (Nat.succ_ne_zero _)]
  · subst h
    rw [max_self, zero_pow (Nat.succ_ne_zero n), mul_zero]
    have A : HasDerivWithinAt (fun t : ℝ => (max 0 t) ^ (n + 1 + 1)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by rw [max_eq_left (mem_Iic.1 hy), zero_pow (Nat.succ_ne_zero _)])
        (by rw [max_self, zero_pow (Nat.succ_ne_zero _)])
    have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1 + 1)) 0 0 := by
      simpa using hasDerivAt_pow (n + 1 + 1) (0 : ℝ)
    have B : HasDerivWithinAt (fun t : ℝ => (max 0 t) ^ (n + 1 + 1)) 0 (Ici 0) 0 :=
      hp.hasDerivWithinAt.congr (fun y hy => by rw [max_eq_right (mem_Ici.1 hy)]) (by rw [max_self])
    have := A.union B
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt univ_mem
  · rw [max_eq_right h.le]
    have hp := hasDerivAt_pow (n + 1 + 1) t
    refine (hp.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [show n + 1 + 1 - 1 = n + 1 by omega]; push_cast; ring
    · filter_upwards [Ioi_mem_nhds h] with y hy
      rw [max_eq_right (le_of_lt hy)]

theorem contDiff_maxpow : ∀ k : ℕ, ContDiff ℝ k (fun t : ℝ => (max 0 t) ^ (k + 1))
  | 0 => by
    simp only [Nat.cast_zero, zero_add, pow_one]
    exact contDiff_zero.2 (continuous_const.max continuous_id)
  | k + 1 => by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_maxpow k t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t : ℝ => (max 0 t) ^ (k + 1 + 1)) = fun t => ((k : ℝ) + 2) * (max 0 t) ^ (k + 1) from
      funext fun t => (hasDerivAt_maxpow k t).deriv]
    exact contDiff_const.mul (contDiff_maxpow k)

/-- `t ↦ (max 0 t)⁴`. -/
def pp4 (t : ℝ) : ℝ := (max 0 t) ^ 4

theorem contDiff_pp4 : ContDiff ℝ 3 pp4 := contDiff_maxpow 3

theorem contDiffAt_pp4 {t : ℝ} (ht : t ≠ 0) (n : ℕ) : ContDiffAt ℝ n pp4 t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [pp4, max_eq_left (le_of_lt (show y < 0 from hy))]
  · refine (contDiff_id.pow 4).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    simp [pp4, max_eq_right (le_of_lt (show 0 < y from hy))]

/-! ### The generic bump -/

/-- `bump q L x = q(x/L)·(max 0 (1 − (x/L)²))⁴`. -/
def bump (q : ℝ → ℝ) (L x : ℝ) : ℝ := q (x / L) * pp4 (1 - (x / L) ^ 2)

/-- The polynomial piece `q(x/L)(1 − (x/L)²)⁴`. -/
def bumpPoly (q : ℝ → ℝ) (L x : ℝ) : ℝ := q (x / L) * (1 - (x / L) ^ 2) ^ 4

variable {q : ℝ → ℝ} {L : ℝ}

theorem contDiff_bump (hq : ContDiff ℝ 3 q) : ContDiff ℝ 3 (bump q L) :=
  (hq.comp (contDiff_id.div_const L)).mul
    (contDiff_pp4.comp (contDiff_const.sub ((contDiff_id.div_const L).pow 2)))

theorem one_sub_sq_nonneg (hL : 0 < L) {x : ℝ} (hx : |x| ≤ L) : 0 ≤ 1 - (x / L) ^ 2 := by
  have h1 : |x / L| ≤ 1 := by rw [abs_div, abs_of_pos hL, div_le_one hL]; exact hx
  have h2 : (x / L) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x / L)]
  linarith

theorem one_sub_sq_neg (hL : 0 < L) {x : ℝ} (hx : L < |x|) : 1 - (x / L) ^ 2 < 0 := by
  have h1 : 1 < |x / L| := by rw [abs_div, abs_of_pos hL, one_lt_div hL]; exact hx
  have h2 : 1 < (x / L) ^ 2 := by
    rw [← sq_abs]; nlinarith
  linarith

theorem bump_eq_poly (hL : 0 < L) {x : ℝ} (hx : |x| ≤ L) : bump q L x = bumpPoly q L x := by
  simp [bump, bumpPoly, pp4, max_eq_right (one_sub_sq_nonneg hL hx)]

theorem bump_eq_zero (hL : 0 < L) {x : ℝ} (hx : L < |x|) : bump q L x = 0 := by
  simp [bump, pp4, max_eq_left (one_sub_sq_neg hL hx).le]

theorem contDiff_bumpPoly (hq : ContDiff ℝ ⊤ q) (n : ℕ) : ContDiff ℝ n (bumpPoly q L) :=
  ((hq.of_le le_top).comp (contDiff_id.div_const L)).mul
    ((contDiff_const.sub ((contDiff_id.div_const L).pow 2)).pow 4)

theorem contDiffAt_bump (hq : ContDiff ℝ ⊤ q) (hL : 0 < L) {x : ℝ} (hx : x ≠ L) (hx' : x ≠ -L) (n : ℕ) :
    ContDiffAt ℝ n (bump q L) x := by
  have hne : 1 - (x / L) ^ 2 ≠ 0 := by
    intro h
    have hL0 : L ≠ 0 := hL.ne'
    have : (x - L) * (x + L) = 0 := by
      field_simp at h; nlinarith [h]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hx (by linarith)
    · exact hx' (by linarith)
  exact (((hq.of_le le_top).comp (contDiff_id.div_const L)).contDiffAt).mul
    ((contDiffAt_pp4 hne n).comp x (contDiff_const.sub ((contDiff_id.div_const L).pow 2)).contDiffAt)

theorem exists_bound_iteratedDeriv_Icc' {g : ℝ → ℝ} (k : ℕ) (hg : ContDiff ℝ k g) (a b : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Icc a b, |iteratedDeriv k g y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hg.continuous_iteratedDeriv k le_rfl).continuousOn
  exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩

/-- Every jet of the bump is bounded off `±L` (no value claimed). -/
theorem bump_jet_bound (hq : ContDiff ℝ ⊤ q) (hL : 0 < L) (k : ℕ) :
    ∃ M : ℝ, ∀ x, x ≠ L → x ≠ -L → |iteratedDeriv k (bump q L) x| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedDeriv_Icc' k (contDiff_bumpPoly (L := L) hq k) (-L) L
  refine ⟨max M 0, fun x h1 h2 => ?_⟩
  have hx : |x| ≠ L := fun h => by
    rcases (abs_eq hL.le).1 h with h | h
    · exact h1 h
    · exact h2 h
  rcases lt_or_gt_of_ne hx with h | h
  · rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := bumpPoly q L) ?_]
    · exact (hM x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩).trans (le_max_left _ _)
    have hO : IsOpen {y : ℝ | |y| < L} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hO.mem_nhds h] with y hy using bump_eq_poly hL (le_of_lt hy)
  · rw [Filter.EventuallyEq.iteratedDeriv_eq k (g := fun _ => (0 : ℝ)) ?_]
    · rw [iteratedDeriv_const]; split_ifs <;> simp
    have hO : IsOpen {y : ℝ | L < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hO.mem_nhds h] with y hy using bump_eq_zero hL hy

/-! ### Jets of polynomials at `0` -/

theorem iteratedDeriv_poly_zero (N : ℕ) (c : ℕ → ℝ) {k : ℕ} (hk : k < N) :
    iteratedDeriv k (fun x : ℝ => ∑ i ∈ Finset.range N, c i * x ^ i) 0 = c k * (k.factorial : ℝ) := by
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  have e : ∀ i ∈ Finset.range N, iteratedDeriv k (fun x : ℝ => c i * x ^ i) 0
      = if k = i then c k * (k.factorial : ℝ) else 0 := by
    intro i _
    rw [iteratedDeriv_const_mul_field (c i) (fun x : ℝ => x ^ i), iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  simp [Finset.mem_range.2 hk]

/-- `η₁ = bump (4·)` (`LB·s·ζ`, `LB = 4`). -/
def eta1 (L : ℝ) : ℝ → ℝ := bump (fun u => 4 * u) L

/-- `η₃ = bump (32/3 ·³)` (`LB³ s³ ζ/6`, `LB = 4`). -/
def eta3 (L : ℝ) : ℝ → ℝ := bump (fun u => 32 / 3 * u ^ 3) L

/-- Coefficients of `η₁` on `|x| ≤ L`. -/
def c1 (L : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then 4 / L else if i = 3 then -16 / L ^ 3 else if i = 5 then 24 / L ^ 5 else
  if i = 7 then -16 / L ^ 7 else if i = 9 then 4 / L ^ 9 else 0

/-- Coefficients of `η₃` on `|x| ≤ L`. -/
def c3 (L : ℝ) (i : ℕ) : ℝ :=
  if i = 3 then 32 / (3 * L ^ 3) else if i = 5 then -128 / (3 * L ^ 5) else if i = 7 then 64 / L ^ 7 else
  if i = 9 then -128 / (3 * L ^ 9) else if i = 11 then 32 / (3 * L ^ 11) else 0

theorem poly1_eq (hL : 0 < L) (x : ℝ) :
    bumpPoly (fun u => 4 * u) L x = ∑ i ∈ Finset.range 10, c1 L i * x ^ i := by
  have hL0 : L ≠ 0 := hL.ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1, bumpPoly]
  norm_num
  field_simp
  ring

theorem poly3_eq (hL : 0 < L) (x : ℝ) :
    bumpPoly (fun u => 32 / 3 * u ^ 3) L x = ∑ i ∈ Finset.range 12, c3 L i * x ^ i := by
  have hL0 : L ≠ 0 := hL.ne'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c3, bumpPoly]
  norm_num
  field_simp
  ring

theorem bump_eventuallyEq_poly (hL : 0 < L) : bump q L =ᶠ[𝓝 0] bumpPoly q L := by
  have hO : IsOpen {y : ℝ | |y| < L} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hO.mem_nhds (show |(0 : ℝ)| < L by simpa using hL)] with y hy using
    bump_eq_poly hL (le_of_lt hy)

theorem eta1_jet (hL : 0 < L) {k : ℕ} (hk : k < 10) :
    iteratedDeriv k (eta1 L) 0 = c1 L k * (k.factorial : ℝ) := by
  rw [eta1, (bump_eventuallyEq_poly hL).iteratedDeriv_eq k]
  rw [show bumpPoly (fun u => 4 * u) L = fun x => ∑ i ∈ Finset.range 10, c1 L i * x ^ i from
    funext (poly1_eq hL)]
  exact iteratedDeriv_poly_zero 10 (c1 L) hk

theorem eta3_jet (hL : 0 < L) {k : ℕ} (hk : k < 12) :
    iteratedDeriv k (eta3 L) 0 = c3 L k * (k.factorial : ℝ) := by
  rw [eta3, (bump_eventuallyEq_poly hL).iteratedDeriv_eq k]
  rw [show bumpPoly (fun u => 32 / 3 * u ^ 3) L = fun x => ∑ i ∈ Finset.range 12, c3 L i * x ^ i from
    funext (poly3_eq hL)]
  exact iteratedDeriv_poly_zero 12 (c3 L) hk

theorem eta1_d1 (hL : 0 < L) : iteratedDeriv 1 (eta1 L) 0 = 4 / L := by
  rw [eta1_jet hL (by norm_num)]; simp [c1]

theorem eta1_d3 (hL : 0 < L) : iteratedDeriv 3 (eta1 L) 0 = -96 / L ^ 3 := by
  rw [eta1_jet hL (by norm_num)]; simp [c1, Nat.factorial]; ring

theorem eta3_d1 (hL : 0 < L) : iteratedDeriv 1 (eta3 L) 0 = 0 := by
  rw [eta3_jet hL (by norm_num)]; simp [c3]

theorem eta3_d3 (hL : 0 < L) : iteratedDeriv 3 (eta3 L) 0 = 64 / L ^ 3 := by
  rw [eta3_jet hL (by norm_num)]; simp [c3, Nat.factorial]; field_simp; ring

theorem contDiff_eta1 : ContDiff ℝ 3 (eta1 L) := contDiff_bump (by fun_prop)
theorem contDiff_eta3 : ContDiff ℝ 3 (eta3 L) := contDiff_bump (by fun_prop)

theorem contDiffAt_eta1 (hL : 0 < L) {x : ℝ} (hx : x ≠ L) (hx' : x ≠ -L) (n : ℕ) :
    ContDiffAt ℝ n (eta1 L) x := contDiffAt_bump (by fun_prop) hL hx hx' n
theorem contDiffAt_eta3 (hL : 0 < L) {x : ℝ} (hx : x ≠ L) (hx' : x ≠ -L) (n : ℕ) :
    ContDiffAt ℝ n (eta3 L) x := contDiffAt_bump (by fun_prop) hL hx hx' n

theorem eta1_jet_bound (hL : 0 < L) (k : ℕ) :
    ∃ M : ℝ, ∀ x, x ≠ L → x ≠ -L → |iteratedDeriv k (eta1 L) x| ≤ M := bump_jet_bound (by fun_prop) hL k
theorem eta3_jet_bound (hL : 0 < L) (k : ℕ) :
    ∃ M : ℝ, ∀ x, x ≠ L → x ≠ -L → |iteratedDeriv k (eta3 L) x| ≤ M := bump_jet_bound (by fun_prop) hL k

theorem eta1_of_gt (hL : 0 < L) {x : ℝ} (hx : L < |x|) : eta1 L x = 0 := bump_eq_zero hL hx
theorem eta3_of_gt (hL : 0 < L) {x : ℝ} (hx : L < |x|) : eta3 L x = 0 := bump_eq_zero hL hx

end CWFlow.Hairclip.F3Def
