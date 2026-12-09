import CWFlow.Hairclip.LemmaU.Weight
import CWFlow.Hairclip.HandOff
import CWFlow.Hairclip.H6.Numbers
import CWFlow.Hairclip.Zone3V2.Lit

/-!
# Zone III v2, N2 and N3: the extended-window weight and the strip constants

`Z0/Z0_REVIEW.md` §3.2–3.3 (route B, `GZ_H6/GZ_H6_REPORT.md` "Decisions"), with the literals of
`GZ_H6/out/LITERAL_TABLE.md`. Pure numbers and one-variable calculus; no flow.

* N2 `wminExt_le_WU`: `W(σ) ≥ 0.715876` on the **extended window** `σ ∈ [−ln(150/145), ℓ₁]`
  (the `ρ = 150λ₁` window of U-fine extended down to present radius `145λ₁`). Proof as `LemmaU.WU_ge_wmin`:
  `x = e^{4σ} ∈ [(145/150)⁴, 81/16]`, the denominator `c/x + 1 + c(16/81)x` (`c = e^{−6/5} ≤ 1/3.3201`) is at most
  its value at the left end, because `(x − x₀)((16/81) x x₀ − 1) ≤ 0` there.
* N3 `strip_numbers`: the strip constants of the window Sobolev bound with the extended weight,
  `S₀ ≤ 0.0108035`, `S₁ ≤ 0.0904424` (`S_k = (B_k/(w ℓ₁) + 2√(B_k B_{k+1})/w)^{1/2}`, `B = B̂^fine`,
  `w = wminExt`), `U(α₁, 225) ≤ 0.050344`, `U(α₁, 253) ≤ 0.0567726`, `F₀ = U(253) + S₀ ≤ 0.0675761`,
  `D₁ = p U + S₁ ≤ (0.142025, 0.148612)`, and the three strip outputs of route B:
  `sS = tan(arctan F₀ + arctan AX_cone) ≤ 0.163`, `kS ≤ 0.051`, `nS ≤ 0.0589`
  (the formulas `stripSS`, `stripKS`, `stripNS`, `nWin` below; `nWin`/`stripNS` = `zone3.py strip_part`, as replayed
  by `gz_h6.py` `Model.strip`).

`y^{p} = y · y^{123/5000}` is bounded through `y^{123} ≤ q^{5000}`, checked by `decide +kernel` on natural numbers.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open Step3 Step3.LemmaU H6

/-! ### `ℓ₁ ≥ 0.40546` -/

theorem ell1_ge : (0.40546 : ℝ) ≤ ell1 := by
  unfold ell1
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := 0.40546) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 10) (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2 ⊢
  linarith

/-! ### N2: the extended-window weight -/

/-- `e^{4 · (−ln(150/145))} = (145/150)⁴`. -/
theorem exp_four_neg_log : Real.exp (4 * -Real.log (150 / 145)) = (145 / 150) ^ 4 := by
  have e : 4 * -Real.log (150 / 145) = Real.log ((145 / 150) ^ 4) := by
    rw [Real.log_pow, show (145 / 150 : ℝ) = (150 / 145)⁻¹ by norm_num, Real.log_inv]; push_cast; ring
  rw [e, Real.exp_log (by norm_num)]

/-- **N2.** `wminExt ≤ W(σ)` on the extended window `[−ln(150/145), ℓ₁]`. -/
theorem wminExt_le_WU {σ : ℝ} (hσ : σ ∈ Icc (-Real.log (150 / 145)) ell1) : wminExt ≤ WU σ := by
  have hx0 : (145 / 150 : ℝ) ^ 4 ≤ Real.exp (4 * σ) := by
    rw [← exp_four_neg_log]; exact Real.exp_le_exp.mpr (by linarith [hσ.1])
  have hx1 : Real.exp (4 * σ) ≤ 81 / 16 := by
    rw [← exp_four_ell1]; exact Real.exp_le_exp.mpr (by linarith [hσ.2])
  have hc0 := Real.exp_pos (-(6 / 5))
  have hc : Real.exp (-(6 / 5)) * 3.3201 ≤ 1 := by
    rw [Real.exp_neg]
    have := exp_six_fifths_ge
    have hp := Real.exp_pos (6 / 5)
    rw [inv_mul_le_iff₀ hp]; linarith
  set c := Real.exp (-(6 / 5))
  set x := Real.exp (4 * σ)
  set x0 : ℝ := (145 / 150) ^ 4 with hx0d
  have hx0p : 0 < x0 := by positivity
  have hxp : 0 < x := lt_of_lt_of_le hx0p hx0
  -- the denominator is at most its value at `x₀`
  have hkey : c / x + c * (16 / 81) * x ≤ c / x0 + c * (16 / 81) * x0 := by
    have hprod : (x - x0) * ((16 / 81) * x * x0 - 1) ≤ 0 := by
      have h1 : 0 ≤ x - x0 := by linarith
      have h2 : (16 / 81) * x * x0 - 1 ≤ 0 := by
        have : (16 / 81) * x * x0 ≤ (16 / 81) * (81 / 16) * x0 := by
          have := mul_le_mul_of_nonneg_right hx1 hx0p.le
          nlinarith
        have hx0v : x0 < 1 := by rw [hx0d]; norm_num
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have e : c / x + c * (16 / 81) * x - (c / x0 + c * (16 / 81) * x0) =
        c * ((x - x0) * ((16 / 81) * x * x0 - 1)) / (x * x0) := by
      field_simp; ring
    have : c * ((x - x0) * ((16 / 81) * x * x0 - 1)) / (x * x0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc0.le hprod) (by positivity)
    linarith
  have hv : c / x0 + c * (16 / 81) * x0 = c * (810000 / 707281 + 707281 / 4100625) := by
    rw [hx0d]; field_simp; norm_num
  rw [WU_eq]
  have hQpos : 0 < c / x + 1 + c * (16 / 81) * x := by positivity
  rw [le_inv_comm₀ (by norm_num [wminExt]) hQpos]
  have : c / x + 1 + c * (16 / 81) * x ≤ 1 + c * (810000 / 707281 + 707281 / 4100625) := by linarith
  refine this.trans ?_
  unfold wminExt
  nlinarith

/-! ### N3: the strip constants -/

/-- `S₀` of the window Sobolev bound with the extended weight `wminExt` (`LemmaU.S0U` with `w_min` replaced). -/
def S0X : ℝ := √(Bf 0 / (wminExt * ell1) + 2 * √(Bf 0 * Bf 1) / wminExt)

/-- `S₁` likewise. -/
def S1X : ℝ := √(Bf 1 / (wminExt * ell1) + 2 * √(Bf 1 * Bf 2) / wminExt)

/-- One strip window `[y₀, y₁]` (ray units) of the `L²` conversion (`zone3.py strip_part`):
`(√(B₂/w) + √(B₁/w)) y₀^{−3/2} + ((p² − p) U + 3(F₀ + sS) D₁²) ((y₀⁻³ − y₁⁻³)/3)^{1/2}`. -/
def nWin (y0 y1 U F0 D1 sS : ℝ) : ℝ :=
  (√(Bf 2 / wminExt) + √(Bf 1 / wminExt)) / (y0 * √y0)
    + ((pExp ^ 2 - pExp) * U + 3 * (F0 + sS) * D1 ^ 2) * √((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3)

/-- Route B strip slope: `tan(arctan F₀ + arctan A)`, `A` the `t₁` axis angle. -/
def stripSS (F0 A : ℝ) : ℝ := tanAdd F0 (Real.arctan A)

/-- Strip `L_c|k|` bound: `(1 + sS²)^{3/2} · 50 · max_w D₁/y₀` (windows `y₀ = 145`, `253/1.5`). -/
def stripKS (sS D11 D12 : ℝ) : ℝ := p32 (sq1 sS) * max (50 * D11 / Rlo) (50 * D12 / (253 / (3 / 2)))

/-- Strip `‖h_xxx‖_{L²}` bound: `(1 + sS²)² (1 + F₀²)^{1/4} 50^{3/2} (n₁² + n₂²)^{1/2}`. -/
def stripNS (sS F0s n1 n2 : ℝ) : ℝ := sq1 sS ^ 2 * √(√(sq1 F0s)) * p32 50 * √(n1 ^ 2 + n2 ^ 2)

/-- `tan(arctan s + arctan A) = (s + A)/(1 − sA)` for `sA < 1`. -/
theorem stripSS_eq {s A : ℝ} (h : s * A < 1) : stripSS s A = (s + A) / (1 - s * A) := by
  unfold stripSS tanAdd
  rw [Real.arctan_add h, Real.tan_arctan]

/-- `y^p ≤ y q` from `y^{123} ≤ q^{5000}`. -/
theorem rpow_pExp_le_of {y q : ℝ} (hy : 0 < y) (hq : 0 ≤ q) (h : y ^ 123 ≤ q ^ 5000) : y ^ pExp ≤ y * q := by
  have e : y ^ pExp = y * y ^ (123 / 5000 : ℝ) := by
    rw [show pExp = 1 + 123 / 5000 by norm_num [pExp], Real.rpow_add hy, Real.rpow_one]
  have hr : 0 ≤ y ^ (123 / 5000 : ℝ) := Real.rpow_nonneg hy.le _
  have hp : (y ^ (123 / 5000 : ℝ)) ^ (5000 : ℕ) = y ^ (123 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have h2 : y ^ (123 / 5000 : ℝ) ≤ q := by
    rw [← pow_le_pow_iff_left₀ hr hq (by norm_num : (5000 : ℕ) ≠ 0), hp]; exact h
  rw [e]; exact mul_le_mul_of_nonneg_left h2 hy.le

/-- A natural-number certificate `y^{123} · 10^{5000k} ≤ n^{5000}` gives `y^{123} ≤ (n/10^k)^{5000}` in `ℝ`. -/
theorem pow_cert {y n k : ℕ} (h : y ^ 123 * 10 ^ (5000 * k) ≤ n ^ 5000) :
    (y : ℝ) ^ 123 ≤ ((n : ℝ) / 10 ^ k) ^ 5000 := by
  have h' : ((y ^ 123 * 10 ^ (5000 * k) : ℕ) : ℝ) ≤ ((n ^ 5000 : ℕ) : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
  have hk : (0 : ℝ) < 10 ^ k := by positivity
  rw [div_pow, le_div_iff₀ (by positivity), ← pow_mul, mul_comm k 5000]
  exact h'

theorem U225_le : Uprof alpha1 225 ≤ U225 := by
  have hc : ((225 : ℕ) : ℝ) ^ 123 ≤ ((11425197 : ℕ) / 10 ^ 7 : ℝ) ^ 5000 := pow_cert (by decide +kernel)
  have hp := rpow_pExp_le_of (y := 225) (q := (11425197 : ℕ) / 10 ^ 7) (by norm_num) (by positivity)
    (by exact_mod_cast hc)
  unfold Uprof U225
  calc cU * alpha1 * (225 : ℝ) ^ pExp ≤ cU * alpha1 * (225 * ((11425197 : ℕ) / 10 ^ 7)) :=
        mul_le_mul_of_nonneg_left hp (by norm_num [cU, alpha1])
    _ ≤ 0.050344 := by norm_num [cU, alpha1]

theorem U253_le : Uprof alpha1 253 ≤ U253 := by
  have hc : ((253 : ℕ) : ℝ) ^ 123 ≤ ((1145821 : ℕ) / 10 ^ 6 : ℝ) ^ 5000 := pow_cert (by decide +kernel)
  have hp := rpow_pExp_le_of (y := 253) (q := (1145821 : ℕ) / 10 ^ 6) (by norm_num) (by positivity)
    (by exact_mod_cast hc)
  unfold Uprof U253
  calc cU * alpha1 * (253 : ℝ) ^ pExp ≤ cU * alpha1 * (253 * ((1145821 : ℕ) / 10 ^ 6)) :=
        mul_le_mul_of_nonneg_left hp (by norm_num [cU, alpha1])
    _ ≤ 0.0567726 := by norm_num [cU, alpha1]

theorem S0X_le : S0X ≤ S0s := by
  unfold S0X S0s
  have hell := ell1_ge
  have hq : √(Bf 0 * Bf 1) ≤ 178841 / 5000000000 := sqrt_le_q (by norm_num) (by norm_num [Bf])
  have h1 : Bf 0 / (wminExt * ell1) ≤ Bf 0 / (wminExt * 0.40546) :=
    div_le_div_of_nonneg_left (by norm_num [Bf]) (by norm_num [wminExt]) (by unfold wminExt; nlinarith)
  have h2 : 2 * √(Bf 0 * Bf 1) / wminExt ≤ 2 * (178841 / 5000000000) / wminExt :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num [wminExt])
  apply sqrt_le_q (by norm_num)
  have h3 : Bf 0 / (wminExt * 0.40546) + 2 * (178841 / 5000000000) / wminExt ≤ (0.0108035 : ℝ) ^ 2 := by
    norm_num [Bf, wminExt]
  linarith

theorem S1X_le : S1X ≤ S1s := by
  unfold S1X S1s
  have hell := ell1_ge
  have hq : √(Bf 1 * Bf 2) ≤ 2603977 / 1000000000 := sqrt_le_q (by norm_num) (by norm_num [Bf])
  have h1 : Bf 1 / (wminExt * ell1) ≤ Bf 1 / (wminExt * 0.40546) :=
    div_le_div_of_nonneg_left (by norm_num [Bf]) (by norm_num [wminExt]) (by unfold wminExt; nlinarith)
  have h2 : 2 * √(Bf 1 * Bf 2) / wminExt ≤ 2 * (2603977 / 1000000000) / wminExt :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num [wminExt])
  apply sqrt_le_q (by norm_num)
  have h3 : Bf 1 / (wminExt * 0.40546) + 2 * (2603977 / 1000000000) / wminExt ≤ (0.0904424 : ℝ) ^ 2 := by
    norm_num [Bf, wminExt]
  linarith

/-- `F₀` of the two windows (`U(α₁, y_b) + S₀`, `y_b = 225, 253`) are below the literal `F0s`. -/
theorem F0_le : U225 + S0s ≤ F0s ∧ U253 + S0s ≤ F0s := by
  norm_num [U225, U253, S0s, F0s]

/-- `D₁ = p U(α₁, y_b) + S₁` of the two windows. -/
theorem D1_le : pExp * U225 + S1s ≤ D1w1 ∧ pExp * U253 + S1s ≤ D1w2 := by
  norm_num [pExp, U225, U253, S1s, D1w1, D1w2]

theorem stripSS_le : stripSS F0s AXcone ≤ sSLit := by
  rw [stripSS_eq (by norm_num [F0s, AXcone])]
  norm_num [F0s, AXcone, sSLit]

theorem stripKS_le : stripKS sSLit D1w1 D1w2 ≤ kSLit := by
  unfold stripKS
  have hp : p32 (sq1 sSLit) ≤ sq1 sSLit * (506599 / 500000) :=
    p32_le (sq1_nonneg _) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num [sq1, sSLit]))
  have hm : max (50 * D1w1 / Rlo) (50 * D1w2 / (253 / (3 / 2))) ≤ 50 * D1w1 / Rlo :=
    max_le le_rfl (by norm_num [D1w1, D1w2, Rlo])
  have hm0 : 0 ≤ max (50 * D1w1 / Rlo) (50 * D1w2 / (253 / (3 / 2))) :=
    le_max_of_le_left (by norm_num [D1w1, Rlo])
  calc p32 (sq1 sSLit) * max (50 * D1w1 / Rlo) (50 * D1w2 / (253 / (3 / 2)))
      ≤ (sq1 sSLit * (506599 / 500000)) * (50 * D1w1 / Rlo) :=
        mul_le_mul hp hm hm0 (by norm_num [sq1, sSLit])
    _ ≤ kSLit := by norm_num [sq1, sSLit, D1w1, Rlo, kSLit]

theorem nWin_le {y0 y1 U F0 D1 r pw N : ℝ} (hy0 : 0 < y0) (hr0 : 0 < r) (hr : r ^ 2 ≤ y0)
    (hpw : (1 / y0 ^ 3 - 1 / y1 ^ 3) / 3 ≤ pw ^ 2) (hpw0 : 0 ≤ pw) (hc : 0 ≤ (pExp ^ 2 - pExp) * U + 3 * (F0 + sSLit) * D1 ^ 2)
    (hN : (37983 / 200000 + 47883 / 2500000) / (y0 * r) + ((pExp ^ 2 - pExp) * U + 3 * (F0 + sSLit) * D1 ^ 2) * pw ≤ N) :
    0 ≤ nWin y0 y1 U F0 D1 sSLit ∧ nWin y0 y1 U F0 D1 sSLit ≤ N := by
  have ha : √(Bf 2 / wminExt) ≤ 37983 / 200000 := sqrt_le_q (by norm_num) (by norm_num [Bf, wminExt])
  have hb : √(Bf 1 / wminExt) ≤ 47883 / 2500000 := sqrt_le_q (by norm_num) (by norm_num [Bf, wminExt])
  have hsr : r ≤ √y0 := (Real.le_sqrt hr0.le hy0.le).mpr hr
  have hden : y0 * r ≤ y0 * √y0 := mul_le_mul_of_nonneg_left hsr hy0.le
  have hden0 : 0 < y0 * r := mul_pos hy0 hr0
  have hnum0 : 0 ≤ √(Bf 2 / wminExt) + √(Bf 1 / wminExt) := by positivity
  have t1 : (√(Bf 2 / wminExt) + √(Bf 1 / wminExt)) / (y0 * √y0) ≤ (37983 / 200000 + 47883 / 2500000) / (y0 * r) :=
    (div_le_div_of_nonneg_left hnum0 hden0 hden).trans (div_le_div_of_nonneg_right (by linarith) hden0.le)
  have t2 : ((pExp ^ 2 - pExp) * U + 3 * (F0 + sSLit) * D1 ^ 2) * √((1 / y0 ^ 3 - 1 / y1 ^ 3) / 3) ≤
      ((pExp ^ 2 - pExp) * U + 3 * (F0 + sSLit) * D1 ^ 2) * pw :=
    mul_le_mul_of_nonneg_left (sqrt_le_q hpw0 hpw) hc
  unfold nWin
  refine ⟨by positivity, by linarith⟩

theorem stripNS_le :
    stripNS sSLit F0s (nWin 145 (253 / (3 / 2)) U225 (U225 + S0s) D1w1 sSLit)
      (nWin (253 / (3 / 2)) 253 U253 (U253 + S0s) D1w2 sSLit) ≤ nSLit := by
  obtain ⟨a0, a1⟩ := nWin_le (y0 := 145) (y1 := 253 / (3 / 2)) (U := U225) (F0 := U225 + S0s) (D1 := D1w1)
    (r := 24083 / 2000) (pw := 7987 / 40000000) (N := 0.00012271) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [pExp, U225, S0s, sSLit, D1w1])
    (by norm_num [pExp, U225, S0s, sSLit, D1w1])
  obtain ⟨b0, b1⟩ := nWin_le (y0 := 253 / (3 / 2)) (y1 := 253) (U := U253) (F0 := U253 + S0s) (D1 := D1w2)
    (r := 129871 / 10000) (pw := 221101 / 1000000000) (N := 0.000099138) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [pExp, U253, S0s, sSLit, D1w2])
    (by norm_num [pExp, U253, S0s, sSLit, D1w2])
  unfold stripNS
  set n1 := nWin 145 (253 / (3 / 2)) U225 (U225 + S0s) D1w1 sSLit
  set n2 := nWin (253 / (3 / 2)) 253 U253 (U253 + S0s) D1w2 sSLit
  have hq : √(n1 ^ 2 + n2 ^ 2) ≤ 789 / 5000000 := by
    apply sqrt_le_q (by norm_num)
    have := pow_le_pow_left₀ a0 a1 2
    have := pow_le_pow_left₀ b0 b1 2
    nlinarith
  have hr4 : √(sq1 F0s) ≤ 125285083 / 125000000 := sqrt_le_q (by norm_num) (by norm_num [sq1, F0s])
  have hr44 : √(√(sq1 F0s)) ≤ 10011397 / 10000000 :=
    (Real.sqrt_le_sqrt hr4).trans (sqrt_le_q (by norm_num) (by norm_num))
  have hp50 : p32 50 ≤ 50 * (707107 / 100000) := p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num))
  have hA : 0 ≤ sq1 sSLit ^ 2 := by positivity
  calc sq1 sSLit ^ 2 * √(√(sq1 F0s)) * p32 50 * √(n1 ^ 2 + n2 ^ 2)
      ≤ sq1 sSLit ^ 2 * (10011397 / 10000000) * (50 * (707107 / 100000)) * (789 / 5000000) := by
        gcongr
        · exact p32_nonneg (by norm_num)
    _ ≤ nSLit := by norm_num [sq1, sSLit, nSLit]

/-- **N3: the strip constants** (route B, `R_lo = 145`). -/
theorem strip_numbers :
    S0X ≤ S0s ∧ S1X ≤ S1s ∧ Uprof alpha1 225 ≤ U225 ∧ Uprof alpha1 253 ≤ U253 ∧
      (U225 + S0s ≤ F0s ∧ U253 + S0s ≤ F0s) ∧ (pExp * U225 + S1s ≤ D1w1 ∧ pExp * U253 + S1s ≤ D1w2) ∧
      stripSS F0s AXcone ≤ sSLit ∧ stripKS sSLit D1w1 D1w2 ≤ kSLit ∧
      stripNS sSLit F0s (nWin 145 (253 / (3 / 2)) U225 (U225 + S0s) D1w1 sSLit)
        (nWin (253 / (3 / 2)) 253 U253 (U253 + S0s) D1w2 sSLit) ≤ nSLit :=
  ⟨S0X_le, S1X_le, U225_le, U253_le, F0_le, D1_le, stripSS_le, stripKS_le, stripNS_le⟩

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Zone3V2.wminExt_le_WU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wminExt_le_WU
/-- info: 'CWFlow.Hairclip.Zone3V2.strip_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strip_numbers
/-- info: 'CWFlow.Hairclip.Zone3V2.stripSS_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stripSS_eq

end CWFlow.Hairclip.Zone3V2
