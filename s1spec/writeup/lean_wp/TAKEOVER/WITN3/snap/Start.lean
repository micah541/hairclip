import CWFlow.Hairclip.P2W2.Refl
import CWFlow.Hairclip.P2A.Start

/-!
# P2W3 1: the start (C7) on cells

`StartCert`: on every open cell the difference of the explicit sine polynomial `CE a₀ j` (one length `L96_lo`) and the base (reflected beyond `l`) is at most `S j`; the weights are
evaluated at cell ends; four sums of printed numbers.  Proved here: the derivatives of the sine sum, the shift to every length in `[L96_lo, L96_hi]` (coefficient sums, computed in the
kernel), the weighted norms.  Program: `TAKEOVER/WITN3/scripts/c7b.py`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P2W3

open CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.C1 Cert4Split P2K P2W P2A P2W2
open CWFlow.Hairclip.P2 hiding sg_cont

/-! ### Derivatives of a sine sum -/

/-- `j`-th derivative of `sinSum`. -/
def sinJ (j : ℕ) : List (ℕ × ℤ × ℤ) → ℝ → ℝ
  | [] => fun _ => 0
  | (n, m, e) :: rest => fun α => modeCoeff m e * (n : ℝ) ^ j * Real.sin ((n : ℝ) * α + j * (π / 2)) + sinJ j rest α

theorem sinJ_der (j : ℕ) (l : List (ℕ × ℤ × ℤ)) (α : ℝ) : HasDerivAt (sinJ j l) (sinJ (j + 1) l α) α := by
  induction l with
  | nil => exact hasDerivAt_const α 0
  | cons p rest ih =>
    obtain ⟨n, m, e⟩ := p
    have h1 : HasDerivAt (fun α : ℝ => (n : ℝ) * α + j * (π / 2)) n α := (((hasDerivAt_id α).const_mul (n : ℝ)).add_const _).congr_deriv (by ring)
    have h2 := (h1.sin.const_mul (modeCoeff m e * (n : ℝ) ^ j)).add ih
    refine h2.congr_deriv ?_
    have : Real.sin ((n : ℝ) * α + ((j + 1 : ℕ) : ℝ) * (π / 2)) = Real.cos ((n : ℝ) * α + j * (π / 2)) := by
      rw [← Real.sin_add_pi_div_two]; push_cast; congr 1; ring
    simp only [sinJ, this, pow_succ]; ring

theorem sinJ_zero (l : List (ℕ × ℤ × ℤ)) : sinJ 0 l = sinSum l := by
  induction l with
  | nil => rfl
  | cons p rest ih => obtain ⟨n, m, e⟩ := p; funext α; simp [sinJ, sinSum, ih]

theorem iter_sinSum (l : List (ℕ × ℤ × ℤ)) (j : ℕ) : iteratedDeriv j (sinSum l) = sinJ j l := by
  induction j with
  | zero => rw [iteratedDeriv_zero, sinJ_zero]
  | succ j ih => rw [iteratedDeriv_succ, ih]; exact funext fun α => (sinJ_der j l α).deriv

/-- `2^E ∑ |c_n| n^j` for exponents `≥ -E`. -/
def NB (E j : ℕ) : List (ℕ × ℤ × ℤ) → ℕ
  | [] => 0
  | (n, m, e) :: rest => m.natAbs * 2 ^ (e + E).toNat * n ^ j + NB E j rest

theorem sinJ_le (E j : ℕ) (l : List (ℕ × ℤ × ℤ)) (h : ∀ p ∈ l, 0 ≤ p.2.2 + E) (α : ℝ) : |sinJ j l α| ≤ (NB E j l : ℝ) / 2 ^ E := by
  induction l with
  | nil => simp [sinJ, NB]
  | cons p rest ih =>
    obtain ⟨n, m, e⟩ := p
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have he : (0 : ℤ) ≤ e + E := h _ List.mem_cons_self
    have h2 : |modeCoeff m e * (n : ℝ) ^ j * Real.sin ((n : ℝ) * α + j * (π / 2))| ≤ ((m.natAbs * 2 ^ (e + E).toNat * n ^ j : ℕ) : ℝ) / 2 ^ E := by
      have a : |modeCoeff m e| = ((m.natAbs * 2 ^ (e + E).toNat : ℕ) : ℝ) / 2 ^ E := by
        have : (2 : ℝ) ^ e = 2 ^ (e + E).toNat / 2 ^ E := by
          rw [eq_div_iff (by positivity), ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg he, ← zpow_add₀ two_ne_zero]
        unfold modeCoeff
        rw [abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) e), this]
        push_cast [Nat.cast_natAbs]; ring
      rw [abs_mul, abs_mul, a, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) j)]
      refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (le_of_eq ?_)
      push_cast; ring
    simp only [sinJ, NB]
    refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
    push_cast; ring

theorem modes_E : ∀ p ∈ modes96, (0 : ℤ) ≤ p.2.2 + (300 : ℕ) := by decide +kernel
theorem NB_num : NB 300 1 modes96 ≤ 230 * 2 ^ 300 ∧ NB 300 4 modes96 ≤ 370731130 * 2 ^ 300 ∧ NB 300 5 modes96 ≤ 82956982053 * 2 ^ 300 := by decide +kernel

theorem sinJ_num {j B : ℕ} (h : NB 300 j modes96 ≤ B * 2 ^ 300) (α : ℝ) : |sinJ j modes96 α| ≤ B := by
  refine (sinJ_le 300 j modes96 modes_E α).trans ((div_le_iff₀ (by positivity)).2 ?_)
  exact_mod_cast h

/-- `B`-Lipschitz. -/
theorem sinJ_lip {j B : ℕ} (h : NB 300 (j + 1) modes96 ≤ B * 2 ^ 300) (α β : ℝ) : |sinJ j modes96 α - sinJ j modes96 β| ≤ B * |α - β| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := sinJ j modes96) (f' := sinJ (j + 1) modes96) (C := (B : ℝ)) (s := univ)
    (fun x _ => (sinJ_der j modes96 x).hasDerivWithinAt) (fun x _ => sinJ_num h x) convex_univ (mem_univ β) (mem_univ α)
  simpa [Real.norm_eq_abs] using this

/-! ### The centre -/

/-- `ctr` as an explicit sine polynomial. -/
def CE (a : ℝ) (j : ℕ) (x : ℝ) : ℝ := -((if j = 0 then a * x else if j = 1 then a else 0) + a ^ j * sinJ j modes96 (π + a * x))
theorem ctr_eq (a : ℝ) (j : ℕ) (x : ℝ) : ctr a j x = CE a j x := by unfold ctr CE thbar96; rw [iter_sinSum]

/-- **Change of the length**, `j = 0, 4`. -/
theorem CE_shift {a a₀ δ x : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ a₀) (ha : 0 ≤ a) (a1 : a ≤ 7 / 1000) (a2 : a₀ ≤ 7 / 1000) (hd : |a - a₀| ≤ δ) :
    |CE a 0 x - CE a₀ 0 x| ≤ 231 * (δ * x) ∧ |CE a 4 x - CE a₀ 4 x| ≤ 4 * (7 / 1000) ^ 3 * 370731130 * δ + (7 / 1000) ^ 4 * 82956982053 * (δ * x) := by
  have dx : |π + a * x - (π + a₀ * x)| ≤ δ * x := by
    rw [show π + a * x - (π + a₀ * x) = (a - a₀) * x by ring, abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_right hd hx
  have d0 : 0 ≤ δ := (abs_nonneg _).trans hd
  constructor
  · have l := (sinJ_lip (j := 0) NB_num.1 (π + a * x) (π + a₀ * x)).trans (mul_le_mul_of_nonneg_left dx (by norm_num))
    have e : CE a 0 x - CE a₀ 0 x = -((a - a₀) * x) - (sinJ 0 modes96 (π + a * x) - sinJ 0 modes96 (π + a₀ * x)) := by simp only [CE, if_true, pow_zero]; ring
    have m : |-((a - a₀) * x)| ≤ δ * x := by rw [abs_neg, abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_right hd hx
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add m l).trans (le_of_eq ?_)); push_cast; ring
  · have l := (sinJ_lip (j := 4) NB_num.2.2 (π + a * x) (π + a₀ * x)).trans (mul_le_mul_of_nonneg_left dx (by norm_num))
    have b := sinJ_num NB_num.2.1 (π + a * x)
    have e : CE a 4 x - CE a₀ 4 x = -((a ^ 4 - a₀ ^ 4) * sinJ 4 modes96 (π + a * x)) - a₀ ^ 4 * (sinJ 4 modes96 (π + a * x) - sinJ 4 modes96 (π + a₀ * x)) := by
      simp only [CE]; norm_num; ring
    have p4 : |a ^ 4 - a₀ ^ 4| ≤ 4 * (7 / 1000) ^ 3 * δ := by
      rw [show a ^ 4 - a₀ ^ 4 = (a ^ 3 + a ^ 2 * a₀ + a * a₀ ^ 2 + a₀ ^ 3) * (a - a₀) by ring, abs_mul]
      refine mul_le_mul ?_ hd (abs_nonneg _) (by positivity)
      have q0 : 0 ≤ a ^ 3 + a ^ 2 * a₀ + a * a₀ ^ 2 + a₀ ^ 3 := by positivity
      rw [abs_of_nonneg q0]
      have r1 : a ^ 3 ≤ (7 / 1000) ^ 3 := by gcongr
      have r2 : a₀ ^ 3 ≤ (7 / 1000) ^ 3 := by gcongr
      have r3 : a ^ 2 * a₀ ≤ (7 / 1000) ^ 2 * (7 / 1000) := by gcongr
      have r4 : a * a₀ ^ 2 ≤ (7 / 1000) * (7 / 1000) ^ 2 := by gcongr
      linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 4)]
    have q1 := mul_le_mul p4 b (abs_nonneg _) (by positivity)
    have q2 := mul_le_mul (pow_le_pow_left₀ h0 a2 4) l (abs_nonneg _) (by positivity)
    push_cast at q1 q2
    linarith

/-! ### Weighted norms from cells -/

theorem wl2_cells {W f : ℝ → ℝ} {x V S : ℕ → ℝ} {n : ℕ} {B : ℝ} (hx : ∀ j < n, x j ≤ x (j + 1)) (hi : ∀ a b, IntervalIntegrable (fun y => W y * f y ^ 2) volume a b)
    (hV : ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)), W y ≤ V j) (hS : ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)), |f y| ≤ S j)
    (V0 : ∀ j < n, 0 ≤ V j) (B0 : 0 ≤ B) (hB : ∑ j ∈ Finset.range n, V j * S j ^ 2 * (x (j + 1) - x j) ≤ B ^ 2) : wl2 W (x 0) (x n) f ≤ B := by
  refine Real.sqrt_le_iff.2 ⟨B0, le_trans ?_ hB⟩
  rw [← intervalIntegral.sum_integral_adjacent_intervals fun j _ => hi _ _]
  refine Finset.sum_le_sum fun j hj => cell_sup (hx j (Finset.mem_range.1 hj)) (hi _ _) fun y hy => ?_
  have hj := Finset.mem_range.1 hj
  refine mul_le_mul (hV j hj y hy) ?_ (sq_nonneg _) (V0 j hj)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS j hj y hy) 2

/-! ### The certificate -/

/-- The base angle beyond `l`, by reflection. -/
def rf0 (th : ℕ → ℝ → ℝ) (l the x : ℝ) : ℝ := if x ≤ l then th 0 x else 2 * the - th 0 (2 * l - x)

/-- **C7 on cells.** `x`: cell ends; `S0, S4`: bounds of the difference; `V0, V4`: values of the weights at cell ends. -/
structure StartCert (lam l the : ℝ) (th : ℕ → ℝ → ℝ) (n : ℕ) (x S0 S4 V0 V4 : ℕ → ℝ) : Prop where
  lam0 : 0 < lam ∧ lam ≤ 5246 / 100000
  l1 : l ≤ 461
  len : |(L96_lo_q : ℝ) / (2 * lam) - l| ≤ nW * l ∧ |(L96_hi_q : ℝ) / (2 * lam) - l| ≤ nW * l
  x0 : x 0 = 0
  xn : x n = 19 / 10 * l
  mono : ∀ j < n, x j ≤ x (j + 1)
  d0 : ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)), |CE (2 * π * lam / L96_lo_q) 0 y - rf0 th l the y| ≤ S0 j
  d4 : ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)), |CE (2 * π * lam / L96_lo_q) 4 y - rf th l 4 y| ≤ S4 j
  w0 : ∀ j < n, wA rW (x j) * cz l (x j) ^ 2 ≤ V0 j
  w4 : ∀ j < n, wA rW (x j) * (sg (x (j + 1)) ^ 4 * cz l (x j) ^ 8) ≤ V4 j
  c0 : ∑ j ∈ Finset.range n, V0 j * (S0 j + 1e-16 * x (j + 1)) ^ 2 * (x (j + 1) - x j) ≤ (7e-16) ^ 2
  t0 : ∑ j ∈ Finset.range n, V0 j * (x (j + 1) - x j) ≤ (1.75) ^ 2
  c4 : ∑ j ∈ Finset.range n, V4 j * (S4 j + 1e-13) ^ 2 * (x (j + 1) - x j) ≤ (5e-9) ^ 2
  t4 : ∑ j ∈ Finset.range n, V4 j * (x (j + 1) - x j) ≤ 48000 ^ 2

theorem L96_pos : (482 / 10 : ℝ) ≤ L96_lo_q ∧ (L96_lo_q : ℝ) ≤ L96_hi_q ∧ (L96_hi_q : ℝ) ≤ (1 + 61 / 10 ^ 18) * L96_lo_q := by
  have h : (482 / 10 : ℚ) ≤ L96_lo_q ∧ L96_lo_q ≤ L96_hi_q ∧ L96_hi_q ≤ (1 + 61 / 10 ^ 18) * L96_lo_q := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 h.1; push_cast at this; exact this
  · exact_mod_cast h.2.1
  · have := (Rat.cast_le (K := ℝ)).2 h.2.2; push_cast at this; exact this

/-- **C7 from cells.** -/
theorem StartCert.switch {th thT : ℕ → ℝ → ℝ} {lam l lT the theT : ℝ} {n : ℕ} {x S0 S4 V0 V4 : ℕ → ℝ} (h : StartCert lam l the th n x S0 S4 V0 V4) (hR : RB th thT l lT the theT) :
    SwitchCert lam l th := by
  obtain ⟨l0, lh, hh⟩ := L96_pos
  have hl := hR.lpos
  have Lp : (0 : ℝ) < L96_lo_q := by linarith
  have hlam := h.lam0
  have lam0 := hlam.1
  set a₀ : ℝ := 2 * π * lam / L96_lo_q with ha₀
  have pi4 := Real.pi_lt_d4
  have pi0 := Real.pi_pos
  have a00 : 0 < a₀ := by positivity
  have a01 : a₀ ≤ 69 / 10000 := by
    rw [ha₀, div_le_iff₀ Lp]
    have := mul_le_mul (show 2 * π ≤ 2 * 3.1416 by linarith) hlam.2 hlam.1.le (by norm_num)
    linarith
  -- the numbers `a` of all lengths
  have hA : ∀ L ∈ Icc (L96_lo_q : ℝ) L96_hi_q, 0 < 2 * π * lam / L ∧ 2 * π * lam / L ≤ a₀ ∧ |2 * π * lam / L - a₀| ≤ 61 / 10 ^ 18 * a₀ := by
    intro L hL
    have L0 : 0 < L := Lp.trans_le hL.1
    have e1 : 2 * π * lam / L ≤ a₀ := div_le_div_of_nonneg_left (by positivity) Lp hL.1
    refine ⟨by positivity, e1, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 e1)]
    have e2 : a₀ * L96_lo_q = 2 * π * lam := by rw [ha₀]; field_simp
    have e3 : a₀ / (1 + 61 / 10 ^ 18) ≤ 2 * π * lam / L := by
      rw [div_le_div_iff₀ (by norm_num) L0, ← e2]
      have := mul_le_mul_of_nonneg_left (hL.2.trans hh) a00.le
      linarith
    have e4 : a₀ * (1 - 61 / 10 ^ 18) ≤ a₀ / (1 + 61 / 10 ^ 18) := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [a00]
    linarith
  -- the base beyond `l`
  have r0 : rf0 th l the = th 0 := by
    funext y; unfold rf0; split_ifs
    · rfl
    · have := hR.refl y; linarith
  have r4 : rf th l 4 = th 4 := hR.rf_eq (by norm_num) (by norm_num)
  have hm : ∀ j k, j ≤ k → k ≤ n → x j ≤ x k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (ih (by omega)).trans (h.mono k (by omega))
  have xpos : ∀ j ≤ n, 0 ≤ x j := fun j hj => h.x0 ▸ hm 0 j (Nat.zero_le _) hj
  have xle : ∀ j ≤ n, x j ≤ 876 := fun j hj => (hm j n hj le_rfl).trans (by rw [h.xn]; linarith [h.l1])
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have wc := wa_cont
  have oc : Continuous (om rW l) := wc.mul ((P2.sg_cont.pow 4).mul (zc.pow 8))
  have t0 := hR.jet.cont (j := 0) (by norm_num)
  have t4 := hR.jet.cont (j := 4) (by norm_num)
  have onn : ∀ y, 0 ≤ om rW l y := fun y => mul_nonneg (wa_pos y).le (mul_nonneg (pow_nonneg (sg_pos y).le _) (pow_nonneg (cz_nonneg l y) _))
  have W0 : ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)), wA rW y * cz l y ^ 2 ≤ V0 j := fun j hj y hy =>
    (mul_le_mul (wa_le (xpos j hj.le) hy.1.le) (pow_le_pow_left₀ (cz_nonneg _ _) (cz_anti hl hy.1.le) 2) (sq_nonneg _) (wa_pos _).le).trans (h.w0 j hj)
  have W4 : ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)), om rW l y ≤ V4 j := fun j hj y hy =>
    (mul_le_mul (wa_le (xpos j hj.le) hy.1.le) (mul_le_mul (pow_le_pow_left₀ (sg_pos _).le (sg_le ((xpos j hj.le).trans hy.1.le) hy.2.le) 4)
      (pow_le_pow_left₀ (cz_nonneg _ _) (cz_anti hl hy.1.le) 8) (pow_nonneg (cz_nonneg _ _) _) (pow_nonneg (sg_pos _).le _))
      (mul_nonneg (pow_nonneg (sg_pos _).le _) (pow_nonneg (cz_nonneg _ _) _)) (wa_pos _).le).trans (h.w4 j hj)
  have v0 : ∀ j < n, 0 ≤ V0 j := fun j hj => (mul_nonneg (wa_pos _).le (sq_nonneg _)).trans (h.w0 j hj)
  have v4 : ∀ j < n, 0 ≤ V4 j := fun j hj => (mul_nonneg (wa_pos _).le (mul_nonneg (pow_nonneg (sg_pos _).le _) (pow_nonneg (cz_nonneg _ _) _))).trans (h.w4 j hj)
  have key : ∀ L ∈ Icc (L96_lo_q : ℝ) L96_hi_q, ∀ j < n, ∀ y ∈ Ioo (x j) (x (j + 1)),
      |ctr (2 * π * lam / L) 0 y - th 0 y| ≤ S0 j + 1e-16 * x (j + 1) ∧ |ctr (2 * π * lam / L) 4 y - th 4 y| ≤ S4 j + 1e-13 := by
    intro L hL j hj y hy
    obtain ⟨p1, p2, p3⟩ := hA L hL
    have y0 : 0 ≤ y := (xpos j hj.le).trans hy.1.le
    have y1 : y ≤ 876 := hy.2.le.trans (xle (j + 1) hj)
    have d : 61 / 10 ^ 18 * a₀ ≤ 421 / 10 ^ 21 := by linarith
    obtain ⟨s0, s4⟩ := CE_shift y0 a00.le p1.le (by linarith) (by linarith) (p3.trans d)
    have b0 := h.d0 j hj y hy
    have b4 := h.d4 j hj y hy
    rw [r0] at b0
    rw [r4] at b4
    rw [ctr_eq, ctr_eq]
    constructor
    · refine (abs_sub_le _ (CE a₀ 0 y) _).trans ?_
      have : (231 : ℝ) * (421 / 10 ^ 21 * y) ≤ 1e-16 * x (j + 1) := by have := hy.2; norm_num; linarith
      linarith
    · refine (abs_sub_le _ (CE a₀ 4 y) _).trans ?_
      have : 4 * (7 / 1000 : ℝ) ^ 3 * 370731130 * (421 / 10 ^ 21) + (7 / 1000) ^ 4 * 82956982053 * (421 / 10 ^ 21 * y) ≤ 1e-13 := by norm_num at y1 ⊢; linarith
      linarith
  refine { len := fun L hL => ?_, n0 := fun L hL => ⟨7e-16, (e96 0 : ℝ) * 1.75, ?_, ?_, ?_⟩, n4 := fun L hL => ⟨5e-9, (2 * π * lam / L) ^ 4 * (e96 4 : ℝ) * 48000, ?_, ?_, ?_⟩ }
  · obtain ⟨e1, e2⟩ := h.len
    have l2 : 0 < 2 * lam := by linarith
    have f1 := div_le_div_of_nonneg_right hL.1 l2.le
    have f2 := div_le_div_of_nonneg_right hL.2 l2.le
    exact abs_le.2 ⟨(abs_le.1 e1).1.trans (by linarith), le_trans (by linarith) (abs_le.1 e2).2⟩
  · unfold e96; norm_num
  · rw [← h.xn, ← h.x0]
    have g : Continuous fun y => ctr (2 * π * lam / L) 0 y - th 0 y := (ctr_cont _ _).sub t0
    have e : wl2 (wA rW) (x 0) (x n) (fun y => cz l y * (ctr (2 * π * lam / L) 0 y - th 0 y)) = wl2 (fun y => wA rW y * cz l y ^ 2) (x 0) (x n) (fun y => ctr (2 * π * lam / L) 0 y - th 0 y) := by
      unfold wl2; congr 1; exact intervalIntegral.integral_congr fun y _ => by ring
    rw [e]
    exact wl2_cells h.mono (fun a b => ((wc.mul (zc.pow 2)).mul (g.pow 2)).intervalIntegrable a b) W0 (fun j hj y hy => (key L hL j hj y hy).1) v0 (by norm_num) h.c0
  · refine mul_le_mul_of_nonneg_left ?_ (by unfold e96; norm_num)
    rw [← h.xn, ← h.x0]
    have e : wl2 (wA rW) (x 0) (x n) (fun y => cz l y) = wl2 (fun y => wA rW y * cz l y ^ 2) (x 0) (x n) (fun _ => 1) := by
      unfold wl2; congr 1; exact intervalIntegral.integral_congr fun y _ => by ring
    rw [e]
    exact wl2_cells (S := fun _ => 1) h.mono (fun a b => ((wc.mul (zc.pow 2)).mul continuous_const).intervalIntegrable a b) W0
      (fun j hj y hy => by simp) v0 (by norm_num) (by simpa using h.t0)
  · obtain ⟨p1, p2, -⟩ := hA L hL
    have := pow_le_pow_left₀ p1.le (p2.trans a01) 4
    have e : (e96 4 : ℝ) = 2.9634409772e-6 := by unfold e96; simp
    rw [e]
    generalize (2 * π * lam / L) ^ 4 = A at this ⊢
    norm_num at this ⊢; linarith
  · rw [← h.xn, ← h.x0]
    have g : Continuous fun y => ctr (2 * π * lam / L) 4 y - th 4 y := (ctr_cont _ _).sub t4
    exact wl2_cells h.mono (fun a b => (oc.mul (g.pow 2)).intervalIntegrable a b) W4 (fun j hj y hy => (key L hL j hj y hy).2) v4 (by norm_num) h.c4
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg (hA L hL).1.le _) (by unfold e96; simp; norm_num))
    rw [← h.xn, ← h.x0]
    exact wl2_cells (S := fun _ => 1) h.mono (fun a b => (oc.mul continuous_const).intervalIntegrable a b) W4 (fun j hj y hy => by simp) v4 (by norm_num) (by simpa using h.t4)

/-- info: 'CWFlow.Hairclip.P2W3.StartCert.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StartCert.switch

end CWFlow.Hairclip.P2W3
