import CWFlow.Hairclip.P2K.Defs
import CWFlow.Hairclip.P2K.Outer
import CWFlow.Hairclip.ThetaL.Alg

/-!
# P2K: the matrix function `M` on `[0, X]`

`Mf T β X x`: the piecewise polynomial table on `[0, 35)`, the explicit formula `oE` on `[35, X]`.  Continuity and right derivative.
-/

open Set Matrix Real MeasureTheory Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.ThetaL (RTab eIx)

/-- `1/M_GG` on `[35, X]`. -/
def oD (al β X x : ℝ) : ℝ := 1 / 8 + al * (√35 / √x) + β * (√X - √x)

/-- The rounded values of `.06`, `-.05` at `x = 35`. -/
def bb1 : ℝ := 64424509 / 2 ^ 30
def bb2 : ℝ := -53687091 / 2 ^ 30

/-- Entry number `e` of `M` on `[35, X]`. -/
def oE (al β X : ℝ) (e : ℕ) (x : ℝ) : ℝ :=
  if e = 1 then bb1 else if e = 2 then bb2 else if e = 5 then -(10 * x / 35) else if e = 9 then (oD al β X x)⁻¹ else 0
def oE1 (al β X : ℝ) (e : ℕ) (x : ℝ) : ℝ :=
  if e = 5 then -(10 / 35) else if e = 9 then (al * √35 + β * x) / (2 * x * √x) / oD al β X x ^ 2 else 0

def mf (T : RTab) (β X : ℝ) (e : ℕ) (x : ℝ) : ℝ := if x < 35 then T.w ⌊2 * x⌋₊ e x else oE (alOf T β X) β X e x
def mf1 (T : RTab) (β X : ℝ) (e : ℕ) (x : ℝ) : ℝ := if x < 35 then T.dw ⌊2 * x⌋₊ e x else oE1 (alOf T β X) β X e x
def Mf (T : RTab) (β X : ℝ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => mf T β X (eIx i j) x
def dMf (T : RTab) (β X : ℝ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => mf1 T β X (eIx i j) x

/-- What the tables satisfy at `x = 35` and `x = 0`. -/
structure TabOK (T : RTab) : Prop where
  z : ∀ e : ℕ, e < 9 → T.Y 70 e = if e = 1 then bb1 else if e = 2 then bb2 else if e = 5 then -10 else 0
  g : 0 < T.Y 70 9
  tip : 0 ≤ T.Y 0 2

theorem tb_ok {R : RawT} (h : chkT R = true) : TabOK (tb R) := by
  simp only [chkT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · have e1 : (R.y.getD 70 []).getD e 0 = ((R.y.getD 70 []).take 9).getD e 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, he, if_true]
    simp only [tb, e1, h1, bb1, bb2]
    interval_cases e <;> norm_num
  · simp only [tb]; have : (0 : ℝ) < (((R.y.getD 70 []).getD 9 0 : ℤ) : ℝ) := by exact_mod_cast h2
    positivity
  · simp only [tb]; have : (0 : ℝ) ≤ (((R.y.getD 0 []).getD 2 0 : ℤ) : ℝ) := by exact_mod_cast h3
    positivity

theorem tabR_ok (n : ℕ) : TabOK (tb (tabR n)) := by
  refine tb_ok ?_
  have h := List.all_eq_true.1 tabs_ok
  unfold tabR
  rw [List.getD_eq_getElem?_getD]
  rcases hq : tabs[n]? with _ | R
  · exact h _ (by simp [tabs])
  · exact h _ (List.mem_of_getElem? hq)

theorem mix_ok {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {A B : RTab} (hA : TabOK A) (hB : TabOK B) : TabOK (mixT t A B) where
  z e he := by simp only [mixT, hA.z e he, hB.z e he]; ring
  g := by
    have a := hA.g
    have b := hB.g
    simp only [mixT]
    rcases h0.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) a.le) (mul_pos h b)
    · rw [← h]; linarith
  tip := add_nonneg (mul_nonneg (by linarith) hA.tip) (mul_nonneg h0 hB.tip)

theorem piece_ok {p : Piece} (hp : p ∈ pieces) : TabOK p.T ∧ 0 < p.β := by
  have h := List.all_eq_true.1 pieces_ok p hp
  simp only [chkP, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (p.t : ℝ) ≤ 64 := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < p.be := by exact_mod_cast h.2
  exact ⟨mix_ok (by positivity) (by linarith) (tabR_ok _) (tabR_ok _), by unfold Piece.β; positivity⟩

/-! ### Cells -/

theorem floor_cell {n : ℕ} {x : ℝ} (h1 : (n : ℝ) / 2 ≤ x) (h2 : x < ((n : ℝ) + 1) / 2) : ⌊2 * x⌋₊ = n :=
  (Nat.floor_eq_iff (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                        linarith)).2 ⟨by linarith, by linarith⟩

theorem w_cont (T : RTab) (n e : ℕ) : Continuous (T.w n e) :=
  continuous_iff_continuousAt.2 fun x => (T.w_hasDerivAt n e x).continuousAt

theorem cells_cont (T : RTab) (e n : ℕ) : ContinuousOn (fun x => T.w ⌊2 * x⌋₊ e x) (Icc 0 ((n : ℝ) / 2)) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_div, Icc_self]; exact continuousOn_singleton _ _
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have e1 : Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) / 2) = Icc 0 ((n : ℝ) / 2) ∪ Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2) :=
      (Icc_union_Icc_eq_Icc (by positivity) (by push_cast; linarith)).symm
    rw [e1]
    refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    refine (w_cont T n e).continuousOn.congr fun x hx => ?_
    push_cast at hx
    rcases hx.2.lt_or_eq with h | h
    · simp only [floor_cell hx.1 h]
    · have : ⌊2 * x⌋₊ = n + 1 := floor_cell (by push_cast; linarith) (by push_cast; linarith)
      simp only [this]
      exact (T.w_node n e h).symm

theorem w_35 (T : RTab) (e : ℕ) : T.w ⌊2 * (35 : ℝ)⌋₊ e 35 = T.Y 70 e := by
  have : ⌊2 * (35 : ℝ)⌋₊ = 70 := floor_cell (by norm_num) (by norm_num)
  rw [this]; simp only [RTab.w]; norm_num

/-! ### The outer formula -/

section outer

variable {al β X : ℝ}

theorem oD_pos (ha : 0 ≤ al) (hb : 0 < β) {x : ℝ} (hx : x ≤ X) : 1 / 8 ≤ oD al β X x := by
  have := mul_nonneg ha (div_nonneg (sqrt_nonneg 35) (sqrt_nonneg x))
  have := mul_nonneg hb.le (sub_nonneg.2 (sqrt_le_sqrt hx))
  unfold oD; linarith

theorem oD_der {x : ℝ} (hx : 0 < x) : HasDerivAt (oD al β X) (-((al * √35 + β * x) / (2 * x * √x))) x := by
  have s0 : √x ≠ 0 := (sqrt_pos.2 hx).ne'
  have ss : √x * √x = x := mul_self_sqrt hx.le
  have d := hasDerivAt_sqrt hx.ne'
  have h := ((((hasDerivAt_const x (√35)).div d s0).const_mul al).const_add (1 / 8)).add ((d.const_sub (√X)).const_mul β)
  refine h.congr_deriv ?_
  have e : x = √x ^ 2 := by rw [sq, ss]
  generalize hq : √x = q at *
  rw [e]
  field_simp
  ring

theorem oE_der (ha : 0 ≤ al) (hb : 0 < β) (e : ℕ) {x : ℝ} (hx : 0 < x) (hX : x ≤ X) : HasDerivAt (oE al β X e) (oE1 al β X e x) x := by
  have hp := oD_pos ha hb hX
  by_cases h5 : e = 5
  · subst h5
    simp only [oE1]; norm_num
    exact (((hasDerivAt_id x).const_mul 10).div_const 35).neg.congr_deriv (by norm_num)
  by_cases h9 : e = 9
  · subst h9
    simp only [oE1]; norm_num
    exact ((oD_der hx).inv (by linarith)).congr_deriv (by ring)
  · simp only [oE1, h5, h9, if_false]
    have : oE al β X e = fun _ => oE al β X e 0 := by funext y; simp [oE, h5, h9]
    rw [this]
    exact hasDerivAt_const _ _

end outer

theorem oE_35 {T : RTab} (hT : TabOK T) (β X : ℝ) {e : ℕ} (he : e < 10) : oE (alOf T β X) β X e 35 = T.Y 70 e := by
  rcases (show e < 9 ∨ e = 9 by omega) with h | h
  · rw [hT.z e h]; interval_cases e <;> simp [oE]
  · subst h
    have s : √(35 : ℝ) / √35 = 1 := div_self (sqrt_pos.2 (by norm_num)).ne'
    have : oD (alOf T β X) β X 35 = (T.Y 70 9)⁻¹ := by unfold oD alOf; rw [s]; ring
    simp [oE, this]

theorem eIx_lt (i j : Fin 4) : eIx i j < 10 := by fin_cases i <;> fin_cases j <;> decide

section glue

variable {T : RTab} {β X : ℝ}

theorem mf_cont (hT : TabOK T) (hX : 35 < X) (ha : 0 ≤ alOf T β X) (hb : 0 < β) {e : ℕ} (he : e < 10) :
    ContinuousOn (mf T β X e) (Icc 0 X) := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 35 by norm_num) hX.le]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have h := cells_cont T e 70
    rw [show ((70 : ℕ) : ℝ) / 2 = 35 by norm_num] at h
    refine h.congr fun x hx => ?_
    unfold mf
    split_ifs with h1
    · rfl
    · have : x = 35 := le_antisymm hx.2 (not_lt.1 h1)
      subst this
      simp only [w_35, oE_35 hT β X he]
  · refine ContinuousOn.congr (f := oE (alOf T β X) β X e) (fun x hx => ?_) fun x hx => ?_
    · exact (oE_der ha hb e (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
    · unfold mf; rw [if_neg (not_lt.2 hx.1)]

theorem mf_der (ha : 0 ≤ alOf T β X) (hb : 0 < β) (e : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 X) :
    HasDerivWithinAt (mf T β X e) (mf1 T β X e x) (Ioi x) x := by
  unfold mf1
  split_ifs with h
  · set n := ⌊2 * x⌋₊ with hn
    have h1 : (n : ℝ) ≤ 2 * x := Nat.floor_le (by linarith [hx.1])
    have h2 : 2 * x < n + 1 := Nat.lt_floor_add_one _
    refine (T.w_hasDerivAt n e x).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp only [mf, if_pos h, ← hn])
    have hU : Iio (min 35 (((n : ℝ) + 1) / 2)) ∈ 𝓝 x := Iio_mem_nhds (lt_min h (by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hy'
    rw [mem_Iio, lt_min_iff] at hy
    rw [mem_Ioi] at hy'
    simp only [mf, if_pos hy.1, floor_cell (n := n) (x := y) (by linarith) hy.2]
  · refine (oE_der ha hb e hx.1 hx.2.le).hasDerivWithinAt.congr (fun y hy => ?_) (by simp only [mf, if_neg h])
    have : ¬ y < 35 := not_lt.2 ((not_lt.1 h).trans (le_of_lt hy))
    simp only [mf, if_neg this]

end glue

/-- info: 'CWFlow.Hairclip.P2K.mf_der' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mf_der

end CWFlow.Hairclip.P2K
