import CWFlow.Hairclip.FluxM.Norm

/-!
# W3B (3): `F:lem:data` at one time, abstract form

Input (`OneHyp`): a function `w`, `C^∞` on `(28, ∞)`; the shell chart identity in jet form at every
`x ∈ (57, 60)`, `σ = x + c`,

  `|Dᵏg(σ) − (z_k(x) − d_k(x))| ≤ χ̄_k(x)`,  `Dᵏg(σ) = Dat k σ (g⁽ᵐ⁾(x))`, `g = w′`,

with `χ̄_k` the `ChartNum.shell` majorant (`chiB`: `A_k`, `B_{k i}(|g⁽ⁱ⁾| + |P⁽ⁱ⁾|)`, `B₄₂₂(2g″² + 2P″²)`), and
the shell norms `‖z_k‖ ≤ zq_k` (`k ≤ 2`), `‖z₃‖ ≤ Z₃`, `‖z₄‖ ≤ Z₄`, `‖Dᵏd‖ ≤ rD_k`, `‖P⁽ⁱ⁾‖ ≤ rP_i`,
`‖P″²‖ ≤ rP2sq`, `‖1‖ ≤ rS`.

Output (W3P §3 / `flux2_lemma_v44.tex:84–90`, Minkowski form `F:sec:impl` (i)):
`M₀² ≤ σ_max y₀²`, `σ_min M₁² ≤ y₁²`, `σ_min³ d₂₂² M₂² ≤ (r₂ + y₁)²`, and, given `M₂ ≤ M̄₂`,
`M₃ ≤ s₃ R₃`, `M₄ ≤ s₄ R₄` (`R₃ = Z₃ + c₃ + 3y₂ + 2y₁`; `R₄` with the level-3 bound inside and `s₂ = sup|g″|`).

No sorry/admit/axiom/native_decide; no number.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.FluxM

open CWFlow.Hairclip Step3 TipRay K6 EIS Flux3

/-- `Dᵏg` at `σ = x + c` from the `x`-jets of `g = w′`. -/
def Gd (c : ℝ) (w : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ChartSys.Dat k (x + c) (fun m => gj w m x)

/-- `σˡ g⁽ˡ⁾`. -/
def Hd (c : ℝ) (w : ℝ → ℝ) (l : ℕ) (x : ℝ) : ℝ := (x + c) ^ l * gj w l x

/-- The pointwise majorant of `χ_k` on the shell (`ChartNum.shell`; `b_i = g⁽ⁱ⁾ + P⁽ⁱ⁾`, `b₂² ≤ 2g″² + 2P″²`). -/
def chiB (w : ℝ → ℝ) (P : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => AshK 0
  | 1 => fun _ => AshK 1
  | 2 => fun x => AshK 2 + Bsh22 * (|gj w 2 x| + |P 2 x|)
  | 3 => fun x => AshK 3 + Bsh32 * (|gj w 2 x| + |P 2 x|) + Bsh33 * (|gj w 3 x| + |P 3 x|)
  | 4 => fun x => AshK 4 + Bsh42 * (|gj w 2 x| + |P 2 x|) + Bsh43 * (|gj w 3 x| + |P 3 x|) +
      Bsh44 * (|gj w 4 x| + |P 4 x|) + Bsh422 * (2 * gj w 2 x ^ 2 + 2 * P 2 x ^ 2)
  | _ => fun _ => 0

/-- **The one-time hypotheses.** -/
structure OneHyp (c : ℝ) (w : ℝ → ℝ) (z d P : ℕ → ℝ → ℝ) (r : MDataWit) (Z3 Z4 : ℝ) : Prop where
  hc : CB c
  w_smooth : ContDiffOn ℝ ∞ w (Ioi 28)
  z_cont : ∀ k ≤ 4, ContinuousOn (z k) (Icc (57 : ℝ) 60)
  d_cont : ∀ k ≤ 4, ContinuousOn (d k) (Icc (57 : ℝ) 60)
  P_cont : ∀ i ≤ 4, ContinuousOn (P i) (Icc (57 : ℝ) 60)
  ident : ∀ x ∈ Ioo (57 : ℝ) 60, ∀ k ≤ 4, |Gd c w k x - (z k x - d k x)| ≤ chiB w P k x
  z0 : Nn c (z 0) ≤ r.zq 0
  z1 : Nn c (z 1) ≤ r.zq 1
  z2 : Nn c (z 2) ≤ r.zq 2
  z3 : Nn c (z 3) ≤ Z3
  z4 : Nn c (z 4) ≤ Z4
  dk : ∀ k : Fin 5, Nn c (d k) ≤ r.rD k
  P2 : Nn c (P 2) ≤ r.rP2
  P3 : Nn c (P 3) ≤ r.rP3
  P4 : Nn c (P 4) ≤ r.rP4
  P2sq : Nn c (fun x => P 2 x ^ 2) ≤ r.rP2sq
  rS : 0 ≤ r.rS ∧ Sds ≤ r.rS ^ 2
  isq : 0 ≤ r.isq ∧ 1 ≤ r.isq ^ 2 * smin

section one

variable {c : ℝ} {w : ℝ → ℝ} {z d P : ℕ → ℝ → ℝ} {r : MDataWit} {Z3 Z4 : ℝ}

theorem Icc_sub_Ioi : Icc (57 : ℝ) 60 ⊆ Ioi 28 := fun x hx => by
  show (28 : ℝ) < x; linarith [hx.1]

theorem gj_cont (h : OneHyp c w z d P r Z3 Z4) (l : ℕ) : ContinuousOn (gj w l) (Icc (57 : ℝ) 60) :=
  (continuousOn_iteratedDeriv_of_cdo isOpen_Ioi h.w_smooth (l + 1)).mono Icc_sub_Ioi

theorem sig_cont : ContinuousOn (fun x : ℝ => x + c) (Icc (57 : ℝ) 60) :=
  (continuous_id.add continuous_const).continuousOn

theorem Gd_cont (h : OneHyp c w z d P r Z3 Z4) (k : ℕ) : ContinuousOn (Gd c w k) (Icc (57 : ℝ) 60) := by
  have g1 := gj_cont h 1; have g2 := gj_cont h 2; have g3 := gj_cont h 3; have g4 := gj_cont h 4
  have g0 := gj_cont h 0
  have s := sig_cont (c := c)
  rcases k with _ | _ | _ | _ | _ | k
  · exact g0
  · exact s.mul g1
  · exact (s.mul g1).add ((s.pow 2).mul g2)
  · exact ((s.mul g1).add ((continuousOn_const.mul (s.pow 2)).mul g2)).add ((s.pow 3).mul g3)
  · exact (((s.mul g1).add ((continuousOn_const.mul (s.pow 2)).mul g2)).add
      ((continuousOn_const.mul (s.pow 3)).mul g3)).add ((s.pow 4).mul g4)
  · exact continuousOn_const

theorem Hd_cont (h : OneHyp c w z d P r Z3 Z4) (l : ℕ) : ContinuousOn (Hd c w l) (Icc (57 : ℝ) 60) :=
  (sig_cont.pow l).mul (gj_cont h l)

/-! ### `‖Dᵏg‖` from the chart identity -/

theorem one_le_rS (h : OneHyp c w z d P r Z3 Z4) : Nn c (fun _ => 1) ≤ r.rS := Nn_one_le h.hc h.rS.1 h.rS.2

theorem nG0 (h : OneHyp c w z d P r Z3 Z4) : Nn c (Gd c w 0) ≤ r.y0 := by
  have hb := Nn_le_sum h.hc (F := Gd c w 0) ![z 0, d 0, fun _ => 1] ![1, 1, AshK 0]
    (fun i => by fin_cases i <;> simp <;> exact (consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 0))
    (Gd_cont h 0) (fun i => by
      fin_cases i
      · exact h.z_cont 0 (by norm_num)
      · exact h.d_cont 0 (by norm_num)
      · exact continuousOn_const)
    (fun x hx => by
      have hi := h.ident x hx 0 (by norm_num)
      simp only [Fin.sum_univ_three, Matrix.cons_val, chiB] at hi ⊢
      have := abs_sub (z 0 x) (d 0 x)
      rw [abs_one, mul_one]
      have e : |Gd c w 0 x| ≤ |Gd c w 0 x - (z 0 x - d 0 x)| + |z 0 x - d 0 x| := by
        have := abs_add_le (Gd c w 0 x - (z 0 x - d 0 x)) (z 0 x - d 0 x); simpa using this
      linarith)
  simp only [Fin.sum_univ_three, Matrix.cons_val, one_mul] at hb
  have e1 := h.z0; have e2 : Nn c (d 0) ≤ r.rD 0 := h.dk 0; have e3 := one_le_rS h
  have hA := consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 0
  unfold MDataWit.y0
  have := mul_le_mul_of_nonneg_left e3 hA
  linarith

theorem nG1 (h : OneHyp c w z d P r Z3 Z4) : Nn c (Gd c w 1) ≤ r.y1 := by
  have hb := Nn_le_sum h.hc (F := Gd c w 1) ![z 1, d 1, fun _ => 1] ![1, 1, AshK 1]
    (fun i => by fin_cases i <;> simp <;> exact (consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 1))
    (Gd_cont h 1) (fun i => by
      fin_cases i
      · exact h.z_cont 1 (by norm_num)
      · exact h.d_cont 1 (by norm_num)
      · exact continuousOn_const)
    (fun x hx => by
      have hi := h.ident x hx 1 (by norm_num)
      simp only [Fin.sum_univ_three, Matrix.cons_val, chiB] at hi ⊢
      have := abs_sub (z 1 x) (d 1 x)
      rw [abs_one, mul_one]
      have e : |Gd c w 1 x| ≤ |Gd c w 1 x - (z 1 x - d 1 x)| + |z 1 x - d 1 x| := by
        have := abs_add_le (Gd c w 1 x - (z 1 x - d 1 x)) (z 1 x - d 1 x); simpa using this
      linarith)
  simp only [Fin.sum_univ_three, Matrix.cons_val, one_mul] at hb
  have e1 := h.z1; have e2 : Nn c (d 1) ≤ r.rD 1 := h.dk 1; have e3 := one_le_rS h
  have hA := consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 1
  unfold MDataWit.y1
  have := mul_le_mul_of_nonneg_left e3 hA
  linarith

theorem nG2 (h : OneHyp c w z d P r Z3 Z4) :
    Nn c (Gd c w 2) ≤ r.zq 2 + r.rD 2 + AshK 2 * r.rS + Bsh22 * (Nn c (gj w 2) + r.rP2) := by
  obtain ⟨-, -, -, -, -, -, hB22, -⟩ := consts_pos
  have hA := consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 2
  have hb := Nn_le_sum h.hc (F := Gd c w 2) ![z 2, d 2, fun _ => 1, gj w 2, P 2] ![1, 1, AshK 2, Bsh22, Bsh22]
    (fun i => by fin_cases i <;> simp <;> assumption)
    (Gd_cont h 2) (fun i => by
      fin_cases i
      · exact h.z_cont 2 (by norm_num)
      · exact h.d_cont 2 (by norm_num)
      · exact continuousOn_const
      · exact gj_cont h 2
      · exact h.P_cont 2 (by norm_num))
    (fun x hx => by
      have hi := h.ident x hx 2 (by norm_num)
      simp only [Fin.sum_univ_five, Matrix.cons_val, chiB] at hi ⊢
      have := abs_sub (z 2 x) (d 2 x)
      rw [abs_one, mul_one]
      have e : |Gd c w 2 x| ≤ |Gd c w 2 x - (z 2 x - d 2 x)| + |z 2 x - d 2 x| := by
        have := abs_add_le (Gd c w 2 x - (z 2 x - d 2 x)) (z 2 x - d 2 x); simpa using this
      linarith)
  simp only [Fin.sum_univ_five, Matrix.cons_val, one_mul] at hb
  have e1 := h.z2; have e2 : Nn c (d 2) ≤ r.rD 2 := h.dk 2; have e3 := one_le_rS h
  have := mul_le_mul_of_nonneg_left e3 hA
  have := mul_le_mul_of_nonneg_left h.P2 hB22
  nlinarith

theorem nG3 (h : OneHyp c w z d P r Z3 Z4) :
    Nn c (Gd c w 3) ≤ Z3 + r.rD 3 + AshK 3 * r.rS + Bsh32 * (Nn c (gj w 2) + r.rP2) +
      Bsh33 * (Nn c (gj w 3) + r.rP3) := by
  obtain ⟨-, -, -, -, -, -, -, hB32, hB33, -⟩ := consts_pos
  have hA := consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 3
  have hb := Nn_le_sum h.hc (F := Gd c w 3) ![z 3, d 3, fun _ => 1, gj w 2, P 2, gj w 3, P 3]
    ![1, 1, AshK 3, Bsh32, Bsh32, Bsh33, Bsh33]
    (fun i => by fin_cases i <;> simp <;> assumption)
    (Gd_cont h 3) (fun i => by
      fin_cases i
      · exact h.z_cont 3 (by norm_num)
      · exact h.d_cont 3 (by norm_num)
      · exact continuousOn_const
      · exact gj_cont h 2
      · exact h.P_cont 2 (by norm_num)
      · exact gj_cont h 3
      · exact h.P_cont 3 (by norm_num))
    (fun x hx => by
      have hi := h.ident x hx 3 (by norm_num)
      simp only [Fin.sum_univ_seven, Matrix.cons_val, chiB] at hi ⊢
      have := abs_sub (z 3 x) (d 3 x)
      rw [abs_one, mul_one]
      have e : |Gd c w 3 x| ≤ |Gd c w 3 x - (z 3 x - d 3 x)| + |z 3 x - d 3 x| := by
        have := abs_add_le (Gd c w 3 x - (z 3 x - d 3 x)) (z 3 x - d 3 x); simpa using this
      linarith)
  simp only [Fin.sum_univ_seven, Matrix.cons_val, one_mul] at hb
  have e1 := h.z3; have e2 : Nn c (d 3) ≤ r.rD 3 := h.dk 3; have e3 := one_le_rS h
  have := mul_le_mul_of_nonneg_left e3 hA
  have := mul_le_mul_of_nonneg_left h.P2 hB32
  have := mul_le_mul_of_nonneg_left h.P3 hB33
  nlinarith

theorem nG4 (h : OneHyp c w z d P r Z3 Z4) :
    Nn c (Gd c w 4) ≤ Z4 + r.rD 4 + AshK 4 * r.rS + Bsh42 * (Nn c (gj w 2) + r.rP2) +
      Bsh43 * (Nn c (gj w 3) + r.rP3) + Bsh44 * (Nn c (gj w 4) + r.rP4) +
      Bsh422 * (2 * Nn c (fun x => gj w 2 x ^ 2) + 2 * r.rP2sq) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hB42, hB43, hB44, hB422, -⟩ := consts_pos
  have hA := consts_pos.2.2.2.2.2.2.2.2.2.2.2.2.2 4
  have h2B : 0 ≤ 2 * Bsh422 := by positivity
  have hb := Nn_le_sum h.hc (F := Gd c w 4)
    ![z 4, d 4, fun _ => 1, gj w 2, P 2, gj w 3, P 3, gj w 4, P 4, fun x => gj w 2 x ^ 2, fun x => P 2 x ^ 2]
    ![1, 1, AshK 4, Bsh42, Bsh42, Bsh43, Bsh43, Bsh44, Bsh44, 2 * Bsh422, 2 * Bsh422]
    (fun i => by fin_cases i <;> simp <;> first | assumption | positivity)
    (Gd_cont h 4) (fun i => by
      fin_cases i
      · exact h.z_cont 4 (by norm_num)
      · exact h.d_cont 4 (by norm_num)
      · exact continuousOn_const
      · exact gj_cont h 2
      · exact h.P_cont 2 (by norm_num)
      · exact gj_cont h 3
      · exact h.P_cont 3 (by norm_num)
      · exact gj_cont h 4
      · exact h.P_cont 4 (by norm_num)
      · exact (gj_cont h 2).pow 2
      · exact (h.P_cont 2 (by norm_num)).pow 2)
    (fun x hx => by
      have hi := h.ident x hx 4 (by norm_num)
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, chiB] at hi ⊢
      have := abs_sub (z 4 x) (d 4 x)
      rw [abs_one, mul_one, abs_of_nonneg (sq_nonneg (gj w 2 x)), abs_of_nonneg (sq_nonneg (P 2 x))]
      have e : |Gd c w 4 x| ≤ |Gd c w 4 x - (z 4 x - d 4 x)| + |z 4 x - d 4 x| := by
        have := abs_add_le (Gd c w 4 x - (z 4 x - d 4 x)) (z 4 x - d 4 x); simpa using this
      linarith)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, one_mul] at hb
  have e1 := h.z4; have e2 : Nn c (d 4) ≤ r.rD 4 := h.dk 4; have e3 := one_le_rS h
  have := mul_le_mul_of_nonneg_left e3 hA
  have := mul_le_mul_of_nonneg_left h.P2 hB42
  have := mul_le_mul_of_nonneg_left h.P3 hB43
  have := mul_le_mul_of_nonneg_left h.P4 hB44
  have := mul_le_mul_of_nonneg_left h.P2sq h2B
  nlinarith

/-! ### `σˡ g⁽ˡ⁾` -/

theorem Hd_eq (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    Hd c w 1 x = Gd c w 1 x ∧ Hd c w 2 x = Gd c w 2 x - Gd c w 1 x ∧
      Hd c w 3 x = Gd c w 3 x - 3 * Gd c w 2 x + 2 * Gd c w 1 x ∧
      Hd c w 4 x = Gd c w 4 x - 6 * Gd c w 3 x + 11 * Gd c w 2 x - 6 * Gd c w 1 x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Hd, Gd, pow_one]; exact H_one (x + c) (fun m => gj w m x)
  · simp only [Hd, Gd]; exact H_two (x + c) (fun m => gj w m x)
  · simp only [Hd, Gd]; exact H_three (x + c) (fun m => gj w m x)
  · simp only [Hd, Gd]; exact H_four (x + c) (fun m => gj w m x)

/-- `‖g⁽ˡ⁾‖ ≤ σ_min⁻ˡ ‖σˡ g⁽ˡ⁾‖`. -/
theorem nGj_le (h : OneHyp c w z d P r Z3 Z4) (l : ℕ) :
    Nn c (gj w l) ≤ 1 / smin ^ l * Nn c (Hd c w l) := by
  have hs : 0 < smin := consts_pos.1
  have hb := Nn_le_sum h.hc (F := gj w l) ![Hd c w l] ![1 / smin ^ l] (fun i => by fin_cases i; simp; positivity)
    (gj_cont h l) (fun i => by fin_cases i; exact Hd_cont h l) (fun x hx => by
      simp only [Fin.sum_univ_one, Matrix.cons_val]
      have hx' := Ioo_subset_Icc_self hx
      have hσ := sig_lo h.hc hx'
      have hσ0 : 0 < x + c := sig_pos h.hc hx'
      rw [Hd, abs_mul, abs_of_pos (pow_pos hσ0 l), ← mul_assoc, div_mul_eq_mul_div, one_mul]
      exact le_mul_of_one_le_left (abs_nonneg _)
        ((one_le_div (pow_pos hs l)).2 (pow_le_pow_left₀ hs.le hσ l)))
  simpa only [Fin.sum_univ_one, Matrix.cons_val] using hb

/-- `M_l² ≤ σ_min^{1−2l} ‖σˡ g⁽ˡ⁾‖²` (`l ≥ 1`). -/
theorem mor_le (h : OneHyp c w z d P r Z3 Z4) {l : ℕ} (hl : 1 ≤ l) :
    U1P.MOR w l ^ 2 ≤ 1 / smin ^ (2 * l - 1) * Nn c (Hd c w l) ^ 2 := by
  have hs : 0 < smin := consts_pos.1
  refine MOR_sq_le h.hc (by positivity) (gj_cont h l) (Hd_cont h l) fun x hx => ?_
  have hσ := sig_lo h.hc hx
  have hσ0 : 0 < x + c := sig_pos h.hc hx
  have hp : 0 < (x + c) ^ (2 * l - 1) := pow_pos hσ0 _
  have hsp : smin ^ (2 * l - 1) ≤ (x + c) ^ (2 * l - 1) := pow_le_pow_left₀ hs.le hσ _
  have e : (x + c) ^ (2 * l) = (x + c) * (x + c) ^ (2 * l - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : gj w l x ^ 2 = Wt c x * Hd c w l x ^ 2 / (x + c) ^ (2 * l - 1) := by
    unfold Wt Hd
    rw [mul_pow, ← pow_mul, mul_comm l 2, e]
    field_simp
  rw [key, div_eq_mul_inv, mul_comm (1 / smin ^ (2 * l - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Wt_nonneg h.hc x hx) (sq_nonneg _))
  rw [one_div]
  exact inv_anti₀ (pow_pos hs _) hsp

theorem mor0_le (h : OneHyp c w z d P r Z3 Z4) : U1P.MOR w 0 ^ 2 ≤ smax * Nn c (Gd c w 0) ^ 2 := by
  refine MOR_sq_le h.hc (by norm_num [smax]) (gj_cont h 0) (Gd_cont h 0) fun x hx => ?_
  have e : Gd c w 0 x = gj w 0 x := rfl
  rw [e, ← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_smax_Wt h.hc hx)

/-! ### Levels 0–2 -/

theorem lvl0 (h : OneHyp c w z d P r Z3 Z4) : U1P.MOR w 0 ^ 2 ≤ smax * r.y0 ^ 2 := by
  refine (mor0_le h).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [smax]))
  exact pow_le_pow_left₀ (Nn_nonneg _) (nG0 h) 2

theorem lvl1 (h : OneHyp c w z d P r Z3 Z4) : U1P.MOR w 1 ^ 2 * smin ≤ r.y1 ^ 2 := by
  have hs : 0 < smin := consts_pos.1
  have h1 := mor_le h (l := 1) le_rfl
  have e1 := (Hd_eq c w 0).1
  have hH : Hd c w 1 = Gd c w 1 := funext fun x => (Hd_eq c w x).1
  rw [hH] at h1
  have h2 : Nn c (Gd c w 1) ^ 2 ≤ r.y1 ^ 2 := pow_le_pow_left₀ (Nn_nonneg _) (nG1 h) 2
  norm_num at h1
  rw [← le_div_iff₀ hs]
  calc U1P.MOR w 1 ^ 2 ≤ smin⁻¹ * Nn c (Gd c w 1) ^ 2 := h1
    _ ≤ smin⁻¹ * r.y1 ^ 2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs.le)
    _ = r.y1 ^ 2 / smin := by ring

/-- Minkowski for the `Hd` relations. -/
theorem nH2 (h : OneHyp c w z d P r Z3 Z4) : Nn c (Hd c w 2) ≤ Nn c (Gd c w 2) + Nn c (Gd c w 1) := by
  have hb := Nn_le_sum h.hc (F := Hd c w 2) ![Gd c w 2, Gd c w 1] ![1, 1] (fun i => by fin_cases i <;> simp)
    (Hd_cont h 2) (fun i => by fin_cases i; exacts [Gd_cont h 2, Gd_cont h 1]) (fun x hx => by
      simp only [Fin.sum_univ_two, Matrix.cons_val, one_mul]
      rw [(Hd_eq c w x).2.1]; exact abs_sub _ _)
  simpa only [Fin.sum_univ_two, Matrix.cons_val, one_mul] using hb

theorem nH3 (h : OneHyp c w z d P r Z3 Z4) :
    Nn c (Hd c w 3) ≤ Nn c (Gd c w 3) + 3 * Nn c (Gd c w 2) + 2 * Nn c (Gd c w 1) := by
  have hb := Nn_le_sum h.hc (F := Hd c w 3) ![Gd c w 3, Gd c w 2, Gd c w 1] ![1, 3, 2]
    (fun i => by fin_cases i <;> simp)
    (Hd_cont h 3) (fun i => by fin_cases i; exacts [Gd_cont h 3, Gd_cont h 2, Gd_cont h 1]) (fun x hx => by
      simp only [Fin.sum_univ_three, Matrix.cons_val, one_mul]
      rw [(Hd_eq c w x).2.2.1]
      have a1 := abs_sub (Gd c w 3 x - 3 * Gd c w 2 x) (-(2 * Gd c w 1 x))
      have a2 := abs_sub (Gd c w 3 x) (3 * Gd c w 2 x)
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a1
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at a2
      have e : Gd c w 3 x - 3 * Gd c w 2 x + 2 * Gd c w 1 x = Gd c w 3 x - 3 * Gd c w 2 x - -(2 * Gd c w 1 x) := by
        ring
      rw [e]; linarith)
  simpa only [Fin.sum_univ_three, Matrix.cons_val, one_mul] using hb

theorem nH4 (h : OneHyp c w z d P r Z3 Z4) :
    Nn c (Hd c w 4) ≤ Nn c (Gd c w 4) + 6 * Nn c (Gd c w 3) + 11 * Nn c (Gd c w 2) + 6 * Nn c (Gd c w 1) := by
  have hb := Nn_le_sum h.hc (F := Hd c w 4) ![Gd c w 4, Gd c w 3, Gd c w 2, Gd c w 1] ![1, 6, 11, 6]
    (fun i => by fin_cases i <;> simp)
    (Hd_cont h 4) (fun i => by fin_cases i; exacts [Gd_cont h 4, Gd_cont h 3, Gd_cont h 2, Gd_cont h 1]) (fun x hx => by
      simp only [Fin.sum_univ_four, Matrix.cons_val, one_mul]
      rw [(Hd_eq c w x).2.2.2]
      have t1 := abs_add_le (Gd c w 4 x) (-(6 * Gd c w 3 x))
      have t2 := abs_add_le (Gd c w 4 x + -(6 * Gd c w 3 x)) (11 * Gd c w 2 x)
      have t3 := abs_add_le (Gd c w 4 x + -(6 * Gd c w 3 x) + 11 * Gd c w 2 x) (-(6 * Gd c w 1 x))
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t1 t3
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11)] at t2
      have e : Gd c w 4 x - 6 * Gd c w 3 x + 11 * Gd c w 2 x - 6 * Gd c w 1 x =
          Gd c w 4 x + -(6 * Gd c w 3 x) + 11 * Gd c w 2 x + -(6 * Gd c w 1 x) := by ring
      rw [e]; linarith)
  simpa only [Fin.sum_univ_four, Matrix.cons_val, one_mul] using hb

theorem lvl2 (h : OneHyp c w z d P r Z3 Z4) :
    U1P.MOR w 2 ^ 2 * (smin ^ 3 * d22 ^ 2) ≤ (r.r2 + r.y1) ^ 2 := by
  have hs : 0 < smin := consts_pos.1
  have hd : 0 < d22 := consts_pos.2.1
  have hB := consts_pos.2.2.2.2.2.2.1
  set X := Nn c (Hd c w 2) with hX
  have hX0 : 0 ≤ X := Nn_nonneg _
  have hg := nGj_le h 2
  have hG2 := nG2 h
  have hG1 := nG1 h
  have hH := nH2 h
  have hm := mor_le h (l := 2) (by norm_num)
  -- `X d₂₂ ≤ r₂ + y₁`
  have hXd : X * d22 ≤ r.r2 + r.y1 := by
    have : X ≤ r.r2 + r.y1 + Bsh22 * (1 / smin ^ 2 * X) := by
      have := mul_le_mul_of_nonneg_left hg hB
      unfold MDataWit.r2; nlinarith
    unfold d22
    have e : X * (1 - Bsh22 / smin ^ 2) = X - Bsh22 * (1 / smin ^ 2 * X) := by field_simp
    rw [e]; linarith
  have hp : 0 ≤ X * d22 := mul_nonneg hX0 hd.le
  have h2 : (X * d22) ^ 2 ≤ (r.r2 + r.y1) ^ 2 := pow_le_pow_left₀ hp hXd 2
  have hm' : U1P.MOR w 2 ^ 2 * smin ^ 3 ≤ X ^ 2 := by
    norm_num at hm
    rw [← le_div_iff₀ (pow_pos hs 3)]
    calc U1P.MOR w 2 ^ 2 ≤ (smin ^ 3)⁻¹ * X ^ 2 := hm
      _ = X ^ 2 / smin ^ 3 := by ring
  calc U1P.MOR w 2 ^ 2 * (smin ^ 3 * d22 ^ 2) = (U1P.MOR w 2 ^ 2 * smin ^ 3) * d22 ^ 2 := by ring
    _ ≤ X ^ 2 * d22 ^ 2 := mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
    _ = (X * d22) ^ 2 := by ring
    _ ≤ _ := h2

/-! ### Levels 3 and 4 -/

/-- From `M² ≤ σ_min^{−p} X²` and `X d ≤ R` to `M ≤ √(1/(σ_min^p d²)) R`. -/
theorem mor_of_absorb {M X R d p : ℝ} (hM : 0 ≤ M) (hX : 0 ≤ X) (hd : 0 < d) (hp : 0 < p)
    (h1 : M ^ 2 ≤ 1 / p * X ^ 2) (h2 : X * d ≤ R) : M ≤ √(1 / (p * d ^ 2)) * R := by
  have hR : 0 ≤ R := (mul_nonneg hX hd.le).trans h2
  have h3 : M ^ 2 ≤ 1 / (p * d ^ 2) * R ^ 2 := by
    have : X ^ 2 ≤ R ^ 2 / d ^ 2 := by
      rw [le_div_iff₀ (pow_pos hd 2), ← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hX hd.le) h2 2
    calc M ^ 2 ≤ 1 / p * X ^ 2 := h1
      _ ≤ 1 / p * (R ^ 2 / d ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / (p * d ^ 2) * R ^ 2 := by field_simp
  calc M = √(M ^ 2) := (Real.sqrt_sq hM).symm
    _ ≤ √(1 / (p * d ^ 2) * R ^ 2) := Real.sqrt_le_sqrt h3
    _ = √(1 / (p * d ^ 2)) * R := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR]

/-- `R₃ = Z₃ + c₃ + 3y₂ + 2y₁`. -/
def R3 (r : MDataWit) (Z3 : ℝ) : ℝ := Z3 + r.c3 + 3 * r.y2 + 2 * r.y1

theorem lvl3 (h : OneHyp c w z d P r Z3 Z4) (hM2 : U1P.MOR w 2 ≤ FWL.M2) :
    U1P.MOR w 3 ≤ √s3sq * R3 r Z3 := by
  have hs : 0 < smin := consts_pos.1
  have hd : 0 < d33 := consts_pos.2.2.1
  obtain ⟨-, -, -, -, -, -, hB22, hB32, hB33, -⟩ := consts_pos
  set X := Nn c (Hd c w 3) with hX
  have hX0 : 0 ≤ X := Nn_nonneg _
  have hg3 := nGj_le h 3
  have hg2 : Nn c (gj w 2) ≤ r.isq * FWL.M2 :=
    (Nn_gj_le h.hc (gj_cont h 2) h.isq.1 h.isq.2).trans (mul_le_mul_of_nonneg_left hM2 h.isq.1)
  have hG3 := nG3 h
  have hG2 := nG2 h
  have hG1 := nG1 h
  have hH := nH3 h
  have hm := mor_le h (l := 3) (by norm_num)
  have hY2 : Nn c (Gd c w 2) ≤ r.y2 := by
    have := mul_le_mul_of_nonneg_left hg2 hB22
    unfold MDataWit.y2 MDataWit.r2; nlinarith
  have hXd : X * d33 ≤ R3 r Z3 := by
    have : X ≤ R3 r Z3 + Bsh33 * (1 / smin ^ 3 * X) := by
      have a1 := mul_le_mul_of_nonneg_left hg3 hB33
      have a2 := mul_le_mul_of_nonneg_left hg2 hB32
      unfold R3 MDataWit.c3; nlinarith
    unfold d33
    have e : X * (1 - Bsh33 / smin ^ 3) = X - Bsh33 * (1 / smin ^ 3 * X) := by field_simp
    rw [e]; linarith
  have hm' : U1P.MOR w 3 ^ 2 ≤ 1 / smin ^ 5 * X ^ 2 := by simpa using hm
  have := mor_of_absorb (MOR_nonneg w 3) hX0 hd (pow_pos hs 5) hm' hXd
  simpa [s3sq] using this

/-- `R₄` (W3P §3, level 4 before the split into 15 entries). -/
def R4 (r : MDataWit) (Z3 Z4 s2 : ℝ) : ℝ :=
  Z4 + r.c4 + Bsh43 * (√(1 / smin) * (√s3sq * R3 r Z3)) + 2 * Bsh422 * (√(1 / smin) * FWL.M2 * s2) +
    6 * (Z3 + r.c3 + Bsh33 * (√(1 / smin) * (√s3sq * R3 r Z3))) + 11 * r.y2 + 6 * r.y1

theorem lvl4 (h : OneHyp c w z d P r Z3 Z4) (hM2 : U1P.MOR w 2 ≤ FWL.M2) {s2 : ℝ} (hs20 : 0 ≤ s2)
    (hs2 : ∀ x ∈ Icc (57 : ℝ) 60, |gj w 2 x| ≤ s2) :
    U1P.MOR w 4 ≤ √s4sq * R4 r Z3 Z4 s2 := by
  have hs : 0 < smin := consts_pos.1
  have hd : 0 < d44 := consts_pos.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hB22, hB32, hB33, hB42, hB43, hB44, hB422, -⟩ := consts_pos
  have hM2p : (0 : ℝ) ≤ FWL.M2 := by norm_num [FWL.M2]
  set X := Nn c (Hd c w 4) with hX
  have hX0 : 0 ≤ X := Nn_nonneg _
  have hg4 := nGj_le h 4
  have hg2 : Nn c (gj w 2) ≤ r.isq * FWL.M2 :=
    (Nn_gj_le h.hc (gj_cont h 2) h.isq.1 h.isq.2).trans (mul_le_mul_of_nonneg_left hM2 h.isq.1)
  -- `‖g‴‖ ≤ √(1/σ_min) M₃ ≤ √(1/σ_min) s₃ R₃`
  have hM3 := lvl3 h hM2
  have hg3 : Nn c (gj w 3) ≤ √(1 / smin) * (√s3sq * R3 r Z3) := by
    have h1 := Nn_gj_sq_le h.hc (gj_cont h 3)
    have h2 : Nn c (gj w 3) ≤ √(1 / smin) * U1P.MOR w 3 := by
      calc Nn c (gj w 3) = √(Nn c (gj w 3) ^ 2) := (Real.sqrt_sq (Nn_nonneg _)).symm
        _ ≤ √(1 / smin * U1P.MOR w 3 ^ 2) := Real.sqrt_le_sqrt h1
        _ = √(1 / smin) * U1P.MOR w 3 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (MOR_nonneg _ _)]
    exact h2.trans (mul_le_mul_of_nonneg_left hM3 (Real.sqrt_nonneg _))
  -- `‖g″²‖ ≤ √(1/σ_min) M̄₂ s₂`
  have hgg : Nn c (fun x => gj w 2 x ^ 2) ≤ √(1 / smin) * FWL.M2 * s2 := by
    have hr0 : 0 ≤ √(1 / smin) * FWL.M2 * s2 := by positivity
    refine Nn_le_of_int h.hc hr0 (C := s2 ^ 2 * Nn c (gj w 2) ^ 2) ?_ ?_
    · rw [Nn_sq h.hc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h5760 (ii_of_cont h.hc ((gj_cont h 2).pow 2))
        ((ii_of_cont h.hc (gj_cont h 2)).const_mul _) fun x hx => ?_
      have hx2 : gj w 2 x ^ 2 ≤ s2 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs2 x hx) 2
      have hW := Wt_nonneg h.hc x hx
      calc Wt c x * (gj w 2 x ^ 2) ^ 2 = (Wt c x * gj w 2 x ^ 2) * gj w 2 x ^ 2 := by ring
        _ ≤ (Wt c x * gj w 2 x ^ 2) * s2 ^ 2 := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hW (sq_nonneg _))
        _ = s2 ^ 2 * (Wt c x * gj w 2 x ^ 2) := by ring
    · have h1 := Nn_gj_sq_le h.hc (gj_cont h 2)
      have hM : U1P.MOR w 2 ^ 2 ≤ FWL.M2 ^ 2 := pow_le_pow_left₀ (MOR_nonneg _ _) hM2 2
      have e : (√(1 / smin) * FWL.M2 * s2) ^ 2 = s2 ^ 2 * (1 / smin * FWL.M2 ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hM (by positivity))) (sq_nonneg _)
  have hG4 := nG4 h
  have hG3 := nG3 h
  have hG2 := nG2 h
  have hG1 := nG1 h
  have hH := nH4 h
  have hm := mor_le h (l := 4) (by norm_num)
  have hY2 : Nn c (Gd c w 2) ≤ r.y2 := by
    have := mul_le_mul_of_nonneg_left hg2 hB22
    unfold MDataWit.y2 MDataWit.r2; nlinarith
  have hY3 : Nn c (Gd c w 3) ≤ Z3 + r.c3 + Bsh33 * (√(1 / smin) * (√s3sq * R3 r Z3)) := by
    have a1 := mul_le_mul_of_nonneg_left hg3 hB33
    have a2 := mul_le_mul_of_nonneg_left hg2 hB32
    unfold MDataWit.c3; nlinarith
  have hXd : X * d44 ≤ R4 r Z3 Z4 s2 := by
    have : X ≤ R4 r Z3 Z4 s2 + Bsh44 * (1 / smin ^ 4 * X) := by
      have a1 := mul_le_mul_of_nonneg_left hg4 hB44
      have a2 := mul_le_mul_of_nonneg_left hg2 hB42
      have a3 := mul_le_mul_of_nonneg_left hg3 hB43
      have a4 := mul_le_mul_of_nonneg_left hgg hB422
      unfold R4 MDataWit.c4; nlinarith
    unfold d44
    have e : X * (1 - Bsh44 / smin ^ 4) = X - Bsh44 * (1 / smin ^ 4 * X) := by field_simp
    rw [e]; linarith
  have hm' : U1P.MOR w 4 ^ 2 ≤ 1 / smin ^ 7 * X ^ 2 := by simpa using hm
  have := mor_of_absorb (MOR_nonneg w 4) hX0 hd (pow_pos hs 7) hm' hXd
  simpa [s4sq] using this

end one

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.FluxM.lvl2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lvl2
/-- info: 'CWFlow.Hairclip.FluxM.lvl4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lvl4

end CWFlow.Hairclip.FluxM
