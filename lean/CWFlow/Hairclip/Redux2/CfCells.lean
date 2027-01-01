import CWFlow.Hairclip.Redux2.CfTable
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# REDUX2: `CfTab S D → NumE0T.cf` at `e02C`

Schwarz' theorem for `pdv`, then the third order Taylor bound of `Redux/CubicCore.lean` at fixed `(x, α)`.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.E02S.NlJ
open CWFlow.Hairclip.Redux

variable {g : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)}

theorem pdv_comm (hU : IsOpen U) (cg : ContDiffOn ℝ 2 g U) (i j : Fin 3) : EqOn (pdv i (pdv j g)) (pdv j (pdv i g)) U := by
  intro h hh
  have cA := cg.contDiffAt (hU.mem_nhds hh)
  have d1 : ∀ m, EqOn (pdv m g) (fun y => fderiv ℝ g y (Pi.single m 1)) U := fun m y hy =>
    pdv_eq ((cg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) m
  have dF : DifferentiableAt ℝ (fderiv ℝ g) h := (cA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ a b : Fin 3, pdv a (pdv b g) h = fderiv ℝ (fderiv ℝ g) h (Pi.single a 1) (Pi.single b 1) := fun a b => by
    rw [pdv_congr hU (d1 b) hh, pdv_eq (dF.clm_apply (differentiableAt_const _))]
    rw [fderiv_clm_apply dF (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (cA.isSymmSndFDerivAt (by simp)).eq _ _

theorem eqOn_pdv {F G : (Fin 3 → ℝ) → ℝ} (hU : IsOpen U) (e : EqOn F G U) (i : Fin 3) : EqOn (pdv i F) (pdv i G) U :=
  fun _ hh => pdv_congr hU e hh i

/-- number of ones among three indices in `{0, 1}` -/
def ones (i j l : Fin 3) : ℕ := (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if l = 1 then 1 else 0)

theorem sorted (hU : IsOpen U) (cg : ContDiffOn ℝ 4 g U) {i j l : Fin 3} (hi : i ≠ 2) (hj : j ≠ 2) (hl : l ≠ 2) :
    EqOn (pdv l (pdv j (pdv i g))) (dm g (3 - ones i j l) (ones i j l)) U := by
  have c3 : ∀ i, ContDiffOn ℝ 3 (pdv i g) U := fun i => cd_pdv (n := 3) hU cg i
  have a : ∀ m, EqOn (pdv 0 (pdv 1 (pdv m g))) (pdv 1 (pdv 0 (pdv m g))) U := fun m =>
    pdv_comm hU ((c3 m).of_le (by norm_num)) 0 1
  have b : EqOn (pdv 0 (pdv 1 g)) (pdv 1 (pdv 0 g)) U := pdv_comm hU (cg.of_le (by norm_num)) 0 1
  have b0 := eqOn_pdv hU b 0
  have b1 := eqOn_pdv hU b 1
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hl | skip
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact a 0
  · exact fun _ _ => rfl
  · exact b0.trans (a 0)
  · exact b1
  · exact (a 1).trans b1
  · exact fun _ _ => rfl

theorem fac_pos (i j : ℕ) : (0 : ℝ) < ((i.factorial * j.factorial : ℕ) : ℝ) := by
  exact_mod_cast Nat.mul_pos i.factorial_pos j.factorial_pos

variable {h : Fin 3 → ℝ} {lo : ℕ} {c : ℕ → ℕ → ℝ}

/-- `T₀ + (r/4) T₁ = i! j! c`. -/
def tb (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := (((3 - n).factorial * n.factorial : ℕ) : ℝ) * c (3 - n) n

theorem CfOne.pb (hc : CfOne g lo c) (hU : IsOpen U) (cg : ContDiffOn ℝ 4 g U) (hs : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.01 → y ∈ U) :
    PB g 0.01 (fun i => |pdv i g 0|) (fun i j => |pdv j (pdv i g) 0|)
      (fun i j l => |dm g (3 - ones i j l) (ones i j l) 0|)
      (fun i j l => 400 * (tb c (ones i j l) - |dm g (3 - ones i j l) (ones i j l) 0|)) where
  k1 i _ := le_rfl
  k2 i j _ _ := le_rfl
  t0 i j l hi hj hl := by rw [sorted hU cg hi hj hl (hs 0 (by norm_num))]
  t1 i j l hi hj hl y h0 h1 := by
    have e := sorted hU cg hi hj hl
    rw [eqOn_pdv hU e 0 (hs y h0), eqOn_pdv hU e 1 (hs y h0)]
    have hn : ones i j l ≤ 3 := by unfold ones; split_ifs <;> norm_num
    have := hc.top (3 - ones i j l) (ones i j l) (by omega) y h0 h1
    rw [div_le_iff₀ (fac_pos _ _)] at this
    unfold tb; linarith

theorem CfOne.cubic (hc : CfOne g lo c) (hU : IsOpen U) (cg : ContDiffOn ℝ 4 g U) (hs : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.01 → y ∈ U)
    (hg : Ind g) (h0 : |h 0| ≤ 0.01) (h1 : |h 1| ≤ 0.01) :
    |g h - g 0 - (∑ i, h i * pdv i g 0) - (∑ i, h i * ∑ j, h j * pdv j (pdv i g) 0) / 2|
      ≤ c 3 0 * |h 0| ^ 3 + c 2 1 * (|h 0| ^ 2 * |h 1|) + c 1 2 * (|h 0| * |h 1| ^ 2) + c 0 3 * |h 1| ^ 3 := by
  refine ((hc.pb hU cg hs).taylor hg hU cg hs h0 h1).trans (le_of_eq ?_)
  have e2 : (![|h 0|, |h 1|, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have e3 : ((2 : Fin 3) = 1) = False := by simp
  simp only [rem3, Fin.sum_univ_three, ones, tb, e2, e3, if_false, zero_mul, add_zero]
  norm_num [Nat.factorial]
  rw [← sq_abs (h 0), ← sq_abs (h 1)]
  ring

theorem CfOne.quad (hc : CfOne g lo c) (hU : IsOpen U) (cg : ContDiffOn ℝ 4 g U) (hs : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.01 → y ∈ U)
    (hg : Ind g) (hl : lo ≤ 2) :
    |(∑ i, h i * ∑ j, h j * pdv j (pdv i g) 0) / 2| ≤ c 2 0 * |h 0| ^ 2 + c 1 1 * (|h 0| * |h 1|) + c 0 2 * |h 1| ^ 2 := by
  refine ((hc.pb hU cg hs).low2 hg).trans ?_
  have e : pdv 0 (pdv 1 g) 0 = pdv 1 (pdv 0 g) 0 := pdv_comm hU (cg.of_le (by norm_num)) 0 1 (hs 0 (by norm_num))
  have a := hc.low 2 0 (by omega) (by omega)
  have b := hc.low 1 1 (by omega) (by omega)
  have d := hc.low 0 2 (by omega) (by omega)
  rw [div_le_iff₀ (fac_pos _ _)] at a b d
  norm_num [dm, Nat.factorial] at a b d
  simp only [e]
  have p0 := abs_nonneg (h 0); have p1 := abs_nonneg (h 1)
  have q0 := mul_le_mul_of_nonneg_left a (mul_nonneg p0 p0)
  have q1 := mul_le_mul_of_nonneg_left b (mul_nonneg p0 p1)
  have q2 := mul_le_mul_of_nonneg_left d (mul_nonneg p1 p1)
  nlinarith

theorem CfOne.lin (hc : CfOne g lo c) (hU : IsOpen U) (cg : ContDiffOn ℝ 4 g U) (hs : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.01 → y ∈ U)
    (hg : Ind g) (hl : lo ≤ 1) : |∑ i, h i * pdv i g 0| ≤ c 1 0 * |h 0| + c 0 1 * |h 1| := by
  refine ((hc.pb hU cg hs).low1 hg).trans ?_
  have a := hc.low 1 0 (by omega) (by omega)
  have b := hc.low 0 1 (by omega) (by omega)
  norm_num [dm, Nat.factorial] at a b
  have q0 := mul_le_mul_of_nonneg_left a (abs_nonneg (h 0))
  have q1 := mul_le_mul_of_nonneg_left b (abs_nonneg (h 1))
  show |h 0| * |pdv 0 g 0| + |h 1| * |pdv 1 g 0| ≤ _
  linarith

/-- **Field `NumE0T.cf`.** -/
theorem cf_of_tab {S : Shrinker} {D : SlowData} (H : CfTab S D) :
    ∀ r : Fin 7, ∀ x ∈ Icc (cfLo r) (cfHi S r), ∀ α h0 h1 h2 : ℝ, |α| ≤ 1e-3 → |h0| ≤ 0.01 → |h1| ≤ 0.01 →
      |R3 S D 1 0 0 α x h0 h1 h2| ≤ 1 / 2 * cfSum e02C r h0 h1 h2 := by
  intro q x hx α h0 h1 h2 hα b0 b1
  set h : Fin 3 → ℝ := ![h0, h1, h2] with hh
  set U := Ual S x (u0d D α x 0)
  have hmem : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.01 → y ∈ U := fun y hy => mem_Ual S (H.tame q x hx α hα) hy
  have hU : IsOpen U := isOpen_Ual S x _
  have h00 : (0 : Fin 3 → ℝ) ∈ U := hmem 0 (by norm_num)
  set g := gl (Gu S D 1 0 0 α x) with hg
  have e := R3_split S D 1 0 0 α x h h00 (hmem h b0) g hg
  have P := H.coef q x hx α hα
  have I := fun l => gl_ind (Gu S D 1 0 0 α x) l
  have cg : ∀ l, ContDiffOn ℝ 4 (g l) U := fun l => gl_cd S 1 0 0 x _ _ _ l
  have t := fun l => (P l).cubic hU (cg l) hmem (I l) (h := h) b0 b1
  have l1 := (P 2).lin hU (cg 2) hmem (I 2) (by simp) (h := h)
  have l2 := (P 2).quad hU (cg 2) hmem (I 2) (by simp) (h := h)
  have l2' := (P 1).quad hU (cg 1) hmem (I 1) (by simp) (h := h)
  have hc := cf_arith q (abs_nonneg h0) b0 (abs_nonneg h1) b1 (abs_nonneg h2)
  have ecf : cfSum e02C q |h0| |h1| |h2| = cfSum e02C q h0 h1 h2 := by
    fin_cases q <;> simp [cfSum, cfSum0, cfSum1, cfSum2, cfSum3, cfSum4, cfSum5, cfSum6, abs_abs]
  rw [ecf] at hc
  show |R3 S D 1 0 0 α x (h 0) (h 1) (h 2)| ≤ _
  rw [e]
  refine le_trans ?_ hc
  have T1b := (abs_add_le _ _).trans (add_le_add (t 1) l2')
  rw [sub_add_cancel] at T1b
  have T2b := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (t 2) l2)) l1)
  rw [sub_add_cancel, sub_add_cancel] at T2b
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (t 0) ?_) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right T1b (abs_nonneg _)
  · rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right T2b (by positivity)

/-- info: 'CWFlow.Hairclip.Redux2.cf_of_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cf_of_tab
end CWFlow.Hairclip.Redux2
