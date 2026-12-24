import CWFlow.Hairclip.F3Ex.Adj

/-!
# F3Ex 5: where `u₃` lives

For the constructed `f₃ = F3 S` the equation of `F` gives, for `x > 0` off the breakpoints (`u3_F3_eq`),

  `u₃ = [Lᵀ, χ]F − a·uOp η₁ − b·uOp η₃`,

`[Lᵀ, χ]F` (`comm`) a combination of `χ′, …, χ⁗` with the weighted jets of `F`. Hence `u₃ = 0` on `(L_F, x_{χ0})` (`u3_F3_mid`): the
certificate for `u₃` is about the ramp `[x_{χ0}, x_{χ1}]` and the bump region `(0, L_F)` only.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.F3Ex

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.F3Def

/-- The commutator of `ρ⁻¹Lᵀρ` with a cutoff, at a point: `c₁, …, c₄` jets of the cutoff, `F₀, …, F₃` jets of `F`. -/
def comm (k m q P1 P2 P3 c1 c2 c3 c4 F0 F1 F2 F3 : ℝ) : ℝ :=
  -(4 * c1 * d3 P1 P2 P3 F0 F1 F2 F3 + 6 * c2 * d2 P1 P2 F0 F1 F2 + 4 * c3 * d1 P1 F0 F1 + c4 * F0)
    - k ^ 2 * (2 * c1 * d1 P1 F0 F1 + c2 * F0) + (k * m + q / 4) * (c1 * F0)

theorem uOp_mul (S : Shrinker) (lam : ℝ) {c F : ℝ → ℝ} {x : ℝ} (hc : ContDiffAt ℝ 4 c x) (hF : ContDiffAt ℝ 4 F x) :
    uOp S lam (fun y => c y * F y) x = c x * uOp S lam F x
      + comm (S.k x) (S.m x) (S.q x) (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (deriv c x) (iteratedDeriv 2 c x)
          (iteratedDeriv 3 c x) (iteratedDeriv 4 c x) (F x) (deriv F x) (iteratedDeriv 2 F x) (iteratedDeriv 3 F x) := by
  have l1 := iteratedDeriv_fun_mul (n := 1) (hc.of_le (by norm_num)) (hF.of_le (by norm_num))
  have l2 := iteratedDeriv_fun_mul (n := 2) (hc.of_le (by norm_num)) (hF.of_le (by norm_num))
  have l3 := iteratedDeriv_fun_mul (n := 3) (hc.of_le (by norm_num)) (hF.of_le (by norm_num))
  have l4 := iteratedDeriv_fun_mul (n := 4) hc hF
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, show Nat.choose 4 2 = 6 from rfl,
    show Nat.choose 4 3 = 4 from rfl, show Nat.choose 3 2 = 3 from rfl, show 4 - 1 = 3 from rfl,
    show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
    Nat.sub_self] at l1 l2 l3 l4
  push_cast at l1 l2 l3 l4
  unfold uOp
  rw [l1, l2, l3, l4]
  unfold uJet comm d4 d3 d2 d1
  ring

theorem uOp_sub (S : Shrinker) (lam : ℝ) {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x) (hg : ContDiffAt ℝ 4 g x) :
    uOp S lam (fun y => f y - g y) x = uOp S lam f x - uOp S lam g x := by
  have e : (fun y => f y - g y) = f - g := rfl
  have l : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ 4 → iteratedDeriv n (f - g) x = iteratedDeriv n f x - iteratedDeriv n g x :=
    fun n hn => iteratedDeriv_sub (hf.of_le hn) (hg.of_le hn)
  have l1 := l 1 (by norm_num)
  simp only [iteratedDeriv_one] at l1
  rw [e]
  unfold uOp
  rw [l1, l 2 (by norm_num), l 3 (by norm_num), l 4 (by norm_num), Pi.sub_apply, uJet_sub]

theorem uOp_const_mul (S : Shrinker) (lam c : ℝ) {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x) :
    uOp S lam (fun y => c * f y) x = c * uOp S lam f x := by
  have l : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ 4 → iteratedDeriv n (fun y => c * f y) x = c * iteratedDeriv n f x :=
    fun n hn => iteratedDeriv_const_mul c (hf.of_le hn)
  have l1 := l 1 (by norm_num)
  simp only [iteratedDeriv_one] at l1
  unfold uOp
  rw [l1, l 2 (by norm_num), l 3 (by norm_num), l 4 (by norm_num), uJet_smul]

/-- **`u₃` for the constructed `f₃`**, `x > 0` off the breakpoints. -/
theorem u3_F3_eq {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {x : ℝ} (hx : 0 < x)
    (hL : x ≠ LF S) (h0 : x ≠ S.xChi0) (h1 : x ≠ S.xChi1) :
    uOp S SDDef.slowLAMT (F3 S) x
      = comm (S.k x) (S.m x) (S.q x) (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (deriv S.chi x) (iteratedDeriv 2 S.chi x)
          (iteratedDeriv 3 S.chi x) (iteratedDeriv 4 S.chi x) (Fadj S x) (deriv (Fadj S) x) (iteratedDeriv 2 (Fadj S) x)
          (iteratedDeriv 3 (Fadj S) x)
        - aOf S (Fadj S) * uOp S SDDef.slowLAMT (eta1 (LF S)) x - bOf S (Fadj S) * uOp S SDDef.slowLAMT (eta3 (LF S)) x := by
  have hLp := LF_pos hlo hhi
  have hF : ContDiffAt ℝ 4 (Fadj S) x := (contDiff_infty.1 (contDiff_Fadj S) 4).contDiffAt
  have hc : ContDiffAt ℝ 4 S.chi x := EI.contDiffAt_chi S h0 h1 4
  have e1 : ContDiffAt ℝ 4 (eta1 (LF S)) x := contDiffAt_eta1 hLp hL (by linarith) 4
  have e3 : ContDiffAt ℝ 4 (eta3 (LF S)) x := contDiffAt_eta3 hLp hL (by linarith) 4
  rw [uOp_congr (show F3 S =ᶠ[𝓝 x] f3Half S (Fadj S) from f3Of_eventuallyEq_pos hx)]
  show uOp S SDDef.slowLAMT (fun y => S.chi y * Fadj S y - aOf S (Fadj S) * eta1 (LF S) y - bOf S (Fadj S) * eta3 (LF S) y) x = _
  rw [uOp_sub S _ ((hc.mul hF).sub (contDiffAt_const.mul e1)) (contDiffAt_const.mul e3),
    uOp_sub S _ (hc.mul hF) (contDiffAt_const.mul e1), uOp_const_mul S _ _ e1, uOp_const_mul S _ _ e3,
    uOp_mul S _ hc hF, Fadj_eq, mul_zero, zero_add]

theorem uOp_zero_of_ev {S : Shrinker} {lam : ℝ} {f : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] fun _ => 0) : uOp S lam f x = 0 := by
  rw [uOp_congr h]; unfold uOp uJet d4 d2 d1; simp

/-- **`u₃ = 0` on `(L_F, x_{χ0})`.** -/
theorem u3_F3_mid {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {x : ℝ}
    (hx : x ∈ Ioo (LF S) S.xChi0) : uOp S SDDef.slowLAMT (F3 S) x = 0 := by
  have hLp := LF_pos hlo hhi
  have h01 : S.xChi0 < S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hnh := Ioi_mem_nhds hx.1
  have z1 : eta1 (LF S) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hnh] with y hy
    exact eta1_of_gt hLp (lt_of_lt_of_le hy (le_abs_self y))
  have z3 : eta3 (LF S) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hnh] with y hy
    exact eta3_of_gt hLp (lt_of_lt_of_le hy (le_abs_self y))
  have zc : S.chi =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Iio_mem_nhds hx.2] with y hy
    exact S.chi_of_le (le_of_lt hy)
  rw [u3_F3_eq hlo hhi (hLp.trans hx.1) hx.1.ne' hx.2.ne (hx.2.trans h01).ne, uOp_zero_of_ev z1, uOp_zero_of_ev z3,
    zc.deriv_eq, zc.iteratedDeriv_eq 2, zc.iteratedDeriv_eq 3, zc.iteratedDeriv_eq 4]
  unfold comm
  simp [iteratedDeriv_const]

end CWFlow.Hairclip.F3Ex

/-- info: 'CWFlow.Hairclip.F3Ex.u3_F3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.u3_F3_eq
/-- info: 'CWFlow.Hairclip.F3Ex.u3_F3_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.u3_F3_mid
