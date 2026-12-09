import CWFlow.Hairclip.TipRay.Jets
import CWFlow.Hairclip.TipRay.Gen

/-!
# TipRay A4: the chart jet system of a shrinker and a smooth tip chart

`chartSysOf S cs hub hO` is the `ChartSys O` of DESIGN1 §2.1 at `x = σ + cs`:
`Y = rayY(Ψ(x, ū(x)))`, `rY = rayY(T x)`, `rH = rayH(T x)`, `u = ū(x)`, `k_i = k⁽ⁱ⁾(x)`, `b_i = ū⁽ⁱ⁺¹⁾(x)`, on any
set `O` where `Yp = (1 − k ū) rY − ū′ rH ≠ 0`. With it, every result of `Jets.lean` applies to the shrinker chart;
`chartSysOf_Fx` identifies `Fx` with DESIGN1's `(α_g rH + ū′ rY)/(α_g rY − ū′ rH)`.

Records `writeup/lean_wp/TAKEOVER/W1A/` (A4 section).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue

theorem hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f x) x := by
  have h := (hf.differentiable_iteratedDeriv i (by exact_mod_cast ENat.natCast_lt_top i)) x
  rw [iteratedDeriv_succ]
  exact h.hasDerivAt

/-- The ray coordinate of the tip point along `x`: `(rayY(Ψ(x, ū x)))′ = (1 − k ū) rY − ū′ rH`. -/
theorem hasDerivAt_tipY (S : Shrinker) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (x : ℝ) :
    HasDerivAt (fun z => S.rayY (S.Psi z (ub z)))
      ((1 - S.k x * ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x)) x := by
  have e : (fun z => S.rayY (S.Psi z (ub z))) = fun z => S.rayY (S.Γ z) - ub z * S.rayH (S.T z) :=
    funext fun z => rayY_Psi S z (ub z)
  rw [e]
  have h1 := trc_hasDerivAt_rayY S (GraphOp.Fr.hasDerivAt_Γ S x)
  have h2 := trc_hasDerivAt_rayH S (GraphOp.Fr.hasDerivAt_T S x)
  rw [(trc_rayY_knu S x).2] at h2
  have hud : HasDerivAt ub (deriv ub x) x := (hub.differentiable (by simp) x).hasDerivAt
  refine (h1.sub (hud.mul h2)).congr_deriv ?_
  ring

/-- **The chart jet system of `(S, cs, ū)`.** -/
def chartSysOf (S : Shrinker) (cs : ℝ) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) {O : Set ℝ}
    (hO : ∀ σ ∈ O, (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) -
      deriv ub (σ + cs) * S.rayH (S.T (σ + cs)) ≠ 0) : ChartSys O where
  Y σ := S.rayY (S.Psi (σ + cs) (ub (σ + cs)))
  rY σ := S.rayY (S.T (σ + cs))
  rH σ := S.rayH (S.T (σ + cs))
  u σ := ub (σ + cs)
  k i σ := iteratedDeriv i S.k (σ + cs)
  b i σ := iteratedDeriv (i + 1) ub (σ + cs)
  hY σ _ := by
    refine ((hasDerivAt_tipY S hub (σ + cs)).comp_add_const σ cs).congr_deriv ?_
    simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one]
  hrY σ _ := by
    have h := trc_hasDerivAt_rayY S (GraphOp.Fr.hasDerivAt_T S (σ + cs))
    rw [(trc_rayY_knu S (σ + cs)).1] at h
    refine (h.comp_add_const σ cs).congr_deriv ?_
    simp only [iteratedDeriv_zero]
  hrH σ _ := by
    have h := trc_hasDerivAt_rayH S (GraphOp.Fr.hasDerivAt_T S (σ + cs))
    rw [(trc_rayY_knu S (σ + cs)).2] at h
    refine (h.comp_add_const σ cs).congr_deriv ?_
    simp only [iteratedDeriv_zero]
  hu σ _ := by
    refine (((hub.differentiable (by simp) (σ + cs)).hasDerivAt).comp_add_const σ cs).congr_deriv ?_
    simp only [zero_add, iteratedDeriv_one]
  hk i σ _ := (hasDerivAt_iteratedDeriv_of_contDiff (GraphOp.Fr.contDiff_k S) i (σ + cs)).comp_add_const σ cs
  hb i σ _ := (hasDerivAt_iteratedDeriv_of_contDiff hub (i + 1) (σ + cs)).comp_add_const σ cs
  hYp σ hσ := by
    simp only [zero_add, iteratedDeriv_zero, iteratedDeriv_one]
    exact hO σ hσ

theorem chartSysOf_Fx (S : Shrinker) (cs : ℝ) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) {O : Set ℝ}
    (hO : ∀ σ ∈ O, (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) -
      deriv ub (σ + cs) * S.rayH (S.T (σ + cs)) ≠ 0) (σ : ℝ) :
    (chartSysOf S cs hub hO).Fx σ =
      (GraphOp.alG (S.k (σ + cs)) (ub (σ + cs)) * S.rayH (S.T (σ + cs)) +
          deriv ub (σ + cs) * S.rayY (S.T (σ + cs))) /
        (GraphOp.alG (S.k (σ + cs)) (ub (σ + cs)) * S.rayY (S.T (σ + cs)) -
          deriv ub (σ + cs) * S.rayH (S.T (σ + cs))) := by
  simp only [ChartSys.Fx, ChartSys.Yp, chartSysOf, zero_add, iteratedDeriv_zero, iteratedDeriv_one, GraphOp.alG]

/-- info: 'CWFlow.Hairclip.TipRay.chartSysOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chartSysOf

/-- info: 'CWFlow.Hairclip.TipRay.chartSysOf_Fx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chartSysOf_Fx

end CWFlow.Hairclip.TipRay
