import CWFlow.Hairclip.F3Ex.LinODE
import CWFlow.Hairclip.F3Ex.Weighted
import CWFlow.Hairclip.F3Def.Def
import CWFlow.Hairclip.SDDef.Lamt

/-!
# F3Ex 3: the adjoint profile `F` and the function `f₃`, constructed

**The program's function** (`step3/gen_hs3.py`: `ltr`, `build_A2`; data `step3/inA5.txt`, sha256 `d4d51f9d…`):
`ws_j = e^φ W^{(j)}`, `j ≤ 3`, with

  `W⁗ = −k² W″ + (km + q/4) W′ + (½ − λ̃) W`   (`Lᵀ W = λ̃ W`),

integrated from `σ = 32` (`x = 32 − σ_tip = S.xChi1`) down to the tip, from four exact doubles `ws_j(32)` (`wsD`; no interval), with
the exact double `λ̃ = SDDef.slowLAMT`. `F = ws₀ = W/ρ`. The profile `k, m, q` and `σ_tip` are those of the exact shrinker, so for a
given `S` there is one `F`.

* `Wadj S`: the solution `(W, W′, W″, W‴)` on `ℝ`; `Wadj_unique`.
* `Fadj S = W/ρ`, smooth; `Fadj_eq`: `ρ⁻¹Lᵀ(ρF) = λ̃F`, that is `uOp S λ̃ F = 0` on `ℝ`; `Fadj_data`: the weighted jets of `F` at
  `x = S.xChi1` are `wsD`; `Fadj_unique`.
* `F3 S = f3Of S (Fadj S)`; `isF3Def_F3`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.F3Ex

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6
  CWFlow.Hairclip.GraphOp CWFlow.Hairclip.S1Ex

/-- `ws₀, …, ws₃` at `σ = 32`: `0.21294411849189518, −1.939091002262411, 2.9151394596950477, 1.9965600784217332`, the exact
doubles (`inA5.txt`). -/
def wsD : E4 := ![7672120421526703 / 2 ^ 55, -2183222378806619 / 2 ^ 50, 6564310492207823 / 2 ^ 51, 4495853612601463 / 2 ^ 51]

/-- The coefficients of the adjoint equation. -/
def cAdj (S : Shrinker) : Fin 4 → ℝ → ℝ :=
  ![fun _ => 1 / 2 - SDDef.slowLAMT, fun x => S.k x * S.m x + S.q x / 4, fun x => -(S.k x) ^ 2, fun _ => 0]

theorem contDiff_mX (S : Shrinker) : ContDiff ℝ ∞ S.m := (contDiff_infty_iff_deriv.mp (Fr.contDiff_k S)).2

theorem contDiff_qX (S : Shrinker) : ContDiff ℝ ∞ S.q := by
  have hG : ContDiff ℝ ∞ S.Γ := S.smooth
  exact hG.inner ℝ S.contDiff_T

theorem contDiff_cAdj (S : Shrinker) (i : Fin 4) : ContDiff ℝ ∞ (cAdj S i) := by
  have hk := Fr.contDiff_k S; have hm := contDiff_mX S; have hq := contDiff_qX S
  fin_cases i
  · exact contDiff_const
  · exact (hk.mul hm).add (hq.div_const 4)
  · exact (hk.pow 2).neg
  · exact contDiff_const

theorem continuous_cAdj (S : Shrinker) (i : Fin 4) : Continuous (cAdj S i) := (contDiff_cAdj S i).continuous

theorem exists_Wadj (S : Shrinker) :
    ∃ y : ℝ → E4, y S.xChi1 = (fun j => rho S.xChi1 * wsD j) ∧ ∀ x, HasDerivAt y (V (cAdj S) x (y x)) x :=
  exists_global (continuous_cAdj S) _ _

/-- `(W, W′, W″, W‴)`. -/
def Wadj (S : Shrinker) : ℝ → E4 := Classical.choose (exists_Wadj S)

theorem Wadj_data (S : Shrinker) (j : Fin 4) : Wadj S S.xChi1 j = rho S.xChi1 * wsD j :=
  congrFun (Classical.choose_spec (exists_Wadj S)).1 j

theorem Wadj_ode (S : Shrinker) (x : ℝ) : HasDerivAt (Wadj S) (V (cAdj S) x (Wadj S x)) x :=
  (Classical.choose_spec (exists_Wadj S)).2 x

/-- The data determine the solution. -/
theorem Wadj_unique (S : Shrinker) {y : ℝ → E4} (h0 : y S.xChi1 = fun j => rho S.xChi1 * wsD j)
    (h : ∀ x, HasDerivAt y (V (cAdj S) x (y x)) x) : y = Wadj S :=
  unique_global (continuous_cAdj S) h (Wadj_ode S) (h0.trans (funext fun j => (Wadj_data S j).symm))

theorem contDiff_Wadj (S : Shrinker) (j : Fin 4) : ContDiff ℝ ∞ fun x => Wadj S x j :=
  contDiff_pi.1 (smooth (contDiff_cAdj S) (Wadj_ode S)) j

/-- **The adjoint profile** `F = e^φ W = W/ρ`. -/
def Fadj (S : Shrinker) (x : ℝ) : ℝ := Wadj S x 0 / rho x

theorem contDiff_Fadj (S : Shrinker) : ContDiff ℝ ∞ (Fadj S) :=
  (contDiff_Wadj S 0).div ModM.contDiff_rhoX fun x => (rho_pos x).ne'

/-! ### The equation of `F` -/

/-- `iteratedDeriv` jets of a smooth function. -/
theorem jet {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt

theorem jet0 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiable (by simp)) x).hasDerivAt

theorem jet1 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have h := jet hf 1 x; rwa [iteratedDeriv_one] at h

/-- For a smooth `f`: `y = (ρf, (ρf)′, (ρf)″, (ρf)‴)` solves the adjoint system iff `uOp S λ̃ f = 0`; here the vector is given by the
weighted jets. -/
def wJ (f : ℝ → ℝ) (x : ℝ) : E4 :=
  ![rho x * f x, rho x * d1 (dphi x) (f x) (deriv f x),
    rho x * d2 (dphi x) (dphi2 x) (f x) (deriv f x) (iteratedDeriv 2 f x),
    rho x * d3 (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (f x) (deriv f x) (iteratedDeriv 2 f x) (iteratedDeriv 3 f x)]

theorem wJ_ode (S : Shrinker) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ x, uOp S SDDef.slowLAMT f x = 0) (x : ℝ) :
    HasDerivAt (wJ f) (V (cAdj S) x (wJ f x)) x := by
  have h0 := jet0 hf x; have h1 := jet1 hf x; have h2 := jet hf 2 x; have h3 := jet hf 3 x
  refine hasDerivAt_pi.2 fun j => ?_
  fin_cases j
  · exact rho_j0 h0
  · exact rho_j1 h0 h1
  · exact rho_j2 h0 h1 h2
  · refine (rho_j3 h0 h1 h2 h3).congr_deriv ?_
    have hx := h x
    unfold uOp uJet at hx
    show _ = (1 / 2 - SDDef.slowLAMT) * (rho x * f x) + (S.k x * S.m x + S.q x / 4) * (rho x * d1 (dphi x) (f x) (deriv f x))
      + -(S.k x) ^ 2 * (rho x * d2 (dphi x) (dphi2 x) (f x) (deriv f x) (iteratedDeriv 2 f x)) + 0 * _
    linear_combination (-rho x) * hx

/-- The solution is the vector of weighted jets of `F`. -/
theorem Wadj_eq_wJ (S : Shrinker) : Wadj S = wJ (Fadj S) := by
  have hF := contDiff_Fadj S
  have comp : ∀ x j, HasDerivAt (fun y => Wadj S y j) (V (cAdj S) x (Wadj S x) j) x := fun x j =>
    hasDerivAt_pi.1 (Wadj_ode S x) j
  have e0 : ∀ x, Wadj S x 0 = rho x * Fadj S x := fun x => by
    unfold Fadj; rw [mul_div_cancel₀ _ (rho_pos x).ne']
  have e1 : ∀ x, Wadj S x 1 = rho x * d1 (dphi x) (Fadj S x) (deriv (Fadj S) x) := fun x => by
    have h := comp x 0
    rw [show (fun y => Wadj S y 0) = fun y => rho y * Fadj S y from funext e0] at h
    exact h.unique (rho_j0 (jet0 hF x))
  have e2 : ∀ x, Wadj S x 2 = rho x * d2 (dphi x) (dphi2 x) (Fadj S x) (deriv (Fadj S) x) (iteratedDeriv 2 (Fadj S) x) :=
    fun x => by
      have h := comp x 1
      rw [show (fun y => Wadj S y 1) = fun y => rho y * d1 (dphi y) (Fadj S y) (deriv (Fadj S) y) from funext e1] at h
      exact h.unique (rho_j1 (jet0 hF x) (jet1 hF x))
  have e3 : ∀ x, Wadj S x 3 = rho x * d3 (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (Fadj S x) (deriv (Fadj S) x)
      (iteratedDeriv 2 (Fadj S) x) (iteratedDeriv 3 (Fadj S) x) := fun x => by
      have h := comp x 2
      rw [show (fun y => Wadj S y 2) = fun y => rho y * d2 (dphi y) (dphi2 y) (Fadj S y) (deriv (Fadj S) y)
        (iteratedDeriv 2 (Fadj S) y) from funext e2] at h
      exact h.unique (rho_j2 (jet0 hF x) (jet1 hF x) (jet hF 2 x))
  funext x j
  fin_cases j
  · exact e0 x
  · exact e1 x
  · exact e2 x
  · exact e3 x

/-- **The equation of `F`**: `ρ⁻¹ Lᵀ(ρF) = λ̃ F` on `ℝ`, as
`−d₄ − k² d₂ + (km + q/4) d₁ + (½ − λ̃) F = 0` with the weighted jets `d_j = (d/dx − φ′)^j F`. -/
theorem Fadj_eq (S : Shrinker) (x : ℝ) : uOp S SDDef.slowLAMT (Fadj S) x = 0 := by
  have hF := contDiff_Fadj S
  have h := hasDerivAt_pi.1 (Wadj_ode S x) 3
  rw [Wadj_eq_wJ] at h
  have h' := (rho_j3 (jet0 hF x) (jet1 hF x) (jet hF 2 x) (jet hF 3 x)).unique h
  have h'' : rho x * uOp S SDDef.slowLAMT (Fadj S) x = 0 := by
    have e : V (cAdj S) x (wJ (Fadj S) x) 3 = (1 / 2 - SDDef.slowLAMT) * (rho x * Fadj S x)
      + (S.k x * S.m x + S.q x / 4) * (rho x * d1 (dphi x) (Fadj S x) (deriv (Fadj S) x))
      + -(S.k x) ^ 2 * (rho x * d2 (dphi x) (dphi2 x) (Fadj S x) (deriv (Fadj S) x) (iteratedDeriv 2 (Fadj S) x))
      + 0 * wJ (Fadj S) x 3 := rfl
    rw [e] at h'
    unfold uOp uJet
    linear_combination -h'
  exact (mul_eq_zero.1 h'').resolve_left (rho_pos x).ne'

/-- **The data of `F`** at `x = 32 − σ_tip`: the weighted jets are the four stored doubles. -/
theorem Fadj_data (S : Shrinker) :
    Fadj S S.xChi1 = wsD 0 ∧ d1 (dphi S.xChi1) (Fadj S S.xChi1) (deriv (Fadj S) S.xChi1) = wsD 1 ∧
      d2 (dphi S.xChi1) (dphi2 S.xChi1) (Fadj S S.xChi1) (deriv (Fadj S) S.xChi1) (iteratedDeriv 2 (Fadj S) S.xChi1)
        = wsD 2 ∧
      d3 (dphi S.xChi1) (dphi2 S.xChi1) (iteratedDeriv 2 dphi S.xChi1) (Fadj S S.xChi1) (deriv (Fadj S) S.xChi1)
        (iteratedDeriv 2 (Fadj S) S.xChi1) (iteratedDeriv 3 (Fadj S) S.xChi1) = wsD 3 := by
  have h := Wadj_data S
  rw [Wadj_eq_wJ] at h
  have hr := (rho_pos S.xChi1).ne'
  exact ⟨mul_left_cancel₀ hr (h 0), mul_left_cancel₀ hr (h 1), mul_left_cancel₀ hr (h 2), mul_left_cancel₀ hr (h 3)⟩

/-- **Uniqueness**: `F` is the only smooth function with this equation and these data. -/
theorem Fadj_unique (S : Shrinker) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ x, uOp S SDDef.slowLAMT f x = 0)
    (h0 : wJ f S.xChi1 = fun j => rho S.xChi1 * wsD j) : f = Fadj S := by
  have e := Wadj_unique S h0 (wJ_ode S hf h)
  funext x
  have hx : rho x * f x = Wadj S x 0 := congrFun (congrFun e x) 0
  unfold Fadj
  rw [← hx, mul_div_cancel_left₀ _ (rho_pos x).ne']

/-! ### `f₃` -/

/-- **`f₃`**: the program's third constraint function, for the shrinker `S`. -/
def F3 (S : Shrinker) : ℝ → ℝ := F3Def.f3Of S (Fadj S)

/-- `IsF3Def` holds; no hypothesis on `S` is needed. -/
theorem isF3Def_F3 (S : Shrinker) : F3Def.IsF3Def S (F3 S) :=
  ⟨Fadj S, 1, one_pos, (contDiff_infty.1 (contDiff_Fadj S) 4).contDiffOn, rfl⟩

end CWFlow.Hairclip.F3Ex

/-- info: 'CWFlow.Hairclip.F3Ex.Fadj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.Fadj_eq
/-- info: 'CWFlow.Hairclip.F3Ex.Fadj_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.Fadj_unique
/-- info: 'CWFlow.Hairclip.F3Ex.isF3Def_F3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.isF3Def_F3
