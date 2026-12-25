import CWFlow.Hairclip.Redux.Taylor
import CWFlow.Hairclip.E02S.NlTaylor
import CWFlow.Hairclip.E02S.NumE0T

/-!
# REDUX, review R_LEAN23 F-2: the fields `NumE0T.alin`, `cdr`, `mstrip` from finite statements

All coefficient functions vanish at `α = 0`; the premises bound their `α`-derivative (mean value form) or
`f′(0) + (α/2) f″(β)` (second order form), which do not vanish and are what `S1LINK/scripts/e02.py` (`alin`, `alin2`)
certifies. Extra premise of `alin`: `|k u₀| < 1` on its `α`-range (`10⁻³`, larger than the range of `drift`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.E02S.NlJ

/-! ### Smoothness in `α` -/

section smooth

variable {a0 a1 a2 : ℝ → ℝ} {β : ℝ} (f1 f2 k m p X X1 X2 d0 d1 d2 : ℝ)

theorem cd_al (h0 : ContDiffAt ℝ 2 a0 β) : ContDiffAt ℝ 2 (fun b => NlJ.al k (a0 b)) β := by unfold NlJ.al; fun_prop

theorem cd_sJ (h0 : ContDiffAt ℝ 2 a0 β) (h1 : ContDiffAt ℝ 2 a1 β) (hal : NlJ.al k (a0 β) ≠ 0) :
    ContDiffAt ℝ 2 (fun b => sJ k (a0 b) (a1 b)) β := by
  have hE : EJ k (a0 β) (a1 β) ≠ 0 := by
    have := sJ_pos (U1 := a1 β) hal
    unfold sJ at this; exact (Real.sqrt_pos.1 this).ne'
  unfold sJ
  refine ContDiffAt.sqrt ?_ hE
  unfold EJ NlJ.al; fun_prop

theorem cd_ptcj (S : Shrinker) (x : ℝ) (h0 : ContDiffAt ℝ 2 a0 β) (h1 : ContDiffAt ℝ 2 a1 β) (h2 : ContDiffAt ℝ 2 a2 β)
    (hal : NlJ.al (S.k x) (a0 β) ≠ 0) (j : Fin 3) :
    ContDiffAt ℝ 2 (fun b => ptcj S X X1 X2 x (a0 b) (a1 b) (a2 b) d0 d1 d2 j) β := by
  generalize hk : S.k x = k at hal
  have hs := cd_sJ k h0 h1 hal
  have hs0 : sJ k (a0 β) (a1 β) ≠ 0 := (sJ_pos (U1 := a1 β) hal).ne'
  have ha := cd_al k h0
  have hal2 : NlJ.al k (a0 β) ^ 2 ≠ 0 := pow_ne_zero _ hal
  have hal3 : NlJ.al k (a0 β) ^ 3 ≠ 0 := pow_ne_zero _ hal
  have hal4 : NlJ.al k (a0 β) ^ 4 ≠ 0 := pow_ne_zero _ hal
  have hs2 : sJ k (a0 β) (a1 β) ^ 2 ≠ 0 := pow_ne_zero _ hs0
  have hs3 : sJ k (a0 β) (a1 β) ^ 3 ≠ 0 := pow_ne_zero _ hs0
  have hs4 : sJ k (a0 β) (a1 β) ^ 4 ≠ 0 := pow_ne_zero _ hs0
  -- `s = J`, `A = al` as opaque smooth functions
  generalize hsd : (fun b => sJ k (a0 b) (a1 b)) = s at hs
  generalize hAd : (fun b => NlJ.al k (a0 b)) = A at ha
  have es : ∀ b, sJ k (a0 b) (a1 b) = s b := fun b => congrFun hsd b
  have eA : ∀ b, NlJ.al k (a0 b) = A b := fun b => congrFun hAd b
  rw [es] at hs0 hs2 hs3 hs4
  rw [eA] at hal hal2 hal3 hal4
  fin_cases j
  · simp only [ptcj, Fin.zero_eta, Fin.isValue, ↓reduceIte, ptc0, pHdC0, pkap, pkapN, HdC0, kap, psJ, pJ1, J1, pPhi1, pPhi2, Phi1,
      Phi2, pal, pal1, pal2, al1, al2, EJ, hk, es, eA]
    fun_prop (disch := assumption)
  · simp only [ptcj, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, ptc1, pHdC1, pkap, pkapN, HdC1, kap, psJ, pJ1, J1, pPhi, pPhi1,
      Phi, Phi1, pal, pal1, al1, EJ, hk, es, eA]
    fun_prop (disch := assumption)
  · simp only [ptcj, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, ptc2, pHdC2, pkap, pkapN, HdC2, kap, psJ, pPhi, Phi, pal, al1,
      EJ, hk, es, eA]
    fun_prop (disch := assumption)

end smooth

variable {S : Shrinker} {D : SlowData}

theorem u0d_alpha (D : SlowData) (x : ℝ) {j : ℕ} (hj : j ≤ 4) (β : ℝ) :
    u0d D β x j = β * iteratedDeriv j D.psi3 x + β ^ 2 * iteratedDeriv j D.h2 x := by
  have h1 : ContDiffAt ℝ j D.psi3 x := (D.psi3_contDiff.of_le (by exact_mod_cast hj)).contDiffAt
  have h2 : ContDiffAt ℝ j D.h2 x := (D.h2_contDiff.of_le (by exact_mod_cast hj)).contDiffAt
  have e : u0 D β = (β • D.psi3) + (β ^ 2 • D.h2) := by funext y; simp [u0]
  unfold u0d
  have h1' : ContDiffAt ℝ j (β • D.psi3) x := h1.const_smul β
  have h2' : ContDiffAt ℝ j (β ^ 2 • D.h2) x := h2.const_smul (β ^ 2)
  rw [e, iteratedDeriv_add h1' h2', iteratedDeriv_const_smul_field,
    iteratedDeriv_const_smul_field]
  simp

theorem cd_u0d (D : SlowData) (x : ℝ) {j : ℕ} (hj : j ≤ 4) (β : ℝ) {n : ℕ∞} : ContDiffAt ℝ n (fun b => u0d D b x j) β := by
  have e : (fun b => u0d D b x j) = fun b => b * iteratedDeriv j D.psi3 x + b ^ 2 * iteratedDeriv j D.h2 x :=
    funext fun b => u0d_alpha D x hj b
  rw [e]; fun_prop

theorem u0d_zero (D : SlowData) (x : ℝ) {j : ℕ} (hj : j ≤ 4) : u0d D 0 x j = 0 := by simp [u0d_alpha D x hj]

theorem acoef_zero (X X1 X2 x : ℝ) (i j : Fin 3) : acoef S D X X1 X2 0 x i j = 0 := by
  simp only [acoef, u0d_zero D x (by norm_num : 0 ≤ 4), u0d_zero D x (by norm_num : 1 ≤ 4),
    u0d_zero D x (by norm_num : 2 ≤ 4), sub_self]

/-- `α ↦ a_ij(α, x)` is `C²` where `|k u₀| < 1`. -/
theorem cd_acoef (X X1 X2 x : ℝ) (i j : Fin 3) {β : ℝ} (hk : |S.k x * u0d D β x 0| < 1) :
    ContDiffAt ℝ 2 (fun b => acoef S D X X1 X2 b x i j) β := by
  have hal : NlJ.al (S.k x) (u0d D β x 0) ≠ 0 := by
    unfold NlJ.al; have := (abs_lt.1 hk).2; intro h; linarith
  have hc0 := cd_u0d D x (by norm_num : 0 ≤ 4) β (n := 2)
  have hev : ∀ᶠ b in nhds β, NlJ.al (S.k x) (u0d D b x 0) ≠ 0 :=
    ((cd_al (S.k x) hc0).continuousAt).eventually_ne hal
  have h := (cd_ptcj X X1 X2 (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) (if i = 2 then 1 else 0) S x hc0
    (cd_u0d D x (by norm_num : 1 ≤ 4) β (n := 2)) (cd_u0d D x (by norm_num : 2 ≤ 4) β (n := 2)) hal j).sub
    (contDiffAt_const (c := tco S X X1 X2 x 0 0 0 i j))
  refine h.congr_of_eventuallyEq (hev.mono fun b hb => ?_)
  simp only [acoef, tco_eq S X X1 X2 x _ _ _ hb i j]

theorem cdrAt_zero (X X1 x : ℝ) : cdrAt S D X X1 0 x = 0 := by
  simp [cdrAt, cdrF, u0d_zero D x (by norm_num : 0 ≤ 4), u0d_zero D x (by norm_num : 1 ≤ 4)]

theorem cd_cdrAt (X X1 x : ℝ) {β : ℝ} (hk : |S.k x * u0d D β x 0| < 1) :
    ContDiffAt ℝ 2 (fun b => cdrAt S D X X1 b x) β := by
  have hc0 := cd_u0d D x (by norm_num : 0 ≤ 4) β (n := 2)
  have hc1 := cd_u0d D x (by norm_num : 1 ≤ 4) β (n := 2)
  have hal : (1 : ℝ) + (-1) * u0d D β x 0 * S.k x ≠ 0 := by
    have := (abs_lt.1 hk).2; intro h; nlinarith
  have hal2 : ((1 : ℝ) + (-1) * u0d D β x 0 * S.k x) ^ 2 ≠ 0 := pow_ne_zero _ hal
  unfold cdrAt cdrF
  fun_prop (disch := assumption)

/-! ### Convenience forms of the two criteria -/

theorem bound_mv {f : ℝ → ℝ} {A C : ℝ} (h0 : f 0 = 0) (hd : ∀ β, |β| ≤ A → ContDiffAt ℝ 2 f β)
    (hC : ∀ β, |β| ≤ A → |deriv f β| ≤ C) {α : ℝ} (hα : |α| ≤ A) : |f α| ≤ C * |α| :=
  abs_le_of_deriv h0 (fun β hβ => (hd β hβ).differentiableAt (by norm_num)) hC hα

theorem bound_t2 {f : ℝ → ℝ} {A C : ℝ} (h0 : f 0 = 0) (hd : ∀ β, |β| ≤ A → ContDiffAt ℝ 2 f β)
    (hC : ∀ α β, |α| ≤ A → |β| ≤ A → |deriv f 0 + α / 2 * iteratedDeriv 2 f β| ≤ C) {α : ℝ} (hα : |α| ≤ A) :
    |f α| ≤ C * |α| := by
  refine abs_le_of_taylor2 (f' := deriv f) (f'' := iteratedDeriv 2 f) h0
    (fun β hβ => ((hd β hβ).differentiableAt (by norm_num)).hasDerivAt) (fun β hβ => ?_) hC hα
  have h1 : ContDiffAt ℝ 1 (deriv f) β := by
    have h := ((hd β hβ).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (fderiv_apply_one_eq_deriv).symm)
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (h1.differentiableAt (by norm_num)).hasDerivAt

/-! ### The fields -/

/-- **`NumE0T.cdr` from its derivative form.** -/
theorem cdr_of_deriv {C : E02C} (hk : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 2.5e-4 → |S.k x * u0d D β x 0| < 1)
    (h : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 2.5e-4 → |deriv (fun b => cdrAt S D 1 0 b x) β| ≤ C.C_DR_CORE) :
    ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α : ℝ, |α| ≤ 2.5e-4 → |cdrAt S D 1 0 α x| ≤ C.C_DR_CORE * |α| :=
  fun x hx _ hα => bound_mv (f := fun b => cdrAt S D 1 0 b x) (cdrAt_zero 1 0 x) (fun β hβ => cd_cdrAt 1 0 x (hk x hx β hβ)) (h x hx) hα

/-- **`NumE0T.alin` from finite statements** (quadratic form: mean value; the other three: second order form). -/
theorem alin_of_deriv {C : E02C} (hk : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 1e-3 → |S.k x * u0d D β x 0| < 1)
    (hq : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ β : ℝ, |β| ≤ 1e-3 → ∀ h0 h1 : ℝ,
      |deriv (fun b => acoef S D 1 0 0 b x 0 0) β * h0 ^ 2
        + (deriv (fun b => acoef S D 1 0 0 b x 0 1) β + deriv (fun b => acoef S D 1 0 0 b x 1 0) β) * (h0 * h1)
        + deriv (fun b => acoef S D 1 0 0 b x 1 1) β * h1 ^ 2| ≤ C.ALIN_sq * (h0 ^ 2 + h1 ^ 2))
    (hAB : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α β : ℝ, |α| ≤ 1e-3 → |β| ≤ 1e-3 →
      |deriv (fun b => acoef S D 1 0 0 b x 0 2 + acoef S D 1 0 0 b x 2 0) 0
        + α / 2 * iteratedDeriv 2 (fun b => acoef S D 1 0 0 b x 0 2 + acoef S D 1 0 0 b x 2 0) β| ≤ C.ALIN_AB)
    (hWB : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α β : ℝ, |α| ≤ 1e-3 → |β| ≤ 1e-3 →
      |deriv (fun b => acoef S D 1 0 0 b x 1 2 + acoef S D 1 0 0 b x 2 1) 0
        + α / 2 * iteratedDeriv 2 (fun b => acoef S D 1 0 0 b x 1 2 + acoef S D 1 0 0 b x 2 1) β| ≤ C.ALIN_W1B)
    (hBB : ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α β : ℝ, |α| ≤ 1e-3 → |β| ≤ 1e-3 →
      |deriv (fun b => acoef S D 1 0 0 b x 2 2) 0
        + α / 2 * iteratedDeriv 2 (fun b => acoef S D 1 0 0 b x 2 2) β| ≤ C.ALIN_BB) :
    ∀ x ∈ Icc (0 : ℝ) S.xChi0, ∀ α : ℝ, |α| ≤ 1e-3 →
      (∀ h0 h1 : ℝ, |acoef S D 1 0 0 α x 0 0 * h0 ^ 2 + (acoef S D 1 0 0 α x 0 1 + acoef S D 1 0 0 α x 1 0) * (h0 * h1)
          + acoef S D 1 0 0 α x 1 1 * h1 ^ 2| ≤ C.ALIN_sq * |α| * (h0 ^ 2 + h1 ^ 2)) ∧
      |acoef S D 1 0 0 α x 0 2 + acoef S D 1 0 0 α x 2 0| ≤ C.ALIN_AB * |α| ∧
      |acoef S D 1 0 0 α x 1 2 + acoef S D 1 0 0 α x 2 1| ≤ C.ALIN_W1B * |α| ∧
      |acoef S D 1 0 0 α x 2 2| ≤ C.ALIN_BB * |α| := by
  intro x hx α hα
  have cd : ∀ i j β, |β| ≤ 1e-3 → ContDiffAt ℝ 2 (fun b => acoef S D 1 0 0 b x i j) β :=
    fun i j β hβ => cd_acoef 1 0 0 x i j (hk x hx β hβ)
  have z := fun i j => acoef_zero (S := S) (D := D) 1 0 0 x i j
  refine ⟨fun h0 h1 => ?_, ?_, ?_, ?_⟩
  · have hd : ∀ i j β, |β| ≤ 1e-3 → HasDerivAt (fun b => acoef S D 1 0 0 b x i j)
        (deriv (fun b => acoef S D 1 0 0 b x i j) β) β := fun i j β hβ => ((cd i j β hβ).differentiableAt (by norm_num)).hasDerivAt
    have hD := fun β (hβ : |β| ≤ 1e-3) => (((hd 0 0 β hβ).mul_const (h0 ^ 2)).add
      (((hd 0 1 β hβ).add (hd 1 0 β hβ)).mul_const (h0 * h1))).add ((hd 1 1 β hβ).mul_const (h1 ^ 2))
    have := abs_le_of_deriv (A := 1e-3) (C := C.ALIN_sq * (h0 ^ 2 + h1 ^ 2)) (by simp [z]) (fun β hβ => (hD β hβ).differentiableAt)
      (fun β hβ => by rw [(hD β hβ).deriv]; exact hq x hx β hβ h0 h1) hα
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    rfl
  · exact bound_t2 (f := fun b => acoef S D 1 0 0 b x 0 2 + acoef S D 1 0 0 b x 2 0) (by simp [z])
      (fun β hβ => (cd 0 2 β hβ).add (cd 2 0 β hβ)) (hAB x hx) hα
  · exact bound_t2 (f := fun b => acoef S D 1 0 0 b x 1 2 + acoef S D 1 0 0 b x 2 1) (by simp [z])
      (fun β hβ => (cd 1 2 β hβ).add (cd 2 1 β hβ)) (hWB x hx) hα
  · exact bound_t2 (f := fun b => acoef S D 1 0 0 b x 2 2) (z 2 2) (fun β hβ => cd 2 2 β hβ) (hBB x hx) hα

/-- **`NumE0T.mstrip` from its derivative form**, at one `x` (weights `X, X₁, X₂ = (χ²)^{(j)}(x)`; `m₀₀ = |b₀₀| + |c_dr|`
through the two signs). -/
theorem mstrip_of_deriv {C : E02C} (hk : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ β : ℝ, |β| ≤ 2.5e-4 → |S.k x * u0d D β x 0| < 1)
    (h : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ β : ℝ, |β| ≤ 2.5e-4 →
      (∀ s ∈ ({1, -1} : Set ℝ), |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 0 0
          + s * cdrAt S D (chiSq S 0 x) (chiSq S 1 x) b x) β| ≤ C.M_STRIP_00) ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 0 1
          + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 1 0) β| ≤ C.M_STRIP_01 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 0 2
          + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 2 0) β| ≤ C.M_STRIP_02 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 1 1) β| ≤ C.M_STRIP_11 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 1 2
          + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 2 1) β| ≤ C.M_STRIP_12 ∧
      |deriv (fun b => acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) b x 2 2) β| ≤ C.M_STRIP_22) :
    ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 →
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 0| + |cdrAt S D (chiSq S 0 x) (chiSq S 1 x) α x|
        ≤ C.M_STRIP_00 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 1 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 0|
        ≤ C.M_STRIP_01 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 0 2 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 0|
        ≤ C.M_STRIP_02 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 1| ≤ C.M_STRIP_11 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 1 2 + acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 1|
        ≤ C.M_STRIP_12 * |α| ∧
    |acoef S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x 2 2| ≤ C.M_STRIP_22 * |α| := by
  intro x hx α hα
  have hh := h x hx
  set Y := chiSq S 0 x; set Y1 := chiSq S 1 x; set Y2 := chiSq S 2 x
  have cd : ∀ i j β, |β| ≤ 2.5e-4 → ContDiffAt ℝ 2 (fun b => acoef S D Y Y1 Y2 b x i j) β :=
    fun i j β hβ => cd_acoef Y Y1 Y2 x i j (hk x hx β hβ)
  have cc : ∀ β, |β| ≤ 2.5e-4 → ContDiffAt ℝ 2 (fun b => cdrAt S D Y Y1 b x) β :=
    fun β hβ => cd_cdrAt Y Y1 x (hk x hx β hβ)
  have z := fun i j => acoef_zero (S := S) (D := D) Y Y1 Y2 x i j
  have zc := cdrAt_zero (S := S) (D := D) Y Y1 x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have p := fun s (hs : s ∈ ({1, -1} : Set ℝ)) => bound_mv (A := 2.5e-4) (C := C.M_STRIP_00)
      (f := fun b => acoef S D Y Y1 Y2 b x 0 0 + s * cdrAt S D Y Y1 b x) (by simp [z, zc])
      (fun β hβ => (cd 0 0 β hβ).add (contDiffAt_const.mul (cc β hβ))) (fun β hβ => (hh β hβ).1 s hs) hα
    have p1 := abs_le.1 (p 1 (by simp)); have p2 := abs_le.1 (p (-1) (by simp))
    rcases abs_cases (acoef S D Y Y1 Y2 α x 0 0) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases abs_cases (cdrAt S D Y Y1 α x) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith [p1.1, p1.2, p2.1, p2.2]
  · exact bound_mv (f := fun b => acoef S D Y Y1 Y2 b x 0 1 + acoef S D Y Y1 Y2 b x 1 0) (by simp [z])
      (fun β hβ => (cd 0 1 β hβ).add (cd 1 0 β hβ)) (fun β hβ => (hh β hβ).2.1) hα
  · exact bound_mv (f := fun b => acoef S D Y Y1 Y2 b x 0 2 + acoef S D Y Y1 Y2 b x 2 0) (by simp [z])
      (fun β hβ => (cd 0 2 β hβ).add (cd 2 0 β hβ)) (fun β hβ => (hh β hβ).2.2.1) hα
  · exact bound_mv (f := fun b => acoef S D Y Y1 Y2 b x 1 1) (z 1 1) (fun β hβ => cd 1 1 β hβ) (fun β hβ => (hh β hβ).2.2.2.1) hα
  · exact bound_mv (f := fun b => acoef S D Y Y1 Y2 b x 1 2 + acoef S D Y Y1 Y2 b x 2 1) (by simp [z])
      (fun β hβ => (cd 1 2 β hβ).add (cd 2 1 β hβ)) (fun β hβ => (hh β hβ).2.2.2.2.1) hα
  · exact bound_mv (f := fun b => acoef S D Y Y1 Y2 b x 2 2) (z 2 2) (fun β hβ => cd 2 2 β hβ) (fun β hβ => (hh β hβ).2.2.2.2.2) hα

/-- info: 'CWFlow.Hairclip.Redux.alin_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alin_of_deriv
/-- info: 'CWFlow.Hairclip.Redux.mstrip_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mstrip_of_deriv
/-- info: 'CWFlow.Hairclip.Redux.cdr_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cdr_of_deriv

end CWFlow.Hairclip.Redux
