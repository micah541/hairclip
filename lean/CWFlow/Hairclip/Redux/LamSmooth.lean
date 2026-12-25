import CWFlow.Hairclip.Redux.Taylor
import CWFlow.Hairclip.Redux.Envelope
import CWFlow.Hairclip.ModM.NlPairGam
import CWFlow.Hairclip.ModM.NlPairFinal2

/-!
# REDUX, review R_LEAN23 F-2: `α ↦ Λ[Ψ](α, x)` is smooth; `NumNl0.lin/off/sl` from fixed functions

`Λ(0, x) = 0` (`dC_i(0, ·) = 0`), and off a finite set of `x` the map `α ↦ Λ(α, x)` is `C²` where `1 − k u₀ ≠ 0`: `dC_i` is
jointly smooth in `(α, x)` (`F` is smooth in its jet vector, `u₀ = αψ̂₃ + α²ĥ₂`), so its `x`-derivatives are smooth in `α`
(`iterDeriv_param`), and `Ψ` does not depend on `α`. Hence `Λ = α(L + r)`, `L = ∂_αΛ(0, ·)`, `|r| ≤ A·M`,
`M ≥ ½|∂²_αΛ|`: the form that `S1LINK/scripts/nl0.py` evaluates.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.ModM

variable {S : Shrinker} {D : SlowData}

/-- `(β, y) ↦ f⁽ʲ⁾(y)` is smooth where `f` is. -/
theorem cd_snd_iter {f : ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p.2) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv j f q.2) p := by
  have h : ∀ q ∈ ({p} : Set (ℝ × ℝ)), ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => f r.2) q := by
    rintro q rfl
    exact hf.comp q contDiffAt_snd
  exact iterDeriv_param h j p rfl

theorem le_inf (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem aV_formula (D : SlowData) (α x : ℝ) (j : Fin 5) :
    aV D α x j = α * iteratedDeriv j D.psi3 x + α ^ 2 * iteratedDeriv j D.h2 x := by
  have hj : (j : ℕ) ≤ 4 := by omega
  have h1 : ContDiffAt ℝ (j : ℕ) D.psi3 x := (D.psi3_contDiff.of_le (by exact_mod_cast hj)).contDiffAt
  have h2 : ContDiffAt ℝ (j : ℕ) D.h2 x := (D.h2_contDiff.of_le (by exact_mod_cast hj)).contDiffAt
  have e : u0 D α = (α • D.psi3) + (α ^ 2 • D.h2) := by funext y; simp [u0]
  unfold aV
  have h1' : ContDiffAt ℝ (j : ℕ) (α • D.psi3) x := h1.const_smul α
  have h2' : ContDiffAt ℝ (j : ℕ) (α ^ 2 • D.h2) x := h2.const_smul (α ^ 2)
  rw [e, iteratedDeriv_add h1' h2', iteratedDeriv_const_smul_field,
    iteratedDeriv_const_smul_field]
  simp

/-- `dC_i` as `G_i` of the unmasked jet vector. -/
theorem dCf_eq (i : Fin 5) (α x : ℝ) (hal : alG (S.k x) (aV D α x 0) ≠ 0) :
    ModM.dCf S D i α x = Gi i (vJ (S.k x) (S.m x) (S.p x) (S.q x) (aV D α x)) := by
  have h0 : alG (S.k x) ((0 : Fin 5 → ℝ) 0) ≠ 0 := by simp [alG]
  unfold ModM.dCf dFX Gi
  rw [dF_eq_fderiv i _ _ _ _ _ hal, dF_eq_fderiv i _ _ _ _ _ h0]
  rfl

/-- The good parameter points. -/
def Ugood (S : Shrinker) (D : SlowData) : Set (ℝ × ℝ) :=
  {p | alG (S.k p.2) (aV D p.1 p.2 0) ≠ 0 ∧ ContDiffAt ℝ ∞ D.psi3 p.2 ∧ ContDiffAt ℝ ∞ D.h2 p.2}

theorem cd_aV {p : ℝ × ℝ} (h1 : ContDiffAt ℝ ∞ D.psi3 p.2) (h2 : ContDiffAt ℝ ∞ D.h2 p.2) (j : Fin 5) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => aV D q.1 q.2 j) p := by
  have e : (fun q : ℝ × ℝ => aV D q.1 q.2 j)
      = fun q => q.1 * iteratedDeriv j D.psi3 q.2 + q.1 ^ 2 * iteratedDeriv j D.h2 q.2 := funext fun q => aV_formula D q.1 q.2 j
  rw [e]
  exact (contDiffAt_fst.mul (cd_snd_iter h1 j)).add ((contDiffAt_fst.pow 2).mul (cd_snd_iter h2 j))

/-- **`dC_i` is jointly smooth.** -/
theorem cd_dCf (i : Fin 5) : ∀ p ∈ Ugood S D, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ModM.dCf S D i q.1 q.2) p := by
  rintro p ⟨hal, h1, h2⟩
  have hk : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.k q.2) p := (Fr.contDiff_k S).contDiffAt.comp p contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.m q.2) p := (contDiff_m (S := S)).contDiffAt.comp p contDiffAt_snd
  have hP : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.p q.2) p := (contDiff_pX S).contDiffAt.comp p contDiffAt_snd
  have hq : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => S.q q.2) p := (contDiff_q (S := S)).contDiffAt.comp p contDiffAt_snd
  have hV : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => vJ (S.k q.2) (S.m q.2) (S.p q.2) (S.q q.2) (aV D q.1 q.2)) p := by
    refine contDiffAt_pi.2 fun l => ?_
    fin_cases l
    · exact hk
    · exact hm
    · exact hP
    · exact hq
    · exact cd_aV h1 h2 0
    · exact cd_aV h1 h2 1
    · exact cd_aV h1 h2 2
    · exact cd_aV h1 h2 3
    · exact cd_aV h1 h2 4
  have hU : vJ (S.k p.2) (S.m p.2) (S.p p.2) (S.q p.2) (aV D p.1 p.2) ∈ Uset := by
    show alG _ _ ≠ 0
    simpa [vJ] using hal
  have hG := (cd_Gi i _ hU).comp p hV
  have hc : ContinuousAt (fun q : ℝ × ℝ => alG (S.k q.2) (aV D q.1 q.2 0)) p := by
    have := hk.continuousAt; have := (cd_aV h1 h2 0).continuousAt
    unfold alG; fun_prop
  exact hG.congr_of_eventuallyEq ((hc.eventually_ne hal).mono fun q hq => dCf_eq i q.1 q.2 hq)

/-- **`α ↦ Λ(α, x)` is smooth** at every good point, for `Ψ ∈ C⁴` at `x`. -/
theorem cd_Lam {Ψ : ℝ → ℝ} {α x : ℝ} (hΨ : ContDiffAt ℝ 4 Ψ x) (hU : (α, x) ∈ Ugood S D) :
    ContDiffAt ℝ ∞ (fun a => ModM.Lam S D Ψ a x) α := by
  have hal : ∀ᶠ a in 𝓝 α, (a, x) ∈ Ugood S D := by
    have hc : ContinuousAt (fun a : ℝ => alG (S.k x) (aV D a x 0)) α := by
      simp only [aV_formula, alG]; fun_prop
    exact (hc.eventually_ne hU.1).mono fun a ha => ⟨ha, hU.2⟩
  have e : (fun a => ModM.Lam S D Ψ a x) =ᶠ[𝓝 α] fun a => ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) *
      ∑ j ∈ Finset.range ((i : ℕ) + 1), ((i : ℕ).choose j : ℝ) * iteratedDeriv j (fun y => ModM.dCf S D i a y) x
        * iteratedDeriv ((i : ℕ) - j) Ψ x := by
    filter_upwards [hal] with a ha
    unfold ModM.Lam
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ 4 := by omega
    have h1 : ContDiffAt ℝ (i : ℕ) (fun y => ModM.dCf S D i a y) x := by
      have := (cd_dCf (S := S) (D := D) i (a, x) ha).comp x
        (show ContDiffAt ℝ ∞ (fun y : ℝ => ((a, y) : ℝ × ℝ)) x by fun_prop)
      exact this.of_le (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ (i : ℕ) Ψ x := hΨ.of_le (by exact_mod_cast hi)
    rw [iteratedDeriv_fun_mul h1 h2]
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  refine ContDiffAt.sum fun i _ => contDiffAt_const.mul (ContDiffAt.sum fun j _ => ?_)
  exact (contDiffAt_const.mul (iterDeriv_param_slice (cd_dCf (S := S) (D := D) i) j hU)).mul contDiffAt_const

theorem lam_zero (Ψ : ℝ → ℝ) (x : ℝ) : ModM.Lam S D Ψ 0 x = 0 := by
  have h : ∀ i y, ModM.dCf S D i 0 y = 0 := by
    intro i y
    have : aV D 0 y = 0 := by funext j; simp [aV_formula]
    simp [ModM.dCf, this]
  unfold ModM.Lam
  simp only [h, zero_mul]
  simp [iteratedDeriv_const]

/-- `L = ∂_αΛ(0, ·)`. -/
def LamL (S : Shrinker) (D : SlowData) (Ψ : ℝ → ℝ) (x : ℝ) : ℝ := deriv (fun a => ModM.Lam S D Ψ a x) 0

/-- **`Λ = α(L + r)`, `|r| ≤ A·m`** when `½|∂²_αΛ| ≤ m` on `|β| ≤ A`. -/
theorem lam_expand {Ψ : ℝ → ℝ} {x A m : ℝ} (hA : 0 ≤ A) (hΨ : ContDiffAt ℝ 4 Ψ x) (hU : ∀ β, |β| ≤ A → (β, x) ∈ Ugood S D)
    (hm : ∀ β, |β| ≤ A → |iteratedDeriv 2 (fun a => ModM.Lam S D Ψ a x) β| ≤ 2 * m) {α : ℝ} (hα : |α| ≤ A) :
    ∃ r, ModM.Lam S D Ψ α x = α * (LamL S D Ψ x + r) ∧ |r| ≤ A * m := by
  have hc := fun β hβ => cd_Lam (S := S) (D := D) hΨ (hU β hβ)
  have hd : ∀ β, |β| ≤ A → HasDerivAt (deriv fun a => ModM.Lam S D Ψ a x) (iteratedDeriv 2 (fun a => ModM.Lam S D Ψ a x) β) β := by
    intro β hβ
    have h1 : ContDiffAt ℝ 1 (deriv fun a => ModM.Lam S D Ψ a x) β := by
      have h := ((hc β hβ).fderiv_right (m := 1) (le_inf 2)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (fderiv_apply_one_eq_deriv).symm)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h1.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨β, hβ, e⟩ := exists_taylor2 (f := fun a => ModM.Lam S D Ψ a x)
    (fun β hβ => ((hc β hβ).differentiableAt (by simp)).hasDerivAt) hd hα
  simp only [lam_zero, sub_zero] at e
  refine ⟨_, e, ?_⟩
  have h2 := hm β (hβ.trans hα)
  have h0 : 0 ≤ m := by nlinarith [abs_nonneg (iteratedDeriv 2 (fun a => ModM.Lam S D Ψ a x) β)]
  rw [abs_mul, abs_div, abs_two]
  calc |α| / 2 * |iteratedDeriv 2 (fun a => ModM.Lam S D Ψ a x) β| ≤ A / 2 * (2 * m) :=
        mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
    _ = A * m := by ring

/-! ### The dual test functions -/

theorem cd_PsiI {Bf : Finset ℝ} (hf : F3Reg D Bf) (i : Fin 3) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 61) (hB : x ∉ Bf)
    (h0 : x ≠ S.xChi0) (h1 : x ≠ S.xChi1) : ContDiffAt ℝ 4 (PsiI S D i) x := by
  have hr : ContDiffAt ℝ 4 rho x := (contDiff_rhoX.of_le (le_inf 4)).contDiffAt
  have hc : ContDiffAt ℝ 4 S.chi x := EI.contDiffAt_chi S h0 h1 4
  have hp : ContDiffAt ℝ 4 S.p x := ((contDiff_pX S).of_le (le_inf 4)).contDiffAt
  have hq : ContDiffAt ℝ 4 (psi2 S) x := ((contDiff_psi2X S).of_le (le_inf 4)).contDiffAt
  have h3 := hf.c4 x hx hB
  have key : ∀ a b c, ContDiffAt ℝ 4 (PsiH S D a b c) x := fun a b c =>
    (hr.mul hc).mul (((contDiffAt_const.mul (hc.mul hp)).add (contDiffAt_const.mul (hc.mul hq))).add (contDiffAt_const.mul h3))
  fin_cases i <;> exact key _ _ _

/-- The exceptional set. -/
def Bad (S : Shrinker) (B Bf : Finset ℝ) : Finset ℝ := insert S.xChi0 (insert S.xChi1 (B ∪ Bf))

theorem ae_good {B Bf : Finset ℝ} {a b : ℝ} : ∀ᵐ x, x ∈ Ioc a b → x ∉ Bad S B Bf ∧ x ∈ Ioc a b := by
  have h : ∀ᵐ x : ℝ, x ∉ (Bad S B Bf : Set ℝ) := (Bad S B Bf).countable_toSet.ae_notMem volume
  filter_upwards [h] with x hx hxm
  exact ⟨by simpa using hx, hxm⟩

/-- `ψ̂₃, ĥ₂ ∈ C^∞` off the finite set `B` (for `SlowData5`: `B = BU1 S`). -/
def SlowSm (D : SlowData) (B : Finset ℝ) : Prop := ∀ x, x ∉ B → ContDiffAt ℝ ∞ D.psi3 x ∧ ContDiffAt ℝ ∞ D.h2 x

/-- The expansion a.e. on `[0, x_χ1]`, with the cell bounds as a function `m`. -/
theorem lam_expand_ae {C : E02C} {B Bf : Finset ℝ} (hlo : -2.25 ≤ S.sigmaTip) (hsm : SlowSm D B) (hf : F3Reg D Bf)
    (hT : NumE0T S D C) (hag : 6 * (1 - C.AG_MIN) < 1) (i : Fin 3) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ S.xChi1) {m : ℝ → ℝ}
    (hm : ∀ x ∈ Icc a b, x ∉ Bad S B Bf → ∀ β, |β| ≤ 5e-4 → |iteratedDeriv 2 (fun a => ModM.Lam S D (PsiI S D i) a x) β| ≤ 2 * m x)
    {α : ℝ} (hα : |α| ≤ 5e-4) :
    ∀ᵐ x, x ∈ Ioc a b → ∃ r, ModM.Lam S D (PsiI S D i) α x = α * (LamL S D (PsiI S D i) x + r) ∧ |r| ≤ 5e-4 * m x := by
  filter_upwards [ae_good (S := S) (B := B) (Bf := Bf) (a := a) (b := b)] with x hx hxm
  obtain ⟨hbad, -⟩ := hx hxm
  simp only [Bad, Finset.mem_insert, Finset.mem_union, not_or] at hbad
  obtain ⟨b0, b1, b2, b3⟩ := hbad
  have hx1 : x ≤ S.xChi1 := hxm.2.trans hb
  have hX : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  have hx0 : 0 < x := lt_of_le_of_lt ha hxm.1
  exact lam_expand (by norm_num) (cd_PsiI hf i ⟨by linarith, by linarith⟩ b3 b0 b1)
    (fun β hβ => ⟨by simpa using al_state S D hT hag ⟨hx0.le, hx1⟩ hβ (z := 0) (by norm_num), hsm x b2⟩)
    (hm x (Ioc_subset_Icc_self hxm) (by simp [Bad, b0, b1, b2, b3])) hα

/-- info: 'CWFlow.Hairclip.Redux.lam_expand_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_expand_ae

end CWFlow.Hairclip.Redux
