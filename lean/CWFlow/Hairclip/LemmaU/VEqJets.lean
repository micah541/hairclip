import CWFlow.Hairclip.Prelude

/-!
# Lemma U, unit M2 (part 1): `τ`-derivatives of `s`-jets on an open set

Generic calculus for the v-equation of Lemma U (`LU_PLAN.md` §2, M2). For `F : ℝ × ℝ → ℝ` that is `C^∞` on an
**open** set `O ⊆ ℝ²` (first coordinate `τ`, second `s`), with the partial derivatives `pT F = ∂_τ F`,
`pS F = ∂_s F` taken from the Fréchet derivative:

* `hasDerivAt_slice_t`, `hasDerivAt_slice_s`: they are the derivatives of the slices;
* `pT_pS`: mixed partials commute on `O` (`ContDiffAt.isSymmSndFDerivAt`);
* `hasDerivAt_iteratedDeriv_slice`: **`∂_τ ∂_s^j F = ∂_s^j ∂_τ F`** at every point of `O`, in the form
  `HasDerivAt (t ↦ iteratedDeriv j (F(t, ·)) x) (iteratedDeriv j (pT F (τ, ·)) x) τ`.

Lemma U's region `{τ ∈ [τ₁, σ], s ∈ [ln 14, ln Ymax(τ)]}` is not a rectangle; it is used through its interior
(`VEq.lean`), which is open and on which the joint smoothness (P1) holds.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.VJ

/-- `∂_τ F` (first coordinate). -/
def pT (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ F q (1, 0)

/-- `∂_s F` (second coordinate). -/
def pS (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ F q (0, 1)

variable {O : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}

theorem contDiffOn_fderiv (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (fderiv ℝ F) O :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hO).1 hF).2

theorem contDiffOn_pT (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (pT F) O :=
  (contDiffOn_fderiv hO hF).clm_apply contDiffOn_const

theorem contDiffOn_pS (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (pS F) O :=
  (contDiffOn_fderiv hO hF).clm_apply contDiffOn_const

theorem hasFDerivAt_of (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {q : ℝ × ℝ} (hq : q ∈ O) :
    HasFDerivAt F (fderiv ℝ F q) q :=
  ((hF.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt

/-- `pT F (τ, x)` is the derivative of `t ↦ F(t, x)`. -/
theorem hasDerivAt_slice_t (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {τ x : ℝ} (hq : (τ, x) ∈ O) :
    HasDerivAt (fun t => F (t, x)) (pT F (τ, x)) τ := by
  have hl : HasDerivAt (fun t : ℝ => ((t, x) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) τ :=
    (hasDerivAt_id τ).prodMk (hasDerivAt_const τ x)
  exact (hasFDerivAt_of hO hF hq).comp_hasDerivAt τ hl

/-- `pS F (t, x)` is the derivative of `y ↦ F(t, y)`. -/
theorem hasDerivAt_slice_s (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {t x : ℝ} (hq : (t, x) ∈ O) :
    HasDerivAt (fun y => F (t, y)) (pS F (t, x)) x := by
  have hl : HasDerivAt (fun y : ℝ => ((t, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hasFDerivAt_of hO hF hq).comp_hasDerivAt x hl

/-- The `t`-slice set `{y | (t, y) ∈ O}` is a neighbourhood of `x`. -/
theorem slice_mem_nhds (hO : IsOpen O) {t x : ℝ} (hq : (t, x) ∈ O) : {y : ℝ | (t, y) ∈ O} ∈ 𝓝 x :=
  (hO.preimage (by fun_prop : Continuous fun y : ℝ => ((t, y) : ℝ × ℝ))).mem_nhds hq

/-- The `x`-slice set `{t | (t, x) ∈ O}` is a neighbourhood of `τ`. -/
theorem sliceT_mem_nhds (hO : IsOpen O) {τ x : ℝ} (hq : (τ, x) ∈ O) : {t : ℝ | (t, x) ∈ O} ∈ 𝓝 τ :=
  (hO.preimage (by fun_prop : Continuous fun t : ℝ => ((t, x) : ℝ × ℝ))).mem_nhds hq

/-- The derivative of the `t`-slice is `pS F` near `x`. -/
theorem deriv_slice_eventually (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {t x : ℝ} (hq : (t, x) ∈ O) :
    deriv (fun y => F (t, y)) =ᶠ[𝓝 x] fun y => pS F (t, y) := by
  filter_upwards [slice_mem_nhds hO hq] with y hy
  exact (hasDerivAt_slice_s hO hF hy).deriv

/-- The `t`-slice is `C^∞` near `x`. -/
theorem slice_contDiffAt (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {t x : ℝ} (hq : (t, x) ∈ O) :
    ContDiffAt ℝ ∞ (fun y => F (t, y)) x :=
  (hF.contDiffAt (hO.mem_nhds hq)).comp x
    ((by fun_prop : ContDiff ℝ ∞ fun y : ℝ => ((t, y) : ℝ × ℝ)).contDiffAt)

/-- **Mixed partials commute** on an open set. -/
theorem pT_pS (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {q : ℝ × ℝ} (hq : q ∈ O) :
    pT (pS F) q = pS (pT F) q := by
  have hD := contDiffOn_fderiv hO hF
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) q :=
    (hD.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have e1 : ∀ v z : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ F p v) q z = fderiv ℝ (fderiv ℝ F) q z v := by
    intro v z
    have h' : HasFDerivAt (fun p => fderiv ℝ F p v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) q)) q :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp q hdiff.hasFDerivAt
    rw [h'.fderiv]
    rfl
  have hsymm := (hF.contDiffAt (hO.mem_nhds hq)).isSymmSndFDerivAt (n := ∞)
    (by simp; exact WithTop.coe_le_coe.2 le_top)
  show fderiv ℝ (fun p => fderiv ℝ F p (0, 1)) q (1, 0) = fderiv ℝ (fun p => fderiv ℝ F p (1, 0)) q (0, 1)
  rw [e1, e1]
  exact hsymm _ _

/-- **`∂_τ ∂_s^j F = ∂_s^j ∂_τ F`** on an open set where `F` is `C^∞`. -/
theorem hasDerivAt_iteratedDeriv_slice (j : ℕ) :
    ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F O → IsOpen O → ∀ {τ x : ℝ}, (τ, x) ∈ O →
      HasDerivAt (fun t => iteratedDeriv j (fun y => F (t, y)) x)
        (iteratedDeriv j (fun y => pT F (τ, y)) x) τ := by
  induction j with
  | zero =>
    intro F hF hO τ x hq
    simpa using hasDerivAt_slice_t hO hF hq
  | succ j ih =>
    intro F hF hO τ x hq
    have hS := contDiffOn_pS hO hF
    have H := ih hS hO hq
    -- left side: `iteratedDeriv (j+1)` of the slice is `iteratedDeriv j` of the `pS F` slice, near `τ`
    have eL : (fun t => iteratedDeriv (j + 1) (fun y => F (t, y)) x) =ᶠ[𝓝 τ]
        fun t => iteratedDeriv j (fun y => pS F (t, y)) x := by
      filter_upwards [sliceT_mem_nhds hO hq] with t ht
      rw [iteratedDeriv_succ']
      exact (deriv_slice_eventually hO hF ht).iteratedDeriv_eq j
    -- right side: commute the partials near `x`
    have eR : iteratedDeriv (j + 1) (fun y => pT F (τ, y)) x = iteratedDeriv j (fun y => pT (pS F) (τ, y)) x := by
      rw [iteratedDeriv_succ']
      refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
      filter_upwards [slice_mem_nhds hO hq] with y hy
      rw [(hasDerivAt_slice_s hO (contDiffOn_pT hO hF) hy).deriv, pT_pS hO hF hy]
    rw [eR]
    exact H.congr_of_eventuallyEq eL

/-- The `t`-slices of `pT F` are `C^∞` near `x` (for `iteratedDeriv` algebra). -/
theorem pT_slice_contDiffAt (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {t x : ℝ} (hq : (t, x) ∈ O) :
    ContDiffAt ℝ ∞ (fun y => pT F (t, y)) x :=
  slice_contDiffAt hO (contDiffOn_pT hO hF) hq

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.VJ.pT_pS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pT_pS
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.VJ.hasDerivAt_iteratedDeriv_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_iteratedDeriv_slice

end CWFlow.Hairclip.Step3.LemmaU.VJ
