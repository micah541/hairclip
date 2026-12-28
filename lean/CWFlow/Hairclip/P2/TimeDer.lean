import CWFlow.Hairclip.P2.Angle

/-!
# P2: differentiation of the level-0 energy in time (unit P2L1, KC3)

`param_int`: differentiation under the integral over a fixed interval from joint continuity.  `cut_energy`: the energy `∫ w Z u²` with a
moving cut-off `Z = ζ(x/ℓ(τ))²`; the interval `[0, X]` is fixed and contains the support of `Z(τ, ·)`.  `angRHS_eq_fderiv`: the right side of
(T) is a directional derivative of the jointly smooth angle function, so it is jointly continuous in `(τ, x)`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Curve

section

variable {a b X : ℝ}

theorem slice {F : ℝ → ℝ → ℝ} {B : Set ℝ} {A : Set ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (A ×ˢ B)) {τ : ℝ} (hτ : τ ∈ A) :
    ContinuousOn (F τ) B :=
  hF.comp (f := fun x : ℝ => (τ, x)) (by fun_prop) fun _ hx => ⟨hτ, hx⟩

theorem slice' {F : ℝ → ℝ → ℝ} {B : Set ℝ} {A : Set ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (A ×ˢ B)) {x : ℝ} (hx : x ∈ B) :
    ContinuousOn (fun τ => F τ x) A :=
  hF.comp (f := fun τ : ℝ => (τ, x)) (by fun_prop) fun _ hτ => ⟨hτ, hx⟩

theorem param_cont (hX : 0 ≤ X) {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc a b ×ˢ Icc 0 X)) :
    ContinuousOn (fun τ => ∫ x in (0 : ℝ)..X, F τ x) (Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  intro τ hτ
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [uIoc_of_le hX]
    exact ((slice hF hs).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hX] at hx
    exact hC (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩
  · refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hX] at hx
    exact slice' hF (Ioc_subset_Icc_self hx) τ hτ

theorem param_int (hX : 0 ≤ X) {F F' : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc a b ×ˢ Icc 0 X))
    (hF' : ContinuousOn (fun q : ℝ × ℝ => F' q.1 q.2) (Icc a b ×ˢ Icc 0 X))
    (hd : ∀ τ ∈ Ioo a b, ∀ x ∈ Icc 0 X, HasDerivAt (fun s => F s x) (F' τ x) τ) {τ : ℝ} (hτ : τ ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..X, F s x) (∫ x in (0 : ℝ)..X, F' τ x) τ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hm : ∀ s ∈ Icc a b, ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2) (Icc a b ×ˢ Icc 0 X) →
      AEStronglyMeasurable (G s) (volume.restrict (uIoc 0 X)) := fun s hs G hG => by
    rw [uIoc_of_le hX]
    exact ((slice hG hs).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (isOpen_Ioo.mem_nhds hτ) ?_ ?_
    (hm τ (Ioo_subset_Icc_self hτ) hF') ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using hm s (Ioo_subset_Icc_self hs) hF
  · exact (slice hF (Ioo_subset_Icc_self hτ)).intervalIntegrable_of_Icc hX
  · refine Eventually.of_forall fun x hx s hs => ?_
    rw [uIoc_of_le hX] at hx
    exact hC (s, x) ⟨Ioo_subset_Icc_self hs, Ioc_subset_Icc_self hx⟩
  · refine Eventually.of_forall fun x hx s hs => ?_
    rw [uIoc_of_le hX] at hx
    exact hd s hs x (Ioc_subset_Icc_self hx)

/-- **KC3.** `Z(τ, x)` is the (power of the) moving cut-off, `Zτ` its time derivative; used with `u` at level 0 and `u⁗` at level 4. -/
theorem cut_energy (hX : 0 ≤ X) {w : ℝ → ℝ} {Z Zτ u uτ : ℝ → ℝ → ℝ} (hw : ContinuousOn w (Icc 0 X))
    (hZ : ContinuousOn (fun q : ℝ × ℝ => Z q.1 q.2) (Icc a b ×ˢ Icc 0 X)) (hZτ : ContinuousOn (fun q : ℝ × ℝ => Zτ q.1 q.2) (Icc a b ×ˢ Icc 0 X))
    (hu : ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) (Icc a b ×ˢ Icc 0 X)) (huτ : ContinuousOn (fun q : ℝ × ℝ => uτ q.1 q.2) (Icc a b ×ˢ Icc 0 X))
    (dZ : ∀ τ ∈ Ioo a b, ∀ x ∈ Icc 0 X, HasDerivAt (fun s => Z s x) (Zτ τ x) τ)
    (du : ∀ τ ∈ Ioo a b, ∀ x ∈ Icc 0 X, HasDerivAt (fun s => u s x) (uτ τ x) τ) :
    ContinuousOn (fun τ => ∫ x in (0 : ℝ)..X, w x * Z τ x * u τ x ^ 2) (Icc a b) ∧
      ∀ τ ∈ Ioo a b, HasDerivAt (fun τ => ∫ x in (0 : ℝ)..X, w x * Z τ x * u τ x ^ 2)
        (∫ x in (0 : ℝ)..X, (w x * Zτ τ x * u τ x ^ 2 + 2 * (w x * Z τ x * u τ x * uτ τ x))) τ := by
  have hw' : ContinuousOn (fun q : ℝ × ℝ => w q.2) (Icc a b ×ˢ Icc 0 X) := hw.comp continuousOn_snd fun q hq => hq.2
  have h1 : ContinuousOn (fun q : ℝ × ℝ => (fun τ x => w x * Z τ x * u τ x ^ 2) q.1 q.2) (Icc a b ×ˢ Icc 0 X) :=
    (hw'.mul hZ).mul (hu.pow 2)
  have h2 : ContinuousOn (fun q : ℝ × ℝ => (fun τ x => w x * Zτ τ x * u τ x ^ 2 + 2 * (w x * Z τ x * u τ x * uτ τ x)) q.1 q.2)
      (Icc a b ×ˢ Icc 0 X) :=
    ((hw'.mul hZτ).mul (hu.pow 2)).add (continuousOn_const.mul (((hw'.mul hZ).mul hu).mul huτ))
  refine ⟨param_cont hX h1, fun τ hτ => param_int (F := fun τ x => w x * Z τ x * u τ x ^ 2)
    (F' := fun τ x => w x * Zτ τ x * u τ x ^ 2 + 2 * (w x * Z τ x * u τ x * uτ τ x)) hX h1 h2 (fun s hs x hx => ?_) hτ⟩
  exact (((dZ s hs x hx).const_mul (w x)).mul ((du s hs x hx).pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

end

/-! ### The real flow -/

section Flow

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {p : ℝ}

/-- The right side of (T) is a directional derivative of `ang`. -/
theorem angRHS_eq_fderiv (h : IsCDF I γ) (hs : U1.SymAbout I γ p) {t l : ℝ} (ht : t ∈ I) (c x : ℝ) :
    angRHS (scJ γ p t l) c x = fderiv ℝ (ang γ p) (t, l * x) (l ^ 4, -c * l * x) := by
  have e1 : HasDerivAt (fun σ : ℝ => t + l ^ 4 * σ) (l ^ 4) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (l ^ 4)).const_add t
  have e2 : HasDerivAt (fun σ : ℝ => l + -c * l * σ) (-c * l) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-c * l)).const_add l
  have h1 := (flow_T h hs (tc := fun σ => t + l ^ 4 * σ) (lam := fun σ => l + -c * l * σ) (c := c) (τ := 0) (by simpa using ht)
    (by simpa using e1) (by simpa using e2) x).1
  simp only [mul_zero, add_zero] at h1
  have hd := (ang_smooth h p).differentiableAt' (isOpen_U h.isOpen) (q := (t, l * x)) ⟨ht, trivial⟩
  have hF : HasFDerivAt (ang γ p) (fderiv ℝ (ang γ p) (t, l * x)) ((fun σ : ℝ => (t + l ^ 4 * σ, (l + -c * l * σ) * x)) 0) := by
    simpa using hd.hasFDerivAt
  have h2 := hF.comp_hasDerivAt (0 : ℝ) (e1.prodMk (e2.mul_const x))
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_))
  simp only [scJ, pow_zero, one_mul]
  rfl

variable {S : Set ℝ} {tc lam c : ℝ → ℝ}

/-- `θ(τ, x)` and its `x`-derivatives are jointly continuous along a continuous clock and scale. -/
theorem scJ_joint (h : IsCDF I γ) (ht : ContinuousOn tc S) (htI : ∀ τ ∈ S, tc τ ∈ I) (hl : ContinuousOn lam S) (j : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => scJ γ p (tc q.1) (lam q.1) j q.2) (S ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => (tc q.1, lam q.1 * q.2)) (S ×ˢ (univ : Set ℝ)) :=
    (ht.comp continuousOn_fst fun q hq => hq.1).prodMk ((hl.comp continuousOn_fst fun q hq => hq.1).mul continuousOn_snd)
  have hmap : MapsTo (fun q : ℝ × ℝ => (tc q.1, lam q.1 * q.2)) (S ×ˢ (univ : Set ℝ)) (I ×ˢ univ) := fun q hq => ⟨htI _ hq.1, trivial⟩
  have h2 : ContinuousOn (fun q : ℝ × ℝ => angJ γ p q.1 j q.2) (I ×ˢ univ) := by
    cases j with
    | zero => exact (ang_smooth h p).continuousOn
    | succ j => exact ((dsn_cd h j).comp (contDiffOn_fst.prodMk (inv_smooth h p)) fun _ hq => ⟨hq.1, trivial⟩).continuousOn
  exact ((hl.comp continuousOn_fst fun q hq => hq.1).pow j).mul (h2.comp h1 hmap)

/-- `θ_τ` (the right side of (T)) is jointly continuous. -/
theorem angRHS_joint (h : IsCDF I γ) (hs : U1.SymAbout I γ p) (ht : ContinuousOn tc S) (htI : ∀ τ ∈ S, tc τ ∈ I) (hl : ContinuousOn lam S)
    (hc : ContinuousOn c S) : ContinuousOn (fun q : ℝ × ℝ => angRHS (scJ γ p (tc q.1) (lam q.1)) (c q.1) q.2) (S ×ˢ univ) := by
  have hl' : ContinuousOn (fun q : ℝ × ℝ => lam q.1) (S ×ˢ (univ : Set ℝ)) := hl.comp continuousOn_fst fun q hq => hq.1
  have ht' : ContinuousOn (fun q : ℝ × ℝ => tc q.1) (S ×ˢ (univ : Set ℝ)) := ht.comp continuousOn_fst fun q hq => hq.1
  have hc' : ContinuousOn (fun q : ℝ × ℝ => c q.1) (S ×ˢ (univ : Set ℝ)) := hc.comp continuousOn_fst fun q hq => hq.1
  have h0 : ContinuousOn (fderiv ℝ (ang γ p)) (I ×ˢ univ) :=
    (ang_smooth h p).continuousOn_fderiv_of_isOpen (isOpen_U h.isOpen) (by simp)
  have h1 := h0.comp (f := fun q : ℝ × ℝ => (tc q.1, lam q.1 * q.2)) (s := S ×ˢ univ) (ht'.prodMk (hl'.mul continuousOn_snd))
    fun q hq => ⟨htI _ hq.1, trivial⟩
  refine (h1.clm_apply ((hl'.pow 4).prodMk ((hc'.neg.mul hl').mul continuousOn_snd))).congr fun q hq => ?_
  exact angRHS_eq_fderiv h hs (htI _ hq.1) (c q.1) q.2

end Flow

/-- info: 'CWFlow.Hairclip.P2.cut_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cut_energy
/-- info: 'CWFlow.Hairclip.P2.angRHS_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms angRHS_joint

end CWFlow.Hairclip.P2
