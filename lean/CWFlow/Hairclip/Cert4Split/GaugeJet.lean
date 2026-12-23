import CWFlow.Curve.Arclength
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Functions of `(t, θ)` with jointly continuous `θ`-derivatives (unit GAUGEL)

`SC n f`: `f` has `n` `θ`-derivatives and all of them are continuous in `(t, θ)`. Nothing is asked in `t`. This is what is needed
up to the initial time, where the inverse function theorem is not available.
-/

open Set Function Real
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve

/-- `n` jointly continuous `θ`-derivatives. -/
def SC : ℕ → (ℝ × ℝ → ℝ) → Prop
  | 0, f => Continuous f
  | n + 1, f => Continuous f ∧ (∀ t θ, DifferentiableAt ℝ (fun x => f (t, x)) θ) ∧ SC n (pθ f)

theorem SC.cont {n : ℕ} {f : ℝ × ℝ → ℝ} (h : SC n f) : Continuous f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem SC.mono {n : ℕ} : ∀ {f : ℝ × ℝ → ℝ}, SC (n + 1) f → SC n f := by
  induction n with
  | zero => exact fun h => h.1
  | succ n ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩

theorem SC.add {n : ℕ} : ∀ {f g : ℝ × ℝ → ℝ}, SC n f → SC n g → SC n (fun q => f q + g q) := by
  induction n with
  | zero => exact fun hf hg => Continuous.add hf hg
  | succ n ih =>
    intro f g hf hg
    refine ⟨hf.1.add hg.1, fun t θ => (hf.2.1 t θ).add (hg.2.1 t θ), ?_⟩
    have e : pθ (fun q => f q + g q) = fun q => pθ f q + pθ g q :=
      funext fun q => ((hf.2.1 q.1 q.2).hasDerivAt.add (hg.2.1 q.1 q.2).hasDerivAt).deriv
    rw [e]
    exact ih hf.2.2 hg.2.2

theorem SC.mul {n : ℕ} : ∀ {f g : ℝ × ℝ → ℝ}, SC n f → SC n g → SC n (fun q => f q * g q) := by
  induction n with
  | zero => exact fun hf hg => Continuous.mul hf hg
  | succ n ih =>
    intro f g hf hg
    refine ⟨hf.1.mul hg.1, fun t θ => (hf.2.1 t θ).mul (hg.2.1 t θ), ?_⟩
    have e : pθ (fun q => f q * g q) = fun q => pθ f q * g q + f q * pθ g q :=
      funext fun q => ((hf.2.1 q.1 q.2).hasDerivAt.mul (hg.2.1 q.1 q.2).hasDerivAt).deriv
    rw [e]
    exact (ih hf.2.2 hg.mono).add (ih hf.mono hg.2.2)

theorem SC.zero (n : ℕ) : SC n (fun _ => 0) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine ⟨continuous_const, fun t θ => differentiableAt_const _, ?_⟩
    have e : pθ (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := funext fun q => deriv_const _ _
    rw [e]; exact ih

theorem SC.cst {c : ℝ → ℝ} (hc : Continuous c) (n : ℕ) : SC n (fun q => c q.1) := by
  cases n with
  | zero => exact hc.comp continuous_fst
  | succ n =>
    refine ⟨hc.comp continuous_fst, fun t θ => (differentiableAt_const (c t) : DifferentiableAt ℝ (fun _ : ℝ => c t) θ), ?_⟩
    have e : pθ (fun q : ℝ × ℝ => c q.1) = fun _ => 0 := funext fun q => deriv_const q.2 (c q.1)
    rw [e]; exact SC.zero n

theorem SC.snd (n : ℕ) : SC n (fun q => q.2) := by
  cases n with
  | zero => exact continuous_snd
  | succ n =>
    refine ⟨continuous_snd, fun t θ => differentiableAt_id, ?_⟩
    have e : pθ (fun q : ℝ × ℝ => q.2) = fun q => (fun _ => (1 : ℝ)) q.1 := funext fun q => deriv_id _
    rw [e]; exact SC.cst continuous_const n

/-- Composition in `θ`. -/
theorem SC.comp {n : ℕ} : ∀ {f p : ℝ × ℝ → ℝ}, SC n f → SC n p → SC n (fun q => f (q.1, p q)) := by
  induction n with
  | zero => exact fun hf hp => Continuous.comp hf (continuous_fst.prodMk hp)
  | succ n ih =>
    intro f p hf hp
    have hd : ∀ t θ, HasDerivAt (fun x => f (t, p (t, x))) (pθ f (t, p (t, θ)) * pθ p (t, θ)) θ := fun t θ =>
      HasDerivAt.comp (h₂ := fun y => f (t, y)) (h := fun x => p (t, x)) θ (hf.2.1 t (p (t, θ))).hasDerivAt (hp.2.1 t θ).hasDerivAt
    refine ⟨hf.1.comp (continuous_fst.prodMk hp.1), fun t θ => (hd t θ).differentiableAt, ?_⟩
    have e : pθ (fun q => f (q.1, p q)) = fun q => pθ f (q.1, p q) * pθ p q := funext fun q => (hd q.1 q.2).deriv
    rw [e]
    exact (ih hf.2.2 hp.mono).mul hp.2.2

/-- Change of the time variable. -/
theorem SC.retime {τ : ℝ → ℝ} (hτ : Continuous τ) {n : ℕ} : ∀ {f : ℝ × ℝ → ℝ}, SC n f → SC n (fun q => f (τ q.1, q.2)) := by
  induction n with
  | zero => exact fun hf => Continuous.comp hf ((hτ.comp continuous_fst).prodMk continuous_snd)
  | succ n ih =>
    intro f hf
    exact ⟨hf.1.comp ((hτ.comp continuous_fst).prodMk continuous_snd), fun t θ => hf.2.1 (τ t) θ, ih hf.2.2⟩

theorem SC.iterate {f : ℝ × ℝ → ℝ} (h : ∀ n, SC n f) (k : ℕ) : ∀ n, SC n (pθ^[k] f) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro n
    rw [iterate_succ_apply']
    exact (ih (n + 1)).2.2

theorem iteratedDeriv_slice (f : ℝ × ℝ → ℝ) (t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => f (t, x)) = fun x => (pθ^[k] f) (t, x) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [iterate_succ_apply']
    rfl

theorem SC.slice {f : ℝ × ℝ → ℝ} (h : ∀ n, SC n f) (t : ℝ) : ContDiff ℝ ∞ (fun x => f (t, x)) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
  rw [iteratedDeriv_slice]
  exact fun x => (SC.iterate h m 1).2.1 t x

theorem SC.jets {f : ℝ × ℝ → ℝ} (h : ∀ n, SC n f) (k : ℕ) :
    Continuous (fun q : ℝ × ℝ => iteratedDeriv k (fun x => f (q.1, x)) q.2) := by
  have e : (fun q : ℝ × ℝ => iteratedDeriv k (fun x => f (q.1, x)) q.2) = pθ^[k] f :=
    funext fun q => congrFun (iteratedDeriv_slice f q.1 k) q.2
  rw [e]
  exact (SC.iterate h k 0).cont

/-! ### The closed strip `[0, T] × ℝ` -/

section Closed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}

theorem uniqueDiffOn_strip (hT : 0 < T) : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ

theorem hasDerivAt_slice_closed {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (θ : ℝ) :
    HasDerivAt (fun x => f (t, x)) (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, θ) (0, 1)) θ := by
  have h1 : HasFDerivWithinAt f (fderivWithin ℝ f (Icc 0 T ×ˢ univ) (t, θ)) (Icc 0 T ×ˢ univ) (t, θ) :=
    (hf.differentiableOn (by simp) (t, θ) ⟨ht, trivial⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun x : ℝ => ((t, x) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) univ θ :=
    ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)).hasDerivWithinAt
  exact (h1.comp_hasDerivWithinAt θ h2 fun x _ => ⟨ht, trivial⟩).hasDerivAt Filter.univ_mem

theorem contDiffOn_pθ_closed (hT : 0 < T) {f : ℝ × ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (pθ f) (Icc 0 T ×ˢ univ) := by
  have h : ContDiffOn ℝ ∞ (fun q => fderivWithin ℝ f (Icc 0 T ×ˢ univ) q ((0, 1) : ℝ × ℝ)) (Icc 0 T ×ˢ univ) :=
    (hf.fderivWithin (uniqueDiffOn_strip hT) (m := ∞) (by simp)).clm_apply contDiffOn_const
  exact h.congr fun q hq => (hasDerivAt_slice_closed hf hq.1 q.2).deriv

/-- Clamping of the time to `[0, T]`. -/
def cl (T t : ℝ) : ℝ := max 0 (min T t)

theorem cl_mem (hT : 0 < T) (t : ℝ) : cl T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩

theorem cl_eq {t : ℝ} (ht : t ∈ Icc 0 T) : cl T t = t := by
  unfold cl; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_cl (T : ℝ) : Continuous (cl T) := continuous_const.max (continuous_const.min continuous_id)

/-- The clamped function. -/
def clp (T : ℝ) (f : ℝ × ℝ → F) (q : ℝ × ℝ) : F := f (cl T q.1, q.2)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem clp_eq (f : ℝ × ℝ → F) {t : ℝ} (ht : t ∈ Icc 0 T) (θ : ℝ) : clp T f (t, θ) = f (t, θ) := by
  unfold clp; simp only [cl_eq ht]

omit [NormedSpace ℝ F] in
theorem continuous_clp (hT : 0 < T) {f : ℝ × ℝ → F} (hf : ContinuousOn f (Icc 0 T ×ˢ univ)) : Continuous (clp T f) :=
  hf.comp_continuous (((continuous_cl T).comp continuous_fst).prodMk continuous_snd) fun q => ⟨cl_mem hT q.1, trivial⟩

theorem SC.clp (hT : 0 < T) (n : ℕ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ) → SC n (clp T f) := by
  induction n with
  | zero => exact fun hf => continuous_clp hT hf.continuousOn
  | succ n ih =>
    intro f hf
    exact ⟨continuous_clp hT hf.continuousOn,
      fun t θ => (hasDerivAt_slice_closed hf (cl_mem hT t) θ).differentiableAt, ih (contDiffOn_pθ_closed hT hf)⟩

end Closed

/-- info: 'CWFlow.Hairclip.Cert4Split.SC.jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SC.jets
/-- info: 'CWFlow.Hairclip.Cert4Split.SC.clp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SC.clp

end CWFlow.Hairclip.Cert4Split
