import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# F3DEF unit 1 (pure Mathlib): even and odd extensions from the half line

Records: `writeup/lean_wp/TAKEOVER/F3DEF/`. For `g : ℝ → ℝ` and a parity flag `p`,
`ext p g x = g x` for `x ≥ 0`, and `g (−x)` (`p = true`, even extension) or `−g (−x)` (`p = false`, odd
extension) for `x < 0`. `ext true g x = g |x|`.

* `hasDerivAt_ext`: the derivative of `ext p g` is `ext (!p) g′` (at `0` this needs `g′(0) = 0` for the even and
  `g(0) = 0` for the odd extension).
* `contDiffOn_ext`: if `g ∈ C^n` on `(−r, r)` and `g^{(k)}(0) = 0` for every `k ≤ n` of the wrong parity
  (odd `k` for `p = true`, even `k` for `p = false`), then `ext p g ∈ C^n` on `(−r, r)`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.F3Def

/-- The even (`p = true`) or odd (`p = false`) extension of `g` from `[0, ∞)`. -/
def ext (p : Bool) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g x else if p then g (-x) else -g (-x)

theorem ext_true_eq (g : ℝ → ℝ) : ext true g = fun x => g |x| := by
  funext x
  by_cases h : 0 ≤ x
  · simp [ext, h, abs_of_nonneg h]
  · simp [ext, h, abs_of_neg (lt_of_not_ge h)]

theorem ext_of_nonneg (p : Bool) (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : ext p g x = g x := by
  simp [ext, hx]

/-- On `(−∞, 0]` the extension is the reflected formula (at `0` for the odd one this needs `g 0 = 0`). -/
theorem ext_eq_left (p : Bool) (g : ℝ → ℝ) (h0 : p = false → g 0 = 0) {x : ℝ} (hx : x ≤ 0) :
    ext p g x = if p then g (-x) else -g (-x) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst h
    cases p
    · simp [ext, h0 rfl]
    · simp [ext]
  · simp [ext, not_le.2 h]

/-- The derivative of the reflected formula. -/
theorem hasDerivAt_refl (p : Bool) {g g' : ℝ → ℝ} {x : ℝ} (hg : HasDerivAt g (g' (-x)) (-x)) :
    HasDerivAt (fun y => if p then g (-y) else -g (-y)) (if p then -g' (-x) else g' (-x)) x := by
  have h1 : HasDerivAt (fun y => g (-y)) (-g' (-x)) x := by
    have := hg.comp x (hasDerivAt_neg x)
    simpa [Function.comp_def, mul_comm] using this
  cases p
  · simp only [Bool.false_eq_true, if_false]
    have h2 := h1.neg
    rw [neg_neg] at h2
    exact h2
  · simpa using h1

theorem hasDerivAt_ext {p : Bool} {g g' : ℝ → ℝ} {r x : ℝ} (hx : x ∈ Ioo (-r) r)
    (hg : ∀ y ∈ Ioo (-r) r, HasDerivAt g (g' y) y)
    (h1 : p = true → g' 0 = 0) (h0 : p = false → g 0 = 0) :
    HasDerivAt (ext p g) (ext (!p) g' x) x := by
  have hnx : -x ∈ Ioo (-r) r := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rcases lt_trichotomy x 0 with h | h | h
  · -- `x < 0`: the reflected formula
    have hd := hasDerivAt_refl p (hg (-x) hnx)
    have hv : ext (!p) g' x = if p then -g' (-x) else g' (-x) := by
      cases p <;> simp [ext, not_le.2 h]
    rw [hv]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    cases p <;> simp [ext, not_le.2 (show y < 0 from hy)]
  · -- `x = 0`: glue the two one-sided derivatives
    subst h
    have hv : ext (!p) g' 0 = g' 0 := by simp [ext]
    rw [hv]
    have hr : (0 : ℝ) ∈ Ioo (-r) r := hx
    have B : HasDerivWithinAt (ext p g) (g' 0) (Ici 0) 0 :=
      (hg 0 hr).hasDerivWithinAt.congr (fun y hy => ext_of_nonneg p g (mem_Ici.1 hy))
        (ext_of_nonneg p g le_rfl)
    have hd := hasDerivAt_refl p (g' := g') (x := 0) (by simpa using hg 0 hr)
    have e : (if p then -g' (-0) else g' (-0)) = g' 0 := by
      cases p
      · simp
      · simp [h1 rfl]
    rw [e] at hd
    have A : HasDerivWithinAt (ext p g) (g' 0) (Iic 0) 0 :=
      hd.hasDerivWithinAt.congr (fun y hy => ext_eq_left p g h0 (mem_Iic.1 hy))
        (ext_eq_left p g h0 le_rfl)
    have := A.union B
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt univ_mem
  · -- `x > 0`: `g` itself
    have hv : ext (!p) g' x = g' x := ext_of_nonneg _ _ h.le
    rw [hv]
    refine (hg x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using ext_of_nonneg p g (le_of_lt hy)

theorem continuousOn_ext {p : Bool} {g : ℝ → ℝ} {r : ℝ} (hg : ContinuousOn g (Ioo (-r) r))
    (h0 : p = false → g 0 = 0) : ContinuousOn (ext p g) (Ioo (-r) r) := by
  intro x hx
  have hO : IsOpen (Ioo (-r) r) := isOpen_Ioo
  have hgc : ∀ y ∈ Ioo (-r) r, ContinuousAt g y := fun y hy => (hg y hy).continuousAt (hO.mem_nhds hy)
  have hnx : -x ∈ Ioo (-r) r := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hrefl : ContinuousAt (fun y => if p then g (-y) else -g (-y)) x := by
    have h1 : ContinuousAt (fun y => g (-y)) x := (hgc (-x) hnx).comp continuousAt_neg
    cases p
    · simp only [Bool.false_eq_true, if_false]
      exact h1.neg
    · simpa using h1
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy x 0 with h | h | h
  · refine hrefl.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    cases p <;> simp [ext, not_le.2 (show y < 0 from hy)]
  · subst h
    have B : ContinuousWithinAt (ext p g) (Ici 0) 0 :=
      (hgc 0 hx).continuousWithinAt.congr (fun y hy => ext_of_nonneg p g (mem_Ici.1 hy))
        (ext_of_nonneg p g le_rfl)
    have A : ContinuousWithinAt (ext p g) (Iic 0) 0 :=
      hrefl.continuousWithinAt.congr (fun y hy => ext_eq_left p g h0 (mem_Iic.1 hy))
        (ext_eq_left p g h0 le_rfl)
    have := A.union B
    rw [Iic_union_Ici, continuousWithinAt_univ] at this
    exact this
  · refine (hgc x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using ext_of_nonneg p g (le_of_lt hy)

/-- **`C^n` of the extension.** The vanishing condition: `g^{(k)}(0) = 0` for `k ≤ n` with `Even k ↔ p = false`. -/
theorem contDiffOn_ext {r : ℝ} : ∀ (n : ℕ) (p : Bool) (g : ℝ → ℝ), ContDiffOn ℝ n g (Ioo (-r) r) →
    (∀ k ≤ n, (Even k ↔ p = false) → iteratedDeriv k g 0 = 0) → ContDiffOn ℝ n (ext p g) (Ioo (-r) r)
  | 0, p, g, hg, hv => by
    simp only [Nat.cast_zero] at hg ⊢
    rw [contDiffOn_zero] at hg ⊢
    exact continuousOn_ext hg fun hp => by simpa using hv 0 le_rfl (by simp [hp])
  | n + 1, p, g, hg, hv => by
    have hO : IsOpen (Ioo (-r) r) := isOpen_Ioo
    have hgd : ∀ y ∈ Ioo (-r) r, HasDerivAt g (deriv g y) y := fun y hy =>
      ((hg.differentiableOn (by simp) y hy).differentiableAt (hO.mem_nhds hy)).hasDerivAt
    have h1 : p = true → deriv g 0 = 0 := fun hp => by
      simpa using hv 1 (by omega) (by simp [hp])
    have h0 : p = false → g 0 = 0 := fun hp => by
      simpa using hv 0 (by omega) (by simp [hp])
    have hder : ∀ y ∈ Ioo (-r) r, HasDerivAt (ext p g) (ext (!p) (deriv g) y) y :=
      fun y hy => hasDerivAt_ext hy hgd h1 h0
    have hgn : ContDiffOn ℝ n (deriv g) (Ioo (-r) r) :=
      hg.deriv_of_isOpen hO (by push_cast; exact le_rfl)
    have hvn : ∀ k ≤ n, (Even k ↔ (!p) = false) → iteratedDeriv k (deriv g) 0 = 0 := by
      intro k hk hpar
      rw [← iteratedDeriv_succ']
      refine hv (k + 1) (by omega) ?_
      rw [Nat.even_add_one]
      cases p <;> simp_all
    have ih := contDiffOn_ext n (!p) (deriv g) hgn hvn
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hO]
    refine ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ih.congr fun y hy => (hder y hy).deriv

end CWFlow.Hairclip.F3Def
