import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# SDDEF unit Glue (pure Mathlib): `C^n` of a function glued at a point with matching `n`-jets

Records: `s1spec/writeup/lean_wp/TAKEOVER/SDDEF/`.
`glue c g h x = g x` for `x ≤ c` and `h x` for `x > c`. If `g ∈ C^n(ℝ)`, `h ∈ C^n` on `(a, ∞)` with `a < c`, and
`g^{(k)}(c) = h^{(k)}(c)` for `k ≤ n`, then `glue c g h ∈ C^n(ℝ)` (`contDiff_glue`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.SDDef

/-- `g` on `(−∞, c]`, `h` on `(c, ∞)`. -/
def glue (c : ℝ) (g h : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ c then g x else h x

variable {a c : ℝ} {g h : ℝ → ℝ}

theorem glue_of_le {x : ℝ} (hx : x ≤ c) : glue c g h x = g x := if_pos hx

theorem glue_of_gt {x : ℝ} (hx : c < x) : glue c g h x = h x := if_neg (not_le.2 hx)

theorem glue_of_ge (h0 : g c = h c) {x : ℝ} (hx : c ≤ x) : glue c g h x = h x := by
  rcases eq_or_lt_of_le hx with rfl | h'
  · simp [glue, h0]
  · exact glue_of_gt h'

theorem hasDerivAt_glue {g' h' : ℝ → ℝ} (hac : a < c) (h0 : g c = h c) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hh : ∀ x ∈ Ioi a, HasDerivAt h (h' x) x) (h1 : g' c = h' c) (x : ℝ) :
    HasDerivAt (glue c g h) (glue c g' h' x) x := by
  rcases lt_trichotomy x c with hx | hx | hx
  · rw [glue_of_le hx.le]
    refine (hg x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using glue_of_le (le_of_lt hy)
  · subst hx
    rw [glue_of_le le_rfl]
    have A : HasDerivWithinAt (glue x g h) (g' x) (Iic x) x :=
      (hg x).hasDerivWithinAt.congr (fun y hy => glue_of_le (mem_Iic.1 hy)) (glue_of_le le_rfl)
    have B : HasDerivWithinAt (glue x g h) (g' x) (Ici x) x := by
      rw [h1]
      exact (hh x hac).hasDerivWithinAt.congr (fun y hy => glue_of_ge h0 (mem_Ici.1 hy)) (glue_of_ge h0 le_rfl)
    have := A.union B
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt univ_mem
  · rw [glue_of_gt hx]
    refine (hh x (lt_trans hac hx)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using glue_of_gt hy

theorem continuous_glue (hac : a < c) (h0 : g c = h c) (hg : Continuous g) (hh : ContinuousOn h (Ioi a)) :
    Continuous (glue c g h) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hhc : ∀ y ∈ Ioi a, ContinuousAt h y := fun y hy => (hh y hy).continuousAt (isOpen_Ioi.mem_nhds hy)
  rcases lt_trichotomy x c with hx | hx | hx
  · refine hg.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy using (glue_of_le (le_of_lt hy)).symm
  · subst hx
    have A : ContinuousWithinAt (glue x g h) (Iic x) x :=
      hg.continuousAt.continuousWithinAt.congr (fun y hy => glue_of_le (mem_Iic.1 hy)) (glue_of_le le_rfl)
    have B : ContinuousWithinAt (glue x g h) (Ici x) x :=
      (hhc x hac).continuousWithinAt.congr (fun y hy => glue_of_ge h0 (mem_Ici.1 hy)) (glue_of_ge h0 le_rfl)
    have := A.union B
    rw [Iic_union_Ici, continuousWithinAt_univ] at this
    exact this
  · refine (hhc x (lt_trans hac hx)).congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy using (glue_of_gt hy).symm

/-- **`C^n` gluing with matching jets.** -/
theorem contDiff_glue (hac : a < c) : ∀ (n : ℕ) (g h : ℝ → ℝ), ContDiff ℝ n g → ContDiffOn ℝ n h (Ioi a) →
    (∀ k ≤ n, iteratedDeriv k g c = iteratedDeriv k h c) → ContDiff ℝ n (glue c g h)
  | 0, g, h, hg, hh, hj => by
    simp only [Nat.cast_zero] at hg hh ⊢
    rw [contDiff_zero] at hg ⊢
    rw [contDiffOn_zero] at hh
    exact continuous_glue hac (by simpa using hj 0 le_rfl) hg hh
  | n + 1, g, h, hg, hh, hj => by
    have hO : IsOpen (Ioi a) := isOpen_Ioi
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast] at hg
    have hg' := contDiff_succ_iff_deriv.1 hg
    have hgd : ∀ x, HasDerivAt g (deriv g x) x := fun x => (hg'.1 x).hasDerivAt
    have hhd : ∀ x ∈ Ioi a, HasDerivAt h (deriv h x) x := fun x hx =>
      ((hh.differentiableOn (by simp) x hx).differentiableAt (hO.mem_nhds hx)).hasDerivAt
    have hder := hasDerivAt_glue hac (by simpa using hj 0 (by omega)) hgd hhd (by simpa using hj 1 (by omega))
    have hhn : ContDiffOn ℝ n (deriv h) (Ioi a) := hh.deriv_of_isOpen hO (by push_cast; exact le_rfl)
    have hjn : ∀ k ≤ n, iteratedDeriv k (deriv g) c = iteratedDeriv k (deriv h) c := by
      intro k hk
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
      exact hj (k + 1) (by omega)
    have ih := contDiff_glue hac n (deriv g) (deriv h) hg'.2.2 hhn hjn
    have hD : deriv (glue c g h) = glue c (deriv g) (deriv h) := funext fun x => (hder x).deriv
    rw [hcast, contDiff_succ_iff_deriv]
    exact ⟨fun x => (hder x).differentiableAt, by simp, hD ▸ ih⟩

/-- info: 'CWFlow.Hairclip.SDDef.contDiff_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contDiff_glue

end CWFlow.Hairclip.SDDef
