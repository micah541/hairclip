import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Z0 / (A1): frame change for one graph piece, calculus core (Mathlib only)

Unit Z0P (`TAKEOVER/Z0P/`). A curve piece is the graph of `G` over `S` (within-derivatives) and, through
`X(y) = A + λ(c y − s G(y))`, the graph of `g` with `g(X y) = B + λ(s y + c G y)`, `c² + s² = 1`
(the two frames are rotations; `λ = L_c/L_m`). With `u = g′∘X`, `D = c + s u`:

* `G′ D = c u − s`, `(c − s G′) D = 1`, `X′ = λ(c − s G′)`;
* `G″ D³ = λ g″(X)`;
* `G‴ D⁵ = λ² (g‴(X) D − 3 s g″(X)²)`.

Review derivation: `R_ZS/REVIEW_ZS.md` §1.2.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.FC

/-! ### Derivatives of a `C³` function within a set and of a two-sided `C³` function -/

theorem iDW_two (G : ℝ → ℝ) (S : Set ℝ) :
    iteratedDerivWithin 2 G S = derivWithin (derivWithin G S) S := by
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]

theorem iDW_three (G : ℝ → ℝ) (S : Set ℝ) :
    iteratedDerivWithin 3 G S = derivWithin (iteratedDerivWithin 2 G S) S := by
  rw [iteratedDerivWithin_succ]

theorem iD_two (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

theorem iD_three (g : ℝ → ℝ) : iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) := by
  rw [iteratedDeriv_succ]

theorem within_derivs {G : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (hG : ContDiffOn ℝ 3 G S) :
    (∀ y ∈ S, HasDerivWithinAt G (derivWithin G S y) S y) ∧
    (∀ y ∈ S, HasDerivWithinAt (derivWithin G S) (iteratedDerivWithin 2 G S y) S y) ∧
    (∀ y ∈ S, HasDerivWithinAt (iteratedDerivWithin 2 G S) (iteratedDerivWithin 3 G S y) S y) := by
  have h1 : ContDiffOn ℝ 2 (derivWithin G S) S := hG.derivWithin hS (by norm_num)
  have h2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 G S) S := by
    rw [iDW_two]; exact h1.derivWithin hS (by norm_num)
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((hG.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  · rw [iDW_two]; exact ((h1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  · rw [iDW_three]; exact ((h2.differentiableOn (by norm_num)) y hy).hasDerivWithinAt

theorem at_derivs {g : ℝ → ℝ} {z : ℝ} (h : ContDiffAt ℝ 3 g z) :
    HasDerivAt g (deriv g z) z ∧ HasDerivAt (deriv g) (iteratedDeriv 2 g z) z ∧
    HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g z) z ∧ ContinuousAt (iteratedDeriv 3 g) z := by
  have h1 : ContDiffAt ℝ 2 (deriv g) z := h.derivWithin (by norm_num)
  have h2 : ContDiffAt ℝ 1 (iteratedDeriv 2 g) z := by rw [iD_two]; exact h1.derivWithin (by norm_num)
  have h3 : ContDiffAt ℝ 0 (iteratedDeriv 3 g) z := by rw [iD_three]; exact h2.derivWithin (by norm_num)
  refine ⟨(h.differentiableAt (by norm_num)).hasDerivAt, ?_, ?_, h3.continuousAt⟩
  · rw [iD_two]; exact (h1.differentiableAt (by norm_num)).hasDerivAt
  · rw [iD_three]; exact (h2.differentiableAt (by norm_num)).hasDerivAt

/-! ### The jet identities -/

/-- **Frame-change jets.** -/
theorem frame_jets {S : Set ℝ} {G X g : ℝ → ℝ} {A B c s lam : ℝ}
    (hS : UniqueDiffOn ℝ S) (hG : ContDiffOn ℝ 3 G S) (hg : ∀ y ∈ S, ContDiffAt ℝ 3 g (X y))
    (hX : ∀ y ∈ S, X y = A + lam * (c * y - s * G y))
    (hgX : ∀ y ∈ S, g (X y) = B + lam * (s * y + c * G y))
    (hcs : c ^ 2 + s ^ 2 = 1) (hlam : lam ≠ 0) :
    ∀ x ∈ S,
      HasDerivWithinAt X (lam * (c - s * derivWithin G S x)) S x ∧
      derivWithin G S x * (c + s * deriv g (X x)) = c * deriv g (X x) - s ∧
      (c - s * derivWithin G S x) * (c + s * deriv g (X x)) = 1 ∧
      iteratedDerivWithin 2 G S x * (c + s * deriv g (X x)) ^ 3 = lam * iteratedDeriv 2 g (X x) ∧
      iteratedDerivWithin 3 G S x * (c + s * deriv g (X x)) ^ 5 =
        lam ^ 2 * (iteratedDeriv 3 g (X x) * (c + s * deriv g (X x)) - 3 * s * iteratedDeriv 2 g (X x) ^ 2) := by
  obtain ⟨hG1, hG2, hG3⟩ := within_derivs hS hG
  set g1 := derivWithin G S
  set g2 := iteratedDerivWithin 2 G S
  set g3 := iteratedDerivWithin 3 G S
  -- step a: derivative of X
  have hXd : ∀ y ∈ S, HasDerivWithinAt X (lam * (c - s * g1 y)) S y := by
    intro y hy
    have h0 : HasDerivWithinAt (fun z => A + lam * (c * z - s * G z)) (lam * (c * 1 - s * g1 y)) S y :=
      ((((hasDerivWithinAt_id y S).const_mul c).sub ((hG1 y hy).const_mul s)).const_mul lam).const_add A
    have h1 := h0.congr_of_mem hX hy
    simpa using h1
  -- step b: first identity, on all of S
  have hid1 : ∀ y ∈ S, g1 y * (c + s * deriv g (X y)) = c * deriv g (X y) - s := by
    intro y hy
    have ha : HasDerivWithinAt (g ∘ X) (deriv g (X y) * (lam * (c - s * g1 y))) S y :=
      (at_derivs (hg y hy)).1.comp_hasDerivWithinAt y (hXd y hy)
    have hb0 : HasDerivWithinAt (fun z => B + lam * (s * z + c * G z)) (lam * (s * 1 + c * g1 y)) S y :=
      ((((hasDerivWithinAt_id y S).const_mul s).add ((hG1 y hy).const_mul c)).const_mul lam).const_add B
    have hb : HasDerivWithinAt (g ∘ X) (lam * (s * 1 + c * g1 y)) S y :=
      hb0.congr_of_mem (fun z hz => by simp [hgX z hz]) hy
    have e := (hS y hy).eq_deriv S ha hb
    have h' : lam * (g1 y * (c + s * deriv g (X y)) - (c * deriv g (X y) - s)) = 0 := by
      linear_combination -e
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hlam)
  have he : ∀ y ∈ S, (c - s * g1 y) * (c + s * deriv g (X y)) = 1 := by
    intro y hy; linear_combination (-s) * hid1 y hy + hcs
  -- step c: second identity, on all of S
  have hid2 : ∀ y ∈ S, g2 y * (c + s * deriv g (X y)) ^ 3 = lam * iteratedDeriv 2 g (X y) := by
    intro y hy
    obtain ⟨-, hd2, -, -⟩ := at_derivs (hg y hy)
    have hu : HasDerivWithinAt (deriv g ∘ X) (iteratedDeriv 2 g (X y) * (lam * (c - s * g1 y))) S y :=
      hd2.comp_hasDerivWithinAt y (hXd y hy)
    have hL : HasDerivWithinAt (fun z => g1 z * (c + s * (deriv g ∘ X) z))
        (g2 y * (c + s * (deriv g ∘ X) y) + g1 y * (s * (iteratedDeriv 2 g (X y) * (lam * (c - s * g1 y)))))
        S y := (hG2 y hy).mul ((hu.const_mul s).const_add c)
    have hR0 : HasDerivWithinAt (fun z => c * (deriv g ∘ X) z - s)
        (c * (iteratedDeriv 2 g (X y) * (lam * (c - s * g1 y)))) S y := (hu.const_mul c).sub_const s
    have hR : HasDerivWithinAt (fun z => g1 z * (c + s * (deriv g ∘ X) z))
        (c * (iteratedDeriv 2 g (X y) * (lam * (c - s * g1 y)))) S y :=
      hR0.congr_of_mem (fun z hz => by simpa using hid1 z hz) hy
    have e := (hS y hy).eq_deriv S hL hR
    simp only [Function.comp] at e
    linear_combination (c + s * deriv g (X y)) ^ 2 * e +
      iteratedDeriv 2 g (X y) * lam * ((c - s * g1 y) * (c + s * deriv g (X y)) + 1) * he y hy
  -- step d: third identity at x
  intro x hx
  refine ⟨hXd x hx, hid1 x hx, he x hx, hid2 x hx, ?_⟩
  obtain ⟨-, hd2, hd3, -⟩ := at_derivs (hg x hx)
  have hu : HasDerivWithinAt (deriv g ∘ X) (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x))) S x :=
    hd2.comp_hasDerivWithinAt x (hXd x hx)
  have hv : HasDerivWithinAt (iteratedDeriv 2 g ∘ X) (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x))) S x :=
    hd3.comp_hasDerivWithinAt x (hXd x hx)
  have hDd : HasDerivWithinAt (fun z => c + s * (deriv g ∘ X) z)
      (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x)))) S x := (hu.const_mul s).const_add c
  have hL : HasDerivWithinAt (fun z => g2 z * ((c + s * (deriv g ∘ X) z) * (c + s * (deriv g ∘ X) z) *
        (c + s * (deriv g ∘ X) z)))
      (g3 x * ((c + s * (deriv g ∘ X) x) * (c + s * (deriv g ∘ X) x) * (c + s * (deriv g ∘ X) x)) +
        g2 x * ((s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x))) * (c + s * (deriv g ∘ X) x) +
          (c + s * (deriv g ∘ X) x) * (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x))))) *
            (c + s * (deriv g ∘ X) x) +
          (c + s * (deriv g ∘ X) x) * (c + s * (deriv g ∘ X) x) *
            (s * (iteratedDeriv 2 g (X x) * (lam * (c - s * g1 x)))))) S x :=
    (hG3 x hx).mul ((hDd.mul hDd).mul hDd)
  have hR0 : HasDerivWithinAt (fun z => lam * (iteratedDeriv 2 g ∘ X) z)
      (lam * (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x)))) S x := hv.const_mul lam
  have hR : HasDerivWithinAt (fun z => g2 z * ((c + s * (deriv g ∘ X) z) * (c + s * (deriv g ∘ X) z) *
        (c + s * (deriv g ∘ X) z)))
      (lam * (iteratedDeriv 3 g (X x) * (lam * (c - s * g1 x)))) S x :=
    hR0.congr_of_mem (fun z hz => by
      simp only [Function.comp]; rw [← hid2 z hz]; ring) hx
  have e := (hS x hx).eq_deriv S hL hR
  simp only [Function.comp] at e
  linear_combination (c + s * deriv g (X x)) ^ 2 * e +
    (lam ^ 2 * iteratedDeriv 3 g (X x) * (c + s * deriv g (X x)) -
      3 * s * lam * iteratedDeriv 2 g (X x) * g2 x * (c + s * deriv g (X x)) ^ 3) * he x hx -
    3 * s * lam * iteratedDeriv 2 g (X x) * hid2 x hx

end CWFlow.Hairclip.Zone3V2.FC
