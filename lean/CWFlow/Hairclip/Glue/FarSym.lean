import CWFlow.Hairclip.U1.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Far/energy M1: symmetry facts under `U1.SymAbout`

**STATUS: COMPILED 2026-12-07 (`PROGRESS_LOG.md` §52)**, no errors or warnings; all axiom guards pass.

`SCOPE_FAR_ENERGY.md` §4, module M1 (planned name `FarEnergy/Sym.lean`; placed in `Glue/`). `PROGRESS_LOG.md` §52.

For a curve `c : ℝ → ℂ` with the reflection symmetry `c (θ₀ - θ) = conj (c (θ₀ + θ))` (the time slices of a flow with
`U1.SymAbout I γ θ₀`, and every rescaled slice `(P).curve γ` of a frame point, the centre `ξ` and scale `λ` being real):

* `eq_reflect`, `deriv_reflect`, `deriv2_reflect`: `c = conj ∘ c ∘ (2θ₀ − ·)`, `c′(φ) = −conj c′(2θ₀ − φ)`,
  `c″(φ) = conj c″(2θ₀ − φ)`;
* `curv_reflect`: the SIGNED curvature is even about `θ₀`, `curv c (θ₀ − θ) = curv c (θ₀ + θ)` (conjugation and
  orientation reversal each flip the sign); `norm_reflect`, `norm_deriv_reflect`;
* `curve_symm`: the rescaled slice inherits the reflection;
* `abs_curv_reflect` (the M1 statement of the scope) and `abs_curv_reflect_curve` (its rescaled form);
* `farEnd_real`: at `θend = θ₀ ± π` the point is real and the tangent purely imaginary.

No smoothness is needed: `deriv` of `conj ∘ f` and of `f (a − ·)` are computed unconditionally (`deriv.star`,
`deriv_comp_const_sub`), and the reflection is an identity of functions. Hence `abs_curv_reflect` needs no `IsCDF`
premise; `farEnd_real` uses only `IsCDF.periodic`. Pure bookkeeping, no hypothesis on the trajectory.
-/

open Set Real
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.Glue.FarSym

open CWFlow.Curve CWFlow.Hairclip Step3

/-! ### A reflection-symmetric curve -/

section Curve

variable {c : ℝ → ℂ} {θ₀ : ℝ}

theorem eq_reflect (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) :
    c = fun φ => conj (c (2 * θ₀ - φ)) := by
  funext φ
  have h := hc (θ₀ - φ)
  rw [sub_sub_cancel, show θ₀ + (θ₀ - φ) = 2 * θ₀ - φ by ring] at h
  exact h

/-- `deriv` of `φ ↦ conj (f (a − φ))`, unconditionally. -/
theorem deriv_conj_const_sub (f : ℝ → ℂ) (a φ : ℝ) :
    deriv (fun φ => conj (f (a - φ))) φ = -conj (deriv f (a - φ)) := by
  have h1 : deriv (fun φ => conj (f (a - φ))) φ = conj (deriv (fun φ => f (a - φ)) φ) := by
    simpa only [starRingEnd_apply] using (deriv.star (f := fun φ => f (a - φ)) (x := φ))
  rw [h1, deriv_comp_const_sub, map_neg]

theorem deriv_reflect (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (φ : ℝ) :
    deriv c φ = -conj (deriv c (2 * θ₀ - φ)) :=
  (congrArg (fun f => deriv f φ) (eq_reflect hc)).trans (deriv_conj_const_sub c _ φ)

theorem deriv2_reflect (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (φ : ℝ) :
    deriv (deriv c) φ = conj (deriv (deriv c) (2 * θ₀ - φ)) := by
  have h : deriv c = fun φ => -conj (deriv c (2 * θ₀ - φ)) := funext (deriv_reflect hc)
  calc deriv (deriv c) φ = deriv (fun φ => -conj (deriv c (2 * θ₀ - φ))) φ :=
        congrArg (fun f => deriv f φ) h
    _ = -deriv (fun φ => conj (deriv c (2 * θ₀ - φ))) φ := deriv.fun_neg
    _ = conj (deriv (deriv c) (2 * θ₀ - φ)) := by rw [deriv_conj_const_sub, neg_neg]

theorem inner_reflect (A B : ℂ) : ⟪conj A, Complex.I * -conj B⟫ = ⟪A, Complex.I * B⟫ := by
  simp only [Complex.inner, Complex.conj_conj, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  ring

/-- **The signed curvature is even about `θ₀`.** -/
theorem curv_reflect (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (θ : ℝ) :
    curv c (θ₀ - θ) = curv c (θ₀ + θ) := by
  have e : 2 * θ₀ - (θ₀ - θ) = θ₀ + θ := by ring
  unfold curv
  rw [deriv2_reflect hc, deriv_reflect hc, e, inner_reflect, norm_neg, Complex.norm_conj]

theorem norm_reflect (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (θ : ℝ) :
    ‖c (θ₀ - θ)‖ = ‖c (θ₀ + θ)‖ := by
  rw [hc, Complex.norm_conj]

theorem norm_deriv_reflect (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ))) (θ : ℝ) :
    ‖deriv c (θ₀ - θ)‖ = ‖deriv c (θ₀ + θ)‖ := by
  rw [deriv_reflect hc, show 2 * θ₀ - (θ₀ - θ) = θ₀ + θ by ring, norm_neg, Complex.norm_conj]

theorem deriv_periodic (hper : ∀ θ, c (θ + 2 * π) = c θ) (x : ℝ) :
    deriv c (x + 2 * π) = deriv c x :=
  (deriv_comp_add_const c (2 * π) x).symm.trans
    (congrArg (fun f => deriv f x) (funext hper : (fun x => c (x + 2 * π)) = c))

/-- At the antipode `θ₀ + π` of a symmetric `2π`-periodic curve: real point, purely imaginary tangent. -/
theorem real_antipode (hc : ∀ θ, c (θ₀ - θ) = conj (c (θ₀ + θ)))
    (hper : ∀ θ, c (θ + 2 * π) = c θ) :
    (c (θ₀ + π)).im = 0 ∧ (deriv c (θ₀ + π)).re = 0 := by
  have hshift : θ₀ - π + 2 * π = θ₀ + π := by ring
  refine ⟨?_, ?_⟩
  · have h := hc π
    rw [← hper (θ₀ - π), hshift] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  · have h := deriv_reflect hc (θ₀ + π)
    rw [show 2 * θ₀ - (θ₀ + π) = θ₀ - π by ring, ← deriv_periodic hper (θ₀ - π), hshift] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.conj_re] at h2
    linarith

end Curve

/-! ### The flow and its rescaled slices -/

section Flow

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}

/-- **The rescaled slice inherits the reflection** (any frame point at a time of `I`; `ξ`, `λ` are real). -/
theorem curve_symm (hs : U1.SymAbout I γ θ₀) {P : FramePt} (ht : P.t ∈ I) (θ : ℝ) :
    P.curve γ (θ₀ - θ) = conj (P.curve γ (θ₀ + θ)) := by
  simp only [FramePt.curve, hs P.t ht θ, map_div₀, map_sub, Complex.conj_ofReal]

/-- **M1 (`SCOPE_FAR_ENERGY.md`): curvature and speed of a time slice are symmetric about `θ₀`.** -/
theorem abs_curv_reflect (hs : U1.SymAbout I γ θ₀) {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    |curv (fun θ' => γ (t, θ')) (θ₀ - θ)| = |curv (fun θ' => γ (t, θ')) (θ₀ + θ)| ∧
      ‖deriv (fun θ' => γ (t, θ')) (θ₀ - θ)‖ = ‖deriv (fun θ' => γ (t, θ')) (θ₀ + θ)‖ :=
  ⟨by rw [curv_reflect (c := fun θ' => γ (t, θ')) (hs t ht) θ],
    norm_deriv_reflect (c := fun θ' => γ (t, θ')) (hs t ht) θ⟩

/-- **The rescaled form**: curvature, speed and modulus of `Γ_P` are symmetric about `θ₀`. -/
theorem abs_curv_reflect_curve (hs : U1.SymAbout I γ θ₀) {P : FramePt} (ht : P.t ∈ I) (θ : ℝ) :
    curv (P.curve γ) (θ₀ - θ) = curv (P.curve γ) (θ₀ + θ) ∧
      |curv (P.curve γ) (θ₀ - θ)| = |curv (P.curve γ) (θ₀ + θ)| ∧
      ‖deriv (P.curve γ) (θ₀ - θ)‖ = ‖deriv (P.curve γ) (θ₀ + θ)‖ ∧
      ‖P.curve γ (θ₀ - θ)‖ = ‖P.curve γ (θ₀ + θ)‖ := by
  have hc := curve_symm hs ht
  exact ⟨curv_reflect hc θ, by rw [curv_reflect hc θ], norm_deriv_reflect hc θ, norm_reflect hc θ⟩

/-- **M1 (`SCOPE_FAR_ENERGY.md`): the far end `θend = θ₀ ± π` is real, with purely imaginary tangent.** -/
theorem farEnd_real (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) {t θend : ℝ} (ht : t ∈ I)
    (he : θend = θ₀ + π ∨ θend = θ₀ - π) :
    (γ (t, θend)).im = 0 ∧ (deriv (fun θ' => γ (t, θ')) θend).re = 0 := by
  have hper : ∀ θ, (fun θ' => γ (t, θ')) (θ + 2 * π) = (fun θ' => γ (t, θ')) θ :=
    fun θ => hγ.periodic t θ
  have key := real_antipode (c := fun θ' => γ (t, θ')) (hs t ht) hper
  rcases he with rfl | rfl
  · exact key
  · have h1 : γ (t, θ₀ - π) = γ (t, θ₀ + π) := by
      have h := hγ.periodic t (θ₀ - π)
      rwa [show θ₀ - π + 2 * π = θ₀ + π by ring, eq_comm] at h
    have h2 : deriv (fun θ' => γ (t, θ')) (θ₀ - π) = deriv (fun θ' => γ (t, θ')) (θ₀ + π) := by
      have h := deriv_periodic (c := fun θ' => γ (t, θ')) hper (θ₀ - π)
      rwa [show θ₀ - π + 2 * π = θ₀ + π by ring, eq_comm] at h
    rw [h1, h2]
    exact key

end Flow

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarSym.curv_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_reflect

/-- info: 'CWFlow.Hairclip.Glue.FarSym.curve_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curve_symm

/-- info: 'CWFlow.Hairclip.Glue.FarSym.abs_curv_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_curv_reflect

/-- info: 'CWFlow.Hairclip.Glue.FarSym.abs_curv_reflect_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_curv_reflect_curve

/-- info: 'CWFlow.Hairclip.Glue.FarSym.farEnd_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farEnd_real

end CWFlow.Hairclip.Glue.FarSym
