import CWFlow.Hairclip.E02S.Gard2
import CWFlow.Hairclip.ModM.NlPairPsiReg

/-!
# F3Ex 2: the weighted adjoint operator `u₃ = ρ⁻¹ Lᵀ(ρ f) − λ f`

With `P₁, …, P₄ = φ′, …, φ⁗` and `d_j = (d/dx − P₁)^j f` one has `(ρf)^{(j)} = ρ d_j` (`rho_j0`–`rho_j3`), and
`ρ⁻¹ Lᵀ(ρ f) = −d₄ − k² d₂ + (km + q/4) d₁ + ½ f` (`Lᵀ` the formal adjoint of `L`, `GraphOp.Lop`, in `dx`; the profile equations are
used). `uOp S λ f` is this function minus `λ f`: an explicit polynomial in the jets of `f`, `φ` and `k, m, q`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.F3Ex

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6

/-! ### The weighted jets -/

/-- `d₁`. -/
def d1 (P1 f0 f1 : ℝ) : ℝ := f1 - P1 * f0
/-- `d₂`. -/
def d2 (P1 P2 f0 f1 f2 : ℝ) : ℝ := f2 - 2 * P1 * f1 + (P1 ^ 2 - P2) * f0
/-- `d₃`. -/
def d3 (P1 P2 P3 f0 f1 f2 f3 : ℝ) : ℝ :=
  f3 - 3 * P1 * f2 + 3 * (P1 ^ 2 - P2) * f1 + (-P1 ^ 3 + 3 * P1 * P2 - P3) * f0
/-- `d₄`. -/
def d4 (P1 P2 P3 P4 f0 f1 f2 f3 f4 : ℝ) : ℝ :=
  f4 - 4 * P1 * f3 + 6 * (P1 ^ 2 - P2) * f2 + 4 * (-P1 ^ 3 + 3 * P1 * P2 - P3) * f1
    + (P1 ^ 4 - 6 * P1 ^ 2 * P2 + 3 * P2 ^ 2 + 4 * P1 * P3 - P4) * f0

/-- `−d₄ − k² d₂ + (km + q/4) d₁ + (½ − λ) f` at a jet. -/
def uJet (lam k m q P1 P2 P3 P4 f0 f1 f2 f3 f4 : ℝ) : ℝ :=
  -d4 P1 P2 P3 P4 f0 f1 f2 f3 f4 - k ^ 2 * d2 P1 P2 f0 f1 f2 + (k * m + q / 4) * d1 P1 f0 f1 + (1 / 2 - lam) * f0

/-- **`uOp S λ f = ρ⁻¹ Lᵀ(ρ f) − λ f`**, as an explicit function (jets by `iteratedDeriv`). -/
def uOp (S : Shrinker) (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  uJet lam (S.k x) (S.m x) (S.q x) (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x)
    (f x) (deriv f x) (iteratedDeriv 2 f x) (iteratedDeriv 3 f x) (iteratedDeriv 4 f x)

theorem uJet_sub (lam k m q P1 P2 P3 P4 f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : ℝ) :
    uJet lam k m q P1 P2 P3 P4 (f0 - g0) (f1 - g1) (f2 - g2) (f3 - g3) (f4 - g4)
      = uJet lam k m q P1 P2 P3 P4 f0 f1 f2 f3 f4 - uJet lam k m q P1 P2 P3 P4 g0 g1 g2 g3 g4 := by
  unfold uJet d4 d2 d1; ring

theorem uJet_smul (lam k m q P1 P2 P3 P4 c f0 f1 f2 f3 f4 : ℝ) :
    uJet lam k m q P1 P2 P3 P4 (c * f0) (c * f1) (c * f2) (c * f3) (c * f4)
      = c * uJet lam k m q P1 P2 P3 P4 f0 f1 f2 f3 f4 := by
  unfold uJet d4 d2 d1; ring

theorem uOp_congr {S : Shrinker} {lam : ℝ} {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    uOp S lam f x = uOp S lam g x := by
  unfold uOp
  rw [h.eq_of_nhds, h.deriv_eq, h.iteratedDeriv_eq 2, h.iteratedDeriv_eq 3, h.iteratedDeriv_eq 4]

/-! ### `(ρf)^{(j)} = ρ d_j` -/

theorem hasDerivAt_P1 (x : ℝ) : HasDerivAt dphi (dphi2 x) x :=
  ((contDiff_dphi.differentiable (by norm_num)) x).hasDerivAt

theorem hasDerivAt_P2 (x : ℝ) : HasDerivAt dphi2 (iteratedDeriv 2 dphi x) x :=
  (rho_wJet4 (x - 1) (x + 1)).p2.d x ⟨by linarith, by linarith⟩

theorem hasDerivAt_P3 (x : ℝ) : HasDerivAt (iteratedDeriv 2 dphi) (iteratedDeriv 3 dphi x) x :=
  (rho_wJet4 (x - 1) (x + 1)).p3.d x ⟨by linarith, by linarith⟩

section jets
variable {f0 f1 f2 f3 : ℝ → ℝ} {f4' : ℝ} {x : ℝ}

theorem rho_j0 (h0 : HasDerivAt f0 (f1 x) x) :
    HasDerivAt (fun y => rho y * f0 y) (rho x * d1 (dphi x) (f0 x) (f1 x)) x :=
  ((EI.hasDerivAt_rho x).mul h0).congr_deriv (by unfold d1; ring)

theorem rho_j1 (h0 : HasDerivAt f0 (f1 x) x) (h1 : HasDerivAt f1 (f2 x) x) :
    HasDerivAt (fun y => rho y * d1 (dphi y) (f0 y) (f1 y)) (rho x * d2 (dphi x) (dphi2 x) (f0 x) (f1 x) (f2 x)) x := by
  have h := (EI.hasDerivAt_rho x).mul (h1.sub ((hasDerivAt_P1 x).mul h0))
  refine h.congr_deriv ?_
  simp only [d2, Pi.mul_apply, Pi.sub_apply]; ring

theorem rho_j2 (h0 : HasDerivAt f0 (f1 x) x) (h1 : HasDerivAt f1 (f2 x) x) (h2 : HasDerivAt f2 (f3 x) x) :
    HasDerivAt (fun y => rho y * d2 (dphi y) (dphi2 y) (f0 y) (f1 y) (f2 y))
      (rho x * d3 (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (f0 x) (f1 x) (f2 x) (f3 x)) x := by
  have p1 := hasDerivAt_P1 x; have p2 := hasDerivAt_P2 x
  have h := (EI.hasDerivAt_rho x).mul ((h2.sub ((p1.const_mul 2).mul h1)).add (((p1.pow 2).sub p2).mul h0))
  refine h.congr_deriv ?_
  simp only [d3, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]; push_cast; ring

theorem rho_j3 (h0 : HasDerivAt f0 (f1 x) x) (h1 : HasDerivAt f1 (f2 x) x) (h2 : HasDerivAt f2 (f3 x) x)
    (h3 : HasDerivAt f3 f4' x) :
    HasDerivAt (fun y => rho y * d3 (dphi y) (dphi2 y) (iteratedDeriv 2 dphi y) (f0 y) (f1 y) (f2 y) (f3 y))
      (rho x * d4 (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x) (f0 x) (f1 x) (f2 x) (f3 x)
        f4') x := by
  have p1 := hasDerivAt_P1 x; have p2 := hasDerivAt_P2 x; have p3 := hasDerivAt_P3 x
  have h := (EI.hasDerivAt_rho x).mul (((h3.sub ((p1.const_mul 3).mul h2)).add
    ((((p1.pow 2).sub p2).const_mul 3).mul h1)).add
    ((((p1.pow 3).neg.add ((p1.const_mul 3).mul p2)).sub p3).mul h0))
  refine h.congr_deriv ?_
  simp only [d4, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.neg_apply]; push_cast; ring

end jets

end CWFlow.Hairclip.F3Ex

/-- info: 'CWFlow.Hairclip.F3Ex.rho_j3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.rho_j3
