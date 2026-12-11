import CWFlow.Hairclip.LemmaU.WJ.WeightJets
import CWFlow.Hairclip.LemmaU.Weight

/-!
# Lemma U, unit M1 (part 3): monotonicity of `W`, the log-derivative of `Dφ`, the `τ`-derivative of `Ψ_ρ`

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`.

* `WU_monotoneOn`, `WU_antitoneOn`: `W` is nondecreasing on `(−∞, ℓ₁/2]` and nonincreasing on `[ℓ₁/2, ∞)`
  (`LU:93`, "increasing for `σ ≤ ½ℓ₁`", symmetric about `½ℓ₁`). Proof: with `x = e^{4σ}`,
  `Q(σ) = c/x + 1 + c(16/81)x`, `Q(a) − Q(b) = (x_b − x_a)(c − c(16/81)x_a x_b)/(x_a x_b) ≥ 0` for
  `x_a ≤ x_b`, `x_a x_b ≤ e^{4ℓ₁} = 81/16`; the other side by `WU_symm`.
* `hasDerivAt_DUphiU`: `(Dφ)′ = Dφ(−4θ − K_b e^{−s})`, `θ = g e^{−4s}/D` (`LU:94`, `LU:130`).
* `hasDerivAt_PsiU_tau`: if `λ′(τ) = −c λ(τ)` (`d ln λ/dτ = −c`) then
  `∂_τ Ψ_ρ(s, τ) = −c · η²(s) · ∂_s[χ²(s + ln λ) W(s − s_ρ)] · D(s) φ(s)` (`LU:121`: `∂_τ[χ²W] = −c ∂_s[χ²W]`,
  `η, D, φ` independent of `τ`). The `∂_s` is the classical derivative at fixed `τ`; `χ² W` is `C²` in `s`.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.WJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-! ### `W` is unimodal -/

theorem WU_monotoneOn : MonotoneOn WU (Iic (ell1 / 2)) := by
  intro a ha b hb hab
  simp only [mem_Iic] at ha hb
  rw [WU_eq, WU_eq]
  have hc := Real.exp_pos (-(6 / 5))
  set c := Real.exp (-(6 / 5))
  have hx1 := Real.exp_pos (4 * a)
  have hx2 := Real.exp_pos (4 * b)
  have h12 : Real.exp (4 * a) ≤ Real.exp (4 * b) := Real.exp_le_exp.2 (by linarith)
  have hP : Real.exp (4 * a) * Real.exp (4 * b) ≤ 81 / 16 := by
    rw [← Real.exp_add, ← LemmaU.exp_four_ell1]; exact Real.exp_le_exp.2 (by linarith)
  set x1 := Real.exp (4 * a)
  set x2 := Real.exp (4 * b)
  have key : c / x1 + 1 + c * (16 / 81) * x1 - (c / x2 + 1 + c * (16 / 81) * x2) =
      (x2 - x1) * (c - c * (16 / 81) * (x1 * x2)) / (x1 * x2) := by
    field_simp; ring
  have hk : 0 ≤ c - c * (16 / 81) * (x1 * x2) := by nlinarith
  have hd : 0 ≤ c / x1 + 1 + c * (16 / 81) * x1 - (c / x2 + 1 + c * (16 / 81) * x2) := by
    rw [key]; exact div_nonneg (mul_nonneg (sub_nonneg.2 h12) hk) (by positivity)
  exact inv_anti₀ (by positivity) (by linarith)

theorem WU_antitoneOn : AntitoneOn WU (Ici (ell1 / 2)) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rw [← WU_symm a, ← WU_symm b]
  exact WU_monotoneOn (by simp only [mem_Iic]; linarith) (by simp only [mem_Iic]; linarith) (by linarith)

/-! ### `(Dφ)′/(Dφ) = −4θ − K_b e^{−s}` -/

/-- `θ = g e^{−4s}/D` (`LU:94`). -/
def thetaU (s : ℝ) : ℝ := gU * Real.exp (-(4 * s)) / DU s

theorem hasDerivAt_DUphiU (s : ℝ) :
    HasDerivAt (fun s => DU s * phiU s) (DU s * phiU s * (-4 * thetaU s - Kb * Real.exp (-s))) s := by
  have hE4 : HasDerivAt (fun s : ℝ => Real.exp (-(4 * s))) (Real.exp (-(4 * s)) * (-4)) s := by
    have := ((hasDerivAt_id s).const_mul 4).neg.exp
    exact this.congr_deriv (by simp)
  have hE1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
    have := (hasDerivAt_id s).neg.exp
    exact this.congr_deriv (by simp)
  have hD : HasDerivAt DU (gU * (Real.exp (-(4 * s)) * (-4))) s := (hE4.const_mul gU).const_add 1
  have hp : HasDerivAt phiU (phiU s * (Kb * (Real.exp (-s) * (-1)))) s := (hE1.const_mul Kb).exp
  have hD0 : DU s ≠ 0 := (DU_pos' s).ne'
  refine (hD.mul hp).congr_deriv ?_
  unfold thetaU
  field_simp
  ring

/-- The log-derivative form `(Dφ)′/(Dφ) = −4θ − K_b e^{−s}` (`LU:130`). -/
theorem logDeriv_DUphiU (s : ℝ) :
    deriv (fun s => DU s * phiU s) s / (DU s * phiU s) = -4 * thetaU s - Kb * Real.exp (-s) := by
  rw [(hasDerivAt_DUphiU s).deriv]
  have : DU s * phiU s ≠ 0 := (mul_pos (DU_pos' s) (phiU_pos' s)).ne'
  exact mul_div_cancel_left₀ _ this

/-! ### The `τ`-derivative of the moving weight -/

/-- `G(u) = χ²(u) W(u − ln ρ)` with `u = ln r` the log physical radius: `χ²(s + ln λ) W(s − s_ρ) = G(s + ln λ)`. -/
def Gchw (lam1 ρ u : ℝ) : ℝ := chiU lam1 (Real.exp u) ^ 2 * WU (u - Real.log ρ)

theorem Gchw_eq {lam1 : ℝ} (h1 : 0 < lam1) (ρ u : ℝ) :
    Gchw lam1 ρ u = (1 - LemmaO.sstep ((u - Real.log (rChi * lam1)) / ell1)) ^ 2 * WU (u - Real.log ρ) := by
  unfold Gchw chiU
  rw [Real.log_div (Real.exp_pos u).ne' (mul_pos (by norm_num [rChi]) h1).ne', Real.log_exp]

theorem differentiable_Gchw {lam1 : ℝ} (h1 : 0 < lam1) (ρ : ℝ) : Differentiable ℝ (Gchw lam1 ρ) := by
  have hs : Differentiable ℝ LemmaO.sstep := LemmaO.contDiff_sstep.differentiable (by norm_num)
  have hW : Differentiable ℝ (fun u => WU (u - Real.log ρ)) :=
    (contDiff_WU_sub (Real.log ρ)).differentiable (by simp)
  have e : Gchw lam1 ρ = fun u =>
      (1 - LemmaO.sstep ((u - Real.log (rChi * lam1)) / ell1)) ^ 2 * WU (u - Real.log ρ) :=
    funext (Gchw_eq h1 ρ)
  rw [e]
  have h1 : Differentiable ℝ (fun u : ℝ => (u - Real.log (rChi * lam1)) / ell1) := by fun_prop
  exact ((differentiable_const _).sub (hs.comp h1)).pow 2 |>.mul hW

/-- For `λ > 0`, `ρ > 0`: `χ²(λe^x) W(x − ln(ρ/λ)) = G(x + ln λ)`. -/
theorem chw_eq_G {lam1 lam ρ : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) (x : ℝ) :
    chiU lam1 (lam * Real.exp x) ^ 2 * WU (x - Real.log (ρ / lam)) = Gchw lam1 ρ (x + Real.log lam) := by
  unfold Gchw
  rw [Real.exp_add, Real.exp_log hl, mul_comm (Real.exp x) lam, Real.log_div hρ.ne' hl.ne']
  congr 2; ring

theorem PsiU_eq_G {lam1 lam ρ : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) (s : ℝ) :
    PsiU lam1 lam ρ s = etaU (Real.exp s) ^ 2 * Gchw lam1 ρ (s + Real.log lam) * DU s * phiU s := by
  rw [← chw_eq_G hl hρ s]; unfold PsiU; ring

/-- **`∂_τ Ψ_ρ = −c η² ∂_s[χ²W] Dφ`** (`LU:121`), given `λ′(τ) = −c λ(τ)`, `λ(τ) > 0`, `ρ > 0`. -/
theorem hasDerivAt_PsiU_tau {lam1 ρ c s τ : ℝ} {lam : ℝ → ℝ} (h1 : 0 < lam1) (hρ : 0 < ρ) (hl : 0 < lam τ)
    (hd : HasDerivAt lam (-c * lam τ) τ) :
    HasDerivAt (fun τ' => PsiU lam1 (lam τ') ρ s)
      (-c * (etaU (Real.exp s) ^ 2 *
        deriv (fun x => chiU lam1 (lam τ * Real.exp x) ^ 2 * WU (x - Real.log (ρ / lam τ))) s *
          DU s * phiU s)) τ := by
  have hG := differentiable_Gchw h1 ρ
  have hlog : HasDerivAt (fun τ' => s + Real.log (lam τ')) (-c * lam τ / lam τ) τ :=
    (hd.log hl.ne').const_add s
  have hcomp := ((hG (s + Real.log (lam τ))).hasDerivAt.comp τ hlog).const_mul (etaU (Real.exp s) ^ 2)
    |>.mul_const (DU s) |>.mul_const (phiU s)
  have hev : ∀ᶠ τ' in 𝓝 τ, PsiU lam1 (lam τ') ρ s =
      etaU (Real.exp s) ^ 2 * Gchw lam1 ρ (s + Real.log (lam τ')) * DU s * phiU s := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hl)] with τ' h'
    exact PsiU_eq_G h' hρ s
  have hderiv : deriv (fun x => chiU lam1 (lam τ * Real.exp x) ^ 2 * WU (x - Real.log (ρ / lam τ))) s =
      deriv (Gchw lam1 ρ) (s + Real.log (lam τ)) := by
    rw [show (fun x => chiU lam1 (lam τ * Real.exp x) ^ 2 * WU (x - Real.log (ρ / lam τ))) =
        fun x => Gchw lam1 ρ (x + Real.log (lam τ)) from funext (chw_eq_G hl hρ), deriv_comp_add_const]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hderiv]
  field_simp

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.WU_monotoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WU_monotoneOn

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.WU_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WU_antitoneOn

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.hasDerivAt_DUphiU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_DUphiU

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.hasDerivAt_PsiU_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_PsiU_tau

end CWFlow.Hairclip.Step3.LemmaU.WJ
