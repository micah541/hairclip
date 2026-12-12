import CWFlow.Hairclip.LemmaU.PUTransportPw
import CWFlow.Hairclip.LemmaU.PUForm
import CWFlow.Hairclip.LemmaU.WJ.WeightMisc

/-!
# Lemma U, unit M4a (part 3): the integrated transport inequality (abstract in `η², χ²`, `z_j`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4A/`. `LU:n` = `lemmaU_v44.tex` line `n`. New file.

`transport_core`: for `c(s) = c₀ − β₀e^{−s}` and the jets of `v`, with `Ψ = E·C·W(s − s_ρ)·D·φ` (`E = η²`, `C = χ²`
abstract, both `C¹` with continuous derivative and vanishing at the two ends of `[lo, hi]`):

`∫∂_τΨ z_j² + 2∫Ψ z_j(−∂^j(c z₁)) ≤ c⁺_b ∫ E′ Θφ z_j² − (1−4ā)g ∫εECWφ z_j² − absCoef ∫e^{−s}Ψ z_j²
  + δ ā ∫e^{−s}Ψ z₁² + ā ∫e^{−s}|C′|EΘφ z_j²`.

Proof: `F = N + Q′` pointwise with `Q = −cΨ z_j²` (so `∫Q′ = 0`, `Ψ(lo) = Ψ(hi) = 0`) and `N` bounded pointwise by
`pw_main`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-- `Ψ = E·C·W(s − s_ρ)·D·φ` (the `PsiU` shape). -/
def psiG (sρ : ℝ) (E C : ℝ → ℝ) (s : ℝ) : ℝ := E s * C s * WU (s - sρ) * DU s * phiU s

theorem hasDerivAt_DU' (s : ℝ) : HasDerivAt DU (gU * (Real.exp (-(4 * s)) * (-4))) s := by
  have hE4 : HasDerivAt (fun s : ℝ => Real.exp (-(4 * s))) (Real.exp (-(4 * s)) * (-4)) s := by
    have := ((hasDerivAt_id s).const_mul 4).neg.exp
    exact this.congr_deriv (by simp)
  exact (hE4.const_mul gU).const_add 1

theorem hasDerivAt_phiU' (s : ℝ) : HasDerivAt phiU (phiU s * (Kb * (Real.exp (-s) * (-1)))) s := by
  have hE1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
    have := (hasDerivAt_id s).neg.exp
    exact this.congr_deriv (by simp)
  exact (hE1.const_mul Kb).exp

theorem exp_neg_le_of_log {lo s : ℝ} (h : Real.log 28 ≤ lo) (hs : lo ≤ s) : Real.exp (-s) ≤ 1 / 28 := by
  calc Real.exp (-s) ≤ Real.exp (-Real.log 28) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / 28 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

theorem transport_core {sρ lo hi c0 β0 : ℝ} {E C dE dC zj zj1 zo it : ℝ → ℝ} {jj dl nj Cj : ℝ}
    (hlohi : lo ≤ hi) (hlo : Real.log 28 ≤ lo)
    (hE : ∀ s, HasDerivAt E (dE s) s) (hC : ∀ s, HasDerivAt C (dC s) s)
    (hdEc : Continuous dE) (hdCc : Continuous dC)
    (hE0 : ∀ s, 0 ≤ E s) (hC01 : ∀ s, 0 ≤ C s ∧ C s ≤ 1) (hdE0 : ∀ s, 0 ≤ dE s)
    (hElo : E lo = 0) (hChi : C hi = 0)
    (hz : ∀ s ∈ Icc lo hi, HasDerivAt zj (zj1 s) s) (hz1c : ContinuousOn zj1 (Icc lo hi))
    (hzo : ContinuousOn zo (Icc lo hi))
    (hit : ∀ s ∈ Icc lo hi, it s =
      (c0 - β0 * Real.exp (-s)) * zj1 s + β0 * Real.exp (-s) * (jj * zj s - dl * zo s))
    (hc0lo : 1 / 4 - SA.abar ≤ c0) (hc0hi : c0 ≤ 1 / 4 + SA.abar) (hβ : |β0| ≤ SA.abar)
    (hn : |2 * jj - 1| ≤ nj) (hdl : 0 ≤ dl) (hCj : Gam1L + nj + dl ≤ Cj)
    (hG : ∀ s ∈ Icc lo hi, |deriv (fun s => WU (s - sρ)) s * DU s + WU (s - sρ) * (gU * (Real.exp (-(4 * s)) * (-4)))|
      ≤ Gam1L * (WU (s - sρ) * DU s)) :
    (∫ s in lo..hi, (-c0 * (E s * (dC s * WU (s - sρ) + C s * deriv (fun s => WU (s - sρ)) s) * DU s * phiU s))
        * zj s ^ 2)
      + 2 * ∫ s in lo..hi, psiG sρ E C s * zj s * -(it s)
    ≤ (1 / 4 + SA.abar + SA.abar / 28) * (∫ s in lo..hi, dE s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2)
      - (1 - 4 * SA.abar) * gU *
          (∫ s in lo..hi, Real.exp (-(4 * s)) * E s * C s * WU (s - sρ) * phiU s * zj s ^ 2)
      - (((1 / 4 - SA.abar) * Kb - SA.abar * (Cj + Kb / 28)) *
          (∫ s in lo..hi, Real.exp (-s) * psiG sρ E C s * zj s ^ 2))
      + dl * (SA.abar * (∫ s in lo..hi, Real.exp (-s) * psiG sρ E C s * zo s ^ 2))
      + SA.abar * (∫ s in lo..hi, Real.exp (-s) * |dC s| * E s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2) := by
  have hWcd := WJ.contDiff_WU_sub sρ
  have hWc : Continuous (fun s => WU (s - sρ)) := hWcd.continuous
  have hWd : ∀ s, HasDerivAt (fun s => WU (s - sρ)) (deriv (fun s => WU (s - sρ)) s) s := fun s =>
    ((hWcd.differentiable (by simp)) s).hasDerivAt
  have hWpc : Continuous (deriv (fun s => WU (s - sρ))) := hWcd.continuous_deriv (by simp)
  have hDc : Continuous DU := WJ.contDiff_DU.continuous
  have hφc : Continuous phiU := WJ.contDiff_phiU.continuous
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun s => (hE s).continuousAt
  have hCc : Continuous C := continuous_iff_continuousAt.2 fun s => (hC s).continuousAt
  have hzc : ContinuousOn zj (Icc lo hi) := fun s hs => (hz s hs).continuousAt.continuousWithinAt
  have hexpc : Continuous fun s : ℝ => Real.exp (-s) := by fun_prop
  have hexp4c : Continuous fun s : ℝ => Real.exp (-(4 * s)) := by fun_prop
  have hdDc : Continuous fun s : ℝ => gU * (Real.exp (-(4 * s)) * (-4)) := by fun_prop
  have hdφc : Continuous fun s : ℝ => phiU s * (Kb * (Real.exp (-s) * (-1))) := by fun_prop
  have hΨc : Continuous (psiG sρ E C) := by unfold psiG; fun_prop
  -- the derivative of Ψ
  obtain ⟨dΨ, hdΨ⟩ : ∃ f : ℝ → ℝ, ∀ s, f s =
      dE s * C s * WU (s - sρ) * DU s * phiU s + E s * dC s * WU (s - sρ) * DU s * phiU s
        + E s * C s * deriv (fun s => WU (s - sρ)) s * DU s * phiU s
        + E s * C s * WU (s - sρ) * (gU * (Real.exp (-(4 * s)) * (-4))) * phiU s
        + E s * C s * WU (s - sρ) * DU s * (phiU s * (Kb * (Real.exp (-s) * (-1)))) :=
    ⟨fun s => dE s * C s * WU (s - sρ) * DU s * phiU s + E s * dC s * WU (s - sρ) * DU s * phiU s
        + E s * C s * deriv (fun s => WU (s - sρ)) s * DU s * phiU s
        + E s * C s * WU (s - sρ) * (gU * (Real.exp (-(4 * s)) * (-4))) * phiU s
        + E s * C s * WU (s - sρ) * DU s * (phiU s * (Kb * (Real.exp (-s) * (-1)))), fun _ => rfl⟩
  have hdΨc : Continuous dΨ := by
    have : dΨ = fun s => dE s * C s * WU (s - sρ) * DU s * phiU s + E s * dC s * WU (s - sρ) * DU s * phiU s
        + E s * C s * deriv (fun s => WU (s - sρ)) s * DU s * phiU s
        + E s * C s * WU (s - sρ) * (gU * (Real.exp (-(4 * s)) * (-4))) * phiU s
        + E s * C s * WU (s - sρ) * DU s * (phiU s * (Kb * (Real.exp (-s) * (-1)))) := funext hdΨ
    rw [this]; fun_prop
  have hΨd : ∀ s, HasDerivAt (psiG sρ E C) (dΨ s) s := by
    intro s
    have := ((((hE s).mul (hC s)).mul (hWd s)).mul (hasDerivAt_DU' s)).mul (hasDerivAt_phiU' s)
    unfold psiG
    rw [hdΨ]
    exact this.congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hΨlo : psiG sρ E C lo = 0 := by unfold psiG; rw [hElo]; ring
  have hΨhi : psiG sρ E C hi = 0 := by unfold psiG; rw [hChi]; ring
  -- Q and its derivative
  have hcd : ∀ s, HasDerivAt (fun s => c0 - β0 * Real.exp (-s)) (β0 * Real.exp (-s)) s := by
    intro s
    have hE1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
      have := (hasDerivAt_id s).neg.exp
      exact this.congr_deriv (by simp)
    exact ((hE1.const_mul β0).const_sub c0).congr_deriv (by ring)
  have hQd : ∀ s ∈ Icc lo hi, HasDerivAt
      (fun s => -((c0 - β0 * Real.exp (-s)) * psiG sρ E C s * zj s ^ 2))
      (-((β0 * Real.exp (-s)) * psiG sρ E C s * zj s ^ 2 + (c0 - β0 * Real.exp (-s)) * dΨ s * zj s ^ 2
        + (c0 - β0 * Real.exp (-s)) * psiG sρ E C s * (2 * zj s * zj1 s))) s := by
    intro s hs
    have := (((hcd s).mul (hΨd s)).mul ((hz s hs).pow 2)).neg
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hz1c' := hz1c
  have hQdc : ContinuousOn (fun s => -((β0 * Real.exp (-s)) * psiG sρ E C s * zj s ^ 2
      + (c0 - β0 * Real.exp (-s)) * dΨ s * zj s ^ 2
      + (c0 - β0 * Real.exp (-s)) * psiG sρ E C s * (2 * zj s * zj1 s))) (Icc lo hi) := by
    fun_prop
  have hFTC : ∫ s in lo..hi, -((β0 * Real.exp (-s)) * psiG sρ E C s * zj s ^ 2
      + (c0 - β0 * Real.exp (-s)) * dΨ s * zj s ^ 2
      + (c0 - β0 * Real.exp (-s)) * psiG sρ E C s * (2 * zj s * zj1 s)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -((c0 - β0 * Real.exp (-s)) * psiG sρ E C s * zj s ^ 2))
      (fun s hs => hQd s (by rwa [Set.uIcc_of_le hlohi] at hs)) (hQdc.intervalIntegrable_of_Icc hlohi)]
    simp [hΨlo, hΨhi]
  -- the two integrals as one integral of `N + Q'`
  have hit'' : ∀ s ∈ Icc lo hi, psiG sρ E C s * zj s * -(it s) =
      psiG sρ E C s * zj s * -((c0 - β0 * Real.exp (-s)) * zj1 s + β0 * Real.exp (-s) * (jj * zj s - dl * zo s)) :=
    fun s hs => by rw [hit s hs]
  have hI2 : (∫ s in lo..hi, psiG sρ E C s * zj s * -(it s)) =
      ∫ s in lo..hi, psiG sρ E C s * zj s *
        -((c0 - β0 * Real.exp (-s)) * zj1 s + β0 * Real.exp (-s) * (jj * zj s - dl * zo s)) :=
    intervalIntegral.integral_congr (fun s hs => hit'' s (by rwa [Set.uIcc_of_le hlohi] at hs))
  have hf1c : ContinuousOn (fun s => (-c0 * (E s * (dC s * WU (s - sρ) + C s * deriv (fun s => WU (s - sρ)) s) * DU s * phiU s))
        * zj s ^ 2) (Icc lo hi) := by fun_prop
  have hf2c : ContinuousOn (fun s => psiG sρ E C s * zj s *
        -((c0 - β0 * Real.exp (-s)) * zj1 s + β0 * Real.exp (-s) * (jj * zj s - dl * zo s))) (Icc lo hi) := by
    fun_prop
  rw [hI2, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hf1c.intervalIntegrable_of_Icc hlohi)
      ((hf2c.intervalIntegrable_of_Icc hlohi).const_mul 2)]
  -- pointwise decomposition `F = N + Q'`
  have hNc : ContinuousOn (fun s => (-c0 * (E s * (dC s * WU (s - sρ) + C s * deriv (fun s => WU (s - sρ)) s) * DU s * phiU s))
        * zj s ^ 2 + ((c0 - β0 * Real.exp (-s)) * dΨ s + β0 * Real.exp (-s) * psiG sρ E C s) * zj s ^ 2
        - 2 * (β0 * Real.exp (-s)) * psiG sρ E C s * zj s * (jj * zj s - dl * zo s)) (Icc lo hi) := by
    fun_prop
  have hFeq : (∫ s in lo..hi, ((-c0 * (E s * (dC s * WU (s - sρ) + C s * deriv (fun s => WU (s - sρ)) s) * DU s * phiU s))
        * zj s ^ 2 + 2 * (psiG sρ E C s * zj s *
        -((c0 - β0 * Real.exp (-s)) * zj1 s + β0 * Real.exp (-s) * (jj * zj s - dl * zo s)))))
      = ∫ s in lo..hi, (((-c0 * (E s * (dC s * WU (s - sρ) + C s * deriv (fun s => WU (s - sρ)) s) * DU s * phiU s))
        * zj s ^ 2 + ((c0 - β0 * Real.exp (-s)) * dΨ s + β0 * Real.exp (-s) * psiG sρ E C s) * zj s ^ 2
        - 2 * (β0 * Real.exp (-s)) * psiG sρ E C s * zj s * (jj * zj s - dl * zo s))
        + -((β0 * Real.exp (-s)) * psiG sρ E C s * zj s ^ 2 + (c0 - β0 * Real.exp (-s)) * dΨ s * zj s ^ 2
        + (c0 - β0 * Real.exp (-s)) * psiG sρ E C s * (2 * zj s * zj1 s))) :=
    intervalIntegral.integral_congr (fun s _ => by ring)
  rw [hFeq, intervalIntegral.integral_add (hNc.intervalIntegrable_of_Icc hlohi) (hQdc.intervalIntegrable_of_Icc hlohi),
    hFTC, add_zero]
  -- the pointwise bound
  have hpw : ∀ s ∈ Icc lo hi, ((-c0 * (E s * (dC s * WU (s - sρ) + C s * deriv (fun s => WU (s - sρ)) s) * DU s * phiU s))
        * zj s ^ 2 + ((c0 - β0 * Real.exp (-s)) * dΨ s + β0 * Real.exp (-s) * psiG sρ E C s) * zj s ^ 2
        - 2 * (β0 * Real.exp (-s)) * psiG sρ E C s * zj s * (jj * zj s - dl * zo s))
      ≤ (1 / 4 + SA.abar + SA.abar / 28) * (dE s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2)
      - (1 - 4 * SA.abar) * gU * (Real.exp (-(4 * s)) * E s * C s * WU (s - sρ) * phiU s * zj s ^ 2)
      - (((1 / 4 - SA.abar) * Kb - SA.abar * (Cj + Kb / 28)) * (Real.exp (-s) * psiG sρ E C s * zj s ^ 2))
      + dl * (SA.abar * (Real.exp (-s) * psiG sρ E C s * zo s ^ 2))
      + SA.abar * (Real.exp (-s) * |dC s| * E s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2) := by
    intro s hs
    have hs' := exp_neg_le_of_log hlo hs.1
    have := pw_main (E s) (C s) (dE s) (dC s) (WU (s - sρ)) (deriv (fun s => WU (s - sρ)) s) (DU s)
      (gU * (Real.exp (-(4 * s)) * (-4))) (phiU s) (phiU s * (Kb * (Real.exp (-s) * (-1)))) (Real.exp (-s))
      (Real.exp (-(4 * s))) (zj s) (zo s) c0 β0 SA.abar gU Kb Gam1L nj dl Cj jj (hE0 s) (hC01 s).1 (hC01 s).2
      (hdE0 s) (WU_pos _) (WJ.DU_pos' s) (WJ.phiU_pos' s) (Real.exp_pos _) hs' (Real.exp_pos _)
      (by norm_num [gU]) (by norm_num [Kb]) rfl rfl (hG s hs) (by norm_num [SA.abar]) (by norm_num [SA.abar])
      hc0lo hc0hi hβ hn hdl hCj
    rw [hdΨ s]
    unfold psiG
    exact this
  have hg1 : ContinuousOn (fun s => dE s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2) (Icc lo hi) := by fun_prop
  have hg2 : ContinuousOn (fun s => Real.exp (-(4 * s)) * E s * C s * WU (s - sρ) * phiU s * zj s ^ 2)
      (Icc lo hi) := by fun_prop
  have hg3 : ContinuousOn (fun s => Real.exp (-s) * psiG sρ E C s * zj s ^ 2) (Icc lo hi) := by fun_prop
  have hg4 : ContinuousOn (fun s => Real.exp (-s) * psiG sρ E C s * zo s ^ 2) (Icc lo hi) := by fun_prop
  have hdCa : Continuous fun s => |dC s| := hdCc.abs
  have hg5 : ContinuousOn (fun s => Real.exp (-s) * |dC s| * E s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2)
      (Icc lo hi) := by fun_prop
  have i1 := hg1.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hlohi
  have i2 := hg2.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hlohi
  have i3 := hg3.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hlohi
  have i4 := hg4.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hlohi
  have i5 := hg5.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hlohi
  have hRc : ContinuousOn (fun s => (1 / 4 + SA.abar + SA.abar / 28) * (dE s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2)
      - (1 - 4 * SA.abar) * gU * (Real.exp (-(4 * s)) * E s * C s * WU (s - sρ) * phiU s * zj s ^ 2)
      - (((1 / 4 - SA.abar) * Kb - SA.abar * (Cj + Kb / 28)) * (Real.exp (-s) * psiG sρ E C s * zj s ^ 2))
      + dl * (SA.abar * (Real.exp (-s) * psiG sρ E C s * zo s ^ 2))
      + SA.abar * (Real.exp (-s) * |dC s| * E s * (WU (s - sρ) * DU s * phiU s) * zj s ^ 2)) (Icc lo hi) := by
    fun_prop
  refine (intervalIntegral.integral_mono_on hlohi (hNc.intervalIntegrable_of_Icc hlohi)
    (hRc.intervalIntegrable_of_Icc hlohi) hpw).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add
      ((((i1.const_mul _).sub (i2.const_mul _)).sub (i3.const_mul _)).add ((i4.const_mul _).const_mul _))
      (i5.const_mul _),
    intervalIntegral.integral_add (((i1.const_mul _).sub (i2.const_mul _)).sub (i3.const_mul _))
      ((i4.const_mul _).const_mul _),
    intervalIntegral.integral_sub ((i1.const_mul _).sub (i2.const_mul _)) (i3.const_mul _),
    intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.transport_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transport_core

end CWFlow.Hairclip.Step3.LemmaU.PU
