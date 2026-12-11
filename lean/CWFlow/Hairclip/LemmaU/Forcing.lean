import CWFlow.Hairclip.LemmaU.VEqZ
import CWFlow.Hairclip.LemmaU.QHDefs
import CWFlow.Hairclip.Toolkit.WL2

/-!
# Lemma U, unit M3: the forcing (Step 9, `LU:359`; formula `LU:275`)

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`; plan `LU_PLAN.md` §2 (M3).
Replay formula: `s1spec/step3nl_v4c_uexport/tools/replay_v2.py:95–98` (`Phi_exact`).

**Derivative calculus [L].** With `U₁ = C e^{ps}` (`VEq.U1s_eq`) and `D = pU d/dU` (`NumUHair.DopSub`):
`∂_s(e^{−ks}H(U₁)) = e^{−ks}((D − k)H)(U₁)` (`hasDerivAt_expH`), `G(U₁) = Φ(U₁)` (`NumUHair.PhiF`), hence
`L G(U₁) = ((D−2)(D−3)Φ)(U₁)` and `∂_s^j(e^{−4s}LG(U₁)) = e^{−4s} cpF_j(U₁)` with `cpF_j = (D−4)^j(D−2)(D−3)Φ`
(`NumUHair.cpF`, the function certified by `QLink.cprime_j`). The `b`-part `b cθ e^{−s}pU₁ = b cθ p C e^{(p−1)s}` has
`∂_s^j = (p − 1)^j ×` itself. Result: **`Rhat_jet`**
`∂_s^j R̂ = b cθ p (p−1)^j e^{−s}U₁ − e^{−4s} cpF_j(U₁)`.
(The text writes `β_s ∂_s^{j+1}U₁`; the exact jet has the factor `(p−1)^j p` instead of `p^{j+1}`; the bound
`b̄pU_max` used by the text and the replay holds for both since `|p − 1| ≤ 1`.)

**Oddness.** `Φ` is odd and `D` preserves oddness, so `|cpF_j(U)| ≤ c'_j|U|` for `|U| ≤ 1/10` follows from the
certificate on `U ∈ (0, 1/10]` (`cpF_abs_le`); `U₁` may be negative (`α(τ₁) < 0`).

**Norm and time integral.** `Ψ ≤ W(s − s_ρ) D(28)φ(28)` on `s ≥ ln 28` (`PsiU_le_W`); `W(σ)e^{−4σ} ≤ e^{4a_W}`
(`WU_mul_exp_le`); `∫_{ln 28}^∞ e^{−4s} ≤ 28^{−4}/4`. So (`forc_wl2_le`)
`‖∂_s^jR̂‖_Ψ ≤ φ_j(τ) = b̄pU_m√(DP·IW)·(λ/ρ) + c'U_m e^{0.6}√DP/(2·28²)·(λ/ρ)²`, and (`forc_time_le`)
`∫_{t₀}^{τ} φ_j ≤ PhiForc(…, y_c)`, `y_c = ρ/λ(t₀)`, the replay's `Φ_j` (`∫ (λ/ρ)^k ≤ (λ(t₀)/ρ)^k/(kc⁻)`,
`lam_div_pow_int_le`). `forc_pair_le`: the Step 0 pairing `|∫Ψ 2z_j ∂_s^jR̂| ≤ 2√𝔈_j φ_j`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

open LemmaO (coefA coefB)
open NumUHair (PhiF DopSub cpF kCprime)

/-! ### Derivative calculus for functions of `U₁` -/

theorem contDiff_DopSub {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ) : ContDiff ℝ ∞ (DopSub c F) := by
  have hd : ContDiff ℝ ∞ (deriv F) := by simpa using ContDiff.iterate_deriv 1 hF
  unfold DopSub
  fun_prop

theorem contDiff_PhiF : ContDiff ℝ ∞ PhiF := by
  have hA := SA.D1.contDiff_coefA; have hB := SA.D1.contDiff_coefB
  unfold PhiF; fun_prop

theorem contDiff_iterate_DopSub {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (c : ℝ) :
    ∀ j : ℕ, ContDiff ℝ ∞ ((DopSub c)^[j] F)
  | 0 => hF
  | j + 1 => by rw [Function.iterate_succ_apply']; exact contDiff_DopSub (contDiff_iterate_DopSub hF c j) c

theorem contDiff_cpF (j : ℕ) : ContDiff ℝ ∞ (cpF j) :=
  contDiff_iterate_DopSub (contDiff_DopSub (contDiff_DopSub contDiff_PhiF 3) 2) 4 j

section dcalc

variable {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
include h1 hl

/-- `∂_s(e^{−ks}H(U₁)) = e^{−ks}((D − k)H)(U₁)`. -/
theorem hasDerivAt_expH {H : ℝ → ℝ} (hH : Differentiable ℝ H) (k s : ℝ) :
    HasDerivAt (fun s => Real.exp (-(k * s)) * H (U1s B τ s))
      (Real.exp (-(k * s)) * DopSub k H (U1s B τ s)) s := by
  have he : HasDerivAt (fun s => Real.exp (-(k * s))) (Real.exp (-(k * s)) * (-k)) s := by
    have := ((hasDerivAt_id s).const_mul k).neg.exp
    simpa using this
  have hc := (hH (U1s B τ s)).hasDerivAt.comp s (hasDerivAt_U1s h1 hl s)
  refine (he.mul hc).congr_deriv ?_
  simp only [DopSub, Function.comp_apply]; ring

/-- `∂_s^j(e^{−ks}H(U₁)) = e^{−ks}((D − k)^j H)(U₁)`. -/
theorem iteratedDeriv_expH (k : ℝ) :
    ∀ (j : ℕ) {H : ℝ → ℝ}, ContDiff ℝ ∞ H →
      iteratedDeriv j (fun s => Real.exp (-(k * s)) * H (U1s B τ s)) =
        fun s => Real.exp (-(k * s)) * ((DopSub k)^[j] H) (U1s B τ s)
  | 0, H, _ => by simp
  | j + 1, H, hH => by
    rw [iteratedDeriv_succ']
    have e : deriv (fun s => Real.exp (-(k * s)) * H (U1s B τ s)) =
        fun s => Real.exp (-(k * s)) * DopSub k H (U1s B τ s) :=
      funext fun s => (hasDerivAt_expH h1 hl (hH.differentiable (by simp)) k s).deriv
    rw [e, iteratedDeriv_expH k j (contDiff_DopSub hH k), Function.iterate_succ_apply]

/-- `∂_s H(U₁) = (DH)(U₁)`. -/
theorem hasDerivAt_H {H : ℝ → ℝ} (hH : Differentiable ℝ H) (s : ℝ) :
    HasDerivAt (fun s => H (U1s B τ s)) (DopSub 0 H (U1s B τ s)) s := by
  have := hasDerivAt_expH h1 hl hH 0 s
  simpa using this

/-- `L(H(U₁)) = ((D−2)(D−3)H)(U₁)`, `L = ∂² − 5∂ + 6`. -/
theorem Lop_H {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (s : ℝ) :
    SA.D1.Lop (fun s => H (U1s B τ s)) s = DopSub 2 (DopSub 3 H) (U1s B τ s) := by
  have hd : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → Differentiable ℝ F := fun hF => hF.differentiable (by simp)
  have e1 : deriv (fun s => H (U1s B τ s)) = fun s => DopSub 0 H (U1s B τ s) :=
    funext fun s => (hasDerivAt_H h1 hl (hd hH) s).deriv
  have e2 : deriv (fun s => DopSub 0 H (U1s B τ s)) = fun s => DopSub 0 (DopSub 0 H) (U1s B τ s) :=
    funext fun s => (hasDerivAt_H h1 hl (hd (contDiff_DopSub hH 0)) s).deriv
  have e3 : DopSub 3 H = fun U => DopSub 0 H U - 3 * H U := by funext U; simp only [DopSub]; ring
  have e4 : deriv (DopSub 3 H) (U1s B τ s) = deriv (DopSub 0 H) (U1s B τ s) - 3 * deriv H (U1s B τ s) := by
    rw [e3]
    exact (((hd (contDiff_DopSub hH 0)) (U1s B τ s)).hasDerivAt.sub
      (((hd hH) (U1s B τ s)).hasDerivAt.const_mul 3)).deriv
  simp only [SA.D1.Lop, SA.D1.iteratedDeriv_two_eq, e1, e2]
  rw [show DopSub 2 (DopSub 3 H) (U1s B τ s) = pExp * U1s B τ s * deriv (DopSub 3 H) (U1s B τ s)
    - 2 * DopSub 3 H (U1s B τ s) from rfl, e4]
  simp only [DopSub]
  ring

theorem slopeG_U1s_fun : SA.slopeG (U1s B τ) = fun s => PhiF (U1s B τ s) := by
  funext s; rw [slopeG_U1s h1 hl]; simp only [PhiF]

/-- The `ε`-part of `R̂`: `e^{−4s} L G(U₁) = e^{−4s} cpF₀(U₁)`. -/
theorem epsPart_eq :
    (fun s => Real.exp (-(4 * s)) * SA.D1.Lop (SA.slopeG (U1s B τ)) s) =
      fun s => Real.exp (-(4 * s)) * cpF 0 (U1s B τ s) := by
  funext s
  rw [slopeG_U1s_fun h1 hl, Lop_H h1 hl contDiff_PhiF]
  rfl

/-- The `b`-part of `R̂` is `(b cθ p C_τ) e^{(p−1)s}`. -/
theorem bPart_eq (cθ : ℝ) :
    (fun s => B.b τ * cθ * Real.exp (-s) * (pExp * U1s B τ s)) =
      fun s => B.b τ * cθ * pExp * U1amp B τ * Real.exp ((pExp - 1) * s) := by
  funext s
  rw [U1s_eq h1 hl, show (pExp - 1) * s = -s + pExp * s by ring, Real.exp_add]
  ring

/-- **The jets of the forcing** (`LU:359`): `∂_s^j R̂ = b cθ p (p−1)^j e^{−s}U₁ − e^{−4s} cpF_j(U₁)`. -/
theorem Rhat_jet (cθ : ℝ) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (Rhat B cθ τ) s =
      B.b τ * cθ * pExp * (pExp - 1) ^ j * Real.exp (-s) * U1s B τ s
        - Real.exp (-(4 * s)) * cpF j (U1s B τ s) := by
  have eR : Rhat B cθ τ = (fun s => B.b τ * cθ * Real.exp (-s) * (pExp * U1s B τ s))
      - fun s => Real.exp (-(4 * s)) * SA.D1.Lop (SA.slopeG (U1s B τ)) s := rfl
  rw [eR, bPart_eq h1 hl, epsPart_eq h1 hl]
  have hc1 : ContDiffAt ℝ j (fun s => B.b τ * cθ * pExp * U1amp B τ * Real.exp ((pExp - 1) * s)) s := by
    fun_prop
  have hc2 : ContDiffAt ℝ j (fun s => Real.exp (-(4 * s)) * cpF 0 (U1s B τ s)) s :=
    ((Real.contDiff_exp.comp (by fun_prop)).mul ((contDiff_cpF 0).comp (U1s_contDiff h1 hl))).contDiffAt.of_le
      (by exact_mod_cast le_top)
  rw [iteratedDeriv_sub hc1 hc2]
  have e1 := iteratedDeriv_const_mul_exp (B.b τ * cθ * pExp * U1amp B τ) (pExp - 1) j
  have e2 := iteratedDeriv_expH h1 hl 4 j (contDiff_cpF 0)
  rw [e1, e2]
  have e3 : ((DopSub 4)^[j] (cpF 0)) = cpF j := rfl
  simp only [e3]
  rw [U1s_eq h1 hl, show (pExp - 1) * s = -s + pExp * s by ring, Real.exp_add]
  ring

end dcalc

/-! ### Oddness of `cpF_j` and the pointwise bound -/

theorem deriv_even_of_odd {F : ℝ → ℝ} (hF : Differentiable ℝ F) (hodd : ∀ U, F (-U) = -F U) (U : ℝ) :
    deriv F (-U) = deriv F U := by
  have h1 : HasDerivAt (fun x => F (-x)) (deriv F (-U) * (-1)) U :=
    (hF (-U)).hasDerivAt.comp U (hasDerivAt_neg U)
  have h2 : HasDerivAt (fun x => F (-x)) (-deriv F U) U := by
    have e : (fun x => F (-x)) = fun x => -F x := funext hodd
    rw [e]; exact (hF U).hasDerivAt.neg
  have := h1.unique h2
  linarith

theorem DopSub_odd {F : ℝ → ℝ} (hF : Differentiable ℝ F) (hodd : ∀ U, F (-U) = -F U) (c : ℝ) (U : ℝ) :
    DopSub c F (-U) = -DopSub c F U := by
  simp only [DopSub, deriv_even_of_odd hF hodd, hodd]; ring

theorem coefA_even (U : ℝ) : coefA (-U) = coefA U := by unfold coefA; ring_nf
theorem coefB_odd (U : ℝ) : coefB (-U) = -coefB U := by unfold coefB; ring_nf

theorem PhiF_odd (U : ℝ) : PhiF (-U) = -PhiF U := by
  simp only [PhiF, coefA_even, coefB_odd]; ring

theorem iterate_odd {c : ℝ} :
    ∀ (j : ℕ) {F : ℝ → ℝ}, ContDiff ℝ ∞ F → (∀ U, F (-U) = -F U) → ∀ U, ((DopSub c)^[j] F) (-U) = -((DopSub c)^[j] F) U
  | 0, F, _, h => h
  | j + 1, F, hF, h => by
    rw [Function.iterate_succ_apply]
    exact iterate_odd j (contDiff_DopSub hF c) (DopSub_odd (hF.differentiable (by simp)) h c)

theorem cpF_odd (j : ℕ) (U : ℝ) : cpF j (-U) = -cpF j U := by
  have h3 := DopSub_odd (contDiff_PhiF.differentiable (by simp)) PhiF_odd 3
  have h2 := DopSub_odd ((contDiff_DopSub contDiff_PhiF 3).differentiable (by simp)) h3 2
  exact iterate_odd j (contDiff_DopSub (contDiff_DopSub contDiff_PhiF 3) 2) h2 U

/-- **`|cpF_j(U)| ≤ c'|U|` for `|U| ≤ 1/10`** from the certificate form on `(0, 1/10]` (`QLink.cprime_j`). -/
theorem cpF_abs_le {j : ℕ} {cp : ℝ} (hcp : NumUHair.PwLe (kCprime j) (Ioc 0 (1 / 10)) cp) {U : ℝ}
    (hU : |U| ≤ 1 / 10) : |cpF j U| ≤ cp * |U| := by
  rcases lt_trichotomy U 0 with h | h | h
  · have hp : -U ∈ Ioc (0 : ℝ) (1 / 10) := ⟨by linarith, by rw [abs_of_neg h] at hU; linarith⟩
    have := hcp (-U) hp
    simp only [kCprime, cpF_odd, abs_neg] at this
    rw [div_le_iff₀ (by linarith)] at this
    rw [abs_of_neg h]; linarith
  · subst h
    have := cpF_odd j 0
    simp only [neg_zero] at this
    have h0 : cpF j 0 = 0 := by linarith
    simp [h0]
  · have hp : U ∈ Ioc (0 : ℝ) (1 / 10) := ⟨h, by rw [abs_of_pos h] at hU; exact hU⟩
    have := hcp U hp
    simp only [kCprime] at this
    rw [div_le_iff₀ h] at this
    rw [abs_of_pos h]; exact this

/-- **Pointwise forcing bound**: `|∂_s^j R̂| ≤ b̄pU_m e^{−s} + c'U_m e^{−4s}` where `|b| ≤ b̄`, `|cθ| ≤ 1`,
`|U₁| ≤ U_m ≤ 1/10`. -/
theorem Rhat_jet_abs_le {B : BSData} {τ cθ cp bb Um : ℝ} {j : ℕ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
    (hb : |B.b τ| ≤ bb) (hc : |cθ| ≤ 1) (hcp : NumUHair.PwLe (kCprime j) (Ioc 0 (1 / 10)) cp)
    (hcp0 : 0 ≤ cp) {s : ℝ} (hU : |U1s B τ s| ≤ Um) (hUm : Um ≤ 1 / 10) :
    |iteratedDeriv j (Rhat B cθ τ) s| ≤ bb * pExp * Um * Real.exp (-s) + cp * Um * Real.exp (-(4 * s)) := by
  rw [Rhat_jet h1 hl]
  have hp1 : |pExp - 1| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) (by rw [abs_le]; norm_num [pExp])
  have hbb : 0 ≤ bb := (abs_nonneg _).trans hb
  have hcpF := cpF_abs_le hcp (hU.trans hUm)
  have e1 : |B.b τ * cθ * pExp * (pExp - 1) ^ j * Real.exp (-s) * U1s B τ s|
      = |B.b τ| * |cθ| * pExp * |pExp - 1| ^ j * Real.exp (-s) * |U1s B τ s| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num [pExp] : (0 : ℝ) < pExp),
      abs_of_pos (Real.exp_pos _)]
  have t1 : |B.b τ * cθ * pExp * (pExp - 1) ^ j * Real.exp (-s) * U1s B τ s| ≤ bb * pExp * Um * Real.exp (-s) := by
    rw [e1]
    have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
    have he := (Real.exp_pos (-s)).le
    calc |B.b τ| * |cθ| * pExp * |pExp - 1| ^ j * Real.exp (-s) * |U1s B τ s|
        ≤ bb * 1 * pExp * 1 * Real.exp (-s) * Um := by gcongr
      _ = bb * pExp * Um * Real.exp (-s) := by ring
  have t2 : |Real.exp (-(4 * s)) * cpF j (U1s B τ s)| ≤ cp * Um * Real.exp (-(4 * s)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(4 * s)) * |cpF j (U1s B τ s)| ≤ Real.exp (-(4 * s)) * (cp * Um) :=
          mul_le_mul_of_nonneg_left (hcpF.trans (mul_le_mul_of_nonneg_left hU hcp0)) (Real.exp_pos _).le
      _ = cp * Um * Real.exp (-(4 * s)) := by ring
  have ht := abs_add_le (B.b τ * cθ * pExp * (pExp - 1) ^ j * Real.exp (-s) * U1s B τ s)
    (-(Real.exp (-(4 * s)) * cpF j (U1s B τ s)))
  rw [abs_neg, ← sub_eq_add_neg] at ht
  exact ht.trans (add_le_add t1 t2)

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.Rhat_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rhat_jet
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.cpF_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cpF_abs_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.Rhat_jet_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rhat_jet_abs_le

end CWFlow.Hairclip.Step3.LemmaU
