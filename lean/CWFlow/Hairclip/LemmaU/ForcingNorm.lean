import CWFlow.Hairclip.LemmaU.Forcing

/-!
# Lemma U, unit M3 (part 2): the weighted norm of the forcing and its time integral (Step 9, `LU:359`)

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`. Replay `Phi_exact`:
`s1spec/step3nl_v4c_uexport/tools/replay_v2.py:95–98`.

On the support `s ∈ [ln 28, ln(379.5λ₁/λ)]` (`a := ln 28`, `b := ln(379.5λ₁/λ)`), with `x := λ/ρ = e^{−s_ρ}`:

* `PsiU_le_W`: `Ψ_ρ ≤ W(s − s_ρ) D(28)φ(28)` (`η, χ ∈ [0, 1]`, `Dφ` decreasing);
* `int_Psi_em2_le`: `∫ Ψ e^{−2s} ≤ DP·IW·x²` (`IW ≥ ∫_ℝ W e^{−2σ}`, `W e^{−2σ}` integrable);
* `int_Psi_em8_le`: `∫ Ψ e^{−8s} ≤ DP e^{6/5} x⁴/(4·28⁴)` (`W(σ)e^{−4σ} ≤ e^{4a_W}`, `∫_{ln 28}^∞ e^{−4s} ≤ 28^{−4}/4`);
* **`forc_wl2_le`**: `‖∂_s^jR̂‖_Ψ ≤ phiForc(x) = b̄pU_m√(DP·IW)·x + c'U_m√DP e^{0.6}/(2·28²)·x²`;
* `lam_le_exp`, `int_lam_pow_le`: `λ(t) ≤ λ(t₀)e^{−c⁻(t−t₀)}`, `∫_{t₀}^{τ}(λ/ρ)^k ≤ (λ(t₀)/ρ)^k/(kc⁻)`;
* **`forc_time_le`**: `∫_{t₀}^{τ} phiForc(λ(t)/ρ) dt ≤ PhiForc(…, y_c)`, `y_c = ρ/λ(t₀)` — the replay's `Φ_j`
  (`PhiForc` with `U_m = 9/100`, `DP = D28phi28`, `IW = int_W_em2s`, `E6 = exp_0p6`, `cp = cprime_j`);
* **`forc_pair_le`**: `|∫ Ψ z_j ∂_s^jR̂| ≤ √𝔈_j · phiForc(λ/ρ)` (the Step 0 forcing pairing);
* `U1s_abs_le`: `|U₁| ≤ 9/100` on the support (`|α(τ₁)| ≤ α₁`; `379.5^p ≤ 379.5·1.161`).
-/

open Set Real Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

open NumUHair (kCprime T_D28phi28 T_int_W_em2s)
open CWFlow.Hairclip.K6 (wl2 wl2_nonneg wl2_sq)

/-! ### The weight -/

theorem etaU_sq_le (y : ℝ) : etaU y ^ 2 ≤ 1 := by
  have h0 := LemmaO.sstep_nonneg (Real.log (y / 28) / Real.log 2)
  have h1 := LemmaO.sstep_le_one (Real.log (y / 28) / Real.log 2)
  unfold etaU; nlinarith

theorem chiU_sq_le (l r : ℝ) : chiU l r ^ 2 ≤ 1 := by
  have h0 := LemmaO.sstep_nonneg (Real.log (r / (rChi * l)) / ell1)
  have h1 := LemmaO.sstep_le_one (Real.log (r / (rChi * l)) / ell1)
  unfold chiU; nlinarith

theorem Dphi_le {s : ℝ} (hs : Real.log 28 ≤ s) : DU s * phiU s ≤ T_D28phi28 := by
  unfold T_D28phi28 DU phiU
  have h4 : Real.exp (-(4 * s)) ≤ Real.exp (-(4 * Real.log 28)) := Real.exp_le_exp.2 (by linarith)
  have h1 : Real.exp (-s) ≤ Real.exp (-Real.log 28) := Real.exp_le_exp.2 (by linarith)
  have hK : (0 : ℝ) ≤ Kb := by norm_num [Kb]
  have hg : (0 : ℝ) ≤ gU := by norm_num [gU]
  have hp : Real.exp (Kb * Real.exp (-s)) ≤ Real.exp (Kb * Real.exp (-Real.log 28)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hK)
  have hD : 1 + gU * Real.exp (-(4 * s)) ≤ 1 + gU * Real.exp (-(4 * Real.log 28)) := by
    have := mul_le_mul_of_nonneg_left h4 hg; linarith
  exact mul_le_mul hD hp (Real.exp_pos _).le (by positivity)

theorem T_D28phi28_nonneg : 0 ≤ T_D28phi28 := by unfold T_D28phi28 DU phiU gU; positivity

theorem PsiU_le_W {l1 l ρ s : ℝ} (hs : Real.log 28 ≤ s) :
    PsiU l1 l ρ s ≤ WU (s - Real.log (ρ / l)) * T_D28phi28 := by
  unfold PsiU
  have hW := (WU_pos (s - Real.log (ρ / l))).le
  have hD := Dphi_le hs
  have he := etaU_sq_le (Real.exp s); have hc := chiU_sq_le l1 (l * Real.exp s)
  have hDp : 0 ≤ DU s * phiU s := by unfold DU phiU gU; positivity
  calc etaU (Real.exp s) ^ 2 * chiU l1 (l * Real.exp s) ^ 2 * WU (s - Real.log (ρ / l)) * DU s * phiU s
      = (etaU (Real.exp s) ^ 2 * chiU l1 (l * Real.exp s) ^ 2) * (WU (s - Real.log (ρ / l)) * (DU s * phiU s)) := by
        ring
    _ ≤ 1 * (WU (s - Real.log (ρ / l)) * T_D28phi28) := by
        apply mul_le_mul _ (mul_le_mul_of_nonneg_left hD hW) (mul_nonneg hW hDp) (by norm_num)
        nlinarith [sq_nonneg (etaU (Real.exp s)), sq_nonneg (chiU l1 (l * Real.exp s))]
    _ = _ := one_mul _

theorem WU_le_exp (σ : ℝ) : WU σ ≤ Real.exp (4 * (σ + 3 / 10)) := by
  unfold WU
  have h1 := Real.exp_pos (-(4 * (σ + 3 / 10)))
  have h2 := Real.exp_pos (4 * (σ - ell1 - 3 / 10))
  calc (Real.exp (-(4 * (σ + 3 / 10))) + 1 + Real.exp (4 * (σ - ell1 - 3 / 10)))⁻¹
      ≤ (Real.exp (-(4 * (σ + 3 / 10))))⁻¹ := inv_anti₀ h1 (by linarith)
    _ = Real.exp (4 * (σ + 3 / 10)) := by rw [← Real.exp_neg]; ring_nf

/-- `W(σ)e^{−4σ} ≤ e^{4a_W} = e^{6/5}`. -/
theorem WU_mul_exp_le (σ : ℝ) : WU σ * Real.exp (-(4 * σ)) ≤ Real.exp (6 / 5) := by
  calc WU σ * Real.exp (-(4 * σ)) ≤ Real.exp (4 * (σ + 3 / 10)) * Real.exp (-(4 * σ)) :=
        mul_le_mul_of_nonneg_right (WU_le_exp σ) (Real.exp_pos _).le
    _ = Real.exp (6 / 5) := by rw [← Real.exp_add]; ring_nf

theorem exp_neg_log_mul {x : ℝ} (hx : 0 < x) (k : ℕ) : Real.exp (-(k * Real.log x)) = (x⁻¹) ^ k := by
  rw [Real.exp_neg, show (k : ℝ) * Real.log x = Real.log (x ^ k) by rw [Real.log_pow],
    Real.exp_log (by positivity), inv_pow]

/-! ### Weighted integrals of exponentials -/

section integrals

variable {l1 l ρ : ℝ} (h1 : 0 < l1) (hl : 0 < l) (hρ : 0 < ρ)
include h1 hl hρ

theorem continuous_PsiU' : Continuous (PsiU l1 l ρ) := continuous_PsiU h1 hl

theorem int_Psi_em2_le {b : ℝ} (hab : Real.log 28 ≤ b) {DP IW : ℝ} (hDP : T_D28phi28 ≤ DP)
    (hint : Integrable (fun σ : ℝ => WU σ * Real.exp (-(2 * σ)))) (hIW : T_int_W_em2s ≤ IW) :
    ∫ s in Real.log 28..b, PsiU l1 l ρ s * Real.exp (-s) ^ 2 ≤ DP * IW * (l / ρ) ^ 2 := by
  set sρ := Real.log (ρ / l)
  have hDP0 : 0 ≤ DP := T_D28phi28_nonneg.trans hDP
  set g : ℝ → ℝ := fun σ => WU σ * Real.exp (-(2 * σ))
  have hg0 : ∀ σ, 0 ≤ g σ := fun σ => mul_nonneg (WU_pos σ).le (Real.exp_pos _).le
  have hgc : Continuous g := by
    have : Continuous WU := by unfold WU; exact Continuous.inv₀ (by fun_prop) fun s => (by positivity)
    exact this.mul (by fun_prop)
  set h : ℝ → ℝ := fun s => Real.exp (-(2 * sρ)) * g (s - sρ)
  have hh : ∀ s, WU (s - sρ) * Real.exp (-s) ^ 2 = h s := by
    intro s; simp only [h, g]
    have e : Real.exp (-s) ^ 2 = Real.exp (-(2 * sρ)) * Real.exp (-(2 * (s - sρ))) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e]; ring
  -- step 1: pointwise
  have i1 : IntervalIntegrable (fun s => PsiU l1 l ρ s * Real.exp (-s) ^ 2) volume (Real.log 28) b :=
    ((continuous_PsiU h1 hl).mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => DP * h s) volume (Real.log 28) b :=
    (continuous_const.mul (continuous_const.mul (hgc.comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _
  have s1 : ∫ s in Real.log 28..b, PsiU l1 l ρ s * Real.exp (-s) ^ 2 ≤ ∫ s in Real.log 28..b, DP * h s := by
    refine intervalIntegral.integral_mono_on hab i1 i2 fun s hs => ?_
    rw [← hh]
    calc PsiU l1 l ρ s * Real.exp (-s) ^ 2 ≤ (WU (s - sρ) * T_D28phi28) * Real.exp (-s) ^ 2 :=
          mul_le_mul_of_nonneg_right (PsiU_le_W hs.1) (sq_nonneg _)
      _ ≤ (WU (s - sρ) * DP) * Real.exp (-s) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDP (WU_pos _).le) (sq_nonneg _)
      _ = DP * (WU (s - sρ) * Real.exp (-s) ^ 2) := by ring
  -- step 2: interval ≤ line
  have s2 : ∫ s in Real.log 28..b, h s ≤ Real.exp (-(2 * sρ)) * ∫ σ, g σ := by
    simp only [h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun σ => g σ) sρ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall hg0)
  have hx : Real.exp (-(2 * sρ)) = (l / ρ) ^ 2 := by
    have := exp_neg_log_mul (div_pos hρ hl) 2
    push_cast at this; rw [this, inv_div]
  have hIg : ∫ σ, g σ ≤ IW := hIW
  rw [intervalIntegral.integral_const_mul] at s1
  calc _ ≤ DP * ∫ s in Real.log 28..b, h s := s1
    _ ≤ DP * (Real.exp (-(2 * sρ)) * ∫ σ, g σ) := mul_le_mul_of_nonneg_left s2 hDP0
    _ ≤ DP * ((l / ρ) ^ 2 * IW) := by
        rw [hx]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIg (sq_nonneg _)) hDP0
    _ = DP * IW * (l / ρ) ^ 2 := by ring

theorem int_exp_neg4_le {b : ℝ} (hab : Real.log 28 ≤ b) :
    ∫ s in Real.log 28..b, Real.exp (-(4 * s)) ≤ 1 / (4 * 28 ^ 4) := by
  have hd : ∀ s ∈ uIcc (Real.log 28) b,
      HasDerivAt (fun s => -(Real.exp (-(4 * s)) / 4)) (Real.exp (-(4 * s))) s := fun s _ => by
    have h0 : HasDerivAt (fun s => -(4 * s)) (-4) s := by
      exact ((hasDerivAt_id s).const_mul (4 : ℝ)).neg.congr_deriv (by ring)
    refine (((Real.hasDerivAt_exp _).comp s h0).div_const 4).neg.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => Real.exp (-(4 * s))).intervalIntegrable _ _)]
  have e28 : Real.exp (-(4 * Real.log 28)) = 1 / 28 ^ 4 := by
    have := exp_neg_log_mul (show (0 : ℝ) < 28 by norm_num) 4
    push_cast at this; rw [this]; norm_num
  rw [e28]
  have := Real.exp_pos (-(4 * b))
  have : (1 : ℝ) / (4 * 28 ^ 4) = 1 / 28 ^ 4 / 4 := by norm_num
  linarith

theorem int_Psi_em8_le {b : ℝ} (hab : Real.log 28 ≤ b) {DP : ℝ} (hDP : T_D28phi28 ≤ DP) :
    ∫ s in Real.log 28..b, PsiU l1 l ρ s * Real.exp (-(4 * s)) ^ 2 ≤
      DP * Real.exp (6 / 5) * (l / ρ) ^ 4 / (4 * 28 ^ 4) := by
  set sρ := Real.log (ρ / l)
  have hDP0 : 0 ≤ DP := T_D28phi28_nonneg.trans hDP
  have hx : Real.exp (-(4 * sρ)) = (l / ρ) ^ 4 := by
    have := exp_neg_log_mul (div_pos hρ hl) 4
    push_cast at this; rw [this, inv_div]
  set K := DP * Real.exp (6 / 5) * (l / ρ) ^ 4
  have i1 : IntervalIntegrable (fun s => PsiU l1 l ρ s * Real.exp (-(4 * s)) ^ 2) volume (Real.log 28) b :=
    ((continuous_PsiU h1 hl).mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => K * Real.exp (-(4 * s))) volume (Real.log 28) b :=
    (by fun_prop : Continuous fun s => K * Real.exp (-(4 * s))).intervalIntegrable _ _
  have s1 : ∫ s in Real.log 28..b, PsiU l1 l ρ s * Real.exp (-(4 * s)) ^ 2 ≤
      ∫ s in Real.log 28..b, K * Real.exp (-(4 * s)) := by
    refine intervalIntegral.integral_mono_on hab i1 i2 fun s hs => ?_
    have hW := WU_mul_exp_le (s - sρ)
    have e : Real.exp (-(4 * s)) ^ 2 = Real.exp (-(4 * (s - sρ))) * Real.exp (-(4 * sρ)) * Real.exp (-(4 * s)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    calc PsiU l1 l ρ s * Real.exp (-(4 * s)) ^ 2 ≤ (WU (s - sρ) * DP) * Real.exp (-(4 * s)) ^ 2 :=
          mul_le_mul_of_nonneg_right ((PsiU_le_W hs.1).trans
            (mul_le_mul_of_nonneg_left hDP (WU_pos _).le)) (sq_nonneg _)
      _ = DP * (WU (s - sρ) * Real.exp (-(4 * (s - sρ)))) * Real.exp (-(4 * sρ)) * Real.exp (-(4 * s)) := by
          rw [e]; ring
      _ ≤ DP * Real.exp (6 / 5) * Real.exp (-(4 * sρ)) * Real.exp (-(4 * s)) := by
          gcongr
      _ = K * Real.exp (-(4 * s)) := by rw [hx]
  rw [intervalIntegral.integral_const_mul] at s1
  have hK : 0 ≤ K := by positivity
  calc _ ≤ K * ∫ s in Real.log 28..b, Real.exp (-(4 * s)) := s1
    _ ≤ K * (1 / (4 * 28 ^ 4)) := mul_le_mul_of_nonneg_left (int_exp_neg4_le h1 hl hρ hab) hK
    _ = _ := by ring

end integrals

/-! ### The weighted norm of `∂_s^j R̂` -/

theorem Rhat_jet_continuous {B : BSData} {τ cθ : ℝ} {j : ℕ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) :
    Continuous (iteratedDeriv j (Rhat B cθ τ)) := by
  have e : iteratedDeriv j (Rhat B cθ τ) = fun s => B.b τ * cθ * pExp * (pExp - 1) ^ j * Real.exp (-s) * U1s B τ s
      - Real.exp (-(4 * s)) * NumUHair.cpF j (U1s B τ s) := funext fun s => Rhat_jet h1 hl cθ j s
  have hUc := (U1s_contDiff (B := B) h1 hl).continuous
  have hcc := (contDiff_cpF j).continuous
  rw [e]; fun_prop

/-- `φ_j` as a function of `x = λ/ρ`: `b̄pU_m√(DP·IW)·x + c'U_m√DP e^{0.6}/(2·28²)·x²`. -/
def phiForc (bb cp Um DP IW E6 x : ℝ) : ℝ :=
  bb * pExp * Um * √(DP * IW) * x + cp * Um * √DP * E6 / (2 * 28 ^ 2) * x ^ 2

/-- **`Φ_j(y_c)`** exactly as `replay_v2.py:95–98` (`Phi_exact`), `b̄ = ā = SA.abar`, `c⁻ = ¼ − ā`. -/
def PhiForc (cp Um DP IW E6 yc : ℝ) : ℝ :=
  (SA.abar * pExp * Um / yc * √(DP * IW) + cp * Um * E6 * √DP / (4 * 28 ^ 4) * (28 / yc) ^ 2) / (1 / 4 - SA.abar)

/-- **The forcing norm** (`LU:359`): `‖∂_s^jR̂‖_Ψ ≤ phiForc(λ/ρ)` on `[ln 28, b]`. -/
theorem forc_wl2_le {B : BSData} {τ ρ cθ cp bb Um DP IW E6 b : ℝ} {j : ℕ} (h1 : 0 < B.lam1)
    (hl : 0 < B.lam τ) (hρ : 0 < ρ) (hab : Real.log 28 ≤ b)
    (hb : |B.b τ| ≤ bb) (hc : |cθ| ≤ 1) (hcp : NumUHair.PwLe (kCprime j) (Ioc 0 (1 / 10)) cp)
    (hcp0 : 0 ≤ cp) (hU : ∀ s ∈ Icc (Real.log 28) b, |U1s B τ s| ≤ Um) (hUm : Um ≤ 1 / 10)
    (hDP : T_D28phi28 ≤ DP) (hint : Integrable (fun σ : ℝ => WU σ * Real.exp (-(2 * σ))))
    (hIW : T_int_W_em2s ≤ IW) (hE6 : Real.exp (3 / 5) ≤ E6) :
    wl2 (PsiU B.lam1 (B.lam τ) ρ) (Real.log 28) b (iteratedDeriv j (Rhat B cθ τ)) ≤
      phiForc bb cp Um DP IW E6 (B.lam τ / ρ) := by
  set W := PsiU B.lam1 (B.lam τ) ρ
  have hW : ∀ x ∈ Icc (Real.log 28) b, 0 ≤ W x := fun x _ => PsiU_nonneg _ _ _ _
  have hWc : Continuous W := continuous_PsiU h1 hl
  have hbb : 0 ≤ bb := (abs_nonneg _).trans hb
  have hUm0 : 0 ≤ Um := (abs_nonneg _).trans (hU _ ⟨le_rfl, hab⟩)
  have hDP0 : 0 ≤ DP := T_D28phi28_nonneg.trans hDP
  set A := bb * pExp * Um
  set C := cp * Um
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hbb (by norm_num [pExp])) hUm0
  have hC : 0 ≤ C := mul_nonneg hcp0 hUm0
  set F := iteratedDeriv j (Rhat B cθ τ)
  have hFc : Continuous F := Rhat_jet_continuous h1 hl
  have hgc : Continuous fun s => A * Real.exp (-s) + C * Real.exp (-(4 * s)) := by fun_prop
  -- domination
  have hdom : wl2 W (Real.log 28) b F ≤ wl2 W (Real.log 28) b (fun s => A * Real.exp (-s) + C * Real.exp (-(4 * s))) :=
    Toolkit.wl2_le_of_abs_le hab hW (fun s hs => by
      rw [abs_of_nonneg (by positivity : 0 ≤ A * Real.exp (-s) + C * Real.exp (-(4 * s)))]
      exact Rhat_jet_abs_le h1 hl hb hc hcp hcp0 (hU s hs) hUm)
      (Toolkit.ii_W_sq_of_continuousOn hab hWc.continuousOn hFc.continuousOn)
      (Toolkit.ii_W_sq_of_continuousOn hab hWc.continuousOn hgc.continuousOn)
  -- Minkowski
  have hmk := Toolkit.wl2_add_le (W := W) (f := fun s => A * Real.exp (-s)) (g := fun s => C * Real.exp (-(4 * s))) hab hW
    (Toolkit.ii_W_sq_of_continuousOn hab hWc.continuousOn (by fun_prop))
    (Toolkit.ii_W_sq_of_continuousOn hab hWc.continuousOn (by fun_prop))
    ((by fun_prop : Continuous fun x => W x * (A * Real.exp (-x)) * (C * Real.exp (-(4 * x)))).intervalIntegrable _ _)
  rw [Toolkit.wl2_const_mul, Toolkit.wl2_const_mul, abs_of_nonneg hA, abs_of_nonneg hC] at hmk
  -- the two norms
  have n1 : wl2 W (Real.log 28) b (fun s => Real.exp (-s)) ≤ √(DP * IW) * (B.lam τ / ρ) := by
    refine Toolkit.wl2_le_of_sq_le (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hDP0 ((integral_nonneg fun σ =>
      mul_nonneg (WU_pos σ).le (Real.exp_pos _).le).trans hIW))]
    exact int_Psi_em2_le h1 hl hρ hab hDP hint hIW
  have n2 : wl2 W (Real.log 28) b (fun s => Real.exp (-(4 * s))) ≤
      √DP * E6 / (2 * 28 ^ 2) * (B.lam τ / ρ) ^ 2 := by
    have hE60 : 0 ≤ E6 := (Real.exp_pos _).le.trans hE6
    refine Toolkit.wl2_le_of_sq_le (by positivity) ?_
    refine (int_Psi_em8_le h1 hl hρ hab hDP).trans ?_
    have hE : Real.exp (6 / 5) ≤ E6 ^ 2 := by
      have : Real.exp (6 / 5) = Real.exp (3 / 5) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le hE6 2
    have e : (√DP * E6 / (2 * 28 ^ 2) * (B.lam τ / ρ) ^ 2) ^ 2 =
        DP * E6 ^ 2 * (B.lam τ / ρ) ^ 4 / (4 * 28 ^ 4) := by
      have hs := Real.sq_sqrt hDP0
      generalize B.lam τ / ρ = x
      rw [show (√DP * E6 / (2 * 28 ^ 2) * x ^ 2) ^ 2 = √DP ^ 2 * E6 ^ 2 * x ^ 4 / (4 * 28 ^ 4) by ring, hs]
    rw [e]
    have hx : 0 ≤ (B.lam τ / ρ) ^ 4 := by positivity
    gcongr
  calc wl2 W (Real.log 28) b F ≤ _ := hdom
    _ ≤ A * wl2 W (Real.log 28) b (fun s => Real.exp (-s)) + C * wl2 W (Real.log 28) b (fun s => Real.exp (-(4 * s))) := hmk
    _ ≤ A * (√(DP * IW) * (B.lam τ / ρ)) + C * (√DP * E6 / (2 * 28 ^ 2) * (B.lam τ / ρ) ^ 2) := by gcongr
    _ = phiForc bb cp Um DP IW E6 (B.lam τ / ρ) := by unfold phiForc; ring

/-! ### `|U₁| ≤ 9/100` on the support -/

theorem rpow_pExp_le40 {t T c : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hT1 : 1 ≤ T) (hc : 0 ≤ c)
    (hTc : T ≤ c ^ (40 : ℕ)) : t ^ pExp ≤ T * c := by
  have e1 : t ^ pExp ≤ T ^ pExp := Real.rpow_le_rpow ht htT (by norm_num [pExp])
  have e2 : T ^ pExp ≤ T ^ (1 + 1 / 40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num [pExp])
  have e3 : T ^ (1 + 1 / 40 : ℝ) = T * T ^ (1 / 40 : ℝ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  have e4 : T ^ (1 / 40 : ℝ) ≤ c := by
    have hle := Real.rpow_le_rpow (by linarith) hTc (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have hpow : (c ^ (40 : ℕ)) ^ (1 / 40 : ℝ) = c := by
      rw [← Real.rpow_natCast c 40, ← Real.rpow_mul hc]; norm_num
    linarith
  calc t ^ pExp ≤ T * T ^ (1 / 40 : ℝ) := by linarith
    _ ≤ T * c := mul_le_mul_of_nonneg_left e4 (by linarith)

/-- `|U₁(λ y)| ≤ 1.3056 · 1.5e-4 · T · c` for `λy ≤ Tλ₁`, `1 ≤ T ≤ c⁴⁰`. -/
theorem abs_U1At_le40 {α₁ lam1 lam y T c : ℝ} (hα : |α₁| ≤ 1.5e-4) (h1 : 0 < lam1) (hl : 0 < lam)
    (hy : 0 < y) (hT : lam * y ≤ T * lam1) (hT1 : 1 ≤ T) (hc : 0 ≤ c) (hTc : T ≤ c ^ (40 : ℕ)) :
    |U1At α₁ lam1 lam y| ≤ 816 / 625 * 1.5e-4 * (T * c) := by
  have ht_pos : 0 < lam * y / lam1 := div_pos (mul_pos hl hy) h1
  have htT : lam * y / lam1 ≤ T := by rw [div_le_iff₀ h1]; exact hT
  have hrp := rpow_pExp_le40 ht_pos.le htT hT1 hc hTc
  have hnn : 0 ≤ (lam * y / lam1) ^ pExp := Real.rpow_nonneg ht_pos.le _
  unfold U1At U1
  rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_pos (by norm_num [cU] : 0 < cU)]
  have hcU : cU * |α₁| ≤ 816 / 625 * 1.5e-4 := by
    rw [show cU = 816 / 625 from rfl]; exact mul_le_mul_of_nonneg_left hα (by norm_num)
  exact mul_le_mul hcU hrp hnn (by norm_num)

/-- **`|U₁| ≤ 9/100` on the support** `s ≤ ln(379.5λ₁/λ)` (`LU:102`: `U_max = 0.09`). -/
theorem U1s_abs_le {B : BSData} {τ s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hα : |B.alpha B.τ₁| ≤ alpha1)
    (hs : s ≤ Real.log (379.5 * B.lam1 / B.lam τ)) : |U1s B τ s| ≤ 9 / 100 := by
  have hy : Real.exp s ≤ 379.5 * B.lam1 / B.lam τ := by
    calc Real.exp s ≤ Real.exp (Real.log (379.5 * B.lam1 / B.lam τ)) := Real.exp_le_exp.2 hs
      _ = _ := Real.exp_log (by positivity)
  have hT : B.lam τ * Real.exp s ≤ 379.5 * B.lam1 := by rw [le_div_iff₀ hl] at hy; linarith
  have := abs_U1At_le40 (hα.trans (by norm_num [alpha1])) h1 hl (Real.exp_pos s) hT (by norm_num)
    (c := 1.161) (by norm_num) (by norm_num)
  exact this.trans (by norm_num)

/-- `|U₁| ≤ 1/80` on the inner ramp `s ≤ ln 56` (`u_export` ramp box `U = 1/80`). -/
theorem U1s_abs_le_ramp {B : BSData} {τ s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1)
    (hα : |B.alpha B.τ₁| ≤ alpha1) (hs : s ≤ Real.log 56) : |U1s B τ s| ≤ 1 / 80 := by
  have hy : Real.exp s ≤ 56 := by
    calc Real.exp s ≤ Real.exp (Real.log 56) := Real.exp_le_exp.2 hs
      _ = 56 := Real.exp_log (by norm_num)
  have hT : B.lam τ * Real.exp s ≤ 56 * B.lam1 := by nlinarith [Real.exp_pos s]
  have := abs_U1At_le40 (hα.trans (by norm_num [alpha1])) h1 hl (Real.exp_pos s) hT (by norm_num)
    (c := 1.106) (by norm_num) (by norm_num)
  exact this.trans (by norm_num)

/-! ### The time integral -/

section time

variable {B : BSData} {σ : ℝ}

/-- `cm := c⁻ = ¼ − ā`. -/
abbrev cm : ℝ := 1 / 4 - SA.abar

theorem cm_pos : 0 < cm := by unfold cm SA.abar; norm_num

/-- `λ(t) ≤ λ(t₀) e^{−c⁻(t − t₀)}` for `τ₁ ≤ t₀ ≤ t ≤ σ`. -/
theorem lam_le_exp (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ) {t0 t : ℝ}
    (ht0 : B.τ₁ ≤ t0) (h : t0 ≤ t) (ht : t ≤ σ) : B.lam t ≤ B.lam t0 * Real.exp (-(cm * (t - t0))) := by
  have hdx : ∀ x ∈ Icc B.τ₁ σ, HasDerivAt (fun y => B.lam y * Real.exp (cm * y))
      (-(1 / 4 - B.a x) * B.lam x * Real.exp (cm * id x) + B.lam x * (Real.exp (cm * id x) * (cm * 1))) x :=
    fun x hx => (hF x hx).lam_deriv.mul ((hasDerivAt_id x).const_mul cm).exp
  have hanti : AntitoneOn (fun x => B.lam x * Real.exp (cm * x)) (Icc B.τ₁ σ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact ((lam_continuousOn hF).mul (by fun_prop : Continuous fun x => Real.exp (cm * x)).continuousOn)
    · intro x hx; rw [interior_Icc] at hx
      exact (hdx x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hxI := Ioo_subset_Icc_self hx
      rw [(hdx x hxI).deriv]
      have ha : B.a x ≤ SA.abar := (abs_le.1 (hab x hxI).1).2
      have hl := hpos x hxI
      have he := Real.exp_pos (cm * id x)
      simp only [id] at he ⊢
      have : -(1 / 4 - B.a x) * B.lam x * Real.exp (cm * x) + B.lam x * (Real.exp (cm * x) * (cm * 1))
          = B.lam x * Real.exp (cm * x) * (B.a x - SA.abar) := by unfold cm; ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have := hanti ⟨ht0, h.trans ht⟩ ⟨ht0.trans h, ht⟩ h
  simp only at this
  have e : B.lam t0 * Real.exp (-(cm * (t - t0))) = B.lam t0 * Real.exp (cm * t0) * Real.exp (-(cm * t)) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [e]
  have h2 : B.lam t = B.lam t * Real.exp (cm * t) * Real.exp (-(cm * t)) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- **`∫_{t₀}^{τ} (λ/ρ)^k ≤ (λ(t₀)/ρ)^k/(kc⁻)`** (`LU:359`, `∫ y_ρ^{−k} ≤ y_c^{−k}/(kc⁻)`). -/
theorem int_lam_pow_le (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    {t0 τ ρ : ℝ} (ht0 : B.τ₁ ≤ t0) (h : t0 ≤ τ) (hτ : τ ≤ σ) (hρ : 0 < ρ) {k : ℕ} (hk : 0 < k) :
    ∫ t in t0..τ, (B.lam t / ρ) ^ k ≤ (B.lam t0 / ρ) ^ k / (k * cm) := by
  set x0 := B.lam t0 / ρ
  have hkc : 0 < (k : ℝ) * cm := mul_pos (by exact_mod_cast hk) cm_pos
  have hx0 : 0 ≤ x0 := div_nonneg (hpos t0 ⟨ht0, h.trans hτ⟩).le hρ.le
  have i1 : IntervalIntegrable (fun t => (B.lam t / ρ) ^ k) volume t0 τ :=
    (((lam_continuousOn hF).mono (Icc_subset_Icc ht0 hτ)).div_const ρ |>.pow k).intervalIntegrable_of_Icc h
  have hg : Continuous fun t => x0 ^ k * Real.exp (-(k * cm * (t - t0))) := by fun_prop
  have s1 : ∫ t in t0..τ, (B.lam t / ρ) ^ k ≤ ∫ t in t0..τ, x0 ^ k * Real.exp (-(k * cm * (t - t0))) := by
    refine intervalIntegral.integral_mono_on h i1 (hg.intervalIntegrable _ _) fun t ht => ?_
    have hl := lam_le_exp hF hpos hab ht0 ht.1 (ht.2.trans hτ)
    have hlt := hpos t ⟨ht0.trans ht.1, ht.2.trans hτ⟩
    have hb : B.lam t / ρ ≤ x0 * Real.exp (-(cm * (t - t0))) := by
      have e1 : x0 * Real.exp (-(cm * (t - t0))) = B.lam t0 * Real.exp (-(cm * (t - t0))) / ρ := by
        simp only [x0]; ring
      rw [e1]; exact div_le_div_of_nonneg_right hl hρ.le
    calc (B.lam t / ρ) ^ k ≤ (x0 * Real.exp (-(cm * (t - t0)))) ^ k :=
          pow_le_pow_left₀ (div_nonneg hlt.le hρ.le) hb k
      _ = x0 ^ k * Real.exp (-(k * cm * (t - t0))) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hd : ∀ t ∈ uIcc t0 τ, HasDerivAt (fun t => -(x0 ^ k * Real.exp (-(k * cm * (t - t0))) / (k * cm)))
      (x0 ^ k * Real.exp (-(k * cm * (t - t0)))) t := fun t _ => by
    have hk0 : (k : ℝ) * cm ≠ 0 := hkc.ne'
    have h0 : HasDerivAt (fun t => -((k : ℝ) * cm * (t - t0))) (-((k : ℝ) * cm)) t := by
      exact (((hasDerivAt_id t).sub_const t0).const_mul ((k : ℝ) * cm)).neg.congr_deriv (by ring)
    refine (((((Real.hasDerivAt_exp _).comp t h0).const_mul (x0 ^ k)).div_const ((k : ℝ) * cm)).neg).congr_deriv ?_
    field_simp
    have : (1 : ℝ) - 4 * SA.abar ≠ 0 := by norm_num [SA.abar]
    rw [mul_div_assoc, div_self this, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)] at s1
  have hpos' : 0 ≤ x0 ^ k * Real.exp (-(k * cm * (τ - t0))) / (k * cm) := by positivity
  have e0 : -(x0 ^ k * Real.exp (-(k * cm * (t0 - t0))) / (k * cm)) = -(x0 ^ k / (k * cm)) := by simp
  rw [e0] at s1
  linarith

/-- **`∫_{t₀}^{τ} φ_j ≤ Φ_j(y_c)`** with `y_c = ρ/λ(t₀)` (the replay's `Phi_exact`). -/
theorem forc_time_le (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    {t0 τ ρ cp Um DP IW E6 : ℝ} (ht0 : B.τ₁ ≤ t0) (h : t0 ≤ τ) (hτ : τ ≤ σ) (hρ : 0 < ρ)
    (hcp : 0 ≤ cp) (hUm : 0 ≤ Um) (hDP : 0 ≤ DP) (hIW : 0 ≤ IW) (hE6 : 0 ≤ E6) :
    ∫ t in t0..τ, phiForc SA.abar cp Um DP IW E6 (B.lam t / ρ) ≤ PhiForc cp Um DP IW E6 (ρ / B.lam t0) := by
  have hl0 := hpos t0 ⟨ht0, h.trans hτ⟩
  have hc := (lam_continuousOn hF).mono (Icc_subset_Icc ht0 hτ)
  have i1 : IntervalIntegrable (fun t => (B.lam t / ρ) ^ 1) volume t0 τ :=
    ((hc.div_const ρ).pow 1).intervalIntegrable_of_Icc h
  have i2 : IntervalIntegrable (fun t => (B.lam t / ρ) ^ 2) volume t0 τ :=
    ((hc.div_const ρ).pow 2).intervalIntegrable_of_Icc h
  set A := SA.abar * pExp * Um * √(DP * IW)
  set C := cp * Um * √DP * E6 / (2 * 28 ^ 2)
  have ha0 : (0 : ℝ) ≤ SA.abar := by norm_num [SA.abar]
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg ha0 (by norm_num [pExp])) hUm) (Real.sqrt_nonneg _)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcp hUm) (Real.sqrt_nonneg _)) hE6) (by norm_num)
  have e : (fun t => phiForc SA.abar cp Um DP IW E6 (B.lam t / ρ)) =
      fun t => A * (B.lam t / ρ) ^ 1 + C * (B.lam t / ρ) ^ 2 := by
    funext t; unfold phiForc; ring
  rw [e, intervalIntegral.integral_add (i1.const_mul A) (i2.const_mul C), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have b1 := int_lam_pow_le hF hpos hab ht0 h hτ hρ (k := 1) (by norm_num)
  have b2 := int_lam_pow_le hF hpos hab ht0 h hτ hρ (k := 2) (by norm_num)
  have hcm := cm_pos
  calc A * (∫ t in t0..τ, (B.lam t / ρ) ^ 1) + C * ∫ t in t0..τ, (B.lam t / ρ) ^ 2
      ≤ A * ((B.lam t0 / ρ) ^ 1 / ((1 : ℕ) * cm)) + C * ((B.lam t0 / ρ) ^ 2 / ((2 : ℕ) * cm)) := by gcongr
    _ = PhiForc cp Um DP IW E6 (ρ / B.lam t0) := by
        unfold PhiForc; simp only [A, C]; unfold cm; field_simp; ring

end time

/-! ### The Step 0 forcing pairing -/

/-- **`|∫ Ψ z_j ∂_s^jR̂| ≤ √𝔈_j · ‖∂_s^jR̂‖_Ψ`** on the support (`LU:285`: the forcing term is
`≤ 2√𝔈_j ‖∂_s^jR̂‖_Ψ`). -/
theorem forc_pair_le {B : BSData} {σ τ ρ cθ : ℝ} {j : ℕ} (hsm : smooth_input B σ) (hτ : τ ∈ Icc B.τ₁ σ)
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) :
    |∫ s in Real.log 28..Real.log (379.5 * B.lam1 / B.lam τ),
        PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s * iteratedDeriv j (Rhat B cθ τ) s| ≤
      √(energyU B.lam1 (B.lam τ) ρ (B.v τ) j) *
        wl2 (PsiU B.lam1 (B.lam τ) ρ) (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))
          (iteratedDeriv j (Rhat B cθ τ)) := by
  have h28 : Real.log 28 ≤ Real.log (379.5 * B.lam1 / B.lam τ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)
  have hY : Real.log (379.5 * B.lam1 / B.lam τ) < Real.log (B.Ymax τ) := by
    unfold BSData.Ymax
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by nlinarith) hl)
  have hsub : Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)) ⊆
      Ioo (Real.log 14) (Real.log (B.Ymax τ)) := fun s hs =>
    ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, lt_of_le_of_lt hs.2 hY⟩
  set W := PsiU B.lam1 (B.lam τ) ρ
  have hW : ∀ x ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)), 0 ≤ W x :=
    fun x _ => PsiU_nonneg _ _ _ _
  have hWc : Continuous W := continuous_PsiU h1 hl
  have hfc := (sDer_v_continuousOn hsm hτ h1 hl j).mono hsub
  have hgc := Rhat_jet_continuous (cθ := cθ) (j := j) h1 hl
  have H := Toolkit.abs_integral_W_mul_le h28 hW
    (Toolkit.ii_W_sq_of_continuousOn h28 hWc.continuousOn hfc)
    (Toolkit.ii_W_sq_of_continuousOn h28 hWc.continuousOn hgc.continuousOn)
    (((hWc.continuousOn.mul hfc).mul hgc.continuousOn).intervalIntegrable_of_Icc h28)
  exact H

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.forc_wl2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forc_wl2_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.forc_time_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forc_time_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.forc_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms forc_pair_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.U1s_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms U1s_abs_le

end CWFlow.Hairclip.Step3.LemmaU
