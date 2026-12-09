import CWFlow.Hairclip.HJW.Num
import CWFlow.Hairclip.Glue.HairConstsW2

/-!
# HJW (4/5): time integration — `θ∫NEGV ≤ X_c + X_s T` on every window of a trajectory (table `A15`)

`G_HJW_REPORT.md` §2 ("the whole window is integrated at once, so `Λ(τ_t)` cancels"), route `U_L1` of
`HJW_REPORT.md` item 8 (here with `½Λ(t₀) ≤ ½L_U`, which is `≤` the stage's `½(max(L_U, N) + 2C′)`).

On a window `[t_a, t_b] ⊆ [τ₁, σ]` of a trajectory with the trajectory hypotheses (`Cells.TrajHyp` for `A15`,
`Cells.totS`) and the B1(a,b) bounds `|α| ≤ ᾱ`, `Λ ≤ L̄ + 2C′`:

* pointwise (`HJW/Phi.lean`): `tot + θ·NEGV ≤ H-part + Φ(|α|)`;
  - everywhere (`ᾱ ≤ α_U`, `L̄ + 2C′ ≤ L_U`; option-U cell): `≤ C_M = max(r₁ᵁ,0)L_U + Φ_U`;
  - in the tail `τ ≥ τ_t = τ₁ + τ_M` (`ᾱ = κ√ℓ`, `L̄ = ℓ ≤ N`; anchor cell, `r₁* < 0`):
    `≤ Φ(|α|) ≤ (|α|/a*)²Φ(a*) ≤ c_T ℓ ≤ c_T(L_F + N e^{−ρ(τ−τ_t)})`;
* split at `m = max(t_a, min(t_b, τ_t))`: march piece `≤ C_M τ_M`, tail piece `≤ c_T(L_F T + N/ρ)`;
* energy (`TrajHyp.energy`, `flux_win`): `−∫tot ≤ ½Λ(t_a) + F₀T + C′ ≤ ½L_U + F₀T + 2C′/2`.

No sorry/axiom; the only certificate used is `HJWCert`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.HJW

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells

/-! ### The tail form of the barriers -/

theorem lbarL_tail (T : Table) : ∀ (L : List Step) (t0 τ : ℝ), (∀ s ∈ L, (0 : ℝ) ≤ s.D) →
    t0 + (L.map fun s => (s.D : ℝ)).sum ≤ τ →
    T.LbarL L t0 τ = max (T.tail.LF : ℝ)
      ((T.tail.N : ℝ) * Real.exp (-(T.tail.rho : ℝ) * (τ - (t0 + (L.map fun s => (s.D : ℝ)).sum)))) := by
  intro L
  induction L with
  | nil => intro t0 τ _ _; simp [Table.LbarL]
  | cons s rest ih =>
    intro t0 τ hD hτ
    have hs : (0 : ℝ) ≤ s.D := hD s List.mem_cons_self
    have hD' : ∀ s' ∈ rest, (0 : ℝ) ≤ s'.D := fun s' hs' => hD s' (List.mem_cons_of_mem _ hs')
    have hr : 0 ≤ (rest.map fun s => (s.D : ℝ)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hy; exact hD' s' hs'
    simp only [List.map_cons, List.sum_cons] at hτ ⊢
    simp only [Table.LbarL]
    rw [if_neg (by linarith), ih (t0 + s.D) τ hD' (by linarith), add_assoc]

theorem abarL_tail (T : Table) : ∀ (L : List Step) (t0 τ : ℝ), (∀ s ∈ L, (0 : ℝ) ≤ s.D) →
    t0 + (L.map fun s => (s.D : ℝ)).sum ≤ τ →
    T.abarL L t0 τ = (T.tail.kappa : ℝ) * Real.sqrt (max (T.tail.LF : ℝ)
      ((T.tail.N : ℝ) * Real.exp (-(T.tail.rho : ℝ) * (τ - (t0 + (L.map fun s => (s.D : ℝ)).sum))))) := by
  intro L
  induction L with
  | nil => intro t0 τ _ _; simp [Table.abarL]
  | cons s rest ih =>
    intro t0 τ hD hτ
    have hs : (0 : ℝ) ≤ s.D := hD s List.mem_cons_self
    have hD' : ∀ s' ∈ rest, (0 : ℝ) ≤ s'.D := fun s' hs' => hD s' (List.mem_cons_of_mem _ hs')
    have hr : 0 ≤ (rest.map fun s => (s.D : ℝ)).sum := List.sum_nonneg fun y hy => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hy; exact hD' s' hs'
    simp only [List.map_cons, List.sum_cons] at hτ ⊢
    simp only [Table.abarL]
    rw [if_neg (by linarith), ih (t0 + s.D) τ hD' (by linarith), add_assoc]

/-- `ℓ(τ)` of `A15` with tail start `τ_t`. -/
def ellT (τt τ : ℝ) : ℝ :=
  max (A15.table.tail.LF : ℝ) ((A15.table.tail.N : ℝ) * Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt)))

theorem A15_Lbar_tail {τ₁ τ : ℝ} (h : τ₁ + tauM ≤ τ) : A15.table.Lbar τ₁ τ = ellT (τ₁ + tauM) τ := by
  unfold Table.Lbar ellT
  rw [lbarL_tail _ _ τ₁ τ A15_D_nonneg (by rw [A15_sumD]; exact h), A15_sumD]

theorem A15_abar_tail {τ₁ τ : ℝ} (h : τ₁ + tauM ≤ τ) :
    A15.table.abar τ₁ τ = (A15.table.tail.kappa : ℝ) * Real.sqrt (ellT (τ₁ + tauM) τ) := by
  unfold Table.abar ellT
  rw [abarL_tail _ _ τ₁ τ A15_D_nonneg (by rw [A15_sumD]; exact h), A15_sumD]

/-! ### Uniform bounds on the barriers -/

private theorem A15_tail_facts :
    (0 : ℝ) < A15.table.tail.rho ∧ (0 : ℝ) < A15.table.tail.LF ∧
      (A15.table.tail.LF : ℝ) ≤ A15.table.tail.N ∧ (0 : ℝ) < A15.table.tail.kappa ∧ 0 < A15.table.nexp ∧
      A15.table.ac.nonnegB = true ∧ A15.table.marchCheck A15.table.steps = true ∧ (0 : ℝ) ≤ A15.table.twoC := by
  obtain ⟨hnn, hst, hmarch, htl⟩ := Cells.tableCheck_parts _ Cells.tableCheck_A15
  have hn := (Cells.startCheck_real _ hst).1
  have htc : (0 : ℝ) ≤ A15.table.twoC := by
    have : (0 : ℚ) ≤ A15.table.twoC := by decide +kernel
    exact_mod_cast this
  obtain ⟨-, -, hρ, -, -, -, hLF0, hLFN, -, -, hκ, -⟩ := Cells.tailCheck_real _ hnn htl 0 le_rfl htc
  exact ⟨hρ, hLF0, hLFN, hκ, hn, hnn, hmarch, htc⟩

theorem A15_kappa_sqrtN_le_aT : (A15.table.tail.kappa : ℝ) * Real.sqrt A15.table.tail.N ≤ (aT : ℝ) := by
  have hκ := A15_tail_facts.2.2.2.1
  have haT : (0 : ℝ) ≤ (aT : ℝ) := by norm_num [aT]
  rw [show (A15.table.tail.kappa : ℝ) * Real.sqrt A15.table.tail.N =
      Real.sqrt ((A15.table.tail.kappa : ℝ) ^ 2 * A15.table.tail.N) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ.le]]
  calc Real.sqrt ((A15.table.tail.kappa : ℝ) ^ 2 * A15.table.tail.N) ≤ Real.sqrt ((aT : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt A15_kappaN_le_aT
    _ = aT := Real.sqrt_sq haT

/-- `ᾱ(τ) ≤ α_U` for `τ ≥ τ₁`. -/
theorem A15_abar_le_aU {τ₁ τ : ℝ} (h : τ₁ ≤ τ) : A15.table.abar τ₁ τ ≤ (aU : ℝ) := by
  obtain ⟨hρ, hLF0, hLFN, hκ, hn, hnn, hmarch, htc⟩ := A15_tail_facts
  exact Glue.abarL_le _ hn hnn htc (A15_kappa_sqrtN_le_aT.trans A15_aT_le_aU) hκ hLFN (hLF0.le.trans hLFN) hρ
    _ hmarch A15_au_le_aU τ₁ τ h

/-- `L̄(τ) + 2C′ ≤ L_U` for `τ ≥ τ₁`. -/
theorem A15_Lbar_le_LU {τ₁ τ : ℝ} (h : τ₁ ≤ τ) : A15.table.Lbar τ₁ τ + A15.table.twoC ≤ (LU : ℝ) := by
  obtain ⟨hρ, hLF0, hLFN, -, hn, hnn, hmarch, htc⟩ := A15_tail_facts
  exact Glue.lbarL_add_twoC_le _ hn hnn htc A15_N_twoC_le_LU hLFN (hLF0.le.trans hLFN) hρ _ hmarch
    A15_hi_le_LU τ₁ τ h

/-! ### Pointwise bounds -/

theorem PhiL_nonneg (al : ℝ) : 0 ≤ PhiL al := by
  have hd : (0 : ℝ) < deltaH := by norm_num [deltaH]
  have t : ∀ {l n : ℝ}, 0 < n → 0 ≤ l ^ 2 / (4 * deltaH * n) := fun hn =>
    div_nonneg (sq_nonneg _) (by positivity)
  unfold PhiL
  have := t (l := lA al) nA_pos; have := t (l := lB al) nB_pos; have := t (l := lD al) nD_pos
  have := t (l := lV0 al) nV0_pos; have := t (l := lV2 al) nV2_pos; have := t (l := lV4 al) nV4_pos
  linarith

/-- **March pointwise bound**: `tot + θ·NEGV ≤ C_M` for `0 ≤ α ≤ α_U`, `x ≥ 0`, `Lyap(x) ≤ L_U`. -/
theorem march_pt (hC : HJWCert) {a : ℝ} {x : VState} (ha0 : 0 ≤ a) (ha : a ≤ (aU : ℝ)) (hx : x.Nonneg)
    (hL : lyap x ≤ (LU : ℝ)) : totS a x + thetaH * NEGV (normsOfVState x) ≤ CM := by
  have h1 := totS_add_theta_le ha0 hx
  have h2 : hPart a x ≤ max (r1U : ℝ) 0 * (LU : ℝ) := hC.march a x ha0 ha hx hL
  have haU : (0 : ℝ) < (aU : ℝ) := by norm_num [aU]
  have hs := PhiL_scale ha0 ha
  have hP0 := PhiL_nonneg (aU : ℝ)
  have ha2 : a ^ 2 ≤ (aU : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h3 : (aU : ℝ) ^ 2 * PhiL a ≤ (aU : ℝ) ^ 2 * PhiL (aU : ℝ) :=
    hs.trans (mul_le_mul_of_nonneg_right ha2 hP0)
  have h4 : PhiL a ≤ PhiL (aU : ℝ) := le_of_mul_le_mul_left h3 (by positivity)
  have h5 := PhiL_aU_le
  unfold CM; linarith

/-- **Tail pointwise bound**: `tot + θ·NEGV ≤ c_T ℓ` for `0 ≤ α ≤ κ√ℓ`, `0 ≤ ℓ ≤ N`, `x ≥ 0`, `Lyap(x) ≤ L_T`. -/
theorem tail_pt (hC : HJWCert) {a l : ℝ} {x : VState} (ha0 : 0 ≤ a)
    (hal : a ≤ (A15.table.tail.kappa : ℝ) * Real.sqrt l) (hl0 : 0 ≤ l) (hlN : l ≤ A15.table.tail.N)
    (hx : x.Nonneg) (hL : lyap x ≤ (LT : ℝ)) : totS a x + thetaH * NEGV (normsOfVState x) ≤ cT * l := by
  have hκ := A15_tail_facts.2.2.2.1
  have haT : a ≤ (aT : ℝ) := by
    refine hal.trans (le_trans ?_ A15_kappa_sqrtN_le_aT)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlN) hκ.le
  have h1 := totS_add_theta_le ha0 hx
  have h2 : hPart a x ≤ max (r1T : ℝ) 0 * (LT : ℝ) := hC.anchor a x ha0 haT hx hL
  have hr : max (r1T : ℝ) 0 = 0 := max_eq_right (by norm_num [r1T])
  rw [hr, zero_mul] at h2
  have haT0 : (0 : ℝ) < (aT : ℝ) := by norm_num [aT]
  have hs := PhiL_scale ha0 haT
  have hP0 := PhiL_nonneg (aT : ℝ)
  have ha2 : a ^ 2 ≤ (A15.table.tail.kappa : ℝ) ^ 2 * l := by
    have := pow_le_pow_left₀ ha0 hal 2
    rwa [mul_pow, Real.sq_sqrt hl0] at this
  have h3 : (aT : ℝ) ^ 2 * PhiL a ≤ (A15.table.tail.kappa : ℝ) ^ 2 * l * PhiT := by
    calc (aT : ℝ) ^ 2 * PhiL a ≤ a ^ 2 * PhiL (aT : ℝ) := hs
      _ ≤ (A15.table.tail.kappa : ℝ) ^ 2 * l * PhiL (aT : ℝ) := mul_le_mul_of_nonneg_right ha2 hP0
      _ ≤ (A15.table.tail.kappa : ℝ) ^ 2 * l * PhiT :=
          mul_le_mul_of_nonneg_left PhiL_aT_le (mul_nonneg (sq_nonneg _) hl0)
  have h4 : PhiL a ≤ cT * l := by
    unfold cT
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### The exponential integral -/

theorem integral_exp_tail_le {ρ τt u v : ℝ} (hρ : 0 < ρ) (hu : τt ≤ u) :
    ∫ τ in u..v, Real.exp (-ρ * (τ - τt)) ≤ 1 / ρ := by
  have hd : ∀ y : ℝ, HasDerivAt (fun τ => -Real.exp (-ρ * (τ - τt)) / ρ) (Real.exp (-ρ * (y - τt))) y := by
    intro y
    have h1 : HasDerivAt (fun τ => -ρ * (τ - τt)) (-ρ) y := by
      simpa using ((hasDerivAt_id y).sub_const τt).const_mul (-ρ)
    have h2 := ((Real.hasDerivAt_exp _).comp y h1).neg.div_const ρ
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have e : -(Real.exp (-ρ * (y - τt)) * -ρ) / ρ = Real.exp (-ρ * (y - τt)) := by field_simp
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)]
  have e1 : Real.exp (-ρ * (u - τt)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : 0 < Real.exp (-ρ * (v - τt)) := Real.exp_pos _
  rw [show -Real.exp (-ρ * (v - τt)) / ρ - -Real.exp (-ρ * (u - τt)) / ρ =
      (Real.exp (-ρ * (u - τt)) - Real.exp (-ρ * (v - τt))) / ρ by ring]
  exact div_le_div_of_nonneg_right (by linarith) hρ.le

/-! ### The window inequality -/

/-- **`θ∫NEGV ≤ X_c + X_s T`** on every window `[t_a, t_b] ⊆ [τ₁, σ]` of a trajectory of the table `A15` with the
verifier RHS `Cells.totS`, the B1(a,b) bounds, and `HJWCert`. -/
theorem negv_window (hC : HJWCert) {τ₁ σ s Cp Sp : ℝ} {tr : Traj}
    (hT : TrajHyp A15.table totS τ₁ σ s Cp Sp tr)
    (hB : ∀ τ ∈ Icc τ₁ σ, |tr.al τ| ≤ A15.table.abar τ₁ τ ∧ tr.Λ τ ≤ A15.table.Lbar τ₁ τ + A15.table.twoC)
    (hV : IntervalIntegrable (fun τ => NEGV (normsOfVState (tr.x τ))) volume τ₁ σ)
    {ta tb : ℝ} (h1 : τ₁ ≤ ta) (h2 : ta ≤ tb) (h3 : tb ≤ σ) :
    thetaH * ∫ τ in ta..tb, NEGV (normsOfVState (tr.x τ)) ≤ XcH + XsH * (tb - ta) := by
  set G : ℝ → ℝ := fun τ => totS |tr.al τ| (tr.x τ) with hGdef
  set V : ℝ → ℝ := fun τ => NEGV (normsOfVState (tr.x τ)) with hVdef
  set f : ℝ → ℝ := fun τ => G τ + thetaH * V τ with hfdef
  set τt : ℝ := τ₁ + tauM with hτt
  have hsσ : τ₁ ≤ σ := h1.trans (h2.trans h3)
  -- integrability on subwindows
  have hsub : ∀ {c d : ℝ}, τ₁ ≤ c → c ≤ d → d ≤ σ → uIcc c d ⊆ uIcc τ₁ σ := fun hc hcd hd => by
    rw [uIcc_of_le hcd, uIcc_of_le hsσ]; exact Icc_subset_Icc hc hd
  have hGi : ∀ {c d : ℝ}, τ₁ ≤ c → c ≤ d → d ≤ σ → IntervalIntegrable G volume c d :=
    fun hc hcd hd => hT.G_int.mono_set (hsub hc hcd hd)
  have hVi : ∀ {c d : ℝ}, τ₁ ≤ c → c ≤ d → d ≤ σ → IntervalIntegrable V volume c d :=
    fun hc hcd hd => hV.mono_set (hsub hc hcd hd)
  have hfi : ∀ {c d : ℝ}, τ₁ ≤ c → c ≤ d → d ≤ σ → IntervalIntegrable f volume c d :=
    fun hc hcd hd => (hGi hc hcd hd).add ((hVi hc hcd hd).const_mul thetaH)
  -- pointwise
  have hM : 0 ≤ tauM := by norm_num [tauM]
  have pm : ∀ τ ∈ Icc τ₁ σ, f τ ≤ CM := by
    intro τ hτ
    obtain ⟨ha, hL⟩ := hB τ hτ
    have hx := hT.x_nonneg τ hτ
    have hl : lyap (tr.x τ) ≤ (LU : ℝ) := by
      rw [hT.lyap_eq τ hτ]; exact hL.trans (A15_Lbar_le_LU hτ.1)
    exact march_pt hC (abs_nonneg _) (ha.trans (A15_abar_le_aU hτ.1)) hx hl
  obtain ⟨hρ, hLF0, hLFN, hκ, -⟩ := A15_tail_facts
  have pt : ∀ τ ∈ Icc τ₁ σ, τt ≤ τ →
      f τ ≤ cT * ((A15.table.tail.LF : ℝ) + A15.table.tail.N * Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt))) := by
    intro τ hτ hτt
    obtain ⟨ha, hL⟩ := hB τ hτ
    rw [A15_abar_tail hτt] at ha
    rw [A15_Lbar_tail hτt] at hL
    have hx := hT.x_nonneg τ hτ
    have he0 : 0 ≤ Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt)) := (Real.exp_pos _).le
    have he1 : Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hN0 : (0 : ℝ) ≤ A15.table.tail.N := hLF0.le.trans hLFN
    have hlN : ellT τt τ ≤ A15.table.tail.N := max_le hLFN (mul_le_of_le_one_right hN0 he1)
    have hl0 : 0 ≤ ellT τt τ := hLF0.le.trans (le_max_left _ _)
    have hlyap : lyap (tr.x τ) ≤ (LT : ℝ) := by
      rw [hT.lyap_eq τ hτ]; linarith [A15_N_twoC_le_LT]
    have := tail_pt hC (abs_nonneg _) ha hl0 hlN hx hlyap
    have hle : ellT τt τ ≤ (A15.table.tail.LF : ℝ) + A15.table.tail.N * Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt)) :=
      max_le (by nlinarith) (by linarith [hLF0])
    exact this.trans (mul_le_mul_of_nonneg_left hle cT_nonneg)
  -- the split point
  set m : ℝ := max ta (min tb τt) with hmdef
  have hta_m : ta ≤ m := le_max_left _ _
  have hm_tb : m ≤ tb := max_le h2 (min_le_left _ _)
  have hsplit : ∫ τ in ta..tb, f τ = (∫ τ in ta..m, f τ) + ∫ τ in m..tb, f τ :=
    (intervalIntegral.integral_add_adjacent_intervals (hfi h1 hta_m (hm_tb.trans h3)) (hfi (h1.trans hta_m) hm_tb h3)).symm
  -- march piece
  have hP1 : ∫ τ in ta..m, f τ ≤ CM * tauM := by
    have hle : ∫ τ in ta..m, f τ ≤ ∫ _τ in ta..m, CM :=
      intervalIntegral.integral_mono_on hta_m (hfi h1 hta_m (hm_tb.trans h3)) intervalIntegrable_const
        fun τ hτ => pm τ ⟨h1.trans hτ.1, hτ.2.trans (hm_tb.trans h3)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : m - ta ≤ tauM := by
      rcases le_total τt ta with hc | hc
      · have : m = ta := max_eq_left ((min_le_right _ _).trans hc)
        rw [this]; linarith
      · have : m ≤ τt := max_le hc (min_le_right _ _)
        linarith
    exact hle.trans (mul_comm (m - ta) CM ▸ mul_le_mul_of_nonneg_left hlen CM_nonneg)
  -- tail piece
  have hP2 : ∫ τ in m..tb, f τ ≤ cT * (A15.table.tail.LF : ℝ) * (tb - ta)
      + cT * (A15.table.tail.N : ℝ) / (A15.table.tail.rho : ℝ) := by
    have hcTLF : 0 ≤ cT * (A15.table.tail.LF : ℝ) := mul_nonneg cT_nonneg hLF0.le
    have hcTN : 0 ≤ cT * (A15.table.tail.N : ℝ) / (A15.table.tail.rho : ℝ) :=
      div_nonneg (mul_nonneg cT_nonneg (hLF0.le.trans hLFN)) hρ.le
    by_cases hc : τt ≤ m
    · have hg : IntervalIntegrable (fun τ => cT * ((A15.table.tail.LF : ℝ)
          + A15.table.tail.N * Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt)))) volume m tb :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hle := intervalIntegral.integral_mono_on hm_tb (hfi (h1.trans hta_m) hm_tb h3) hg
        fun τ hτ => pt τ ⟨h1.trans (hta_m.trans hτ.1), hτ.2.trans h3⟩ (hc.trans hτ.1)
      have hexp := integral_exp_tail_le (u := m) (v := tb) (τt := τt) hρ hc
      have he : IntervalIntegrable (fun τ => Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt))) volume m tb :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const (he.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul] at hle
      have hN0 : (0 : ℝ) ≤ A15.table.tail.N := hLF0.le.trans hLFN
      have h4 : (A15.table.tail.N : ℝ) * ∫ τ in m..tb, Real.exp (-(A15.table.tail.rho : ℝ) * (τ - τt))
          ≤ A15.table.tail.N / A15.table.tail.rho := by
        have := mul_le_mul_of_nonneg_left hexp hN0
        rwa [mul_one_div] at this
      have h5 : cT * ((tb - m) * (A15.table.tail.LF : ℝ)) ≤ cT * (A15.table.tail.LF : ℝ) * (tb - ta) := by
        have : (tb - m) * (A15.table.tail.LF : ℝ) ≤ (tb - ta) * A15.table.tail.LF :=
          mul_le_mul_of_nonneg_right (by linarith) hLF0.le
        nlinarith [cT_nonneg]
      have h6 := mul_le_mul_of_nonneg_left h4 cT_nonneg
      rw [mul_div_assoc'] at h6
      nlinarith
    · have : m = tb := by
        have hmin : min tb τt = tb := by
          by_contra hne
          have : min tb τt = τt := (min_choice tb τt).resolve_left hne
          exact hc (this ▸ le_max_right ta _)
        rw [hmdef, hmin, max_eq_right h2]
      rw [this, intervalIntegral.integral_same]
      positivity
  -- integral of f
  have hfsplit : ∫ τ in ta..tb, f τ = (∫ τ in ta..tb, G τ) + thetaH * ∫ τ in ta..tb, V τ := by
    rw [intervalIntegral.integral_add (hGi h1 h2 h3) ((hVi h1 h2 h3).const_mul thetaH), intervalIntegral.integral_const_mul]
  -- the energy inequality
  have hE := hT.energy ta tb h1 h2 h3
  have hφ := hT.flux_win ta tb h1 h2 h3
  have hφi : IntervalIntegrable tr.φ volume ta tb := hT.φ_int.mono_set (hsub h1 h2 h3)
  have hEi : ∫ u in ta..tb, (totS |tr.al u| (tr.x u) + (A15.table.F0 : ℝ) - s + tr.φ u)
      = (∫ u in ta..tb, G u) + ((A15.table.F0 : ℝ) - s) * (tb - ta) + ∫ u in ta..tb, tr.φ u := by
    have hc1 : IntervalIntegrable (fun u => G u + (A15.table.F0 : ℝ) - s) volume ta tb :=
      ((hGi h1 h2 h3).add intervalIntegrable_const).sub intervalIntegrable_const
    have e1 : (fun u => totS |tr.al u| (tr.x u) + (A15.table.F0 : ℝ) - s + tr.φ u)
        = fun u => (G u + (A15.table.F0 : ℝ) - s) + tr.φ u := rfl
    rw [e1, intervalIntegral.integral_add hc1 hφi, intervalIntegral.integral_sub ((hGi h1 h2 h3).add intervalIntegrable_const)
      intervalIntegrable_const, intervalIntegral.integral_add (hGi h1 h2 h3) intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  rw [hEi] at hE
  have hΛb : 0 ≤ tr.Λ tb := by
    rw [← hT.lyap_eq tb ⟨h1.trans h2, h3⟩]; exact lyap_nonneg
  have hΛa : tr.Λ ta ≤ (LU : ℝ) := (hB ta ⟨h1, h2.trans h3⟩).2.trans (A15_Lbar_le_LU h1)
  have hCp := hT.Cp_le
  have hSp := hT.Sp_le
  have hTt : 0 ≤ tb - ta := by linarith
  have hSpT : Sp * (tb - ta) ≤ s * (tb - ta) := mul_le_mul_of_nonneg_right hSp hTt
  have hftot : ∫ τ in ta..tb, f τ ≤ CM * tauM + cT * (A15.table.tail.LF : ℝ) * (tb - ta)
      + cT * (A15.table.tail.N : ℝ) / (A15.table.tail.rho : ℝ) := by
    rw [hsplit]; linarith
  rw [hfsplit] at hftot
  show thetaH * ∫ τ in ta..tb, V τ ≤ XcH + XsH * (tb - ta)
  unfold XcH XsH
  nlinarith

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.HJW.negv_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms negv_window
/-- info: 'CWFlow.Hairclip.HJW.A15_Lbar_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A15_Lbar_tail
/-- info: 'CWFlow.Hairclip.HJW.A15_abar_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A15_abar_tail

end CWFlow.Hairclip.HJW
