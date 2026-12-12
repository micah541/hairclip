import CWFlow.Hairclip.LemmaU.PUArithLit
import CWFlow.Hairclip.LemmaU.ConvGeom
import CWFlow.Hairclip.LemmaU.WJ.WeightMisc
import CWFlow.Hairclip.LemmaU.WJ.WeightBridge
import CWFlow.Hairclip.Glue.LemmaNCore

/-!
# Lemma U, unit M8b: launched centres and **Lemma launch (b)** (late centres)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M8B/` (review `R_PUS/REVIEW_PUS.md` F-2). New file; nothing existing is
edited. `LU:n` = `lemmaU_v44.tex` line `n`.

* `launched_of_ge` (IVT on `λ`): every `ρ ∈ [56λ(τ), 253λ₁]`, `ρ > 0`, is launched by `τ`.
* `launched_facts`: a centre launched at `t` has `ρ ≤ 253λ₁`, `ln(ρ/λ(t)) ≥ ln 56`, `λ(t) ≤ λ₁`, `56λ(t) ≤ ρ`.
* `launchTime_exists`: the launch time `τ_ρ` (`τ₁` for present centres, `ρ = 56λ(τ_ρ)` for late ones), after which
  the centre stays launched.
* **`energy_late_le`** (Lemma launch (b), `LU:150–160`): at `τ_ρ` with `ρ = 56λ(τ_ρ)`,
  `𝔈^ρ_j(τ_ρ) ≤ launchLate puLit K.Eh K.Bh j = (√(C_A^D Ê_j) + √Δ^in_j)² + q^D·2B̂_j`, from `BS σ` (the neighbours,
  B3U(a) at `τ_ρ`: `𝔈^{ρ'} ≤ 2B̂`), `UInputs` (`E^A ≤ Ê`, Lemma dU) and `QLink QHair` (`C_A^D`, `q^D`, `Δ^in`).
* **`launchSpec_late`**: `LaunchSpec uLit_late B (56λ(τ_ρ)) τ_ρ` for `HairKEq K`.
* `launchSpec_present`: `LaunchSpec U B ρ τ₁` for a present centre in a `y_c`-cell from Lemma launch (a)
  (`Launch.launch_cell`).

Status (M8b, 2026-12-12): this file is unit 1 and is complete as stated. The rest of M8b is in `PUReg` (the `UReg`,
`OuterTimeHyp`, `OuterPtHyp` producers), `PULaunchGlue` and `PULaunchDispatch` (the dispatcher for M9:
`Launched` ⟹ `τ_ρ`, `U` (`uLit_late` or a present cell), `LaunchSpec U B ρ τ_ρ`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.L2

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### Launched centres -/

section launched

variable {B : BSData} {σ : ℝ}

/-- **IVT for launch times**: every `ρ ∈ [56λ(τ), r_χλ₁]`, `ρ > 0`, is launched by `τ`. -/
theorem launched_of_ge (hF : frame_input B σ) {τ ρ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (h0 : 0 < ρ)
    (hlo : 56 * B.lam τ ≤ ρ) (hhi : ρ ≤ rChi * B.lam1) : Launched B.lam1 B.lam B.τ₁ τ ρ := by
  by_cases h : 56 * B.lam1 ≤ ρ
  · exact ⟨h0, hhi, Or.inl h⟩
  · push_neg at h
    have hc : ContinuousOn B.lam (Icc B.τ₁ τ) := (lam_continuousOn hF).mono (Icc_subset_Icc_right hτ.2)
    have e1 : B.lam B.τ₁ = B.lam1 := rfl
    have hmem : ρ / 56 ∈ Icc (B.lam τ) (B.lam B.τ₁) := by
      rw [e1]
      constructor
      · rw [le_div_iff₀ (by norm_num)]; linarith
      · rw [div_le_iff₀ (by norm_num)]; linarith
    obtain ⟨τ', hτ', e⟩ := intermediate_value_Icc' hτ.1 hc hmem
    exact ⟨h0, hhi, Or.inr ⟨τ', hτ', by rw [e]; ring⟩⟩

/-- The facts used by the forks for a centre launched at `t ∈ [τ₁, σ]`. -/
theorem launched_facts (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ) {t ρ : ℝ}
    (ht : t ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ t ρ) :
    0 < ρ ∧ ρ ≤ 253 * B.lam1 ∧ Real.log 56 ≤ Real.log (ρ / B.lam t) ∧ B.lam t ≤ B.lam1 ∧
      56 * B.lam t ≤ ρ := by
  have hle := lam_le_lam1 hF hpos hab ht
  have hanti : AntitoneOn B.lam (Icc B.τ₁ t) := (lam_antitoneOn hF hpos hab).mono (Icc_subset_Icc_right ht.2)
  have h56 := WJ.rho_ge56_of_launched hL hanti hle
  have hl := hpos t ht
  have hr := hL.2.1
  unfold rChi at hr
  exact ⟨hL.1, hr, Real.log_le_log (by norm_num) ((le_div_iff₀ hl).2 (by linarith)), hle, h56⟩

/-- **The launch time** of a centre launched by `τ`: `τ_ρ = τ₁` (present) or `ρ = 56λ(τ_ρ)` (late); the centre is
launched at every later time. -/
theorem launchTime_exists {τ ρ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ τ ρ) :
    ∃ τρ ∈ Icc B.τ₁ τ, ((τρ = B.τ₁ ∧ 56 * B.lam1 ≤ ρ) ∨ ρ = 56 * B.lam τρ) ∧
      ∀ t, τρ ≤ t → Launched B.lam1 B.lam B.τ₁ t ρ := by
  obtain ⟨h0, h1, h | ⟨τρ, hτρ, e⟩⟩ := hL
  · exact ⟨B.τ₁, ⟨le_rfl, hτ.1⟩, Or.inl ⟨rfl, h⟩, fun t _ => ⟨h0, h1, Or.inl h⟩⟩
  · exact ⟨τρ, hτρ, Or.inr e, fun t ht => ⟨h0, h1, Or.inr ⟨τρ, ⟨hτρ.1, ht⟩, e⟩⟩⟩

end launched

/-! ### Small facts -/

theorem log56_le_log350 : Real.log 56 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)

theorem half_ell1_le : ell1 / 2 ≤ Real.log (350 / 56) := by
  have h1 : ell1 ≤ Real.log (350 / 56) := by unfold ell1; exact Real.log_le_log (by norm_num) (by norm_num)
  have := ell1_pos
  linarith

theorem log350_sub_log56 : Real.log 350 - Real.log 56 = Real.log (350 / 56) := by
  rw [Real.log_div (by norm_num) (by norm_num)]

theorem qDSeries_nonneg (i : ℕ) : 0 ≤ qDSeries i := (WU_pos _).le

theorem din_link (hQ : QLink QHair) {j : ℕ} (hj : j < 3) : T_Delta_in j ≤ puLit.Din j := by
  interval_cases j
  · exact hQ.Delta_in_0
  · exact hQ.Delta_in_1
  · exact hQ.Delta_in_2

theorem puLit_Din_nonneg {j : ℕ} (hj : j < 3) : 0 ≤ puLit.Din j := by
  interval_cases j <;> norm_num [puLit, QHair]

theorem puLit_CAD_nonneg : 0 ≤ puLit.CAD := by norm_num [puLit, QHair]

theorem puLit_qD_nonneg : 0 ≤ puLit.qD := by norm_num [puLit, QHair]

theorem continuous_W56 : Continuous fun s : ℝ => WU (s - Real.log 56) * DU s * phiU s :=
  ((continuous_WU.comp (continuous_id.sub continuous_const)).mul continuous_DU).mul continuous_phiU

theorem continuous_etaA_exp : Continuous fun s : ℝ => etaA (Real.exp s) := by
  have hss : Continuous LemmaO.sstep := LemmaO.contDiff_sstep.continuous
  unfold etaA etaIn etaOut
  exact (hss.comp (((Real.continuous_exp.div_const 14).log fun s => by positivity).div_const _)).mul
    (continuous_const.sub (hss.comp (((Real.continuous_exp.div_const 350).log fun s => by positivity).div_const _)))

/-- `W(s − ln 56) D φ = c₂(56, eˢ) · 28/eˢ`. -/
theorem W56_eq_c2 (s : ℝ) : WU (s - Real.log 56) * DU s * phiU s = c2Fun 56 (Real.exp s) * (28 / Real.exp s) := by
  unfold c2Fun
  rw [Real.log_div (Real.exp_pos s).ne' (by norm_num), Real.log_exp]
  have := Real.exp_pos s
  field_simp

/-! ### Lemma launch (b) -/

section late

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {σ : ℝ}

/-- The geometry at a late launch time: `λ ≤ λ₁`, `ln 350 < T = ln(379.5λ₁/λ)`, `T < ln Y_max`. -/
theorem late_geom (hIn : UInputs B K σ) {τρ : ℝ} (hτρ : τρ ∈ Icc B.τ₁ σ) :
    0 < B.lam1 ∧ 0 < B.lam τρ ∧ B.lam τρ ≤ B.lam1 ∧
      Real.log 350 < Real.log (379.5 * B.lam1 / B.lam τρ) ∧
      Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) ⊆ Ioo (Real.log 14) (Real.log (B.Ymax τρ)) ∧
      Real.log 379.5 ≤ Real.log (379.5 * B.lam1 / B.lam τρ) := by
  obtain ⟨h1, -, -, -, hpos, hF, hab, -⟩ := hIn
  have hl := hpos τρ hτρ
  have hle := lam_le_lam1 hF hpos hab hτρ
  have hT : 379.5 ≤ 379.5 * B.lam1 / B.lam τρ := by rw [le_div_iff₀ hl]; nlinarith
  refine ⟨h1, hl, hle, Real.log_lt_log (by norm_num) (by linarith), ?_, Real.log_le_log (by norm_num) hT⟩
  intro s hs
  refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, lt_of_le_of_lt hs.2 ?_⟩
  unfold BSData.Ymax
  exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by nlinarith) hl)

/-- **Region I** of Lemma launch (b): `∫_{ln28}^{ln350} Ψ_ρ z_j² ≤ (√(C_A^D Ê_j) + √Δ^in_j)²`. -/
theorem regionI_le (hIn : UInputs B K σ) (hQ : QLink QHair) {τρ : ℝ} (hτρ : τρ ∈ Icc B.τ₁ σ) {j : ℕ}
    (hj : j < 3) :
    (∫ s in Real.log 28..Real.log 350,
        PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
      ≤ (√(puLit.CAD * K.Eh j) + √(puLit.Din j)) ^ 2 := by
  obtain ⟨h1, hl, hle, h350, hsub, -⟩ := late_geom hIn hτρ
  obtain ⟨-, -, -, -, hpos, hF, hab, hαm, hsm, -, hSA, -, -⟩ := hIn
  set a := Real.log 28
  set m := Real.log 350
  have ham : a ≤ m := Real.log_le_log (by norm_num) (by norm_num)
  have hm700 : m ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have h14a : Real.log 14 ≤ a := Real.log_le_log (by norm_num) (by norm_num)
  have hsubI : Icc a m ⊆ Ioo (Real.log 14) (Real.log (B.Ymax τρ)) := fun s hs =>
    hsub ⟨hs.1, hs.2.trans h350.le⟩
  set W := fun s : ℝ => WU (s - Real.log 56) * DU s * phiU s with hWdef
  have hW0 : ∀ s ∈ Icc a m, 0 ≤ W s := fun s _ =>
    mul_nonneg (mul_nonneg (WU_pos _).le (DU_pos s).le) (phiU_pos s).le
  have hWc : Continuous W := continuous_W56
  set z := sDer j (B.v τρ)
  set zA := sDer j (B.vA τρ)
  set zd := sDer j (deltaU B τρ)
  have hv3 : ∀ s ∈ Icc a m, ContDiffAt ℝ 3 (fun s => B.v τρ (Real.exp s)) s := fun s hs =>
    ((vexp_contDiffOn hsm hτρ h1 hl).contDiffAt (isOpen_Ioo.mem_nhds (hsubI hs))).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hsplit : ∀ s ∈ Icc a m, zA s = z s + zd s := fun s hs =>
    Glue.LN.sDer_vA_eq (by omega) h1 hl (hv3 s hs)
  have cz : ContinuousOn z (Icc a m) := (sDer_v_continuousOn hsm hτρ h1 hl j).mono hsubI
  have cd : Continuous zd := Glue.LN.sDer_deltaU_continuous j h1 hl
  have czA : ContinuousOn zA (Icc a m) :=
    (cz.add cd.continuousOn).congr fun s hs => hsplit s hs
  have hlog : Real.log (56 * B.lam τρ / B.lam τρ) = Real.log 56 := by
    rw [mul_div_assoc, div_self hl.ne', mul_one]
  -- step 1: Ψ ≤ W
  have i1 : IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * z s ^ 2) volume a m :=
    ((continuous_PsiU h1 hl).continuousOn.mul (cz.pow 2)).intervalIntegrable_of_Icc ham
  have i2 : IntervalIntegrable (fun s => W s * z s ^ 2) volume a m :=
    (hWc.continuousOn.mul (cz.pow 2)).intervalIntegrable_of_Icc ham
  have st1 : (∫ s in a..m, PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * z s ^ 2) ≤ ∫ s in a..m, W s * z s ^ 2 :=
    intervalIntegral.integral_mono_on ham i1 i2 fun s _ => by
      have h := PsiU_le_WDphi B.lam1 (B.lam τρ) (56 * B.lam τρ) s
      rw [hlog] at h
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  -- step 2: Minkowski
  set g := fun s => -zd s
  have e2 : (∫ s in a..m, W s * z s ^ 2) = K6.wl2 W a m (fun s => zA s + g s) ^ 2 := by
    rw [K6.wl2_sq ham hW0]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ham] at hs
    simp only [g, hsplit s hs]
    ring
  have iA : IntervalIntegrable (fun s => W s * zA s ^ 2) volume a m :=
    (hWc.continuousOn.mul (czA.pow 2)).intervalIntegrable_of_Icc ham
  have iG : IntervalIntegrable (fun s => W s * g s ^ 2) volume a m :=
    (hWc.continuousOn.mul (cd.continuousOn.neg.pow 2)).intervalIntegrable_of_Icc ham
  have iAG : IntervalIntegrable (fun s => W s * zA s * g s) volume a m :=
    ((hWc.continuousOn.mul czA).mul cd.continuousOn.neg).intervalIntegrable_of_Icc ham
  have mk := Toolkit.wl2_add_le ham hW0 iA iG iAG
  -- step 3: the (A) part
  have hEh0 : 0 ≤ K.Eh j := (energyA_nonneg _ _).trans (hSA.1 τρ hτρ j hj)
  have hCE : 0 ≤ puLit.CAD * K.Eh j := mul_nonneg puLit_CAD_nonneg hEh0
  have nA : K6.wl2 W a m zA ≤ √(puLit.CAD * K.Eh j) := by
    refine Toolkit.wl2_le_of_sq_le (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hCE]
    set w := fun s : ℝ => 28 / Real.exp s * etaA (Real.exp s) ^ 2 with hwdef
    have hwc : Continuous w :=
      (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne').mul (continuous_etaA_exp.pow 2)
    have hbig : IntervalIntegrable (fun s => w s * zA s ^ 2) volume (Real.log 14) (Real.log 700) :=
      ConvGeom.vA_shell_integrable hF hpos hab hαm hsm hτρ j hwc
        (Real.log_le_log (by norm_num) (by norm_num)) le_rfl le_rfl
    have hsmall : IntervalIntegrable (fun s => w s * zA s ^ 2) volume a m :=
      (hwc.continuousOn.mul (czA.pow 2)).intervalIntegrable_of_Icc ham
    have p1 : (∫ s in a..m, W s * zA s ^ 2) ≤ ∫ s in a..m, puLit.CAD * (w s * zA s ^ 2) :=
      intervalIntegral.integral_mono_on ham iA (hsmall.const_mul _) fun s hs => by
        have hy : Real.exp s ∈ Icc (28 : ℝ) 350 := by
          constructor
          · rw [← Real.exp_log (show (0 : ℝ) < 28 by norm_num)]; exact Real.exp_le_exp.2 hs.1
          · rw [← Real.exp_log (show (0 : ℝ) < 350 by norm_num)]; exact Real.exp_le_exp.2 hs.2
        have hc := hQ.CA_D (Real.exp s) hy
        have he : etaA (Real.exp s) = 1 := etaA_of_mem hy
        have hW : W s = c2Fun 56 (Real.exp s) * (28 / Real.exp s) := W56_eq_c2 s
        simp only [hwdef, he, one_pow, mul_one]
        rw [hW]
        have h28 : 0 ≤ 28 / Real.exp s := by positivity
        have : c2Fun 56 (Real.exp s) * (28 / Real.exp s) ≤ puLit.CAD * (28 / Real.exp s) :=
          mul_le_mul_of_nonneg_right hc h28
        nlinarith [sq_nonneg (zA s)]
    have p2 : (∫ s in a..m, w s * zA s ^ 2) ≤ ∫ s in Real.log 14..Real.log 700, w s * zA s ^ 2 :=
      intervalIntegral.integral_mono_interval h14a ham hm700
        (Filter.Eventually.of_forall fun s => mul_nonneg (by positivity) (sq_nonneg _)) hbig
    have p3 : (∫ s in Real.log 14..Real.log 700, w s * zA s ^ 2) = energyA (B.vA τρ) j := rfl
    rw [intervalIntegral.integral_const_mul] at p1
    calc (∫ s in a..m, W s * zA s ^ 2) ≤ puLit.CAD * ∫ s in a..m, w s * zA s ^ 2 := p1
      _ ≤ puLit.CAD * energyA (B.vA τρ) j := mul_le_mul_of_nonneg_left (p2.trans p3.le) puLit_CAD_nonneg
      _ ≤ puLit.CAD * K.Eh j := mul_le_mul_of_nonneg_left (hSA.1 τρ hτρ j hj) puLit_CAD_nonneg
  -- step 4: the δU part
  have hD0 := puLit_Din_nonneg hj
  have nD : K6.wl2 W a m g ≤ √(puLit.Din j) := by
    refine Toolkit.wl2_le_of_sq_le (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hD0]
    set F := fun s : ℝ => W s * Real.exp (2 * pExp * s) with hFdef
    have hFi : IntervalIntegrable F volume a m :=
      (hWc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have q1 : (∫ s in a..m, W s * g s ^ 2) ≤ ∫ s in a..m, (pExp ^ j * cdU) ^ 2 * F s :=
      intervalIntegral.integral_mono_on ham iG (hFi.const_mul _) fun s hs => by
        have hb := lemma_dU hF hpos hab hαm hτρ j (Real.exp_pos s)
        rw [Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp] at hb
        have hsq : g s ^ 2 ≤ (pExp ^ j * cdU * Real.exp (s * pExp)) ^ 2 := by
          simp only [g, neg_sq]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        have e : (pExp ^ j * cdU * Real.exp (s * pExp)) ^ 2 = (pExp ^ j * cdU) ^ 2 * Real.exp (2 * pExp * s) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
        simp only [hFdef]
        have hW := hW0 s hs
        rw [e] at hsq
        nlinarith [mul_le_mul_of_nonneg_left hsq hW]
    rw [intervalIntegral.integral_const_mul] at q1
    refine q1.trans (le_trans (le_of_eq ?_) (din_link hQ hj))
    unfold T_Delta_in
    simp only [hFdef, hWdef]
    rw [mul_pow, ← pow_mul, mul_comm j 2]
  -- combine
  have hsum0 : 0 ≤ K6.wl2 W a m zA + K6.wl2 W a m g :=
    add_nonneg (K6.wl2_nonneg _ _ _ _) (K6.wl2_nonneg _ _ _ _)
  calc (∫ s in a..m, PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * z s ^ 2)
      ≤ ∫ s in a..m, W s * z s ^ 2 := st1
    _ = K6.wl2 W a m (fun s => zA s + g s) ^ 2 := e2
    _ ≤ (K6.wl2 W a m zA + K6.wl2 W a m g) ^ 2 := pow_le_pow_left₀ (K6.wl2_nonneg _ _ _ _) mk 2
    _ ≤ (√(puLit.CAD * K.Eh j) + √(puLit.Din j)) ^ 2 := pow_le_pow_left₀ hsum0 (add_le_add nA nD) 2

/-- One piece of **region II**: `∫_{min(ln350+iℓ₁, T)}^{min(ln350+(i+1)ℓ₁, T)} Ψ_ρ z_j² ≤ W(σ₀+iℓ₁)/w_min · 2B̂_j`. -/
theorem piece_le (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) {τρ : ℝ} (hτρ : τρ ∈ Icc B.τ₁ σ)
    {j : ℕ} (hj : j < 3) (i : ℕ) :
    (∫ s in min (Real.log 350 + i * ell1) (Real.log (379.5 * B.lam1 / B.lam τρ))..
        min (Real.log 350 + ((i : ℝ) + 1) * ell1) (Real.log (379.5 * B.lam1 / B.lam τρ)),
        PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
      ≤ qDSeries i / wminU * (2 * K.Bh j) := by
  obtain ⟨h1, hl, hle, h350, hsub, h3795⟩ := late_geom hIn hτρ
  have hF := hIn.2.2.2.2.2.1
  have hB3 : MemB3Ua B K τρ := (hBS τρ hτρ).2.2.1.2
  set T := Real.log (379.5 * B.lam1 / B.lam τρ) with hTdef
  set m := Real.log 350
  set a := Real.log 28
  have hell := ell1_pos
  have hw := wminU_pos
  set z := sDer j (B.v τρ)
  have cz : ContinuousOn z (Icc a T) := (sDer_v_continuousOn hIn.2.2.2.2.2.2.2.2.1 hτρ h1 hl j).mono hsub
  have haT : a ≤ T := le_trans (Real.log_le_log (by norm_num) (by norm_num)) h350.le
  have hint : ∀ r : ℝ, IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τρ) r s * z s ^ 2) volume a T := fun r =>
    ((continuous_PsiU h1 hl).continuousOn.mul (cz.pow 2)).intervalIntegrable_of_Icc haT
  -- B̂ ≥ 0 from the centre `r_χλ₁`
  have hBh : 0 ≤ 2 * K.Bh j := by
    have hL : Launched B.lam1 B.lam B.τ₁ τρ (rChi * B.lam1) :=
      ⟨by unfold rChi; positivity, le_rfl, Or.inl (by unfold rChi; nlinarith)⟩
    refine le_trans ?_ (hB3 _ hL j hj)
    exact intervalIntegral.integral_nonneg haT fun s _ => mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)
  have hR0 : 0 ≤ qDSeries i / wminU * (2 * K.Bh j) := mul_nonneg (div_nonneg (qDSeries_nonneg i) hw.le) hBh
  by_cases hiT : T ≤ m + i * ell1
  · have e1 : min (m + i * ell1) T = T := min_eq_right hiT
    have e2 : min (m + ((i : ℝ) + 1) * ell1) T = T := min_eq_right (by nlinarith)
    rw [e1, e2, intervalIntegral.integral_same]
    exact hR0
  push_neg at hiT
  set lo := m + i * ell1 with hlodef
  set c := min lo (T - ell1) with hcdef
  set hi := min (m + ((i : ℝ) + 1) * ell1) T with hhidef
  have elo : min lo T = lo := min_eq_left hiT.le
  rw [elo]
  have hci : c + ell1 = hi := by
    rw [hcdef, hhidef, ← min_add_add_right, hlodef]; congr 1 <;> ring
  have hclo : c ≤ lo := min_le_left _ _
  have hlohi : lo ≤ hi := le_min (by nlinarith) hiT.le
  have hhiT : hi ≤ T := min_le_right _ _
  have hmlo : m ≤ lo := by have : (0 : ℝ) ≤ i * ell1 := by positivity
                           linarith
  -- the neighbour centre `ρ' = λ e^c`
  have hT253 : Real.log 56 ≤ T - ell1 := by
    have e : Real.log 379.5 - ell1 = Real.log 253 := by
      unfold ell1; rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have : Real.log 56 ≤ Real.log 253 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hc56 : Real.log 56 ≤ c := le_min (log56_le_log350.trans hmlo) hT253
  set ρ' := B.lam τρ * Real.exp c with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'lo : 56 * B.lam τρ ≤ ρ' := by
    have : (56 : ℝ) ≤ Real.exp c := by
      rw [← Real.exp_log (show (0 : ℝ) < 56 by norm_num)]; exact Real.exp_le_exp.2 hc56
    rw [hρ']; nlinarith
  have hρ'hi : ρ' ≤ rChi * B.lam1 := by
    have hcT : Real.exp c ≤ Real.exp (T - ell1) := Real.exp_le_exp.2 (min_le_right _ _)
    have eT : Real.exp (T - ell1) = rChi * B.lam1 / B.lam τρ := by
      rw [Real.exp_sub, hTdef, Real.exp_log (by positivity)]; unfold ell1
      rw [Real.exp_log (by norm_num)]; unfold rChi; field_simp; ring
    rw [eT] at hcT
    rw [hρ']
    calc B.lam τρ * Real.exp c ≤ B.lam τρ * (rChi * B.lam1 / B.lam τρ) := mul_le_mul_of_nonneg_left hcT hl.le
      _ = rChi * B.lam1 := by field_simp
  have hL' := launched_of_ge hF hτρ hρ'0 hρ'lo hρ'hi
  have hE' := hB3 ρ' hL' j hj
  have hlog' : Real.log (ρ' / B.lam τρ) = c := by
    rw [hρ', show B.lam τρ * Real.exp c / B.lam τρ = Real.exp c by field_simp, Real.log_exp]
  have hlog56 : Real.log (56 * B.lam τρ / B.lam τρ) = Real.log 56 := by
    rw [mul_div_assoc, div_self hl.ne', mul_one]
  -- pointwise comparison
  have hpt : ∀ s ∈ Icc lo hi, PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * z s ^ 2
      ≤ qDSeries i / wminU * (PsiU B.lam1 (B.lam τρ) ρ' s * z s ^ 2) := by
    intro s hs
    set A := etaU (Real.exp s) ^ 2 * chiU B.lam1 (B.lam τρ * Real.exp s) ^ 2 with hAdef
    have hA0 : 0 ≤ A := by positivity
    have hDP : 0 ≤ DU s * phiU s := mul_nonneg (DU_pos s).le (phiU_pos s).le
    have eρ : PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s = A * WU (s - Real.log 56) * (DU s * phiU s) := by
      unfold PsiU; rw [hlog56]; ring
    have eρ' : PsiU B.lam1 (B.lam τρ) ρ' s = A * WU (s - c) * (DU s * phiU s) := by
      unfold PsiU; rw [hlog']; ring
    have hWc : wminU ≤ WU (s - c) := WU_ge_wmin ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hW56 : WU (s - Real.log 56) ≤ qDSeries i := by
      unfold qDSeries
      refine WJ.WU_antitoneOn (show ell1 / 2 ≤ Real.log (350 / 56) + i * ell1 by
        have : (0 : ℝ) ≤ i * ell1 := by positivity
        linarith [half_ell1_le]) ?_ ?_
      · show ell1 / 2 ≤ s - Real.log 56
        have : (0 : ℝ) ≤ i * ell1 := by positivity
        linarith [half_ell1_le, log350_sub_log56, hs.1]
      · linarith [log350_sub_log56, hs.1]
    rw [eρ, eρ']
    have hz := sq_nonneg (z s)
    have hWp := (WU_pos (s - Real.log 56)).le
    have key : wminU * (A * WU (s - Real.log 56) * (DU s * phiU s) * z s ^ 2)
        ≤ qDSeries i * (A * WU (s - c) * (DU s * phiU s) * z s ^ 2) := by
      have hX : 0 ≤ A * (DU s * phiU s) * z s ^ 2 := by positivity
      calc wminU * (A * WU (s - Real.log 56) * (DU s * phiU s) * z s ^ 2)
          = (wminU * WU (s - Real.log 56)) * (A * (DU s * phiU s) * z s ^ 2) := by ring
        _ ≤ (WU (s - c) * qDSeries i) * (A * (DU s * phiU s) * z s ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hX
          exact mul_le_mul hWc hW56 hWp (WU_pos _).le
        _ = qDSeries i * (A * WU (s - c) * (DU s * phiU s) * z s ^ 2) := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    linarith [key]
  have hsubI : uIcc lo hi ⊆ uIcc a T := by
    rw [uIcc_of_le hlohi, uIcc_of_le haT]
    exact Icc_subset_Icc (le_trans (Real.log_le_log (by norm_num) (by norm_num)) hmlo) hhiT
  have i1 := (hint (56 * B.lam τρ)).mono_set hsubI
  have i2 := (hint ρ').mono_set hsubI
  calc (∫ s in lo..hi, PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * z s ^ 2)
      ≤ ∫ s in lo..hi, qDSeries i / wminU * (PsiU B.lam1 (B.lam τρ) ρ' s * z s ^ 2) :=
        intervalIntegral.integral_mono_on hlohi i1 (i2.const_mul _) hpt
    _ = qDSeries i / wminU * ∫ s in lo..hi, PsiU B.lam1 (B.lam τρ) ρ' s * z s ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ qDSeries i / wminU * ∫ s in a..T, PsiU B.lam1 (B.lam τρ) ρ' s * z s ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (qDSeries_nonneg i) hw.le)
        exact intervalIntegral.integral_mono_interval
          (le_trans (Real.log_le_log (by norm_num) (by norm_num)) hmlo) hlohi hhiT
          (Filter.Eventually.of_forall fun s => mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)) (hint ρ')
    _ ≤ qDSeries i / wminU * (2 * K.Bh j) :=
        mul_le_mul_of_nonneg_left hE' (div_nonneg (qDSeries_nonneg i) hw.le)


/-- `B̂_j ≥ 0` (from B3U(a) at the present centre `r_χλ₁`). -/
theorem twoBh_nonneg (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) {τρ : ℝ} (hτρ : τρ ∈ Icc B.τ₁ σ)
    {j : ℕ} (hj : j < 3) : 0 ≤ 2 * K.Bh j := by
  obtain ⟨h1, hl, -, h350, -, -⟩ := late_geom hIn hτρ
  have hB3 : MemB3Ua B K τρ := (hBS τρ hτρ).2.2.1.2
  have haT : Real.log 28 ≤ Real.log (379.5 * B.lam1 / B.lam τρ) :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num)) h350.le
  have hL : Launched B.lam1 B.lam B.τ₁ τρ (rChi * B.lam1) :=
    ⟨by unfold rChi; positivity, le_rfl, Or.inl (by unfold rChi; nlinarith)⟩
  refine le_trans ?_ (hB3 _ hL j hj)
  exact intervalIntegral.integral_nonneg haT fun s _ => mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)

/-- **Region II** of Lemma launch (b): `∫_{ln350}^{T} Ψ_ρ z_j² ≤ q^D · 2B̂_j` (finitely many window pieces, then the
`q^D` series). -/
theorem regionII_le (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) (hQ : QLink QHair) {τρ : ℝ}
    (hτρ : τρ ∈ Icc B.τ₁ σ) {j : ℕ} (hj : j < 3) :
    (∫ s in Real.log 350..Real.log (379.5 * B.lam1 / B.lam τρ),
        PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
      ≤ puLit.qD * (2 * K.Bh j) := by
  obtain ⟨h1, hl, hle, h350, hsub, -⟩ := late_geom hIn hτρ
  have hell := ell1_pos
  have hw := wminU_pos
  have hBh := twoBh_nonneg hBS hIn hτρ hj
  have cz : ContinuousOn (sDer j (B.v τρ)) (Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ))) :=
    (sDer_v_continuousOn hIn.2.2.2.2.2.2.2.2.1 hτρ h1 hl j).mono hsub
  have haT : Real.log 28 ≤ Real.log (379.5 * B.lam1 / B.lam τρ) :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num)) h350.le
  have ham : Real.log 28 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have hint : IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
      volume (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) :=
    ((continuous_PsiU h1 hl).continuousOn.mul (cz.pow 2)).intervalIntegrable_of_Icc haT
  have hint' : ∀ c d : ℝ, c ∈ Icc (Real.log 350) (Real.log (379.5 * B.lam1 / B.lam τρ)) →
      d ∈ Icc (Real.log 350) (Real.log (379.5 * B.lam1 / B.lam τρ)) →
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
        volume c d := fun c d hc hd =>
    hint.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le haT]; exact ⟨ham.trans hc.1, hc.2⟩)
      (by rw [uIcc_of_le haT]; exact ⟨ham.trans hd.1, hd.2⟩))
  have hmin_mem : ∀ x : ℝ, Real.log 350 ≤ x →
      min x (Real.log (379.5 * B.lam1 / B.lam τρ)) ∈ Icc (Real.log 350) (Real.log (379.5 * B.lam1 / B.lam τρ)) :=
    fun x hx => ⟨le_min hx h350.le, min_le_right _ _⟩
  have hN : ∀ N : ℕ, (∫ s in Real.log 350..min (Real.log 350 + (N : ℝ) * ell1) (Real.log (379.5 * B.lam1 / B.lam τρ)),
      PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
        ≤ (∑ i ∈ Finset.range N, qDSeries i) / wminU * (2 * K.Bh j) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, Finset.range_zero, Finset.sum_empty, zero_div, zero_mul]
      rw [min_eq_left h350.le, intervalIntegral.integral_same]
    | succ N ih =>
      have hp := piece_le hBS hIn hτρ hj N
      have hx1 : Real.log 350 ≤ Real.log 350 + (N : ℝ) * ell1 := by
        have : (0 : ℝ) ≤ (N : ℝ) * ell1 := by positivity
        linarith
      have hx2 : Real.log 350 ≤ Real.log 350 + ((N : ℝ) + 1) * ell1 := by
        have : (0 : ℝ) ≤ ((N : ℝ) + 1) * ell1 := by positivity
        linarith
      rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hint' _ _ ⟨le_rfl, h350.le⟩ (hmin_mem _ hx1))
        (hint' _ _ (hmin_mem _ hx1) (hmin_mem _ hx2)), Finset.sum_range_succ]
      have e : (∑ i ∈ Finset.range N, qDSeries i + qDSeries N) / wminU * (2 * K.Bh j)
          = (∑ i ∈ Finset.range N, qDSeries i) / wminU * (2 * K.Bh j) + qDSeries N / wminU * (2 * K.Bh j) := by
        ring
      rw [e]
      exact add_le_add ih hp
  obtain ⟨N, hN'⟩ := exists_nat_ge ((Real.log (379.5 * B.lam1 / B.lam τρ) - Real.log 350) / ell1)
  have hTN : Real.log (379.5 * B.lam1 / B.lam τρ) ≤ Real.log 350 + (N : ℝ) * ell1 := by
    rw [div_le_iff₀ hell] at hN'; linarith
  have h0 := hN N
  rw [min_eq_right hTN] at h0
  have hs : ∑ i ∈ Finset.range N, qDSeries i ≤ ∑' i, qDSeries i :=
    Summable.sum_le_tsum (Finset.range N) (fun i _ => qDSeries_nonneg i) hQ.qD_summable
  have hts : 0 ≤ ∑' i, qDSeries i := tsum_nonneg qDSeries_nonneg
  have hTq : (∑' i, qDSeries i) / wminU ≤ T_qD := by
    unfold T_qD
    rw [div_le_div_iff_of_pos_right hw]
    have hd := DU_ge_one (Real.log 350)
    have hp := phiU_ge_one (Real.log 350)
    have h1' : 1 ≤ DU (Real.log 350) * phiU (Real.log 350) := by nlinarith
    nlinarith
  calc _ ≤ (∑ i ∈ Finset.range N, qDSeries i) / wminU * (2 * K.Bh j) := h0
    _ ≤ (∑' i, qDSeries i) / wminU * (2 * K.Bh j) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hw.le) hBh
    _ ≤ T_qD * (2 * K.Bh j) := mul_le_mul_of_nonneg_right hTq hBh
    _ ≤ puLit.qD * (2 * K.Bh j) := mul_le_mul_of_nonneg_right hQ.qD hBh

/-- **Lemma launch (b)** (`LU:150–160`): at a late launch time `τ_ρ` (`ρ = 56λ(τ_ρ)`),
`𝔈^ρ_j(τ_ρ) ≤ launchLate puLit K.Eh K.Bh j = Ê_j C_A^D + Δ^in_j + 2√(C_A^D Ê_j Δ^in_j) + q^D·2B̂_j`. -/
theorem energy_late_le (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) (hQ : QLink QHair) {τρ : ℝ}
    (hτρ : τρ ∈ Icc B.τ₁ σ) {j : ℕ} (hj : j < 3) :
    EU B (56 * B.lam τρ) j τρ ≤ launchLate puLit K.Eh K.Bh j := by
  obtain ⟨h1, hl, hle, h350, hsub, -⟩ := late_geom hIn hτρ
  have cz : ContinuousOn (sDer j (B.v τρ)) (Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ))) :=
    (sDer_v_continuousOn hIn.2.2.2.2.2.2.2.2.1 hτρ h1 hl j).mono hsub
  have ham : Real.log 28 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have hint : ∀ c d : ℝ, c ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) →
      d ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) →
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
        volume c d := fun c d hc hd =>
    (((continuous_PsiU h1 hl).continuousOn.mul (cz.pow 2)).intervalIntegrable_of_Icc (hc.1.trans hc.2)).mono_set
      (by rw [uIcc_of_le (hc.1.trans hc.2)]; exact uIcc_subset_Icc hc hd)
  have hE : EU B (56 * B.lam τρ) j τρ
      = (∫ s in Real.log 28..Real.log 350,
          PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2)
        + ∫ s in Real.log 350..Real.log (379.5 * B.lam1 / B.lam τρ),
          PsiU B.lam1 (B.lam τρ) (56 * B.lam τρ) s * sDer j (B.v τρ) s ^ 2 := by
    have hm : Real.log 350 ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) := ⟨ham, h350.le⟩
    have ha : Real.log 28 ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) := ⟨le_rfl, ham.trans h350.le⟩
    have hT : Real.log (379.5 * B.lam1 / B.lam τρ) ∈ Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τρ)) :=
      ⟨ham.trans h350.le, le_rfl⟩
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _ ha hm) (hint _ _ hm hT)]
    rfl
  have hI := regionI_le hIn hQ hτρ hj
  have hII := regionII_le hBS hIn hQ hτρ hj
  have hEh0 : 0 ≤ K.Eh j := (energyA_nonneg _ _).trans (hIn.2.2.2.2.2.2.2.2.2.2.1.1 τρ hτρ j hj)
  have hCE : 0 ≤ puLit.CAD * K.Eh j := mul_nonneg puLit_CAD_nonneg hEh0
  have hD0 := puLit_Din_nonneg hj
  have hsq : (√(puLit.CAD * K.Eh j) + √(puLit.Din j)) ^ 2
      = K.Eh j * puLit.CAD + puLit.Din j + 2 * √(puLit.CAD * K.Eh j * puLit.Din j) := by
    rw [add_sq, Real.sq_sqrt hCE, Real.sq_sqrt hD0, Real.sqrt_mul hCE]
    ring
  rw [hE]
  unfold launchLate
  rw [hsq] at hI
  linarith

/-- **`LaunchSpec` for late centres** (the late cell `uLit_late`), for every `K` with `HairKEq K`. -/
theorem launchSpec_late (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ) (hQ : QLink QHair)
    (hK : HairKEq K) {τρ : ℝ} (hτρ : τρ ∈ Icc B.τ₁ σ) : LaunchSpec uLit_late B (56 * B.lam τρ) τρ := by
  intro j hj
  have h := energy_late_le hBS hIn hQ hτρ hj
  have e : launchLate puLit K.Eh K.Bh j = launchLate puLit Glue.hairK.Eh Glue.hairK.Bh j := by
    unfold launchLate; rw [hK.1 j, hK.2.1 j]
  rw [e] at h
  interval_cases j
  · exact h.trans launch_le_late_0
  · exact h.trans launch_le_late_1
  · exact h.trans launch_le_late_2

end late

/-! ### Present centres (Lemma launch (a) on a cell) -/

/-- **`LaunchSpec` for a present centre** in the `y_c`-cell `[a, b]` (Lemma launch (a), `Launch.launch_cell`):
any `c₂ ≥ c2True a b`, `c₃ ≥ c3True a b` with `c₂H₂ + c₃H₃ ≤ 𝓛_j`. -/
theorem launchSpec_present {B : BSData} {U : UData} (h1 : lam1Pos_input B) (hsm : smooth_input B B.τ₁)
    (h2 : handoffH2_input B) (h3 : handoffH3_input B) {a b ρ c2 c3 : ℝ} (ha : 0 < a)
    (hyc : ρ / B.lam1 ∈ Icc a b) (hc2 : c2True a b ≤ c2) (hc3 : c3True a b ≤ c3)
    (hL : ∀ j < 3, launchPresent c2 c3 j ≤ U.c.launch j) : LaunchSpec U B ρ B.τ₁ := by
  intro j hj
  have h := launch_cell h1 hsm h2 h3 ha hyc hj
  have hH2 : 0 ≤ H2thr j := by interval_cases j <;> norm_num [H2thr]
  have hH3 : 0 ≤ H3thr j := by interval_cases j <;> norm_num [H3thr]
  refine le_trans ?_ (hL j hj)
  unfold launchPresent
  show energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hc2 hH2, mul_le_mul_of_nonneg_right hc3 hH3]

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.L2.launchSpec_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launchSpec_late
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.L2.energy_late_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_late_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.L2.launchSpec_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launchSpec_present
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.L2.launched_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launched_of_ge
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.L2.launched_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launched_facts
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.L2.launchTime_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launchTime_exists

end CWFlow.Hairclip.Step3.LemmaU.PU.L2
