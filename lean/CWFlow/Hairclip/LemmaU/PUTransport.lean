import CWFlow.Hairclip.LemmaU.PUTransportCore
import CWFlow.Hairclip.LemmaU.PUFix

/-!
# Lemma U, unit M4a (part 4): `TransportSpec` at `puTerms` (Lemma T (i)-(iv))

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4A/`. `LU:n` = `lemmaU_v44.tex` line `n`. New file; nothing edited.

`transportSpec_puTerms`: for `j < 3` and every `t ∈ (τρ, σ)`,
`trans_j(t) ≤ c⁺_b dInfl_j − (1−4ā)g dDamp_j − absCoef_j dAbs_j + bcD_j + oT_j(t)`.

Premises (carried explicitly, R-PUT N-2): on `(τρ, σ)`: `FrameLaw`, `0 < λ`, `λ ≤ λ₁`, `s_ρ(t) ≥ ln 56`,
`|a|, |b| ≤ ā`, `|cθ| ≤ 1`, smoothness of `s ↦ v(t, e^s)` on `(ln 14, ln Ymax(t))` (the open chart interval, which
contains the closed support `[ln 28, ln(379.5λ₁/λ)]`), and the `Γ₁(Θ)` bound `PwLe kGam1Theta WtDom Gam1L`
(`QLink QHair`.`Gamma1_Theta`, `Q.Gamma1_Theta = Gam1L` by `rfl`). `ρ ≤ 253λ₁` is not needed here.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### Iterated derivatives on an open set -/

section iter

variable {u : ℝ → ℝ} {I : Set ℝ}

theorem contDiffOn_iter (hI : IsOpen I) (hu : ContDiffOn ℝ ∞ u I) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k u) I := by
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen hI (by simp)

theorem hasDerivAt_iter (hI : IsOpen I) (hu : ContDiffOn ℝ ∞ u I) (k : ℕ) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u s) s := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k u) s :=
    (((contDiffOn_iter hI hu k).differentiableOn (by simp)) s hs).differentiableAt (hI.mem_nhds hs)
  have := hd.hasDerivAt
  rwa [← iteratedDeriv_succ] at this

theorem hasDerivAt_cOf (a b cθ s : ℝ) :
    HasDerivAt (SA.D1.cOf a b cθ) (b * cθ * Real.exp (-s)) s := by
  have hE1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
    have := (hasDerivAt_id s).neg.exp
    exact this.congr_deriv (by simp)
  have := (hE1.const_mul (b * cθ)).const_sub (1 / 4 - a)
  unfold SA.D1.cOf
  exact this.congr_deriv (by ring)

theorem hasDerivAt_betaE (b cθ s : ℝ) :
    HasDerivAt (fun s => b * cθ * Real.exp (-s)) (-(b * cθ * Real.exp (-s))) s := by
  have hE1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s := by
    have := (hasDerivAt_id s).neg.exp
    exact this.congr_deriv (by simp)
  exact (hE1.const_mul (b * cθ)).congr_deriv (by ring)

/-- `∂⁰(c z₁) = c z₁`. -/
theorem itD0 (a b cθ s : ℝ) :
    iteratedDeriv 0 (fun s' => SA.D1.cOf a b cθ s' * iteratedDeriv 1 u s') s
      = SA.D1.cOf a b cθ s * iteratedDeriv 1 u s := by simp

/-- `∂¹(c z₁) = β z₁ + c z₂`, `β = b cθ e^{−s}`. -/
theorem itD1 (hI : IsOpen I) (hu : ContDiffOn ℝ ∞ u I) (a b cθ : ℝ) {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv 1 (fun s' => SA.D1.cOf a b cθ s' * iteratedDeriv 1 u s') s
      = b * cθ * Real.exp (-s) * iteratedDeriv 1 u s + SA.D1.cOf a b cθ s * iteratedDeriv 2 u s := by
  rw [iteratedDeriv_one]
  exact (((hasDerivAt_cOf a b cθ s).mul (hasDerivAt_iter hI hu 1 hs)).deriv)

/-- `∂²(c z₁) = −β z₁ + 2β z₂ + c z₃`. -/
theorem itD2 (hI : IsOpen I) (hu : ContDiffOn ℝ ∞ u I) (a b cθ : ℝ) {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv 2 (fun s' => SA.D1.cOf a b cθ s' * iteratedDeriv 1 u s') s
      = -(b * cθ * Real.exp (-s)) * iteratedDeriv 1 u s + 2 * (b * cθ * Real.exp (-s)) * iteratedDeriv 2 u s
        + SA.D1.cOf a b cθ s * iteratedDeriv 3 u s := by
  have h1 : ∀ s' ∈ I, deriv (fun s' => SA.D1.cOf a b cθ s' * iteratedDeriv 1 u s') s'
      = b * cθ * Real.exp (-s') * iteratedDeriv 1 u s' + SA.D1.cOf a b cθ s' * iteratedDeriv 2 u s' :=
    fun s' hs' => ((hasDerivAt_cOf a b cθ s').mul (hasDerivAt_iter hI hu 1 hs')).deriv
  have hev : deriv (fun s' => SA.D1.cOf a b cθ s' * iteratedDeriv 1 u s') =ᶠ[𝓝 s]
      fun s' => b * cθ * Real.exp (-s') * iteratedDeriv 1 u s' + SA.D1.cOf a b cθ s' * iteratedDeriv 2 u s' :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds hs) h1
  have d1 : HasDerivAt (iteratedDeriv 1 u) (iteratedDeriv 2 u s) s := hasDerivAt_iter hI hu 1 hs
  have d2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u s) s := hasDerivAt_iter hI hu 2 hs
  have hd : HasDerivAt (fun s' => b * cθ * Real.exp (-s') * iteratedDeriv 1 u s'
        + SA.D1.cOf a b cθ s' * iteratedDeriv 2 u s')
      (-(b * cθ * Real.exp (-s)) * iteratedDeriv 1 u s + b * cθ * Real.exp (-s) * iteratedDeriv 2 u s
        + (b * cθ * Real.exp (-s) * iteratedDeriv 2 u s + SA.D1.cOf a b cθ s * iteratedDeriv 3 u s)) s :=
    ((hasDerivAt_betaE b cθ s).mul d1).add ((hasDerivAt_cOf a b cθ s).mul d2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]
  ring

end iter

/-! ### Small facts on the weights -/

theorem dEtaSq_of_ge {s : ℝ} (hs : Real.log 56 ≤ s) : dEtaSq s = 0 := by
  unfold dEtaSq
  have h1 : 1 ≤ (s - Real.log 28) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    rw [WJ.log56_eq] at hs; linarith
  have : LemmaO.sstep1 ((s - Real.log 28) / Real.log 2) = 0 := by
    unfold LemmaO.sstep1
    rw [LemmaO.clamp01_of_one_le h1]
    unfold LemmaO.sPoly1; norm_num
  rw [this]; ring

theorem dInfl_eq {B : BSData} {ρ t : ℝ} {j : ℕ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1)
    (hzc : ContinuousOn (fun s => zU B j t s) (Icc (Real.log 28) (supTop B t))) :
    dInfl B ρ j t = ∫ s in Real.log 28..supTop B t,
      dEtaSq s * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s) * zU B j t s ^ 2 := by
  have h56 : Real.log 56 ≤ supTop B t := by
    unfold supTop
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)
  have h28 : Real.log 28 ≤ Real.log 56 := Real.log_le_log (by norm_num) (by norm_num)
  have hF : ContinuousOn (fun s => dEtaSq s * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s) * zU B j t s ^ 2)
      (Icc (Real.log 28) (supTop B t)) := by
    have h1' : Continuous (fun s => WU (s - Real.log (ρ / B.lam t))) := (WJ.contDiff_WU_sub _).continuous
    have h2' : Continuous DU := WJ.contDiff_DU.continuous
    have h3' : Continuous phiU := WJ.contDiff_phiU.continuous
    have h4' := continuous_dEtaSq
    fun_prop
  have iA : IntervalIntegrable (fun s => dEtaSq s * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s) * zU B j t s ^ 2)
      volume (Real.log 28) (Real.log 56) :=
    (hF.mono (Icc_subset_Icc_right h56)).intervalIntegrable_of_Icc h28
  have iB : IntervalIntegrable (fun s => dEtaSq s * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s) * zU B j t s ^ 2)
      volume (Real.log 56) (supTop B t) :=
    (hF.mono (Icc_subset_Icc_left h28)).intervalIntegrable_of_Icc h56
  rw [← intervalIntegral.integral_add_adjacent_intervals iA iB]
  have h0 : ∫ s in Real.log 56..supTop B t,
      dEtaSq s * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s) * zU B j t s ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_)]
    · simp
    · rw [Set.uIcc_of_le h56] at hs
      simp only [dEtaSq_of_ge hs.1, zero_mul]
  rw [h0, add_zero]
  unfold dInfl
  exact intervalIntegral.integral_congr (fun s _ => by simp only [thPhi, deriv_etaSq'])

/-! ### The transport inequality at a fixed time -/

theorem transport_at {B : BSData} {ρ cθ t : ℝ} {j : ℕ} {jj dl nj : ℝ}
    (h1 : 0 < B.lam1) (hρ : 0 < ρ) (hΓ : PwLe kGam1Theta WtDom Gam1L)
    (hfr : FrameLaw B t) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1)
    (hs56 : Real.log 56 ≤ Real.log (ρ / B.lam t))
    (ha : |B.a t| ≤ SA.abar) (hbc : |B.b t * cθ| ≤ SA.abar)
    (hsm : ContDiffOn ℝ ∞ (fun s => B.v t (Real.exp s)) (Ioo (Real.log 14) (Real.log (B.Ymax t))))
    (hn : |2 * jj - 1| ≤ nj) (hdl : 0 ≤ dl) (hCj : Gam1L + nj + dl ≤ CjU j)
    (hit : ∀ s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)),
      iteratedDeriv j (fun s' => SA.D1.cOf (B.a t) (B.b t) cθ s' * iteratedDeriv 1 (fun s => B.v t (Real.exp s)) s') s
        = (1 / 4 - B.a t - B.b t * cθ * Real.exp (-s)) * iteratedDeriv (j + 1) (fun s => B.v t (Real.exp s)) s
          + B.b t * cθ * Real.exp (-s) * (jj * iteratedDeriv j (fun s => B.v t (Real.exp s)) s
            - dl * iteratedDeriv 1 (fun s => B.v t (Real.exp s)) s)) :
    transPU B ρ cθ j t ≤ cplusB * dInfl B ρ j t - (1 - 4 * SA.abar) * gU * dDamp B ρ j t
      - absCoef j * dAbs B ρ j t + dl * (SA.abar * dAbs B ρ 1 t) + oTPU B ρ j t := by
  have hI : IsOpen (Ioo (Real.log 14) (Real.log (B.Ymax t))) := isOpen_Ioo
  have hlohi : Real.log 28 ≤ supTop B t := (WJ.log28_lt_3795 h1 hl hle).le
  have hsub : Icc (Real.log 28) (supTop B t) ⊆ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
    intro s hs
    refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, lt_of_le_of_lt hs.2 ?_⟩
    unfold supTop BSData.Ymax
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by nlinarith) hl)
  have hz : ∀ s ∈ Icc (Real.log 28) (supTop B t),
      HasDerivAt (iteratedDeriv j (fun s => B.v t (Real.exp s))) (iteratedDeriv (j + 1) (fun s => B.v t (Real.exp s)) s) s :=
    fun s hs => hasDerivAt_iter hI hsm j (hsub hs)
  have hz1c : ContinuousOn (iteratedDeriv (j + 1) (fun s => B.v t (Real.exp s))) (Icc (Real.log 28) (supTop B t)) :=
    (contDiffOn_iter hI hsm (j + 1)).continuousOn.mono hsub
  have hzoc : ContinuousOn (iteratedDeriv 1 (fun s => B.v t (Real.exp s))) (Icc (Real.log 28) (supTop B t)) :=
    (contDiffOn_iter hI hsm 1).continuousOn.mono hsub
  have hzjc : ContinuousOn (iteratedDeriv j (fun s => B.v t (Real.exp s))) (Icc (Real.log 28) (supTop B t)) :=
    (contDiffOn_iter hI hsm j).continuousOn.mono hsub
  have hElo : etaU (Real.exp (Real.log 28)) ^ 2 = 0 := by
    rw [Real.exp_log (by norm_num), etaU_of_le (by norm_num) le_rfl]; norm_num
  have hChi : chiU B.lam1 (B.lam t * Real.exp (supTop B t)) ^ 2 = 0 := by
    have : B.lam t * Real.exp (supTop B t) = 379.5 * B.lam1 := by
      unfold supTop
      rw [Real.exp_log (by positivity)]; field_simp
    rw [this, chiU_of_ge h1 le_rfl]; norm_num
  have hΓ' : ∀ s ∈ Icc (Real.log 28) (supTop B t),
      |deriv (fun s => WU (s - Real.log (ρ / B.lam t))) s * DU s
        + WU (s - Real.log (ρ / B.lam t)) * (gU * (Real.exp (-(4 * s)) * (-4)))|
      ≤ Gam1L * (WU (s - Real.log (ρ / B.lam t)) * DU s) := by
    intro s hs
    have hWd := ((WJ.contDiff_WU_sub (Real.log (ρ / B.lam t))).differentiable (by simp)) s
    have hTh := hWd.hasDerivAt.mul (hasDerivAt_DU' s)
    have hk := hΓ (s, Real.log (ρ / B.lam t)) ⟨hs.1, hs56⟩
    have hTpos : 0 < WU (s - Real.log (ρ / B.lam t)) * DU s := mul_pos (WU_pos _) (WJ.DU_pos' s)
    have hk' : |deriv (fun y => WU (y - Real.log (ρ / B.lam t)) * DU y) s
        / (WU (s - Real.log (ρ / B.lam t)) * DU s)| ≤ Gam1L := hk
    have hTh' : HasDerivAt (fun y => WU (y - Real.log (ρ / B.lam t)) * DU y)
        (deriv (fun s => WU (s - Real.log (ρ / B.lam t))) s * DU s
          + WU (s - Real.log (ρ / B.lam t)) * (gU * (Real.exp (-(4 * s)) * (-4)))) s := hTh
    rw [hTh'.deriv, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos] at hk'
    exact hk'
  have hcore := transport_core (sρ := Real.log (ρ / B.lam t)) (lo := Real.log 28) (hi := supTop B t)
    (c0 := 1 / 4 - B.a t) (β0 := B.b t * cθ)
    (E := fun s => etaU (Real.exp s) ^ 2) (C := fun s => chiU B.lam1 (B.lam t * Real.exp s) ^ 2)
    (dE := dEtaSq) (dC := dChiSq B.lam1 (B.lam t))
    (zj := iteratedDeriv j (fun s => B.v t (Real.exp s)))
    (zj1 := iteratedDeriv (j + 1) (fun s => B.v t (Real.exp s)))
    (zo := iteratedDeriv 1 (fun s => B.v t (Real.exp s)))
    (it := fun s => iteratedDeriv j (fun s' => SA.D1.cOf (B.a t) (B.b t) cθ s'
      * iteratedDeriv 1 (fun s => B.v t (Real.exp s)) s') s)
    (jj := jj) (dl := dl) (nj := nj) (Cj := CjU j)
    hlohi le_rfl hasDerivAt_etaSq' (hasDerivAt_chiSqExp h1 hl) continuous_dEtaSq (continuous_dChiSq h1 hl)
    (fun s => sq_nonneg _) (fun s => ⟨sq_nonneg _, chiU_sq_le _ _⟩) dEtaSq_nonneg hElo hChi hz hz1c hzoc
    (fun s hs => by simpa using hit s (hsub hs))
    (by have := (abs_le.1 ha).2; linarith) (by have := (abs_le.1 ha).1; linarith) hbc hn hdl hCj hΓ'
  have hPsit : ∀ s, deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t =
      -(1 / 4 - B.a t) * (etaU (Real.exp s) ^ 2 *
        (dChiSq B.lam1 (B.lam t) s * WU (s - Real.log (ρ / B.lam t))
          + chiU B.lam1 (B.lam t * Real.exp s) ^ 2 * deriv (fun s => WU (s - Real.log (ρ / B.lam t))) s)
        * DU s * phiU s) := by
    intro s
    have h := (WJ.hasDerivAt_PsiU_tau (s := s) h1 hρ hl hfr.lam_deriv).deriv
    have hWd := ((WJ.contDiff_WU_sub (Real.log (ρ / B.lam t))).differentiable (by simp)) s
    have hm : HasDerivAt (fun x => chiU B.lam1 (B.lam t * Real.exp x) ^ 2 * WU (x - Real.log (ρ / B.lam t)))
        (dChiSq B.lam1 (B.lam t) s * WU (s - Real.log (ρ / B.lam t))
          + chiU B.lam1 (B.lam t * Real.exp s) ^ 2 * deriv (fun s => WU (s - Real.log (ρ / B.lam t))) s) s :=
      (hasDerivAt_chiSqExp h1 hl s).mul hWd.hasDerivAt
    rw [h, hm.deriv]
  beta_reduce at hcore
  refine le_of_eq_of_le ?_ (hcore.trans (le_of_eq ?_))
  · unfold transPU
    congr 1
    exact intervalIntegral.integral_congr (fun s _ => by rw [hPsit s]; rfl)
  · have eD : dDamp B ρ j t = ∫ s in Real.log 28..supTop B t,
        Real.exp (-(4 * s)) * etaU (Real.exp s) ^ 2 * chiU B.lam1 (B.lam t * Real.exp s) ^ 2
          * WU (s - Real.log (ρ / B.lam t)) * phiU s * iteratedDeriv j (fun s => B.v t (Real.exp s)) s ^ 2 := rfl
    have eA : dAbs B ρ j t = ∫ s in Real.log 28..supTop B t,
        Real.exp (-s) * psiG (Real.log (ρ / B.lam t)) (fun s => etaU (Real.exp s) ^ 2)
          (fun s => chiU B.lam1 (B.lam t * Real.exp s) ^ 2) s
          * iteratedDeriv j (fun s => B.v t (Real.exp s)) s ^ 2 := rfl
    have eA1 : dAbs B ρ 1 t = ∫ s in Real.log 28..supTop B t,
        Real.exp (-s) * psiG (Real.log (ρ / B.lam t)) (fun s => etaU (Real.exp s) ^ 2)
          (fun s => chiU B.lam1 (B.lam t * Real.exp s) ^ 2) s
          * iteratedDeriv 1 (fun s => B.v t (Real.exp s)) s ^ 2 := rfl
    have eO : oTPU B ρ j t = SA.abar * ∫ s in Real.log 28..supTop B t,
        Real.exp (-s) * |dChiSq B.lam1 (B.lam t) s| * etaU (Real.exp s) ^ 2
          * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s)
          * iteratedDeriv j (fun s => B.v t (Real.exp s)) s ^ 2 := by
      unfold oTPU
      congr 1
      exact intervalIntegral.integral_congr (fun s _ => by simp only [deriv_chiSqExp h1 hl s]; rfl)
    have eI : dInfl B ρ j t = ∫ s in Real.log 28..supTop B t,
        dEtaSq s * (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s)
          * iteratedDeriv j (fun s => B.v t (Real.exp s)) s ^ 2 := dInfl_eq h1 hl hle hzjc
    rw [eI, eD, eA, eA1, eO]
    unfold absCoef cminU cplusB
    ring

/-! ### `TransportSpec` at `puTerms` -/

/-- **`TransportSpec` at `puTerms`** (Lemma T (i)–(iv), `LU:110–126`). -/
theorem transportSpec_puTerms {P : PUConsts} {B : BSData} {ρ τρ σ cθ : ℝ} {j : ℕ} (hj : j < 3)
    (h1 : 0 < B.lam1) (hρ : 0 < ρ) (hcθ : |cθ| ≤ 1) (hΓ : PwLe kGam1Theta WtDom Gam1L)
    (hfr : ∀ t ∈ Ioo τρ σ, FrameLaw B t) (hl : ∀ t ∈ Ioo τρ σ, 0 < B.lam t)
    (hle : ∀ t ∈ Ioo τρ σ, B.lam t ≤ B.lam1)
    (hs56 : ∀ t ∈ Ioo τρ σ, Real.log 56 ≤ Real.log (ρ / B.lam t))
    (hab : ∀ t ∈ Ioo τρ σ, |B.a t| ≤ SA.abar ∧ |B.b t| ≤ SA.abar)
    (hsm : ∀ t ∈ Ioo τρ σ,
      ContDiffOn ℝ ∞ (fun s => B.v t (Real.exp s)) (Ioo (Real.log 14) (Real.log (B.Ymax t)))) :
    TransportSpec B ρ τρ σ (puTerms P B ρ cθ) j := by
  intro t ht
  have hbc : |B.b t * cθ| ≤ SA.abar := by
    rw [abs_mul]
    calc |B.b t| * |cθ| ≤ SA.abar * 1 :=
          mul_le_mul (hab t ht).2 hcθ (abs_nonneg _) (by norm_num [SA.abar])
      _ = SA.abar := mul_one _
  have hI : IsOpen (Ioo (Real.log 14) (Real.log (B.Ymax t))) := isOpen_Ioo
  have hsmt := hsm t ht
  show transPU B ρ cθ j t ≤ _
  interval_cases j
  · have := transport_at (j := 0) (jj := 0) (dl := 0) (nj := 1) h1 hρ hΓ (hfr t ht) (hl t ht) (hle t ht) (hs56 t ht)
      (hab t ht).1 hbc hsmt (by norm_num) le_rfl (by norm_num [CjU])
      (fun s hs => by rw [itD0]; norm_num [SA.D1.cOf])
    have e : bcD B ρ 0 t = 0 := rfl
    show _ ≤ _ + bcD B ρ 0 t + oTPU B ρ 0 t
    rw [e]; simpa using this
  · have := transport_at (j := 1) (jj := 1) (dl := 0) (nj := 1) h1 hρ hΓ (hfr t ht) (hl t ht) (hle t ht) (hs56 t ht)
      (hab t ht).1 hbc hsmt (by norm_num) le_rfl (by norm_num [CjU])
      (fun s hs => by rw [itD1 hI hsmt (B.a t) (B.b t) cθ hs]; simp [SA.D1.cOf]; ring)
    have e : bcD B ρ 1 t = 0 := rfl
    show _ ≤ _ + bcD B ρ 1 t + oTPU B ρ 1 t
    rw [e]; simpa using this
  · have := transport_at (j := 2) (jj := 2) (dl := 1) (nj := 3) h1 hρ hΓ (hfr t ht) (hl t ht) (hle t ht) (hs56 t ht)
      (hab t ht).1 hbc hsmt (by norm_num) (by norm_num) (by show Gam1L + 3 + 1 ≤ Gam1L + 4; linarith)
      (fun s hs => by rw [itD2 hI hsmt (B.a t) (B.b t) cθ hs]; simp [SA.D1.cOf]; ring)
    have e : bcD B ρ 2 t = SA.abar * dAbs B ρ 1 t := rfl
    show _ ≤ _ + bcD B ρ 2 t + oTPU B ρ 2 t
    rw [e]; linarith

/-- The same, at the instantiation `P = U.P` of F-3. -/
theorem transportSpec_puTermsU {U : UData} {B : BSData} {ρ τρ σ cθ : ℝ} {j : ℕ} (hj : j < 3)
    (h1 : 0 < B.lam1) (hρ : 0 < ρ) (hcθ : |cθ| ≤ 1) (hΓ : PwLe kGam1Theta WtDom Gam1L)
    (hfr : ∀ t ∈ Ioo τρ σ, FrameLaw B t) (hl : ∀ t ∈ Ioo τρ σ, 0 < B.lam t)
    (hle : ∀ t ∈ Ioo τρ σ, B.lam t ≤ B.lam1)
    (hs56 : ∀ t ∈ Ioo τρ σ, Real.log 56 ≤ Real.log (ρ / B.lam t))
    (hab : ∀ t ∈ Ioo τρ σ, |B.a t| ≤ SA.abar ∧ |B.b t| ≤ SA.abar)
    (hsm : ∀ t ∈ Ioo τρ σ,
      ContDiffOn ℝ ∞ (fun s => B.v t (Real.exp s)) (Ioo (Real.log 14) (Real.log (B.Ymax t)))) :
    TransportSpec B ρ τρ σ (puTermsU U B ρ cθ) j :=
  transportSpec_puTerms hj h1 hρ hcθ hΓ hfr hl hle hs56 hab hsm

/-- `Q.Gamma1_Theta = Gam1L`: the `Γ₁(Θ)` premise from the certificate record. -/
theorem gam1_of_qlink (h : QLink QHair) : PwLe kGam1Theta WtDom Gam1L := h.Gamma1_Theta

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.transportSpec_puTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transportSpec_puTerms
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.transport_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transport_at
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.itD2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms itD2
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.dInfl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dInfl_eq

set_option pp.parens true in
#check @transportSpec_puTerms
set_option pp.parens true in
#check @transport_at
set_option pp.parens true in
#check @transport_core
set_option pp.parens true in
#check @pw_main

end CWFlow.Hairclip.Step3.LemmaU.PU
