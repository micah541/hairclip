import CWFlow.Hairclip.LemmaU.PUEnergyTools
import CWFlow.Hairclip.LemmaU.WJ.WeightMisc

/-!
# Lemma U, unit M4b (part 2): the time derivative of `𝔈^ρ_j` with the moving weight and the moving upper limit

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4B/`. New file; nothing existing is edited. `LU:n` = `lemmaU_v44.tex`.

`𝔈_j(t) = ∫_{ln 28}^{supTop(t)} Ψ(t, s) z_j(t, s)² ds`, `supTop(t) = ln(379.5λ₁/λ(t))` (`energyU`). The weight
`Ψ(t, ·)` vanishes for `s ≥ supTop(t)` (`χ = 0` there), so near `t₀` the energy is the integral over the **fixed**
interval `[ln 28, supTop(t₀) + δ]` (`δ = ln(700/379.5)/3`), which lies inside the open chart interval
`(ln 14, ln Ymax(t))` for `t` near `t₀` (`LU:281–283`, `LU_PLAN` F-8). Differentiation under the integral sign with a
constant bound (`PUE.hasDerivAt_integral_const_bound`) uses

* `Ψ(t, s) = η(eˢ)² G(s + ln λ(t)) D(s) φ(s)` (`WJ.PsiU_eq_G`) with `G = WJ.Gchw ∈ C²`, so `∂_tΨ = −c(t)·PG(t, s)`,
  `c = ¼ − a`, `|c| ≤ 1` by `modAB_input`;
* `z_j = (∂_s)^j F − p^j U₁` and `∂_t z_j = (∂_s)^j ∂_t F + p^j c pU₁` on the interior of the (P1) region
  (`smooth_input`), both jointly continuous there.

The contribution of `(supTop(t₀), supTop(t₀) + δ]` vanishes (`Ψ = ∂_tΨ = 0` there), and `∂_t z_j = ∂_s^j vRHS` on the
support (M2 `zT_hasDerivAt`, uniqueness of the derivative). Result: **`EU_hasDerivAt`**

  `𝔈_j′(t₀) = ∫_{ln 28}^{supTop(t₀)} (∂_tΨ z_j² + Ψ · 2 z_j ∂_s^j vRHS)`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PUE

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.PU

section leib

variable {B : BSData} {σ ρ : ℝ}

/-- The interior of the (P1) region (open). -/
abbrev OU (B : BSData) (σ : ℝ) : Set (ℝ × ℝ) := interior (RgnU B σ)

theorem OU_fst {t s : ℝ} (h : (t, s) ∈ OU B σ) : t ∈ Icc B.τ₁ σ := (interior_subset h).1

theorem lam1_pos (hpos : lamPos_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) : 0 < B.lam1 :=
  hpos B.τ₁ ⟨le_rfl, ht.1.trans ht.2⟩

theorem mem_OU (hpos : lamPos_input B σ) (hF : frame_input B σ) {t s : ℝ} (ht : t ∈ Ioo B.τ₁ σ)
    (hs : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t))) : (t, s) ∈ OU B σ := by
  have hτI : t ∈ Icc B.τ₁ σ := Ioo_subset_Icc_self ht
  exact mem_interior_iff_mem_nhds.2 (rgnU_mem_nhds (lam1_pos hpos hτI) (hpos t hτI) (hF t hτI) ht hs)

/-- The `s`-slice `s ↦ v(t, eˢ)` is `C^∞` on the open chart interval. -/
theorem vsl_contDiffOn (hpos : lamPos_input B σ) (hsm : smooth_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) :
    ContDiffOn ℝ ∞ (fun s => B.v t (Real.exp s)) (Ioo (Real.log 14) (Real.log (B.Ymax t))) := by
  rw [v_slice]
  exact ((fexp_contDiffOn hsm ht).mono Ioo_subset_Icc_self).sub
    (U1s_contDiff (lam1_pos hpos ht) (hpos t ht)).contDiffOn

/-- `z_j` in the two-variable form. -/
def zq (B : BSData) (j : ℕ) (t s : ℝ) : ℝ := (VJ.pS^[j] (Fq B)) (t, s) - pExp ^ j * U1s B t s

/-- `∂_t z_j` in the two-variable form. -/
def ztq (B : BSData) (j : ℕ) (t s : ℝ) : ℝ :=
  (VJ.pS^[j] (VJ.pT (Fq B))) (t, s) + pExp ^ j * ((1 / 4 - B.a t) * (pExp * U1s B t s))

theorem zU_eq_zq (hpos : lamPos_input B σ) (hsm : smooth_input B σ) (j : ℕ) {t s : ℝ} (h : (t, s) ∈ OU B σ) :
    zU B j t s = zq B j t s := by
  have ht := OU_fst h
  have h1 := lam1_pos hpos ht
  have hlt := hpos t ht
  have hFO : ContDiffOn ℝ ∞ (Fq B) (OU B σ) := hsm.mono interior_subset
  have hc1 : ContDiffAt ℝ j (fun y => Fq B (t, y)) s :=
    (VJ.slice_contDiffAt isOpen_interior hFO h).of_le (by exact_mod_cast le_top)
  have hc2 : ContDiffAt ℝ j (U1s B t) s := (U1s_contDiff h1 hlt).contDiffAt.of_le (by exact_mod_cast le_top)
  show iteratedDeriv j ((fun y => Fq B (t, y)) - U1s B t) s = _
  rw [iteratedDeriv_sub hc1 hc2, iteratedDeriv_U1s h1 hlt, iteratedDeriv_slice_eq isOpen_interior j hFO h]
  rfl

/-- **`∂_t z_j`** at every interior point of the (P1) region. -/
theorem zU_hasDerivAt_t (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ) (j : ℕ)
    {t s : ℝ} (h : (t, s) ∈ OU B σ) :
    HasDerivAt (fun t' => zU B j t' s) (ztq B j t s) t := by
  have ht := OU_fst h
  have h1 := lam1_pos hpos ht
  have hl := hpos t ht
  have hFL := hF t ht
  have hOo : IsOpen (OU B σ) := isOpen_interior
  have hFO : ContDiffOn ℝ ∞ (Fq B) (OU B σ) := hsm.mono interior_subset
  have eL : (fun t' => zU B j t' s) =ᶠ[𝓝 t]
      fun t' => iteratedDeriv j (fun y => Fq B (t', y)) s - pExp ^ j * U1s B t' s := by
    filter_upwards [VJ.sliceT_mem_nhds hOo h] with t' ht'
    have htR := OU_fst ht'
    have hlt := hpos t' htR
    have hc1 : ContDiffAt ℝ j (fun y => Fq B (t', y)) s :=
      (VJ.slice_contDiffAt hOo hFO ht').of_le (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℝ j (U1s B t') s := (U1s_contDiff h1 hlt).contDiffAt.of_le (by exact_mod_cast le_top)
    show iteratedDeriv j ((fun y => Fq B (t', y)) - U1s B t') s = _
    rw [iteratedDeriv_sub hc1 hc2, iteratedDeriv_U1s h1 hlt]
  have hA := VJ.hasDerivAt_iteratedDeriv_slice j hFO hOo h
  rw [iteratedDeriv_slice_eq hOo j (VJ.contDiffOn_pT hOo hFO) h] at hA
  have hB : HasDerivAt (fun t' => pExp ^ j * U1s B t' s)
      (pExp ^ j * (-(1 / 4 - B.a t) * (pExp * U1s B t s))) t :=
    (propB'_transport hFL h1 hl (Real.exp_pos s)).const_mul _
  refine ((hA.sub hB).congr_of_eventuallyEq eL).congr_deriv ?_
  unfold ztq; ring

/-! ### The weight -/

/-- `PG(t, s) = η(eˢ)² G′(s + ln λ(t)) D(s) φ(s)`, so that `∂_tΨ = −(¼ − a)·PG`. -/
def PG (B : BSData) (ρ t s : ℝ) : ℝ :=
  etaU (Real.exp s) ^ 2 * deriv (WJ.Gchw B.lam1 ρ) (s + Real.log (B.lam t)) * DU s * phiU s

theorem hasDerivAt_PsiU_G (hρ : 0 < ρ) {t s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hFL : FrameLaw B t) :
    HasDerivAt (fun t' => PsiU B.lam1 (B.lam t') ρ s) (-(1 / 4 - B.a t) * PG B ρ t s) t := by
  have hG := WJ.differentiable_Gchw h1 ρ
  have hlog : HasDerivAt (fun τ' => s + Real.log (B.lam τ')) (-(1 / 4 - B.a t) * B.lam t / B.lam t) t :=
    (hFL.lam_deriv.log hl.ne').const_add s
  have hcomp := ((hG (s + Real.log (B.lam t))).hasDerivAt.comp t hlog).const_mul (etaU (Real.exp s) ^ 2)
    |>.mul_const (DU s) |>.mul_const (phiU s)
  have hev : ∀ᶠ τ' in 𝓝 t, PsiU B.lam1 (B.lam τ') ρ s =
      etaU (Real.exp s) ^ 2 * WJ.Gchw B.lam1 ρ (s + Real.log (B.lam τ')) * DU s * phiU s := by
    filter_upwards [hFL.lam_deriv.continuousAt.eventually (lt_mem_nhds hl)] with τ' h'
    exact WJ.PsiU_eq_G h' hρ s
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold PG
  field_simp

theorem contDiff_Gchw (h1 : 0 < B.lam1) (ρ : ℝ) : ContDiff ℝ 2 (WJ.Gchw B.lam1 ρ) := by
  have e : WJ.Gchw B.lam1 ρ = fun u =>
      (1 - LemmaO.sstep ((u - Real.log (rChi * B.lam1)) / ell1)) ^ 2 * WU (u - Real.log ρ) :=
    funext (WJ.Gchw_eq h1 ρ)
  rw [e]
  have hs : ContDiff ℝ 2 fun u : ℝ => LemmaO.sstep ((u - Real.log (rChi * B.lam1)) / ell1) :=
    LemmaO.contDiff_sstep.comp (by fun_prop)
  exact ((contDiff_const.sub hs).pow 2).mul (contDiff_infty.1 (WJ.contDiff_WU_sub (Real.log ρ)) 2)

theorem continuous_deriv_Gchw (h1 : 0 < B.lam1) (ρ : ℝ) : Continuous (deriv (WJ.Gchw B.lam1 ρ)) :=
  (contDiff_Gchw h1 ρ).continuous_deriv (by norm_num)

theorem continuous_Gchw (h1 : 0 < B.lam1) (ρ : ℝ) : Continuous (WJ.Gchw B.lam1 ρ) :=
  (contDiff_Gchw h1 ρ).continuous

theorem continuous_etaU_exp : Continuous fun s : ℝ => etaU (Real.exp s) := by
  have hss : Continuous LemmaO.sstep := LemmaO.contDiff_sstep.continuous
  unfold etaU
  exact hss.comp (((Real.continuous_exp.div_const 28).log fun s => (by positivity)).div_const _)

/-- `Ψ(t, s) = 0` for `s ≥ supTop(t)`. -/
theorem PsiU_eq_zero_of_ge {t s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hs : supTop B t ≤ s) :
    PsiU B.lam1 (B.lam t) ρ s = 0 := by
  have hr : 379.5 * B.lam1 ≤ B.lam t * Real.exp s := by
    have h0 : 0 < 379.5 * B.lam1 / B.lam t := by positivity
    have := Real.exp_le_exp.2 hs
    rw [supTop, Real.exp_log h0] at this
    rw [div_le_iff₀ hl] at this
    linarith
  unfold PsiU
  rw [chiU_of_ge h1 hr]
  ring

/-- `G′(u) = 0` for `u > ln(379.5λ₁)` (`G = χ²W` vanishes there). -/
theorem deriv_Gchw_eq_zero (h1 : 0 < B.lam1) {u : ℝ} (hu : Real.log (379.5 * B.lam1) < u) :
    deriv (WJ.Gchw B.lam1 ρ) u = 0 := by
  have hev : WJ.Gchw B.lam1 ρ =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have : 379.5 * B.lam1 ≤ Real.exp v := by
      have := Real.exp_le_exp.2 (le_of_lt hv)
      rwa [Real.exp_log (by positivity)] at this
    unfold WJ.Gchw
    rw [chiU_of_ge h1 this]; ring
  rw [hev.deriv_eq]; simp

theorem PG_eq_zero_of_gt {t s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hs : supTop B t < s) :
    PG B ρ t s = 0 := by
  have hu : Real.log (379.5 * B.lam1) < s + Real.log (B.lam t) := by
    have e : supTop B t = Real.log (379.5 * B.lam1) - Real.log (B.lam t) := by
      unfold supTop; rw [Real.log_div (by positivity) hl.ne']
    linarith
  unfold PG
  rw [deriv_Gchw_eq_zero h1 hu]; ring

/-! ### The bound -/

theorem abs_c_le (hab : modAB_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) : |1 / 4 - B.a t| ≤ 1 := by
  have h := (hab t ht).1
  have hb : SA.abar ≤ 1 / 2 := by norm_num [SA.abar]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem bound_H' {c g z Ψ q u p C1 C2 C3 C4 C5 : ℝ} (n : ℕ) (hc : |c| ≤ 1) (hg : |g| ≤ C1) (hz : |z| ≤ C2)
    (hq : |q| ≤ C3) (hu : |u| ≤ C4) (hΨ : |Ψ| ≤ C5) :
    |-c * g * z ^ 2 + Ψ * (2 * z * (q + p ^ n * (c * (p * u))))|
      ≤ C1 * C2 ^ 2 + C5 * (2 * C2 * (C3 + |p| ^ n * (|p| * C4))) := by
  have hC1 : 0 ≤ C1 := (abs_nonneg _).trans hg
  have hC2 : 0 ≤ C2 := (abs_nonneg _).trans hz
  have hC3 : 0 ≤ C3 := (abs_nonneg _).trans hq
  have hC4 : 0 ≤ C4 := (abs_nonneg _).trans hu
  have hC5 : 0 ≤ C5 := (abs_nonneg _).trans hΨ
  have e1 : |-c * g * z ^ 2| ≤ C1 * C2 ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_pow]
    calc |c| * |g| * |z| ^ 2 ≤ 1 * C1 * C2 ^ 2 := by gcongr
      _ = C1 * C2 ^ 2 := by ring
  have hcp : |c| * (|p| * |u|) ≤ |p| * C4 := by
    calc |c| * (|p| * |u|) ≤ 1 * (|p| * C4) :=
          mul_le_mul hc (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) (by positivity) zero_le_one
      _ = |p| * C4 := by ring
  have e2 : |q + p ^ n * (c * (p * u))| ≤ C3 + |p| ^ n * (|p| * C4) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    exact add_le_add hq (mul_le_mul_of_nonneg_left hcp (by positivity))
  have e3 : |Ψ * (2 * z * (q + p ^ n * (c * (p * u))))| ≤ C5 * (2 * C2 * (C3 + |p| ^ n * (|p| * C4))) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    gcongr
  exact (abs_add_le _ _).trans (add_le_add e1 e3)

/-- Restriction of a two-variable continuity statement to the slice `{t₀} × S`. -/
theorem contOn_slice {F : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} {S : Set ℝ} {t0 : ℝ} (hF : ContinuousOn F K)
    (h : ∀ s ∈ S, ((t0, s) : ℝ × ℝ) ∈ K) : ContinuousOn (fun s => F (t0, s)) S :=
  hF.comp (by fun_prop : Continuous fun s : ℝ => ((t0, s) : ℝ × ℝ)).continuousOn h

/-! ### The moving-limit derivative -/

/-- `δ = ln(700/379.5)/3 > 0`: the margin between the support top and the chart top. -/
def dTop : ℝ := Real.log (700 / 379.5) / 3

theorem dTop_pos : 0 < dTop := by unfold dTop; have := Real.log_pos (by norm_num : (1 : ℝ) < 700 / 379.5); positivity

theorem logYmax_eq (h1 : 0 < B.lam1) {t : ℝ} (hl : 0 < B.lam t) :
    Real.log (B.Ymax t) = supTop B t + 3 * dTop := by
  unfold BSData.Ymax supTop dTop
  rw [show 700 * B.lam1 / B.lam t = (700 / 379.5) * (379.5 * B.lam1 / B.lam t) by field_simp,
    Real.log_mul (by norm_num) (by positivity)]
  ring

theorem log28_le_supTop (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) {t : ℝ}
    (ht : t ∈ Icc B.τ₁ σ) : Real.log 28 ≤ supTop B t :=
  (WJ.log28_lt_3795 (lam1_pos hpos ht) (hpos t ht) (lam_le_lam1 hF hpos hab ht)).le

/-- The integrand `H(t, s) = Ψ(t, s) z_j(t, s)²` and its `t`-derivative. -/
def Hq (B : BSData) (ρ : ℝ) (j : ℕ) (t s : ℝ) : ℝ := PsiU B.lam1 (B.lam t) ρ s * zU B j t s ^ 2

def Hq' (B : BSData) (ρ : ℝ) (j : ℕ) (t s : ℝ) : ℝ :=
  -(1 / 4 - B.a t) * PG B ρ t s * zU B j t s ^ 2 + PsiU B.lam1 (B.lam t) ρ s * (2 * zU B j t s * ztq B j t s)

theorem continuousOn_zU (hpos : lamPos_input B σ) (hsm : smooth_input B σ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc B.τ₁ σ) : ContinuousOn (fun s => zU B j t s) (Ioo (Real.log 14) (Real.log (B.Ymax t))) :=
  continuousOn_iteratedDeriv_open isOpen_Ioo (vsl_contDiffOn hpos hsm ht) j

/-- **The moving-limit derivative of `𝔈_j`** (`LU:281–289`, Step 0). -/
theorem EU_hasDerivAt (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hab : modAB_input B σ) {cθ : ℝ} (hsl : SlopeOn B σ cθ) (hρ : 0 < ρ) (j : ℕ) {t0 : ℝ}
    (ht0 : t0 ∈ Ioo B.τ₁ σ) :
    HasDerivAt (EU B ρ j)
      (∫ s in Real.log 28..supTop B t0, (deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t0 * zU B j t0 s ^ 2
        + PsiU B.lam1 (B.lam t0) ρ s * (2 * zU B j t0 s * iteratedDeriv j (vRHS B cθ t0) s))) t0 := by
  have ht0I : t0 ∈ Icc B.τ₁ σ := Ioo_subset_Icc_self ht0
  have h1 := lam1_pos hpos ht0I
  set a := Real.log 28
  set T0 := supTop B t0
  set S1 := T0 + dTop
  have hdT := dTop_pos
  have haT0 : a ≤ T0 := log28_le_supTop hpos hF hab ht0I
  -- choice of ε
  have hTc : ContinuousAt (supTop B) t0 := by
    unfold supTop
    exact (continuousAt_const.div (hF t0 ht0I).lam_deriv.continuousAt (hpos t0 ht0I).ne').log
      (ne_of_gt (div_pos (mul_pos (by norm_num) h1) (hpos t0 ht0I)))
  obtain ⟨ε1, hε1, hε1'⟩ := Metric.continuousAt_iff.1 hTc dTop hdT
  obtain ⟨ε2, hε2, hε2'⟩ := Metric.isOpen_iff.1 isOpen_Ioo t0 ht0
  set ε := min ε1 ε2 / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; exact half_pos (lt_min hε1 hε2)
  have hcb : ∀ t ∈ Metric.closedBall t0 ε, t ∈ Ioo B.τ₁ σ ∧ |supTop B t - T0| < dTop := by
    intro t ht
    have hd : dist t t0 < min ε1 ε2 := lt_of_le_of_lt (Metric.mem_closedBall.1 ht)
      (by rw [hεdef]; linarith [lt_min hε1 hε2])
    refine ⟨hε2' (Metric.mem_ball.2 (lt_of_lt_of_le hd (min_le_right _ _))), ?_⟩
    have := hε1' (lt_of_lt_of_le hd (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hK : ∀ t ∈ Metric.closedBall t0 ε, ∀ s ∈ Icc a S1, (t, s) ∈ OU B σ := by
    intro t ht s hs
    obtain ⟨htI, hT⟩ := hcb t ht
    have hl := hpos t (Ioo_subset_Icc_self htI)
    refine mem_OU hpos hF htI ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, ?_⟩
    rw [logYmax_eq h1 hl]
    rw [abs_lt] at hT
    linarith [hs.2]
  have hball : ∀ t ∈ Metric.ball t0 ε, t ∈ Metric.closedBall t0 ε := fun t ht => Metric.ball_subset_closedBall ht
  -- compact bounds
  have hKc : IsCompact (Metric.closedBall t0 ε ×ˢ Icc a S1) := (isCompact_closedBall t0 ε).prod isCompact_Icc
  have hKO : Metric.closedBall t0 ε ×ˢ Icc a S1 ⊆ OU B σ := fun q hq => hK q.1 hq.1 q.2 hq.2
  have hKI : ∀ q ∈ Metric.closedBall t0 ε ×ˢ Icc a S1, q.1 ∈ Icc B.τ₁ σ := fun q hq => OU_fst (hKO hq)
  have hFO : ContDiffOn ℝ ∞ (Fq B) (OU B σ) := hsm.mono interior_subset
  have hlamc : ContinuousOn (fun q : ℝ × ℝ => B.lam q.1) (Metric.closedBall t0 ε ×ˢ Icc a S1) :=
    (lam_continuousOn hF).comp continuousOn_fst fun q hq => hKI q hq
  have hlogc : ContinuousOn (fun q : ℝ × ℝ => Real.log (B.lam q.1)) (Metric.closedBall t0 ε ×ˢ Icc a S1) :=
    hlamc.log fun q hq => (hpos q.1 (hKI q hq)).ne'
  have hU1c : ContinuousOn (fun q : ℝ × ℝ => U1s B q.1 q.2) (Metric.closedBall t0 ε ×ˢ Icc a S1) := by
    have hc : ContinuousOn (fun q : ℝ × ℝ => U1amp B q.1 * Real.exp (pExp * q.2))
        (Metric.closedBall t0 ε ×ˢ Icc a S1) := by
      unfold U1amp
      exact ((continuousOn_const.mul ((hlogc.sub continuousOn_const).const_smul pExp).rexp)).mul
        (by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (pExp * q.2)).continuousOn
    refine hc.congr fun q hq => ?_
    show U1s B q.1 q.2 = _
    rw [U1s_eq h1 (hpos q.1 (hKI q hq))]
  have hPGc : ContinuousOn (fun q : ℝ × ℝ => PG B ρ q.1 q.2) (Metric.closedBall t0 ε ×ˢ Icc a S1) := by
    unfold PG
    have hd := continuous_deriv_Gchw h1 ρ
    have he := continuous_etaU_exp
    exact (((he.comp continuous_snd).continuousOn.pow 2).mul
      (hd.comp_continuousOn (continuous_snd.continuousOn.add hlogc))).mul
      ((WJ.contDiff_DU.continuous.comp continuous_snd).continuousOn) |>.mul
      ((WJ.contDiff_phiU.continuous.comp continuous_snd).continuousOn)
  have hPsic : ContinuousOn (fun q : ℝ × ℝ => PsiU B.lam1 (B.lam q.1) ρ q.2)
      (Metric.closedBall t0 ε ×ˢ Icc a S1) := by
    have hG := continuous_Gchw h1 ρ
    have he := continuous_etaU_exp
    have hc : ContinuousOn (fun q : ℝ × ℝ => etaU (Real.exp q.2) ^ 2 * WJ.Gchw B.lam1 ρ (q.2 + Real.log (B.lam q.1))
        * DU q.2 * phiU q.2) (Metric.closedBall t0 ε ×ˢ Icc a S1) :=
      (((he.comp continuous_snd).continuousOn.pow 2).mul
        (hG.comp_continuousOn (continuous_snd.continuousOn.add hlogc))).mul
        ((WJ.contDiff_DU.continuous.comp continuous_snd).continuousOn) |>.mul
        ((WJ.contDiff_phiU.continuous.comp continuous_snd).continuousOn)
    exact hc.congr fun q hq => WJ.PsiU_eq_G (hpos q.1 (hKI q hq)) hρ q.2
  have hzc : ContinuousOn (fun q : ℝ × ℝ => zq B j q.1 q.2) (Metric.closedBall t0 ε ×ˢ Icc a S1) := by
    unfold zq
    exact ((contDiffOn_pS_iter isOpen_interior j hFO).continuousOn.mono hKO).sub (continuousOn_const.mul hU1c)
  have hQc : ContinuousOn (fun q : ℝ × ℝ => (VJ.pS^[j] (VJ.pT (Fq B))) q) (Metric.closedBall t0 ε ×ˢ Icc a S1) :=
    (contDiffOn_pS_iter isOpen_interior j (VJ.contDiffOn_pT isOpen_interior hFO)).continuousOn.mono hKO
  obtain ⟨C1, hC1⟩ := hKc.exists_bound_of_continuousOn hPGc
  obtain ⟨C2, hC2⟩ := hKc.exists_bound_of_continuousOn hzc
  obtain ⟨C3, hC3⟩ := hKc.exists_bound_of_continuousOn hQc
  obtain ⟨C4, hC4⟩ := hKc.exists_bound_of_continuousOn hU1c
  obtain ⟨C5, hC5⟩ := hKc.exists_bound_of_continuousOn hPsic
  -- the derivative under the integral on `[a, S1]`
  have hS1 : a ≤ S1 := by linarith
  have hsub : ∀ t ∈ Metric.closedBall t0 ε, Icc a S1 ⊆ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
    intro t ht s hs
    have := hK t ht s hs
    have hl := hpos t (OU_fst this)
    obtain ⟨htI, hT⟩ := hcb t ht
    refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, ?_⟩
    rw [logYmax_eq h1 hl]; rw [abs_lt] at hT; linarith [hs.2]
  have hcon' : ContinuousOn (Hq' B ρ j t0) (Icc a S1) := by
    have hmem : ∀ s ∈ Icc a S1, ((t0, s) : ℝ × ℝ) ∈ Metric.closedBall t0 ε ×ˢ Icc a S1 :=
      fun s hs => ⟨Metric.mem_closedBall_self hε.le, hs⟩
    have hzt : ContinuousOn (fun s => ztq B j t0 s) (Icc a S1) := by
      show ContinuousOn (fun s => (VJ.pS^[j] (VJ.pT (Fq B))) (t0, s)
        + pExp ^ j * ((1 / 4 - B.a t0) * (pExp * U1s B t0 s))) (Icc a S1)
      exact (contOn_slice hQc hmem).add (continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul (contOn_slice hU1c hmem))))
    have hPG0 : ContinuousOn (fun s => PG B ρ t0 s) (Icc a S1) := contOn_slice hPGc hmem
    have hz0 := (continuousOn_zU hpos hsm j ht0I).mono (hsub t0 (Metric.mem_closedBall_self hε.le))
    have hP0 := (continuous_PsiU (ρ := ρ) h1 (hpos t0 ht0I)).continuousOn (s := Icc a S1)
    unfold Hq'
    exact ((continuousOn_const.mul hPG0).mul (hz0.pow 2)).add (hP0.mul ((continuousOn_const.mul hz0).mul hzt))
  have key := hasDerivAt_integral_const_bound (H := Hq B ρ j) (H' := Hq' B ρ j) (a := a) (b := S1) (t0 := t0)
    (ε := ε) (C := C1 * C2 ^ 2 + C5 * (2 * C2 * (C3 + |pExp| ^ j * (|pExp| * C4)))) hS1 hε
    (fun t ht => by
      have htI : t ∈ Icc B.τ₁ σ := OU_fst (hK t (hball t ht) a ⟨le_rfl, hS1⟩)
      exact (continuous_PsiU h1 (hpos t htI)).continuousOn.mul
        (((continuousOn_zU hpos hsm j htI).mono (hsub t (hball t ht))).pow 2))
    hcon'
    (fun t ht s hs => by
      have hq := hK t (hball t ht) s hs
      have hqK : ((t, s) : ℝ × ℝ) ∈ Metric.closedBall t0 ε ×ˢ Icc a S1 := ⟨hball t ht, hs⟩
      have htI := OU_fst hq
      have hz : |zU B j t s| ≤ C2 := by
        rw [zU_eq_zq hpos hsm j hq]; simpa [Real.norm_eq_abs] using hC2 _ hqK
      have hg : |PG B ρ t s| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 _ hqK
      have hq3 : |(VJ.pS^[j] (VJ.pT (Fq B))) (t, s)| ≤ C3 := by simpa [Real.norm_eq_abs] using hC3 _ hqK
      have hu : |U1s B t s| ≤ C4 := by simpa [Real.norm_eq_abs] using hC4 _ hqK
      have hΨ : |PsiU B.lam1 (B.lam t) ρ s| ≤ C5 := by simpa [Real.norm_eq_abs] using hC5 _ hqK
      unfold Hq' ztq
      exact bound_H' j (abs_c_le hab htI) hg hz hq3 hu hΨ)
    (fun t ht s hs => by
      have hq := hK t (hball t ht) s hs
      have htI := OU_fst hq
      have hP := hasDerivAt_PsiU_G hρ h1 (hpos t htI) (hF t htI) (s := s)
      have hZ := zU_hasDerivAt_t hpos hF hsm j hq
      unfold Hq Hq'
      exact (hP.mul (hZ.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring))
  -- the energy agrees with the fixed-limit integral near `t0`
  have hEq : ∀ t ∈ Metric.ball t0 ε, EU B ρ j t = ∫ s in a..S1, Hq B ρ j t s := by
    intro t ht
    have htc := hball t ht
    obtain ⟨htI, hT⟩ := hcb t htc
    have htI' := Ioo_subset_Icc_self htI
    have hl := hpos t htI'
    have hcon : ContinuousOn (Hq B ρ j t) (Icc a S1) :=
      (continuous_PsiU h1 hl).continuousOn.mul (((continuousOn_zU hpos hsm j htI').mono (hsub t htc)).pow 2)
    have haT : a ≤ supTop B t := log28_le_supTop hpos hF hab htI'
    have hTS : supTop B t ≤ S1 := by rw [abs_lt] at hT; linarith
    have i1 : IntervalIntegrable (Hq B ρ j t) volume a (supTop B t) :=
      (hcon.mono (Icc_subset_Icc le_rfl hTS)).intervalIntegrable_of_Icc haT
    have i2 : IntervalIntegrable (Hq B ρ j t) volume (supTop B t) S1 :=
      (hcon.mono (Icc_subset_Icc haT le_rfl)).intervalIntegrable_of_Icc hTS
    have h0 : ∫ s in supTop B t..S1, Hq B ρ j t s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_)]
      · simp
      · rw [uIcc_of_le hTS] at hs
        simp only [Hq, PsiU_eq_zero_of_ge h1 hl hs.1, zero_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, h0, add_zero]
    rfl
  have key2 : HasDerivAt (EU B ρ j) (∫ s in a..S1, Hq' B ρ j t0 s) t0 :=
    key.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds t0 hε) hEq)
  -- cut the derivative back to `[a, T0]` and identify the integrand
  have hl0 := hpos t0 ht0I
  have j1 : IntervalIntegrable (Hq' B ρ j t0) volume a T0 :=
    (hcon'.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc haT0
  have j2 : IntervalIntegrable (Hq' B ρ j t0) volume T0 S1 :=
    (hcon'.mono (Icc_subset_Icc haT0 le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hz2 : ∫ s in T0..S1, Hq' B ρ j t0 s = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0 : ℝ)) (by linarith) (fun s hs => ?_)]
    · simp
    · simp only [Hq', PsiU_eq_zero_of_ge h1 hl0 hs.1.le, PG_eq_zero_of_gt h1 hl0 hs.1]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, hz2, add_zero] at key2
  refine key2.congr_deriv (intervalIntegral.integral_congr_Ioo_of_le haT0 fun s hs => ?_)
  have hsupp : s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam t0)) := hs
  have hq : (t0, s) ∈ OU B σ := hK t0 (Metric.mem_closedBall_self hε.le) s ⟨hs.1.le, by linarith [hs.2]⟩
  have hu1 := zU_hasDerivAt_t hpos hF hsm j hq
  have hu2 := zT_hasDerivAt hpos hF hsm hsl j ht0 hsupp
  have hPd := (hasDerivAt_PsiU_G hρ h1 hl0 (hF t0 ht0I) (s := s)).deriv
  have huq : ztq B j t0 s = iteratedDeriv j (vRHS B cθ t0) s := hu1.unique hu2
  simp only [Hq', hPd, huq]

end leib

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.EU_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms EU_hasDerivAt

end CWFlow.Hairclip.Step3.LemmaU.PUE
