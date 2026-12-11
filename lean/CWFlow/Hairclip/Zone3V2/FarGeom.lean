import CWFlow.Hairclip.Zone3V2.ConeThm
import CWFlow.Hairclip.Zone3V2.Mirror

/-!
# Zone III v2, unit Z5c (far regime), part 1: plane geometry at `t₁`

Unit Z5CP. Distances in a cylinder frame, the hand-off ray coordinate is `1/λ₁`-Lipschitz, the `t₁` arc of a
member is a graph with slope `≤ 0.08` (diameter of a portion with `ξ`-range `Δ` is `≤ √1.0064 Δ`), the order
lemmas for the side members (`210 > 146.84` argument of R_ZS G-1, here with the chart points `490`, `640`:
`150 > 145.47`), and the monotonicity of the hand-off ray chart `ϑ₁` on `[490, 700]`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

/-! ### Frames and distances -/

theorem norm_sq_frame (K : Cyl) (z w : ℂ) :
    ‖z - w‖ ^ 2 = (K.xi z - K.xi w) ^ 2 + (K.eta z - K.eta w) ^ 2 := by
  have h1 : K.xi z - K.xi w = ((z - w) * conj K.e).re := by
    simp only [Cyl.xi, ← Complex.sub_re]; congr 1; ring
  have h2 : K.eta z - K.eta w = ((z - w) * conj K.e).im := by
    simp only [Cyl.eta, ← Complex.sub_im]; congr 1; ring
  have hn : ‖(z - w) * conj K.e‖ = ‖z - w‖ := by rw [norm_mul, Complex.norm_conj, K.norm_e, mul_one]
  rw [h1, h2, ← hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem abs_xi_sub_le (K : Cyl) (z w : ℂ) : |K.xi z - K.xi w| ≤ ‖z - w‖ := by
  have h := norm_sq_frame K z w
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq_abs]; nlinarith [sq_nonneg (K.eta z - K.eta w)]

section ray

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

/-- The hand-off ray coordinate is `1/λ₁`-Lipschitz. -/
theorem lam_Yh_le (hP : PathData S γ θ₀ B τ') (z w : ℂ) : B.lam1 * |Yh S B z - Yh S B w| ≤ ‖z - w‖ := by
  rw [← Ed_abs hP (s := 1) (Or.inl rfl)]
  exact abs_xi_sub_le _ z w

/-- Two chart points at `t₁` are at distance `≥ λ₁ |y − y'|`. -/
theorem chart_dist (hP : PathData S γ θ₀ B τ') {y y' : ℝ} (hy : y ∈ Icc yG0 700) (hy' : y' ∈ Icc yG0 700) :
    B.lam1 * |y - y'| ≤ ‖γ (B.t1, B.ϑ₁ y) - γ (B.t1, B.ϑ₁ y')‖ := by
  have := lam_Yh_le hP (γ (B.t1, B.ϑ₁ y)) (γ (B.t1, B.ϑ₁ y'))
  rwa [Yh_chart hP hy, Yh_chart hP hy'] at this

/-- `ϑ₁` is continuous and injective on `[yG0, 700]`. -/
theorem theta1_cont (hP : PathData S γ θ₀ B τ') : ContinuousOn B.ϑ₁ (Icc yG0 700) :=
  ((pd_ray hP).ϑ_contDiffOn.continuousOn).congr (fun y hy => hP.theta1 y hy)

theorem theta1_inj (hP : PathData S γ θ₀ B τ') : InjOn B.ϑ₁ (Icc yG0 700) := by
  intro y hy y' hy' he
  have h1 := Yh_chart hP hy
  rw [he, Yh_chart hP hy'] at h1
  exact h1.symm

/-- `ϑ₁ y ∈ uIcc (ϑ₁ a) (ϑ₁ b)` for `a ≤ y ≤ b` in `[yG0, 700]`. -/
theorem theta1_between (hP : PathData S γ θ₀ B τ') {a b y : ℝ} (ha : yG0 ≤ a) (hb : b ≤ 700)
    (hy : y ∈ Icc a b) : B.ϑ₁ y ∈ uIcc (B.ϑ₁ a) (B.ϑ₁ b) := by
  have hab : a ≤ b := hy.1.trans hy.2
  have hsub : Icc a b ⊆ Icc yG0 700 := Icc_subset_Icc ha hb
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab ((theta1_cont hP).mono hsub)
      ((theta1_inj hP).mono hsub) with h | h
  · exact Icc_subset_uIcc ⟨h.monotoneOn haI hy hy.1, h.monotoneOn hy hbI hy.2⟩
  · exact Icc_subset_uIcc' ⟨h.antitoneOn hy hbI hy.2, h.antitoneOn haI hy hy.1⟩

/-- **The chart range `[490, 640]` lies in the far family** (with the far-order premise). -/
theorem theta1_640_far (hP : PathData S γ θ₀ B τ') (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) :
    B.ϑ₁ 640 ∈ farCentres B.ϑ₁ B.θend := by
  have h := theta1_between hP (a := 490) (b := 700) (y := 640) (by norm_num [yG0]) le_rfl ⟨by norm_num, by norm_num⟩
  unfold farCentres farR0 at hfar ⊢
  exact uIcc_subset_uIcc_left hfar h

/-- The centres of the far family between `ϑ₁ 490` and `ϑ₁ 640` are chart points. -/
theorem theta1_surj (hP : PathData S γ θ₀ B τ') {θ : ℝ} (hθ : θ ∈ uIcc (B.ϑ₁ 490) (B.ϑ₁ 640)) :
    ∃ y ∈ Icc (490 : ℝ) 640, B.ϑ₁ y = θ := by
  have hsub : Icc (490 : ℝ) 640 ⊆ Icc yG0 700 := Icc_subset_Icc (by norm_num [yG0]) (by norm_num)
  have h := intermediate_value_uIcc (a := (490 : ℝ)) (b := 640) (f := B.ϑ₁)
    (((theta1_cont hP).mono hsub).mono (by rw [uIcc_of_le (by norm_num)]))
  obtain ⟨y, hy, rfl⟩ := h hθ
  rw [uIcc_of_le (by norm_num)] at hy
  exact ⟨y, hy, rfl⟩

end ray

/-! ### The `t₁` arc of a member -/

section arc

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ t : ℝ} {C : Cyl} {um up : ℝ → ℝ} {F : OFamily} {a b : ℝ}

/-- `ξ` is strictly increasing along the `t₁` arc. -/
theorem t1_xi_mono (hJ : GraphArc γ C t₁ t um up) (ht : t₁ ≤ t) :
    StrictMonoOn (fun u => C.xi (γ (t₁, u))) (Icc (um t₁) (up t₁)) :=
  MonoArc.strictMonoOn hJ ⟨le_rfl, ht⟩

/-- `η` is `0.08`-Lipschitz in `ξ` along the `t₁` arc. -/
theorem t1_eta_lip (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t) (hJ : GraphArc γ C t₁ t um up)
    (hma : um t₁ = a) (hpb : up t₁ = b) (hD : OData F γ C t₁ a b) (hs0 : F.s0 ≤ 0.08)
    {u1 u2 : ℝ} (hu1 : u1 ∈ Icc (um t₁) (up t₁)) (hu2 : u2 ∈ Icc (um t₁) (up t₁)) :
    |C.eta (γ (t₁, u1)) - C.eta (γ (t₁, u2))| ≤ 0.08 * |C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))| := by
  have ht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, hlt.le⟩
  have hL := C.L_pos
  obtain ⟨hτ1, -, hx1, -, hg1⟩ := pt_on_arc hJ ht1 hu1
  obtain ⟨-, -, hx2, -, hg2⟩ := pt_on_arc hJ ht1 hu2
  simp only [sub_self, zero_div] at hτ1 hg1 hg2
  have hG := slice_smooth hγ hsub hlt hJ hτ1
  have hsl : ∀ y ∈ Icc (-C.X) C.X,
      |iteratedDerivWithin 1 (fun y => graphFn γ C t₁ um up (0, y)) (Icc (-C.X) C.X) y| ≤ 0.08 := by
    intro y hy
    have e := dx_zero (X := C.X) (γ := γ) (C := C) hma hpb 1 y
    have h0 : |dx C.X (graphFn γ C t₁ um up) 1 0 y| ≤ F.s0 := by rw [e]; exact hD.slope y hy
    exact h0.trans hs0
  have hlip := slice_lip hG hsl hx2 hx1
  rw [hg1, hg2] at hlip
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hL] at hlip
  have := mul_le_mul_of_nonneg_right hlip hL.le
  rw [div_mul_cancel₀ _ hL.ne', show 0.08 * (|C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))| / C.L) * C.L =
    0.08 * |C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))| by field_simp] at this
  exact this

/-- Diameter of a portion of the `t₁` arc: `‖z₁ − z₂‖² ≤ 1.0064 (Δξ)²`. -/
theorem t1_dist (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t) (hJ : GraphArc γ C t₁ t um up)
    (hma : um t₁ = a) (hpb : up t₁ = b) (hD : OData F γ C t₁ a b) (hs0 : F.s0 ≤ 0.08)
    {u1 u2 : ℝ} (hu1 : u1 ∈ Icc (um t₁) (up t₁)) (hu2 : u2 ∈ Icc (um t₁) (up t₁)) :
    ‖γ (t₁, u1) - γ (t₁, u2)‖ ^ 2 ≤ 1.0064 * (C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))) ^ 2 := by
  have h := t1_eta_lip hγ hsub hlt hJ hma hpb hD hs0 hu1 hu2
  rw [norm_sq_frame C]
  have h2 := mul_le_mul h h (abs_nonneg _) (by positivity)
  rw [← abs_mul, abs_mul_self, show 0.08 * |C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))| *
    (0.08 * |C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))|) = 0.0064 * |C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))| ^ 2 by ring,
    sq_abs] at h2
  nlinarith

/-- **No two points `150 λ₁` apart** in a portion of the `t₁` arc between `ξ = ξ₀` and `ξ = ξ₀ ± 145 λ₁`. -/
theorem t1_no_far_pair (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t) (hJ : GraphArc γ C t₁ t um up)
    (hma : um t₁ = a) (hpb : up t₁ = b) (hD : OData F γ C t₁ a b) (hs0 : F.s0 ≤ 0.08) {lam1 : ℝ} (hl : 0 < lam1)
    {v w u1 u2 : ℝ} (hv : v ∈ Icc (um t₁) (up t₁)) (hw : w ∈ Icc (um t₁) (up t₁))
    (hvw : |C.xi (γ (t₁, v)) - C.xi (γ (t₁, w))| ≤ 145 * lam1)
    (hu1 : u1 ∈ uIcc v w) (hu2 : u2 ∈ uIcc v w)
    (hfar : 150 * lam1 ≤ ‖γ (t₁, u1) - γ (t₁, u2)‖) : False := by
  have hsubJ : uIcc v w ⊆ Icc (um t₁) (up t₁) := uIcc_subset_Icc hv hw
  have hm := (t1_xi_mono hJ hlt.le).monotoneOn
  -- `ξ(u_i)` lies between `ξ(v)` and `ξ(w)`
  have hb : ∀ u ∈ uIcc v w, C.xi (γ (t₁, u)) ∈ uIcc (C.xi (γ (t₁, v))) (C.xi (γ (t₁, w))) := by
    intro u hu
    rcases le_total v w with h | h
    · rw [uIcc_of_le h] at hu
      exact Icc_subset_uIcc ⟨hm hv (hsubJ (by rw [uIcc_of_le h]; exact hu)) hu.1,
        hm (hsubJ (by rw [uIcc_of_le h]; exact hu)) hw hu.2⟩
    · rw [uIcc_of_ge h] at hu
      exact Icc_subset_uIcc' ⟨hm hw (hsubJ (by rw [uIcc_of_ge h]; exact hu)) hu.1,
        hm (hsubJ (by rw [uIcc_of_ge h]; exact hu)) hv hu.2⟩
  have hd : |C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))| ≤ 145 * lam1 := by
    have h1 := hb u1 hu1; have h2 := hb u2 hu2
    rw [mem_uIcc] at h1 h2
    rw [abs_le] at hvw ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, hvw.1, hvw.2]
  have hdist := t1_dist hγ hsub hlt hJ hma hpb hD hs0 (hsubJ hu1) (hsubJ hu2)
  have h150 := pow_le_pow_left₀ (by positivity) hfar 2
  have h145 : (C.xi (γ (t₁, u1)) - C.xi (γ (t₁, u2))) ^ 2 ≤ (145 * lam1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  nlinarith

end arc

/-! ### The order lemmas for the side members -/

/-- R1 (opposite side): `θ'` moves from `θF` in the direction from `p` to `q`. -/
theorem side_order_R1 {p e q θF θ' : ℝ} (hF : θF ∈ uIcc p e) (hq : q ∈ uIcc p e) (hqp : q ≠ p)
    (hdir : 0 < (θ' - θF) * (q - p)) :
    θ' ∈ uIcc p e ∨ 2 * e - θ' ∈ uIcc p e ∨ (2 * e - p ∈ uIcc θF θ' ∧ 2 * e - q ∈ uIcc θF θ') := by
  rcases le_total p e with hpe | hpe
  · rw [uIcc_of_le hpe] at hF hq ⊢
    have hqp' : p < q := lt_of_le_of_ne hq.1 (Ne.symm hqp)
    have hθ : θF < θ' := by
      by_contra h; push Not at h; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hqp'.le)]
    by_cases h1 : θ' ≤ e
    · exact Or.inl ⟨by linarith [hF.1], h1⟩
    by_cases h2 : p ≤ 2 * e - θ'
    · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
    push Not at h1 h2
    refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> rw [uIcc_of_le hθ.le] <;> constructor <;>
      linarith [hF.1, hF.2, hq.1, hq.2]
  · rw [uIcc_of_ge hpe] at hF hq ⊢
    have hqp' : q < p := lt_of_le_of_ne hq.2 hqp
    have hθ : θ' < θF := by
      by_contra h; push Not at h; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hqp'.le)]
    by_cases h1 : e ≤ θ'
    · exact Or.inl ⟨h1, by linarith [hF.2]⟩
    by_cases h2 : 2 * e - θ' ≤ p
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    push Not at h1 h2
    refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> rw [uIcc_of_ge hθ.le] <;> constructor <;>
      linarith [hF.1, hF.2, hq.1, hq.2]

/-- R2 (both sides): `q` lies between `p` and `θF`. -/
theorem side_order_R2 {p e q θF θ' : ℝ} (hF : θF ∈ uIcc p e) (hq : q ∈ uIcc p θF) :
    θ' ∈ uIcc p e ∨ 2 * e - θ' ∈ uIcc p e ∨ (p ∈ uIcc θF θ' ∧ q ∈ uIcc θF θ') ∨
      (2 * e - p ∈ uIcc θF θ' ∧ 2 * e - q ∈ uIcc θF θ') := by
  rcases le_total p e with hpe | hpe
  · rw [uIcc_of_le hpe] at hF ⊢
    rw [uIcc_of_le hF.1] at hq
    by_cases h0 : θ' ≤ θF
    · by_cases h1 : p ≤ θ'
      · exact Or.inl ⟨h1, by linarith [hF.2]⟩
      push Not at h1
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> rw [uIcc_of_ge h0] <;> constructor <;>
        linarith [hF.1, hF.2, hq.1, hq.2]
    push Not at h0
    by_cases h1 : θ' ≤ e
    · exact Or.inl ⟨by linarith [hF.1], h1⟩
    by_cases h2 : p ≤ 2 * e - θ'
    · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
    push Not at h1 h2
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> rw [uIcc_of_le h0.le] <;> constructor <;>
      linarith [hF.1, hF.2, hq.1, hq.2]
  · rw [uIcc_of_ge hpe] at hF ⊢
    rw [uIcc_of_ge hF.2] at hq
    by_cases h0 : θF ≤ θ'
    · by_cases h1 : θ' ≤ p
      · exact Or.inl ⟨by linarith [hF.1], h1⟩
      push Not at h1
      refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> rw [uIcc_of_le h0] <;> constructor <;>
        linarith [hF.1, hF.2, hq.1, hq.2]
    push Not at h0
    by_cases h1 : e ≤ θ'
    · exact Or.inl ⟨h1, by linarith [hF.2]⟩
    by_cases h2 : 2 * e - θ' ≤ p
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    push Not at h1 h2
    refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)) <;> rw [uIcc_of_ge h0.le] <;> constructor <;>
      linarith [hF.1, hF.2, hq.1, hq.2]

theorem mem_reflectSet_of {c θ' : ℝ} {Θ : Set ℝ} (h : 2 * c - θ' ∈ Θ) : θ' ∈ reflectSet c Θ :=
  ⟨2 * c - θ', h, by ring⟩

end CWFlow.Hairclip.Zone3V2.Cone
