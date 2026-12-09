import CWFlow.Hairclip.Zone3V2.ConePiece

/-!
# Zone III v2, unit Z5a (cone regime), part 8: one member, a point and a segment

Unit Z5AP. `covered` + `member_point` (`memberCase`) and `covered` + `member_point` + `segment_L2` +
`piece_scale` (`memberSegment`), for one member `M` of a base `C`, in terms of an auxiliary axis `E`
(`E = dCyl s` in the assembly).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

section case

variable {t₁ t : ℝ} {C M E : Cyl} {umC upC umM upM : ℝ → ℝ} {Fc Fm : OFamily} {ac bc am bm θm : ℝ}
  {d0 d1 d2 cM aM Δ dA dK : ℝ}

/-- The hypotheses on one member `M` of the base `C` (all arcs on `[t₁, t]`, `t₁ < t`). -/
structure MemberHyp (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ t : ℝ) (C M E : Cyl) (umC upC umM upM : ℝ → ℝ)
    (Fc Fm : OFamily) (ac bc am bm θm d0 d1 d2 cM aM Δ dA dK : ℝ) : Prop where
  hγ : IsCDF I γ
  hsub : Icc t₁ t ⊆ I
  hlt : t₁ < t
  hJC : GraphArc γ C t₁ t umC upC
  hJM : GraphArc γ M t₁ t umM upM
  hslC : ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
    |dx C.X (graphFn γ C t₁ umC upC) 1 τ x| ≤ 1 / 4
  hslM : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ x ∈ Icc (-M.X) M.X,
    |dx M.X (graphFn γ M t₁ umM upM) 1 τ x| ≤ 1 / 4
  hmaC : umC t₁ = ac
  hpbC : upC t₁ = bc
  hDC : OData Fc γ C t₁ ac bc
  hmaM : umM t₁ = am
  hpbM : upM t₁ = bm
  hDM : OData Fm γ M t₁ am bm
  hcz : M.z0 = γ (t₁, θm)
  hArcM : ArcAt γ M t₁ θm am bm
  hθM : θm ∈ Icc (umM t₁) (upM t₁)
  hs0C : Fc.s0 ≤ 0.08
  hs0M : Fm.s0 ≤ 0.08
  hX2 : 2 ≤ M.X
  hn3 : 0 ≤ Fm.n3
  hC0 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
    |graphFn γ M t₁ umM upM (τ, y) - graphFn γ M t₁ umM upM (0, y)| ≤ d0
  hd1 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
    |dx M.X (graphFn γ M t₁ umM upM) 1 τ y - dx M.X (graphFn γ M t₁ umM upM) 1 0 y| ≤ d1
  hd2 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
    |dx M.X (graphFn γ M t₁ umM upM) 2 τ y - dx M.X (graphFn γ M t₁ umM upM) 2 0 y| ≤ d2
  hcos : 0 < (C.e * conj M.e).re
  hsin : |(C.e * conj M.e).im| ≤ 0.16
  hmeet : ∀ s ∈ Icc t₁ t, max (umC s) (umM s) ≤ min (upC s) (upM s)
  hangC : |(C.e * conj E.e).im| < 4 * (C.e * conj E.e).re
  hangM : |(M.e * conj E.e).im| < 4 * (M.e * conj E.e).re
  hcM : cM ≤ (M.e * conj E.e).re
  haM : |(M.e * conj E.e).im| ≤ aM
  hΔ : d0 * 0.16 / 0.9742 ≤ Δ
  hd0 : 0 ≤ d0
  hΔ1 : Δ ≤ 1 / 2
  hdA : d1 + Fm.m2 * Δ ≤ dA
  hdA1 : dA ≤ 1 / 10
  hdK : C.L / M.L * (d2 + Fm.n3 * √Δ) ≤ dK

theorem memberCase (H : MemberHyp I γ t₁ t C M E umC upC umM upM Fc Fm ac bc am bm θm d0 d1 d2 cM aM Δ dA dK)
    {σ u : ℝ} (hσ : σ ∈ Icc t₁ t) (huC : u ∈ Icc (umC σ) (upC σ))
    (hY : |E.xi (γ (σ, u)) - E.xi M.z0| ≤ M.L * (cM - (0.08 + d0) * aM)) :
    (u ∈ Icc (umM σ) (upM σ) ∧ |M.xi (γ (σ, u))| ≤ M.L) ∧
      |dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) (C.xi (γ (σ, u)) / C.L)| ≤
        Real.tan (Real.arctan 0.08 + dA) ∧
      |dx C.X (graphFn γ C t₁ umC upC) 2 ((σ - t₁) / C.L ^ 4) (C.xi (γ (σ, u)) / C.L) /
          (1 + dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) (C.xi (γ (σ, u)) / C.L) ^ 2) ^
            ((3 : ℝ) / 2)| ≤ p32 (sq1 0.08) * Fc.m2 + dK := by
  have hτM : (σ - t₁) / M.L ^ 4 ∈ Icc 0 ((t - t₁) / M.L ^ 4) :=
    ⟨div_nonneg (by linarith [hσ.1]) (by positivity [M.L_pos]),
      div_le_div_of_nonneg_right (by linarith [hσ.2]) (pow_pos M.L_pos 4).le⟩
  have hb := member_h_le H.hγ H.hsub H.hlt.le H.hcz H.hArcM (by rw [← H.hmaM, ← H.hpbM] at *; exact H.hDM)
    H.hJM H.hθM (by linarith [H.hX2]) H.hC0
  have hb1 : ∀ y ∈ ({-1, 1} : Set ℝ),
      |graphFn γ M t₁ umM upM ((σ - t₁) / M.L ^ 4, y)| ≤ 0.08 + d0 := by
    intro y hy
    have hy' : y ∈ Icc (-1 : ℝ) 1 := by
      rcases hy with rfl | rfl <;> norm_num
    have := hb _ hτM y hy'
    have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
    rw [hy1, mul_one] at this
    linarith [H.hs0M]
  have hcov := covered H.hγ H.hsub H.hlt H.hJC H.hJM H.hslC H.hslM H.hangC H.hangM hσ (H.hmeet σ hσ)
    (by linarith [H.hX2]) hb1 H.hcM H.haM (by linarith [H.hd0]) huC hY
  refine ⟨hcov, ?_⟩
  exact member_point H.hγ H.hsub H.hlt H.hJC H.hJM H.hslC H.hslM H.hmaC H.hpbC H.hDC H.hmaM H.hpbM H.hDM
    H.hs0C H.hs0M H.hX2 H.hn3 H.hC0 H.hd1 H.hd2 H.hcos H.hsin H.hmeet H.hΔ H.hd0 H.hΔ1 H.hdA H.hdA1 H.hdK
    hσ huC hcov.1 hcov.2

/-- **One member segment of the `L²` sum.** -/
theorem memberSegment (H : MemberHyp I γ t₁ t C M E umC upC umM upM Fc Fm ac bc am bm θm d0 d1 d2 cM aM Δ dA dK)
    {σ : ℝ} (hσ : σ ∈ Icc t₁ t) {a b : ℝ} (hab : a ≤ b) (haI : -C.X ≤ a) (hbI : b ≤ C.X)
    (hYseg : ∀ x ∈ Icc a b, ∀ u ∈ Icc (umC σ) (upC σ), C.xi (γ (σ, u)) = C.L * x →
      |E.xi (γ (σ, u)) - E.xi M.z0| ≤ M.L * (cM - (0.08 + d0) * aM))
    {sc kc sm d3 Lc Lm l len : ℝ} (hsc : Real.tan (Real.arctan 0.08 + dA) ≤ sc)
    (hkc : p32 (sq1 0.08) * Fc.m2 + dK ≤ kc) (hsm : 0.08 + d1 ≤ sm) (hsm1 : sm ≤ 1 / 4)
    (hd3 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4),
      ∫ y in (-1 : ℝ)..1, (dx M.X (graphFn γ M t₁ umM upM) 3 τ y - dx M.X (graphFn γ M t₁ umM upM) 3 0 y) ^ 2
        ≤ d3 ^ 2) (hd30 : 0 ≤ d3)
    (hl : 0 < l) (hLc : 0 < Lc) (hLm : 0 < Lm) (hCL : C.L = Lc * l) (hML : M.L = Lm * l)
    (hlen : Lc * (b - a) ≤ len) :
    ∫ x in a..b, dx C.X (graphFn γ C t₁ umC upC) 3 ((σ - t₁) / C.L ^ 4) x ^ 2 ≤
      piece Lc sc kc Lm Fm.n3 d3 sm len ^ 2 := by
  have hI0 : 0 ≤ ∫ x in a..b, dx C.X (graphFn γ C t₁ umC upC) 3 ((σ - t₁) / C.L ^ 4) x ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  rcases eq_or_lt_of_le hab with he | hlt'
  · rw [he, intervalIntegral.integral_same]; positivity
  have hτC : (σ - t₁) / C.L ^ 4 ∈ Icc 0 ((t - t₁) / C.L ^ 4) :=
    ⟨div_nonneg (by linarith [hσ.1]) (by positivity [C.L_pos]),
      div_le_div_of_nonneg_right (by linarith [hσ.2]) (pow_pos C.L_pos 4).le⟩
  have hτCs : t₁ + C.L ^ 4 * ((σ - t₁) / C.L ^ 4) = σ := by
    have := C.L_pos; field_simp; ring
  have hτM : (σ - t₁) / M.L ^ 4 ∈ Icc 0 ((t - t₁) / M.L ^ 4) :=
    ⟨div_nonneg (by linarith [hσ.1]) (by positivity [M.L_pos]),
      div_le_div_of_nonneg_right (by linarith [hσ.2]) (pow_pos M.L_pos 4).le⟩
  have hS : Icc a b ⊆ Icc (-C.X) C.X := Icc_subset_Icc haI hbI
  -- the pointwise facts on the segment
  have hpt : ∀ x ∈ Icc a b, ∃ u ∈ Icc (umC σ) (upC σ), C.xi (γ (σ, u)) = C.L * x := by
    intro x hx
    obtain ⟨u, hu, -, h2⟩ := arc_pt H.hJC hτC (hS hx)
    rw [hτCs] at hu h2
    exact ⟨u, hu, h2⟩
  have hcase : ∀ x ∈ Icc a b, ∀ u ∈ Icc (umC σ) (upC σ), C.xi (γ (σ, u)) = C.L * x →
      (u ∈ Icc (umM σ) (upM σ) ∧ |M.xi (γ (σ, u))| ≤ M.L) ∧
      |dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) x| ≤ sc ∧
      |dx C.X (graphFn γ C t₁ umC upC) 2 ((σ - t₁) / C.L ^ 4) x| /
          (1 + dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) x ^ 2) ^ ((3 : ℝ) / 2) ≤ kc := by
    intro x hx u hu hxu
    obtain ⟨h1, h2, h3⟩ := memberCase H hσ hu (hYseg x hx u hu hxu)
    have hxe : C.xi (γ (σ, u)) / C.L = x := by rw [hxu]; field_simp [C.L_pos.ne']
    rw [hxe] at h2 h3
    refine ⟨h1, h2.trans hsc, ?_⟩
    have hQ : 0 < (1 + dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) x ^ 2) ^ ((3 : ℝ) / 2) := by
      linarith [one_le_rpow32 (dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) x)]
    rw [abs_div, abs_of_pos hQ] at h3
    exact h3.trans hkc
  have hsm' : ∀ y ∈ Icc (-1 : ℝ) 1, |dx M.X (graphFn γ M t₁ umM upM) 1 ((σ - t₁) / M.L ^ 4) y| ≤ sm := by
    intro y hy
    have h1 := H.hd1 _ hτM y hy
    have hyX : y ∈ Icc (-M.X) M.X := ⟨by linarith [hy.1, H.hX2], by linarith [hy.2, H.hX2]⟩
    have e := dx_zero (X := M.X) (γ := γ) (C := M) H.hmaM H.hpbM 1 y
    have h0 : |dx M.X (graphFn γ M t₁ umM upM) 1 0 y| ≤ 0.08 :=
      (le_of_eq_of_le (congrArg abs e) (H.hDM.slope y hyX)).trans H.hs0M
    have := abs_sub_abs_le_abs_sub (dx M.X (graphFn γ M t₁ umM upM) 1 ((σ - t₁) / M.L ^ 4) y)
      (dx M.X (graphFn γ M t₁ umM upM) 1 0 y)
    linarith
  -- `‖h^M_xxx(τ)‖_{L²(−1, 1)} ≤ n₃ + d₃`
  have hτ0 : (0 : ℝ) ∈ Icc 0 ((t - t₁) / M.L ^ 4) := ⟨le_rfl, div_nonneg (by linarith [H.hlt]) (by positivity [M.L_pos])⟩
  have hMU : UniqueDiffOn ℝ (Icc (-M.X) M.X) := uniqueDiffOn_Icc (by linarith [M.X_pos])
  have hc3 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4),
      ContinuousOn (fun y => dx M.X (graphFn γ M t₁ umM upM) 3 τ y) (Icc (-M.X) M.X) := fun τ hτ =>
    (slice_smooth H.hγ H.hsub H.hlt H.hJM hτ).continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.2 le_top) hMU
  have hl2 : ∫ y in (-M.X)..M.X, dx M.X (graphFn γ M t₁ umM upM) 3 0 y ^ 2 ≤ Fm.n3 ^ 2 := by
    simp only [dx_zero H.hmaM H.hpbM]
    exact H.hDM.l2
  have hn := member_n (by linarith [H.hX2]) (hc3 0 hτ0) (hc3 _ hτM) hl2 H.hn3 (hd3 _ hτM) hd30
  have hseg := segment_L2 H.hγ H.hsub H.hlt H.hJC H.hJM H.hslC (re_ge_987 (by
      rw [norm_mul, Complex.norm_conj, C.norm_e, M.norm_e, one_mul]) H.hcos H.hsin) H.hsin H.hX2 hσ hlt' haI hbI
    (fun x hx u hu hxu => (hcase x hx u hu hxu).1)
    (fun x hx => by obtain ⟨u, hu, hxu⟩ := hpt x hx; exact (hcase x hx u hu hxu).2.1)
    (fun x hx => by obtain ⟨u, hu, hxu⟩ := hpt x hx; exact (hcase x hx u hu hxu).2.2)
    hsm' hsm1 hn (by linarith [H.hn3])
  have hsc0 : 0 ≤ sc := by
    obtain ⟨u, hu, hxu⟩ := hpt a ⟨le_rfl, hab⟩
    exact (abs_nonneg _).trans (hcase a ⟨le_rfl, hab⟩ u hu hxu).2.1
  have hsm0 : 0 ≤ sm := (abs_nonneg _).trans (hsm' 0 ⟨by norm_num, by norm_num⟩)
  rw [hCL, hML] at hseg
  have hsc' := hseg.trans (piece_scale (n3 := Fm.n3) (d3 := d3) hl hLc hLm hsc0 hsm0 hab hlen)
  rw [hCL] at hI0 ⊢
  have hP0 : 0 ≤ piece Lc sc kc Lm Fm.n3 d3 sm len := (Real.sqrt_nonneg _).trans hsc'
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsc' 2
  rwa [Real.sq_sqrt hI0] at this

end case

end CWFlow.Hairclip.Zone3V2.Cone
