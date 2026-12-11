import CWFlow.Hairclip.Zone3V2.FarSide

/-!
# Zone III v2, unit Z5c (far regime), part 4: tools for the far base

Unit Z5CP. `psi_eqL` (`psi_eq` for any unit `L_r`), `cut_exists` (a cut point of a monotone function, clamped to
the interval), `l2_split5`, the far-base constants (`hkcF`, `fin_memberF`), and the member point / member segment
for a member centred on the base's own `t₁` arc (auxiliary axis `E = C`: own member and side members).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

section frame

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}

theorem psi_eqL (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) {C : Cyl} {yc Lr : ℝ}
    (hz : C.z0 = γ (B.t1, B.ϑ₁ yc)) (hyc : yc ∈ Icc yG0 700) (hCL : C.L = Lr * B.lam1) (x v : ℝ) :
    s * (Yh S B (cylPt C x v) - yc) =
      Lr * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re - v * (C.e * conj ((s : ℂ) * S.rayDir)).im) := by
  have hl := pd_lam1 hP
  have h1 := xiE_sub (dCyl S B s hs) C (cylPt C x v)
  obtain ⟨hx1, hx2⟩ := xi_cylPt C x v
  rw [hx1, hx2, dCyl_xi hl hs, dCyl_xi hl hs, hz, Yh_chart hP hyc, hCL] at h1
  have hE : (dCyl S B s hs).e = (s : ℂ) * S.rayDir := rfl
  rw [hE] at h1
  have : B.lam1 * (s * (Yh S B (cylPt C x v) - yc)) = B.lam1 *
      (Lr * (x * (C.e * conj ((s : ℂ) * S.rayDir)).re - v * (C.e * conj ((s : ℂ) * S.rayDir)).im)) := by
    linear_combination h1
  exact mul_left_cancel₀ hl.ne' this

end frame

/-! ### Real analysis -/

/-- A cut point of a monotone continuous function, clamped to `[a, b]`. -/
theorem cut_exists {ψ : ℝ → ℝ} {a b : ℝ} (v : ℝ) (hab : a ≤ b) (hc : ContinuousOn ψ (Icc a b)) :
    ∃ c ∈ Icc a b, (a < c → ψ c ≤ v) ∧ (c < b → v ≤ ψ c) := by
  by_cases h1 : ψ b ≤ v
  · exact ⟨b, ⟨hab, le_rfl⟩, fun _ => h1, fun h => absurd h (lt_irrefl _)⟩
  by_cases h2 : v ≤ ψ a
  · exact ⟨a, ⟨le_rfl, hab⟩, fun h => absurd h (lt_irrefl _), fun _ => h2⟩
  push Not at h1 h2
  obtain ⟨c, hc', hcv⟩ := intermediate_value_Icc hab hc ⟨h2.le, h1.le⟩
  exact ⟨c, hc', fun _ => hcv.le, fun _ => hcv.ge⟩

theorem l2_split5 {f : ℝ → ℝ} {X : ℝ} (hf : ContinuousOn f (Icc (-X) X)) {z1 z2 z3 z4 : ℝ}
    (h1 : -X ≤ z1) (h12 : z1 ≤ z2) (h23 : z2 ≤ z3) (h34 : z3 ≤ z4) (h4 : z4 ≤ X) {A1 A2 A3 A4 A5 : ℝ}
    (b1 : ∫ x in (-X)..z1, f x ≤ A1) (b2 : ∫ x in z1..z2, f x ≤ A2) (b3 : ∫ x in z2..z3, f x ≤ A3)
    (b4 : ∫ x in z3..z4, f x ≤ A4) (b5 : ∫ x in z4..X, f x ≤ A5) :
    ∫ x in (-X)..X, f x ≤ A1 + A2 + A3 + A4 + A5 := by
  have ii : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → IntervalIntegrable f volume a b := fun a b ha hab hb =>
    (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl h1 (by linarith))
    (ii _ _ h1 (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ h1 h12 (by linarith))
      (ii _ _ (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ (by linarith) h23 (by linarith))
      (ii _ _ (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ (by linarith) h34 h4)
      (ii _ _ (by linarith) h4 le_rfl)]
  linarith

theorem l2_split3 {f : ℝ → ℝ} {X : ℝ} (hf : ContinuousOn f (Icc (-X) X)) {z1 z2 : ℝ}
    (h1 : -X ≤ z1) (h12 : z1 ≤ z2) (h2 : z2 ≤ X) {A1 A2 A3 : ℝ}
    (b1 : ∫ x in (-X)..z1, f x ≤ A1) (b2 : ∫ x in z1..z2, f x ≤ A2) (b3 : ∫ x in z2..X, f x ≤ A3) :
    ∫ x in (-X)..X, f x ≤ A1 + A2 + A3 := by
  have ii : ∀ a b, -X ≤ a → a ≤ b → b ≤ X → IntervalIntegrable f volume a b := fun a b ha hab hb =>
    (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ _ le_rfl h1 (by linarith))
    (ii _ _ h1 (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ h1 h12 h2) (ii _ _ (by linarith) h2 le_rfl)]
  linarith

/-- The R1/R2 alternative for a centre `θF` and a point `q` of `uIcc p e`. -/
theorem regime_alt {p e q θF : ℝ} (hF : θF ∈ uIcc p e) (hq : q ∈ uIcc p e) :
    q ∈ uIcc p θF ∨ θF ∈ uIcc p q := by
  rcases le_total p e with hpe | hpe
  · rw [uIcc_of_le hpe] at hF hq
    rcases le_total q θF with h | h
    · left; rw [uIcc_of_le hF.1]; exact ⟨hq.1, h⟩
    · right; rw [uIcc_of_le hq.1]; exact ⟨hF.1, h⟩
  · rw [uIcc_of_ge hpe] at hF hq
    rcases le_total q θF with h | h
    · right; rw [uIcc_of_ge hq.2]; exact ⟨h, hF.2⟩
    · left; rw [uIcc_of_ge hF.2]; exact ⟨h, hq.2⟩

/-! ### Far-base constants -/

theorem hkcF : p32 (sq1 0.08) * farFam.m2 + dKf ≤ kCovFDrift devC devF dCurv := by
  unfold kCovFDrift kCovF dKf
  rw [show farFam.s0 = 0.08 by norm_num [farFam]]
  linarith

theorem fin_memberF {g1 g2 : ℝ} (h1 : |g1| ≤ Real.tan (Real.arctan 0.08 + dAc))
    (h2 : |g2 / (1 + g1 ^ 2) ^ ((3 : ℝ) / 2)| ≤ p32 (sq1 0.08) * farFam.m2 + dKf) :
    |g1| ≤ farSlope2 devC devF ∧ |g2| ≤ farK2_2 devC devF := by
  have h1' := h1.trans hsc_eq
  unfold farSlope2 farSlopeDrift farK2_2 farK2Drift
  exact ⟨h1', abs_g2_le h1' (h2.trans hkcF)⟩

theorem sCovF_ge : 0.08 ≤ farSlope2 devC devF := sCov_ge

theorem kCovF_ge : 0.04 ≤ farK2_2 devC devF := by
  unfold farK2_2 farK2Drift
  have h1 := one_le_p32sq1 (sCovDrift devC devF dAng)
  have h2 := one_le_p32sq1 0.08
  have h3 : p32 (sq1 0.08) * farFam.m2 + dKf ≤ kCovFDrift devC devF dCurv := hkcF
  rw [dKf_eq, show farFam.m2 = 0.04 by norm_num [farFam]] at h3
  nlinarith

theorem farK3_ge : 0.004 ≤ farK3_2 devC devF := by
  unfold farK3_2
  set P := piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 113 farFam.n3 devF.d3
    (tanAdd farFam.s0 devF.d1) lenFown
  have hsc : 0 ≤ sCovDrift devC devF dAng := (by norm_num : (0 : ℝ) ≤ 0.08).trans sCov_ge
  have hk : 0 ≤ kCovFDrift devC devF dCurv := by
    unfold kCovFDrift dCurv; norm_num [coneFam, farFam]; linarith [kCovF_le.1]
  have hsm : 0 ≤ tanAdd farFam.s0 devF.d1 := smf_bounds.1
  have hP : 0.004 ≤ P := by
    have h1 : 1 ≤ sq1 (sCovDrift devC devF dAng) ^ 2 := by unfold sq1; nlinarith [sq_nonneg (sCovDrift devC devF dAng)]
    have h2 : 1 ≤ √(√(sq1 (tanAdd farFam.s0 devF.d1))) := by
      have : 1 ≤ sq1 (tanAdd farFam.s0 devF.d1) := by unfold sq1; nlinarith [sq_nonneg (tanAdd farFam.s0 devF.d1)]
      have h3 : 1 ≤ √(sq1 (tanAdd farFam.s0 devF.d1)) := by
        have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_one] at this
      have := Real.sqrt_le_sqrt h3; rwa [Real.sqrt_one] at this
    have h3 : p32 ((113 : ℝ) / 113) = 1 := by norm_num [p32]
    have h4 : 0 ≤ 3 * (sCovDrift devC devF dAng + tanAdd farFam.s0 devF.d1) * kCovFDrift devC devF dCurv ^ 2 *
        √(lenFown / 113) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hsc hsm)) (sq_nonneg _)) (Real.sqrt_nonneg _)
    have h5 : farFam.n3 + devF.d3 = 0.032771 := by norm_num [farFam, devF]
    simp only [P, piece]
    rw [h3, h5]
    nlinarith
  have h0 : 0 ≤ P := by linarith
  have : (0.004 : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP 2
  rw [show (0.004 : ℝ) = √(0.004 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  have := sq_nonneg (piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3
    (tanAdd coneFam.s0 devC.d1) lenF300)
  have := sq_nonneg (piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 50 coneFam.n3 devC.d3
    (tanAdd coneFam.s0 devC.d1) lenF380)
  have := sq_nonneg (piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 113 farFam.n3 devF.d3
    (tanAdd farFam.s0 devF.d1) lenFside)
  nlinarith

/-! ### Members centred on the base's own `t₁` arc (auxiliary axis `E = C`) -/

section self

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ t : ℝ} {C M : Cyl} {umC upC umM upM : ℝ → ℝ} {ac bc am bm θm cM aM : ℝ}

/-- Pointwise bounds at a base point covered by a member centred on the base's `t₁` arc. -/
theorem selfPt (H : MemberHyp I γ t₁ t C M C umC upC umM upM farFam farFam ac bc am bm θm 0.00093 devF.d1 devF.d2
      cM aM 1.53e-4 dAc dKf)
    {lam1 c R : ℝ} (hl : 0 < lam1) (hCL : C.L = 113 * lam1) (hML : M.L = 113 * lam1)
    (hc : C.xi M.z0 = c * lam1) (hR : R ≤ 113 * (cM - (0.08 + 0.00093) * aM))
    {τ x : ℝ} (hτ : τ ∈ Icc 0 ((t - t₁) / C.L ^ 4)) (hx : x ∈ Icc (-C.X) C.X) (hxr : |113 * x - c| ≤ R) :
    |dx C.X (graphFn γ C t₁ umC upC) 1 τ x| ≤ farSlope2 devC devF ∧
      |dx C.X (graphFn γ C t₁ umC upC) 2 τ x| ≤ farK2_2 devC devF := by
  obtain ⟨u, hu, -, hxi⟩ := arc_pt H.hJC hτ hx
  have hσ := Gauge.mem_time C hτ
  have hτσ : (t₁ + C.L ^ 4 * τ - t₁) / C.L ^ 4 = τ := by rw [add_sub_cancel_left]; field_simp [C.L_pos.ne']
  have hxe : C.xi (γ (t₁ + C.L ^ 4 * τ, u)) / C.L = x := by rw [hxi]; field_simp [C.L_pos.ne']
  have hY : |C.xi (γ (t₁ + C.L ^ 4 * τ, u)) - C.xi M.z0| ≤ M.L * (cM - (0.08 + 0.00093) * aM) := by
    rw [hxi, hc, hCL, hML, show 113 * lam1 * x - c * lam1 = lam1 * (113 * x - c) by ring, abs_mul,
      abs_of_pos hl, show 113 * lam1 * (cM - (0.08 + 0.00093) * aM) = lam1 * (113 * (cM - (0.08 + 0.00093) * aM)) by ring]
    exact mul_le_mul_of_nonneg_left (hxr.trans hR) hl.le
  obtain ⟨-, hs1, hk1⟩ := memberCase H hσ hu hY
  rw [hτσ, hxe] at hs1 hk1
  exact fin_memberF hs1 hk1

/-- `L²` bound on a segment covered by a member centred on the base's `t₁` arc. -/
theorem selfSeg (H : MemberHyp I γ t₁ t C M C umC upC umM upM farFam farFam ac bc am bm θm 0.00093 devF.d1
      devF.d2 cM aM 1.53e-4 dAc dKf)
    (hd3 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∫ y in (-1 : ℝ)..1,
      (dx M.X (graphFn γ M t₁ umM upM) 3 τ y - dx M.X (graphFn γ M t₁ umM upM) 3 0 y) ^ 2 ≤ devF.d3 ^ 2)
    {lam1 c R len : ℝ} (hl : 0 < lam1) (hCL : C.L = 113 * lam1) (hML : M.L = 113 * lam1)
    (hc : C.xi M.z0 = c * lam1) (hR : R ≤ 113 * (cM - (0.08 + 0.00093) * aM))
    {τ a b : ℝ} (hτ : τ ∈ Icc 0 ((t - t₁) / C.L ^ 4)) (hab : a ≤ b) (ha : -C.X ≤ a) (hb : b ≤ C.X)
    (hxr : ∀ x ∈ Icc a b, |113 * x - c| ≤ R) (hlen : 113 * (b - a) ≤ len) :
    ∫ x in a..b, dx C.X (graphFn γ C t₁ umC upC) 3 τ x ^ 2 ≤
      piece 113 (sCovDrift devC devF dAng) (kCovFDrift devC devF dCurv) 113 farFam.n3 devF.d3
        (tanAdd farFam.s0 devF.d1) len ^ 2 := by
  have hσ := Gauge.mem_time C hτ
  have hτσ : (t₁ + C.L ^ 4 * τ - t₁) / C.L ^ 4 = τ := by rw [add_sub_cancel_left]; field_simp [C.L_pos.ne']
  have := memberSegment H hσ hab ha hb (fun x hx u hu hxu => by
      rw [hxu, hc, hCL, hML, show 113 * lam1 * x - c * lam1 = lam1 * (113 * x - c) by ring, abs_mul,
        abs_of_pos hl, show 113 * lam1 * (cM - (0.08 + 0.00093) * aM) = lam1 * (113 * (cM - (0.08 + 0.00093) * aM)) by ring]
      exact mul_le_mul_of_nonneg_left ((hxr x hx).trans hR) hl.le)
    hsc_eq hkcF hsmF (smf_bounds.2.trans (by norm_num)) hd3 (by norm_num [devF]) hl (by norm_num)
    (by norm_num) hCL hML hlen
  rwa [hτσ] at this

end self

end CWFlow.Hairclip.Zone3V2.Cone
