import CWFlow.Hairclip.Zone3V2.FarGeom
import CWFlow.Hairclip.Zone3V2.AxisAngle
import CWFlow.Hairclip.Zone3V2.ZGlue

/-!
# D5A Wave 1, U2–U3: member selection, arc membership (`|x_M| ≤ 1`), and Lemma O deviations

For every bootstrap time `τ ∈ [τ₁, σ]` and every point `y ∈ [14, Ymax τ]` whose physical radius `r = λ(τ) y` lies
in `[253λ₁, 700λ₁]`, assigns the appropriate Lemma O member (`cone 300`, `cone 380`, `far 490`, or `far 650.25`)
and packages:
* `theta1_65025_far`: `ϑ₁ 650.25 ∈ farCentres ϑ₁ θend` (from `HandOffFar`);
* `Yh_sub_phys`: `|Yh(γ(t(τ), ϑ(τ, y))) - λ(τ)y/λ₁| ≤ 10⁻⁵` (from `Glue.frame_bounds`);
* `MemberCovAt`: cylinder `C`, B4 graph arc `J` on `[t₁, t(τ)]`, `ϑ(τ, y) ∈ J(t(τ))`, **`|x_M| ≤ 1` (`|C.xi| ≤ C.L`)**,
  `C⁰` bound `|h_M(τ, y) - h_M(0, y)| ≤ d₀`, and Lemma O deviations `devC`/`devF` via `memberDev_cone'`/`far'`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6 Zone3V2 Zone3V2.Cone
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI)

/-! ### Centre membership and axis angles -/

theorem theta1_300_cone (ϑ₁ : ℝ → ℝ) : ϑ₁ 300 ∈ coneCentres ϑ₁ :=
  mem_image_of_mem _ ⟨by norm_num [coneR0], by norm_num [coneR1]⟩

theorem theta1_380_cone (ϑ₁ : ℝ → ℝ) : ϑ₁ 380 ∈ coneCentres ϑ₁ :=
  mem_image_of_mem _ ⟨by norm_num [coneR0], by norm_num [coneR1]⟩

theorem theta1_490_far (ϑ₁ : ℝ → ℝ) (θend : ℝ) : ϑ₁ 490 ∈ farCentres ϑ₁ θend := by
  show ϑ₁ farR0 ∈ uIcc (ϑ₁ farR0) θend
  exact left_mem_uIcc

theorem theta1_65025_far {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' : ℝ}
    (hP : PathData S γ θ₀ B τ') (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend) :
    B.ϑ₁ 650.25 ∈ farCentres B.ϑ₁ B.θend := by
  have h := theta1_between hP (a := 490) (b := 700) (y := 650.25) (by norm_num [yG0]) le_rfl
    ⟨by norm_num, by norm_num⟩
  unfold farCentres farR0 at hfar ⊢
  exact uIcc_subset_uIcc_left hfar h

theorem axis_300_le {B : BSData} (hax : AxisAngles (B.f B.τ₁)) : |B.f B.τ₁ 300| ≤ AX300 :=
  hax.1 300 ⟨by norm_num, by norm_num⟩

theorem axis_380_le {B : BSData} (hax : AxisAngles (B.f B.τ₁)) : |B.f B.τ₁ 380| ≤ AXcone :=
  hax.2.1 380 ⟨by norm_num, by norm_num⟩

theorem axis_490_le {B : BSData} (hax : AxisAngles (B.f B.τ₁)) : |B.f B.τ₁ 490| ≤ AX490 :=
  hax.2.2.1 490 ⟨by norm_num, by norm_num⟩

theorem axis_65025_le {B : BSData} (hax : AxisAngles (B.f B.τ₁)) : |B.f B.τ₁ 650.25| ≤ AX700 :=
  hax.2.2.2.2 650.25 ⟨by norm_num, by norm_num⟩

/-! ### Hand-off ray coordinate drift -/

theorem rayY_add (S : Shrinker) (z w : ℂ) : S.rayY (z + w) = S.rayY z + S.rayY w := by
  unfold Shrinker.rayY; rw [mul_add, Complex.add_re]

theorem abs_rayY_le (S : Shrinker) (z : ℂ) : |S.rayY z| ≤ ‖z‖ := by
  unfold Shrinker.rayY
  calc |(conj S.rayDir * z).re| ≤ ‖conj S.rayDir * z‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, Complex.norm_conj, S.norm_rayDir, one_mul]

/-- The hand-off ray coordinate `Yh` of a ray-chart point `(τ, y)` differs from `λ(τ)y / λ₁` by at most `10⁻⁵`. -/
theorem Yh_sub_phys {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {σ τ y : ℝ} (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ') (hBS : Step3.BS S D γ θ₀ B K σ)
    (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ)) :
    |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - B.lam τ * y / B.lam1| ≤ 1 / 100000 := by
  have hl1 : 0 < B.lam1 := hlam B.τ₁ ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hdrift := (frame_bounds (hτ.1.trans hτ.2) hFL hlam hF2).2.2.1 τ hτ
  have hray := (hBS τ hτ).1.2.1.ray.graph y hy
  have hz : γ ((B.P τ).t, B.ϑ (τ, y)) =
      (B.lam τ : ℂ) * S.rayPt y (B.h (τ, y)) + ((B.P τ).xi : ℂ) := by
    rw [gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne']
    exact congrArg (fun w => ((B.P τ).lam : ℂ) * w + ((B.P τ).xi : ℂ)) hray
  have hsub : (γ ((B.P τ).t, B.ϑ (τ, y)) - ((B.P B.τ₁).xi : ℂ)) / (B.lam1 : ℂ) =
      ((B.lam τ / B.lam1 : ℝ) : ℂ) * S.rayPt y (B.h (τ, y)) +
        ((((B.P τ).xi - (B.P B.τ₁).xi) / B.lam1 : ℝ) : ℂ) := by
    rw [hz]; push_cast
    have hl1' : (B.lam1 : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
    field_simp; ring
  have hYh : Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - B.lam τ * y / B.lam1 =
      S.rayY ((((B.P τ).xi - (B.P B.τ₁).xi) / B.lam1 : ℝ) : ℂ) := by
    unfold Yh
    rw [hsub, rayY_add, rayY_ofReal_mul, S.rayY_rayPt S.norm_rayDir]
    ring
  rw [hYh]
  calc |S.rayY ((((B.P τ).xi - (B.P B.τ₁).xi) / B.lam1 : ℝ) : ℂ)|
      ≤ ‖((((B.P τ).xi - (B.P B.τ₁).xi) / B.lam1 : ℝ) : ℂ)‖ := abs_rayY_le S _
    _ = |(B.P τ).xi - (B.P B.τ₁).xi| / B.lam1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hl1]
    _ ≤ (1 / 100000 * B.lam1) / B.lam1 := div_le_div_of_nonneg_right hdrift hl1.le
    _ = 1 / 100000 := mul_div_cancel_right₀ _ hl1.ne'

/-! ### Covering + `|x_M| ≤ 1` + deviations bundle -/

/-- At time `t = (B.P τ).t`, `u = B.ϑ (τ, y)` lies on member `M`'s B4 arc with `|ξ_M| ≤ M.L` (`|x_M| ≤ 1`),
Lemma O `C⁰` bound `d0`, and deviations `dev`. -/
structure MemberCovProps (γ : ℝ × ℝ → ℂ) (t₁ t lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (F : OFamily) (yc d0 : ℝ) (dev : Dev)
    (u : ℝ) (C : Cyl) (um up : ℝ → ℝ) (ac bc : ℝ) : Prop where
  hC : IsMemberCyl (fun θ => γ (t₁, θ)) (ϑ₁ yc) (F.Lrel * lam1) F.X C
  hArc : ArcAt γ C t₁ (ϑ₁ yc) ac bc
  hOD : OData F γ C t₁ ac bc
  hJ : GraphArc γ C t₁ t um up
  hθ : ϑ₁ yc ∈ Icc (um t₁) (up t₁)
  hA : HypA C.X ((t - t₁) / C.L ^ 4) F.K F.K (graphFn γ C t₁ um up)
  hu : u ∈ Icc (um t) (up t)
  hx1 : |C.xi (γ (t, u))| ≤ C.L
  hC0 : ∀ τ' ∈ Icc 0 ((t - t₁) / C.L ^ 4), ∀ x ∈ Icc (-1 : ℝ) 1,
    |graphFn γ C t₁ um up (τ', x) - graphFn γ C t₁ um up (0, x)| ≤ d0
  hdev : ∀ τ' ∈ Icc 0 ((t - t₁) / C.L ^ 4),
    (∀ x ∈ Icc (-1 : ℝ) 1,
      |dx C.X (graphFn γ C t₁ um up) 1 τ' x - dx C.X (graphFn γ C t₁ um up) 1 0 x| ≤ dev.d1 ∧
      |dx C.X (graphFn γ C t₁ um up) 2 τ' x - dx C.X (graphFn γ C t₁ um up) 2 0 x| ≤ dev.d2) ∧
    ∫ x in (-1 : ℝ)..1,
      (dx C.X (graphFn γ C t₁ um up) 3 τ' x - dx C.X (graphFn γ C t₁ um up) 3 0 x) ^ 2 ≤ dev.d3 ^ 2

/-- Existential wrapper for `MemberCovProps`. -/
def MemberCovAt (γ : ℝ × ℝ → ℂ) (t₁ t lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (F : OFamily) (yc d0 : ℝ) (dev : Dev)
    (u : ℝ) : Prop :=
  ∃ C : Cyl, ∃ um up : ℝ → ℝ, ∃ ac bc : ℝ, MemberCovProps γ t₁ t lam1 ϑ₁ F yc d0 dev u C um up ac bc

/-- Covering with `|ξ_M| ≤ M.L` when `t = t₁` (fallback for `covered` which requires `ta < tb`). -/
private theorem covered_at_t1 {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData}
    {M : Cyl} {um up : ℝ → ℝ} {F : OFamily} {yc ac bc s AM b1 cM aM u : ℝ}
    (hγ : IsCDF I γ) (ht1 : B.t1 ∈ I) (hs : s = 1 ∨ s = -1)
    (hArc : ArcAt γ M B.t1 (B.ϑ₁ yc) ac bc) (hOD : OData F γ M B.t1 ac bc)
    (hJ : GraphArc γ M B.t1 B.t1 um up) (hθ : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1))
    (hX1 : 1 ≤ M.X) (hs0 : F.s0 ≤ 0.08) (hAM4 : AM < 4)
    (hq0 : 0 < (M.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(M.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AM * (M.e * conj ((s : ℂ) * S.rayDir)).re)
    (hcM : cM ≤ (M.e * conj ((s : ℂ) * S.rayDir)).re)
    (haM : |(M.e * conj ((s : ℂ) * S.rayDir)).im| ≤ aM)
    (hb1 : ∀ y ∈ ({-1, 1} : Set ℝ), |graphFn γ M B.t1 um up (0, y)| ≤ b1) (hb10 : 0 ≤ b1)
    (hu : u ∈ Icc (um B.t1) (up B.t1))
    (hY : |(dCyl S B s hs).xi (γ (B.t1, u)) - (dCyl S B s hs).xi M.z0| ≤ M.L * (cM - b1 * aM)) :
    |M.xi (γ (B.t1, u))| ≤ M.L := by
  have hL := M.L_pos
  have hσ : B.t1 ∈ Icc B.t1 B.t1 := ⟨le_rfl, le_rfl⟩
  set E := dCyl S B s hs
  have hEe : E.e = (s : ℂ) * S.rayDir := rfl
  obtain ⟨⟨qm, hqm, eqm⟩, ⟨qp, hqp, eqp⟩⟩ := qpm_exists hJ hσ hX1
  have hetam := eta_at hJ hσ hqm (y := -1) (by rw [eqm]; ring)
  have hetap := eta_at hJ hσ hqp (y := 1) (by rw [eqp]; ring)
  simp only [sub_self, zero_div] at hetam hetap
  have hbm := hb1 (-1) (by simp)
  have hbp := hb1 1 (by simp)
  set r := M.e * conj E.e
  have hrim : |r.im| ≤ aM := by simp only [r, hEe]; exact haM
  have hrre : cM ≤ r.re := by simp only [r, hEe]; exact hcM
  have hba : |M.L * graphFn γ M B.t1 um up (0, 1) * r.im| ≤ M.L * (b1 * aM) := by
    rw [abs_mul, abs_mul, abs_of_pos hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hbp hrim (abs_nonneg _) hb10) hL.le
  have hbm' : |M.L * graphFn γ M B.t1 um up (0, -1) * r.im| ≤ M.L * (b1 * aM) := by
    rw [abs_mul, abs_mul, abs_of_pos hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hbm hrim (abs_nonneg _) hb10) hL.le
  have hp : M.L * (cM - b1 * aM) ≤ E.xi (γ (B.t1, qp)) - E.xi M.z0 := by
    rw [xiE_sub, eqp, hetap]
    have := (abs_le.1 hba).2
    nlinarith
  have hm : E.xi (γ (B.t1, qm)) - E.xi M.z0 ≤ -(M.L * (cM - b1 * aM)) := by
    rw [xiE_sub, eqm, hetam]
    have := (abs_le.1 hbm').1
    nlinarith
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJ hσ) hArc.1 hθ hArc.2
  have hposM : ∀ v ∈ Icc (um B.t1) (up B.t1), 0 < pθ (xiOf E γ) (B.t1, v) := by
    intro v hv
    have hv' : v ∈ Icc ac bc := by simpa [hma, hpb] using hv
    obtain ⟨hw, hws⟩ := slope_ratio_at_t1 hγ ht1 hArc.1 hOD.slope hv'
    have hws' : |((pθ γ (B.t1, v) * conj M.e).im)| ≤ (pθ γ (B.t1, v) * conj M.e).re / 4 := by
      have hF0 : F.s0 ≤ 1 / 4 := by linarith
      calc |(pθ γ (B.t1, v) * conj M.e).im| ≤ F.s0 * (pθ γ (B.t1, v) * conj M.e).re := hws
        _ ≤ 1 / 4 * (pθ γ (B.t1, v) * conj M.e).re := mul_le_mul_of_nonneg_right hF0 hw.le
        _ = (pθ γ (B.t1, v) * conj M.e).re / 4 := by ring
    rw [Gauge.pθ_xiOf hγ ht1 v]
    have he : pθ γ (B.t1, v) * conj E.e = (pθ γ (B.t1, v) * conj M.e) * (M.e * conj E.e) := by
      calc pθ γ (B.t1, v) * conj E.e = pθ γ (B.t1, v) * (conj M.e * M.e) * conj E.e := by
            rw [conj_mul_self_unit M, mul_one]
        _ = _ := by ring
    rw [he]
    have hang : |(M.e * conj E.e).im| < 4 * (M.e * conj E.e).re := by
      rw [hEe]; exact lt_of_le_of_lt hq (mul_lt_mul_of_pos_right hAM4 hq0)
    exact re_mul_pos hw hws' hang
  have hmeet : max (um B.t1) (um B.t1) ≤ min (up B.t1) (up B.t1) := by
    rw [max_self, min_self]; exact hθ.1.trans hθ.2
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  obtain ⟨-, h1, h2⟩ := cover_mem hJ hσ hposM hposM hmeet hu hqm hqp (by linarith) (by linarith)
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← eqm]; exact h1
  · rw [← eqp]; exact h2

/-- Generic covering + `|x_M| ≤ 1` + deviations for one zone-III piece at time `τ ∈ [τ₁, σ]`. -/
private theorem member_cov_of_piece {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ τ y : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ)
    {F : OFamily} {yc R AM E d0 : ℝ} {dev : Dev}
    (hyc : yc ∈ Icc yG0 700)
    (hB4c : F = coneFam → B.ϑ₁ yc ∈ coneCentres B.ϑ₁)
    (hB4f : F = farFam → B.ϑ₁ yc ∈ farCentres B.ϑ₁ B.θend)
    (hAX : |B.f B.τ₁ yc| ≤ AM) (hAM0 : 0 ≤ AM) (hAM4 : AM < 4)
    (_hR0 : 0 ≤ R)
    (hbase_num : (1 + 0.182 * 0.182) * R < F.X * F.Lrel)
    (hcover_num : (R + 1 / 100000) / 0.9838 + 0.182 * E < F.X * F.Lrel)
    (hcone_num : R + 1 / 100000 ≤ F.Lrel * (1 - AM ^ 2 / 2 - (0.08 + d0) * AM))
    (hFam : (F = coneFam ∧ E = 37.6135 ∧ d0 = 0.00227 ∧ dev = devC) ∨
            (F = farFam ∧ E = 56.606 ∧ d0 = 0.00093 ∧ dev = devF))
    (hτ : τ ∈ Icc B.τ₁ σ)
    (hy : y ∈ Icc yG0 (B.Ymax τ)) (hy1 : B.lam τ * y / B.lam1 ∈ Icc 253 700)
    (hdist : |B.lam τ * y / B.lam1 - yc| ≤ R) :
    MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ F yc d0 dev (B.ϑ (τ, y)) := by
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, -⟩ := frame_bounds hστ hFL hlam hF2
  have hl1 : B.lam1 = P₁.lam := hid.lam1_eq
  have hl : 0 < B.lam1 := hl1 ▸ H.lam_pos
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I :=
    (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have httτ : B.t1 ≤ (B.P τ).t := (htm τ hτ).1
  have h5 := h5_of_handOff hid H
  have hB4τ : MemB4 γ B τ := (hBS τ hτ).2.1.2.2.2.2
  have hFLτ : ∀ τ' ∈ Icc B.τ₁ τ, FrameLaw B τ' := fun τ' hτ' => hFL τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩
  have hlamτ : ∀ τ' ∈ Icc B.τ₁ τ, 0 < B.lam τ' := fun τ' hτ' => hlam τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩
  have hBSτ : Step3.BS S D γ θ₀ B K τ := hBS.mono hτ.2
  have hF2τ : ∀ τ' ∈ Icc B.τ₁ τ, MemF2 B τ' := fun τ' hτ' => (hBSτ τ' hτ').2.1.2.1
  have hhorτ : (1 - 4 / 1000000) * ((B.P τ).t - B.t1) ≤ B.lam1 ^ 4 :=
    (frame_bounds hτ.1 hFLτ hlamτ hF2τ).2.2.2
  have hϑcτ : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ τ yG0 B.Ymax) :=
    hϑc.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hτ.2⟩, hp.2⟩)
  have hFpos : 0 < F.Lrel ∧ 0 < F.X ∧ F.s0 ≤ 0.08 ∧ 1 ≤ F.X := by
    rcases hFam with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;> norm_num [coneFam, farFam]
  have hC_ex : ∃ C : Cyl, IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) (F.Lrel * B.lam1) F.X C := by
    have hd : deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) ≠ 0 := hγ.reg B.t1 ht1 (B.ϑ₁ yc)
    have hn : ‖deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc)‖ ≠ 0 := norm_ne_zero_iff.2 hd
    have he : ‖deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) /
        (‖deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc)‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]
    exact ⟨⟨γ (B.t1, B.ϑ₁ yc), deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) /
      (‖deriv (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc)‖ : ℂ), F.Lrel * B.lam1, F.X, he,
      mul_pos hFpos.1 hl, hFpos.2.1⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨C, hC⟩ := hC_ex
  -- Deviations + B4 arc `(um, up, hJ, hθ, hA, hdev)` directly from `memberDev_cone'` / `memberDev_far'`
  have hdev_data : ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P τ).t um up ∧ B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) ∧
      HypA C.X (((B.P τ).t - B.t1) / C.L ^ 4) F.K F.K (graphFn γ C B.t1 um up) ∧
      ∀ τ' ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4),
        (∀ x ∈ Icc (-1 : ℝ) 1,
          |dx C.X (graphFn γ C B.t1 um up) 1 τ' x - dx C.X (graphFn γ C B.t1 um up) 1 0 x| ≤ dev.d1 ∧
          |dx C.X (graphFn γ C B.t1 um up) 2 τ' x - dx C.X (graphFn γ C B.t1 um up) 2 0 x| ≤ dev.d2) ∧
        ∫ x in (-1 : ℝ)..1,
          (dx C.X (graphFn γ C B.t1 um up) 3 τ' x - dx C.X (graphFn γ C B.t1 um up) 3 0 x) ^ 2 ≤ dev.d3 ^ 2 := by
    rcases hFam with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    · exact memberDev_cone' hγ hwinτ httτ hl hhorτ
        (fun θc hθc K' hK' => h5.1 θc hθc K' hK')
        (fun θc hθc K' hK' => hB4τ.1 θc hθc K' hK') _ (hB4c rfl) C hC
    · exact memberDev_far' hγ hwinτ httτ hl hhorτ
        (fun θc hθc K' hK' => h5.2 θc hθc K' hK')
        (fun θc hθc K' hK' => hB4τ.2 θc hθc K' hK') _ (hB4f rfl) C hC
  obtain ⟨um, up, hJ, hθ, hA, hdev⟩ := hdev_data
  have h5_data : ∃ ac bc : ℝ, ArcAt γ C B.t1 (B.ϑ₁ yc) ac bc ∧ OData F γ C B.t1 ac bc := by
    rcases hFam with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩
    · exact h5.1 _ (hB4c rfl) C hC
    · exact h5.2 _ (hB4f rfl) C hC
  obtain ⟨ac, bc, hArc, hOD⟩ := h5_data
  -- `η` height bound and `cover_core` at `τ`
  have heta : ∀ s ∈ Icc B.t1 (B.P τ).t, ∀ v ∈ Icc (um s) (up s), |C.eta (γ (s, v))| ≤ E * B.lam1 := by
    rcases hFam with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · exact eta_cone hγ hwinτ httτ hl hhorτ hC hArc hOD hJ hθ hA
    · exact eta_far hγ hwinτ httτ hl hhorτ hC hArc hOD hJ hθ hA
  set yphys := B.lam τ * y / B.lam1 with hyphys
  have hyy : B.lam1 * yphys / B.lam τ = y := by rw [hyphys]; field_simp [hl.ne', (hlam τ hτ).ne']
  have hu : B.ϑ (τ, y) ∈ Icc (um (B.P τ).t) (up (B.P τ).t) := by
    have h1 := cover_core hγ ht hid H hτ.1 hFLτ hlamτ hBSτ hϑcτ hyc hy1 hC hJ hθ heta
      (fun y' hy' => by
        have hb : |y' - yc| ≤ R := by
          rcases le_total yc yphys with h | h
          · rw [uIcc_of_le h] at hy'
            rw [abs_of_nonneg (by linarith [hy'.1])]
            have := (abs_le.1 hdist).2; linarith [hy'.2]
          · rw [uIcc_of_ge h] at hy'
            rw [abs_of_nonpos (by linarith [hy'.2])]
            have := (abs_le.1 hdist).1; linarith [hy'.1]
        have hm : (1 + 0.182 * 0.182) * |y' - yc| ≤ (1 + 0.182 * 0.182) * R :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
        linarith)
      (by
        have : (|yphys - yc| + 1 / 100000) / 0.9838 ≤ (R + 1 / 100000) / 0.9838 :=
          div_le_div_of_nonneg_right (by linarith) (by norm_num)
        linarith)
    rwa [hyy] at h1
  -- axis angle of `C` vs `dCyl S B s hs`
  obtain ⟨s, hs, hax_fn⟩ := axis_sign hγ ht1 hPD
  obtain ⟨hq0, hq⟩ := hax_fn yc hyc hC
  have hqAM : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ AM * (C.e * conj ((s : ℂ) * S.rayDir)).re :=
    hq.trans (mul_le_mul_of_nonneg_right hAX hq0.le)
  have hCn : ‖C.e * conj ((s : ℂ) * S.rayDir)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, C.norm_e, norm_sD hs, one_mul]
  obtain ⟨hcM, -, haM⟩ := unit_bounds hCn hAM0 hq0 hqAM
  -- bound `(dCyl S B s hs).xi (γ ((B.P τ).t, B.ϑ (τ, y))) - (dCyl S B s hs).xi C.z0`
  have hdriftYh := Yh_sub_phys hFL hlam hF2 hBS hτ hy
  set Ed := dCyl S B s hs
  have hE_diff : |Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y))) - Ed.xi C.z0| ≤ C.L * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM) := by
    have hzc : Ed.xi C.z0 = s * (B.lam1 * yc) := by
      have hzc0 : C.z0 = γ (B.t1, B.ϑ₁ yc) := hC.1
      rw [hzc0, dCyl_xi hl, Yh_chart hPD hyc]
    have hzp : Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y))) = s * (B.lam1 * Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))) :=
      dCyl_xi hl hs _
    have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have h1 : |Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y))) - Ed.xi C.z0| =
        B.lam1 * |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yc| := by
      rw [hzp, hzc, show s * (B.lam1 * Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))) - s * (B.lam1 * yc) =
        s * B.lam1 * (Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yc) by ring, abs_mul, abs_mul, habs_s, one_mul,
        abs_of_pos hl]
    have h2 : |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yc| ≤ R + 1 / 100000 := by
      calc |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yc|
          = |(Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yphys) + (yphys - yc)| := by ring_nf
        _ ≤ |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yphys| + |yphys - yc| := abs_add_le _ _
        _ ≤ 1 / 100000 + R := add_le_add hdriftYh hdist
        _ = R + 1 / 100000 := by ring
    rw [h1, hC.2.2.1]
    calc B.lam1 * |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - yc|
        ≤ B.lam1 * (R + 1 / 100000) := mul_le_mul_of_nonneg_left h2 hl.le
      _ ≤ B.lam1 * (F.Lrel * (1 - AM ^ 2 / 2 - (0.08 + d0) * AM)) :=
          mul_le_mul_of_nonneg_left hcone_num hl.le
      _ = F.Lrel * B.lam1 * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM) := by ring
  -- C⁰ bound on `[0, ((B.P τ).t - B.t1)/C.L^4]`
  have hC0 : ∀ τ' ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4), ∀ x ∈ Icc (-1 : ℝ) 1,
      |graphFn γ C B.t1 um up (τ', x) - graphFn γ C B.t1 um up (0, x)| ≤ d0 := by
    rcases hFam with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -, rfl, -⟩
    · refine member_C0 (Fc := coneFam) (P := LemmaO.coneP) (ρ := 1.6001e-7) hγ hwinτ httτ hArc
        hOD hJ hθ hA LemmaO.cone_adm hC.2.2.2 (by norm_num [coneFam, LemmaO.coneP])
        (by norm_num [LemmaO.coneP]) (by norm_num [coneFam, LemmaO.coneP]) ?_ cone_C0_dev (by norm_num)
      have hL : C.L = 50 * B.lam1 := by rw [hC.2.2.1]; norm_num [coneFam]
      exact tratio_cone hl hhorτ hL
    · refine member_C0 (Fc := farFam) (P := LemmaO.farP) (ρ := 6.134e-9) hγ hwinτ httτ hArc
        hOD hJ hθ hA LemmaO.far_adm hC.2.2.2 (by norm_num [farFam, LemmaO.farP])
        (by norm_num [LemmaO.farP]) (by norm_num [farFam, LemmaO.farP]) ?_ far_C0_dev (by norm_num)
      have hL : C.L = 113 * B.lam1 := by rw [hC.2.2.1]; norm_num [farFam]
      exact tratio_far hl hhorτ hL
  have hX1 : 1 ≤ C.X := by rw [hC.2.2.2]; exact hFpos.2.2.2
  have hd0n : 0 ≤ d0 := by rcases hFam with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩ <;> norm_num
  have hC_L4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have hτ_end : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 httτ) hC_L4.le, le_rfl⟩
  have hb1 : ∀ x ∈ ({-1, 1} : Set ℝ), |graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, x)| ≤ 0.08 + d0 := by
    intro x hx
    have hxI : x ∈ Icc (-1 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
    have hml := member_h_le hγ hwinτ httτ hC.1 hArc hOD hJ hθ hX1 hC0 _ hτ_end x hxI
    have hxabs : |x| = 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [hxabs, mul_one] at hml
    exact hml.trans (add_le_add hFpos.2.2.1 le_rfl)
  have hx1 : |C.xi (γ ((B.P τ).t, B.ϑ (τ, y)))| ≤ C.L := by
    rcases eq_or_lt_of_le httτ with hteq | hlt
    · have hJ0 : GraphArc γ C B.t1 B.t1 um up := by rw [← hteq] at hJ; exact hJ
      have hu0 : B.ϑ (τ, y) ∈ Icc (um B.t1) (up B.t1) := by rw [← hteq] at hu; exact hu
      have hE0 : |Ed.xi (γ (B.t1, B.ϑ (τ, y))) - Ed.xi C.z0| ≤ C.L * ((1 - AM ^ 2 / 2) - (0.08 + d0) * AM) := by
        rw [← hteq] at hE_diff; exact hE_diff
      have hb10 : ∀ x ∈ ({-1, 1} : Set ℝ), |graphFn γ C B.t1 um up (0, x)| ≤ 0.08 + d0 := by
        have e0 : ((B.P τ).t - B.t1) / C.L ^ 4 = 0 := by rw [← hteq, sub_self, zero_div]
        intro x hx; simpa [e0] using hb1 x hx
      have hres := covered_at_t1 hγ ht1 hs hArc hOD hJ0 hθ hX1 hFpos.2.2.1 hAM4 hq0 hqAM
        hcM haM hb10 (by linarith [hd0n]) hu0 hE0
      rw [← hteq]; exact hres
    · have hangC : |(C.e * conj Ed.e).im| < 4 * (C.e * conj Ed.e).re :=
        lt_of_le_of_lt hqAM (mul_lt_mul_of_pos_right hAM4 hq0)
      exact (covered hγ hwinτ hlt hJ hJ hA.slope hA.slope hangC hangC ⟨httτ, le_rfl⟩
        (by rw [max_self, min_self]; exact hJ.le _ ⟨httτ, le_rfl⟩) hX1 hb1 hcM haM
        (by linarith [hd0n]) hu hE_diff).2
  exact ⟨C, um, up, ac, bc, ⟨hC, hArc, hOD, hJ, hθ, hA, hu, hx1, hC0, hdev⟩⟩

/-! ### The four Zone-III pieces -/

section pieces

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ τ y : ℝ}

/-- Piece 1 (`r/λ₁ ∈ [253, 331.5]`): cone `300`. -/
theorem cov_cone300 (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hlo : 253 ≤ B.lam τ * y / B.lam1) (hhi : B.lam τ * y / B.lam1 ≤ 331.5) :
    MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam 300 0.00227 devC (B.ϑ (τ, y)) :=
  member_cov_of_piece hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD
    (yc := 300) (R := 47) (AM := AX300) (E := 37.6135) (d0 := 0.00227) (dev := devC)
    ⟨by norm_num [yG0], by norm_num⟩ (fun _ => theta1_300_cone B.ϑ₁) (fun h => by simp [coneFam, farFam] at h)
    (axis_300_le hax) (by norm_num [AX300]) (by norm_num [AX300]) (by norm_num)
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam, AX300])
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hτ hy ⟨hlo, by linarith⟩ (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Piece 2 (`r/λ₁ ∈ [331.5, 379.5]`): cone `380`. -/
theorem cov_cone380 (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hlo : 331.5 ≤ B.lam τ * y / B.lam1) (hhi : B.lam τ * y / B.lam1 ≤ 379.5) :
    MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam 380 0.00227 devC (B.ϑ (τ, y)) :=
  member_cov_of_piece hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD
    (yc := 380) (R := 48.5) (AM := AXcone) (E := 37.6135) (d0 := 0.00227) (dev := devC)
    ⟨by norm_num [yG0], by norm_num⟩ (fun _ => theta1_380_cone B.ϑ₁) (fun h => by simp [coneFam, farFam] at h)
    (axis_380_le hax) (by norm_num [AXcone]) (by norm_num [AXcone]) (by norm_num)
    (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam, AXcone])
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hτ hy ⟨by linarith, by linarith⟩ (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Piece 3 (`r/λ₁ ∈ [379.5, 600.5]`): far `490`. -/
theorem cov_far490 (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hlo : 379.5 ≤ B.lam τ * y / B.lam1) (hhi : B.lam τ * y / B.lam1 ≤ 600.5) :
    MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam 490 0.00093 devF (B.ϑ (τ, y)) :=
  member_cov_of_piece hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD
    (yc := 490) (R := 110.5) (AM := AX490) (E := 56.606) (d0 := 0.00093) (dev := devF)
    ⟨by norm_num [yG0], by norm_num⟩ (fun h => by simp [coneFam, farFam] at h)
    (fun _ => theta1_490_far B.ϑ₁ B.θend)
    (axis_490_le hax) (by norm_num [AX490]) (by norm_num [AX490]) (by norm_num)
    (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam, AX490])
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hτ hy ⟨by linarith, by linarith⟩ (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Piece 4 (`r/λ₁ ∈ [600.5, 700]`): far `650.25`. -/
theorem cov_far65025 (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc yG0 (B.Ymax τ))
    (hlo : 600.5 ≤ B.lam τ * y / B.lam1) (hhi : B.lam τ * y / B.lam1 ≤ 700) :
    MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam 650.25 0.00093 devF (B.ϑ (τ, y)) :=
  member_cov_of_piece hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD
    (yc := 650.25) (R := 49.75) (AM := AX700) (E := 56.606) (d0 := 0.00093) (dev := devF)
    ⟨by norm_num [yG0], by norm_num⟩ (fun h => by simp [coneFam, farFam] at h)
    (fun _ => theta1_65025_far hPD hfar)
    (axis_65025_le hax) (by norm_num [AX700]) (by norm_num [AX700]) (by norm_num)
    (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam, AX700])
    (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hτ hy ⟨by linarith, hhi⟩ (abs_le.2 ⟨by linarith, by linarith⟩)

end pieces

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.theta1_65025_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms theta1_65025_far

/-- info: 'CWFlow.Hairclip.Glue.Z3D.Yh_sub_phys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Yh_sub_phys

/-- info: 'CWFlow.Hairclip.Glue.Z3D.cov_cone300' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_cone300

/-- info: 'CWFlow.Hairclip.Glue.Z3D.cov_cone380' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_cone380

/-- info: 'CWFlow.Hairclip.Glue.Z3D.cov_far490' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_far490

/-- info: 'CWFlow.Hairclip.Glue.Z3D.cov_far65025' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cov_far65025

end CWFlow.Hairclip.Glue.Z3D

