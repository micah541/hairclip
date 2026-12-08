import CWFlow.Hairclip.Glue.RegClosedGS
import CWFlow.Hairclip.U1P.RayFamily

/-!
# The bootstrap field `reg_closed`: the ray-chart limit with the moving top (layer A2) and the field

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.RegClosedRay` succeeds; all axiom guards pass;
PROGRESS_LOG §34). `reg_closed_statement` is PROVED for `bsCanon` (`regClosed_bsCanon`).

`SCOPE_REG_CONT_SLOPE.md` §1 (Block A, rows A2, A4); `PROGRESS_LOG.md` §33 ("What remains for `reg_closed`").

`Glue/RegClosedGS.lean` proved, for `B = bsCanon …` and `σ > τ₁`, the (GS) conjunct of `MemReg σ` and the Lemma O
clause `OMembersAt` at `t(σ)`. What was missing is a ray chart `(h, ϑ)` of `Γ_{P(σ)}` on `[14, Ymax(σ)]` with
`|f| ≤ ½`, linked (`link`, `dir`) to the **same** tip chart as the (GS) witness. This module proves it and concludes
`reg_closed_statement` for `bsCanon`.

## Route (no Arzelà–Ascoli)
* **Uniform transversality** (`ray_vec`): along a ray chart `ϑ′·rayY(c′(ϑ)) = 1` and `|ϑ′|·|c′| ≤ 1 + |f|`; with
  `|f| ≤ ½` and `|c′| ≥ c₀/2` this gives `|rayY(c′(ϑ))| ≥ c₀/3` uniformly in the member.
* **Window root** (`ray_near`): for a curve `cₙ` `ε`-close to `c` in `C¹` with a ray chart on `[14, Yₙ]`,
  `|Yₙ − Y| ≤ ε`, the root of `rayY(c(θ)) = y` in a window of fixed width around `ϑₙ(min(y, Yₙ))` is a ray chart of
  `c` on the **whole** `[14, Y]`. The moving top is absorbed here: for `y ∈ (Yₙ, Y]` the window is centred at the top
  point `ϑₙ(Yₙ)` and `|rayY(c(ϑₙ(Yₙ))) − y| ≤ 2ε` still holds. `C^∞` by the 1-D IFT (`exists_implicit_E`).
* **Uniqueness without the link** (`sec_unique`, from `U1P.ray_core`): two monotone sections of `rayY ∘ c` running
  in the same direction coincide when `rayY ∘ c < Y` on the segment between their base points. The base points lie
  near the tip arc `θ([0, 60])` (the GS-4 tip-chart closeness `tip_close`, from `chart_near` + `tipChart_unique`), and
  `rayY ∘ c ≤ 184 + C₁·d` there (`arm_rayY_lt`, `Num.TipS`). So all window charts coincide; this replaces
  Arzelà–Ascoli and gives `ϑₙ(y) → ϑ(y)`, `f_n(y) → f(y)` for `y < Y`.
* **Endpoints**: `|f(Y)| ≤ ½` at the moving top by continuity of `f` on the closed chart interval; `link` by
  closedness of the tip arc (the base point is within `52ε/c₀` of it for every admissible `ε`); `dir` from the signs.
* `ray_limit_curve` (one limit curve), `ray_limit_frame` (frame points), `regClosed_bsCanon` (the field).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift

/-! ### Generic facts -/

section generic

theorem rayY_smul' (S : Shrinker) (r : ℝ) (z : ℂ) : S.rayY (r • z) = r * S.rayY z := by
  rw [← rayYL_apply, ← rayYL_apply, map_smul, smul_eq_mul]

theorem rayY_sub' (S : Shrinker) (z w : ℂ) : S.rayY (z - w) = S.rayY z - S.rayY w := by
  rw [← rayYL_apply, ← rayYL_apply, ← rayYL_apply, map_sub]

/-- `rayH` as a continuous linear map. -/
def rayHL (S : Shrinker) : ℂ →L[ℝ] ℝ := Complex.imCLM.comp ((conj S.rayDir) • ContinuousLinearMap.id ℝ ℂ)

theorem rayHL_apply (S : Shrinker) (z : ℂ) : rayHL S z = S.rayH z := by
  simp [rayHL, Shrinker.rayH]

theorem rayH_smul' (S : Shrinker) (r : ℝ) (z : ℂ) : S.rayH (r • z) = r * S.rayH z := by
  rw [← rayHL_apply, ← rayHL_apply, map_smul, smul_eq_mul]

theorem abs_rayY_le (S : Shrinker) (z : ℂ) : |S.rayY z| ≤ ‖z‖ := by
  have h1 := rayY_le_norm S z
  have h2 := rayY_le_norm S (-z)
  rw [← rayYL_apply, map_neg, rayYL_apply, norm_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Differentiating a ray chart.** `ϑ′ c′(ϑ) = e^{iθ_∞}(1 + i h′)`: `ϑ′ rayY(c′) = 1`, `ϑ′ rayH(c′) = h′`,
`|ϑ′| |c′| ≤ 1 + |h′|` (ray analogue of `U1P.chart_T`). -/
theorem ray_vec (S : Shrinker) {c : ℝ → ℂ} {Y₀ Y₁ : ℝ} (hY : Y₀ < Y₁) {h ϑ : ℝ → ℝ}
    (hh : DifferentiableOn ℝ h (Icc Y₀ Y₁)) (hϑ : DifferentiableOn ℝ ϑ (Icc Y₀ Y₁))
    (hg : ∀ y ∈ Icc Y₀ Y₁, c (ϑ y) = S.rayPt y (h y)) {y : ℝ} (hy : y ∈ Icc Y₀ Y₁) {c' : ℂ}
    (hc : HasDerivAt c c' (ϑ y)) :
    derivWithin ϑ (Icc Y₀ Y₁) y * S.rayY c' = 1 ∧
      derivWithin ϑ (Icc Y₀ Y₁) y * S.rayH c' = derivWithin h (Icc Y₀ Y₁) y ∧
      |derivWithin ϑ (Icc Y₀ Y₁) y| * ‖c'‖ ≤ 1 + |derivWithin h (Icc Y₀ Y₁) y| := by
  have hI : UniqueDiffWithinAt ℝ (Icc Y₀ Y₁) y := uniqueDiffOn_Icc hY y hy
  have hϑ' : HasDerivWithinAt ϑ (derivWithin ϑ (Icc Y₀ Y₁) y) (Icc Y₀ Y₁) y := (hϑ y hy).hasDerivWithinAt
  have hh' : HasDerivWithinAt h (derivWithin h (Icc Y₀ Y₁) y) (Icc Y₀ Y₁) y := (hh y hy).hasDerivWithinAt
  have h1 : HasDerivWithinAt (c ∘ ϑ) (derivWithin ϑ (Icc Y₀ Y₁) y • c') (Icc Y₀ Y₁) y :=
    hc.scomp_hasDerivWithinAt y hϑ'
  have h2 : HasDerivWithinAt (fun z => S.rayPt z (h z)) (S.rayPt 1 (derivWithin h (Icc Y₀ Y₁) y))
      (Icc Y₀ Y₁) y := by
    have := ((hasDerivWithinAt_id y (Icc Y₀ Y₁)).ofReal_comp.add
      (hh'.ofReal_comp.mul_const Complex.I)).const_mul S.rayDir
    refine this.congr_deriv ?_
    simp [Shrinker.rayPt]
  have h1' : HasDerivWithinAt (fun z => S.rayPt z (h z)) (derivWithin ϑ (Icc Y₀ Y₁) y • c') (Icc Y₀ Y₁) y :=
    h1.congr_of_mem (fun z hz => (hg z hz).symm) hy
  have he : derivWithin ϑ (Icc Y₀ Y₁) y • c' = S.rayPt 1 (derivWithin h (Icc Y₀ Y₁) y) :=
    hI.eq_deriv _ h1' h2
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg S.rayY he
    rwa [rayY_smul', S.rayY_rayPt S.norm_rayDir] at this
  · have := congrArg S.rayH he
    rwa [rayH_smul', S.rayH_rayPt S.norm_rayDir] at this
  · have := congrArg norm he
    rw [norm_smul, Real.norm_eq_abs] at this
    rw [this]
    simp only [Shrinker.rayPt]
    rw [norm_mul, S.norm_rayDir, one_mul]
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_I]

theorem deriv_periodic_of {c : ℝ → ℂ} (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) :
    Function.Periodic (deriv c) (2 * Real.pi) := by
  intro θ
  have hf : c = fun y => c (y + 2 * Real.pi) := funext fun y => (hper y).symm
  show deriv c (θ + 2 * Real.pi) = deriv c θ
  conv_rhs => rw [hf]
  rw [deriv_comp_add_const]

/-- A periodic `C¹` curve has a global bound on `|c′|`. -/
theorem periodic_bound_deriv {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) :
    ∃ C1 : ℝ, ∀ θ, ‖deriv c θ‖ ≤ C1 := by
  have hdc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hdc.continuousOn
  refine ⟨C, fun θ => ?_⟩
  obtain ⟨y, hy, hθy⟩ := (deriv_periodic_of hper).exists_mem_Ico₀ (by positivity) θ
  rw [hθy]; exact hC y (Ico_subset_Icc_self hy)

/-- `c′` of a periodic `C¹` curve is uniformly continuous on `ℝ`. -/
theorem periodic_uc_deriv {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) :
    ∀ η > 0, ∃ ρ > 0, ∀ a b : ℝ, |a - b| ≤ ρ → ‖deriv c a - deriv c b‖ ≤ η := by
  intro η hη
  have hdc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  have hp : Function.Periodic (deriv c) (2 * Real.pi) := deriv_periodic_of hper
  have hp0 : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨ρ0, hρ0, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(2 * Real.pi)) (b := 2 * (2 * Real.pi))).uniformContinuousOn_of_continuous
      hdc.continuousOn) η hη
  refine ⟨min (ρ0 / 2) (2 * Real.pi), lt_min (by linarith) hp0, fun a b hab => ?_⟩
  have ha := sub_toIcoDiv_zsmul_mem_Ico hp0 0 a
  rw [zero_add] at ha
  set k := toIcoDiv hp0 0 a
  rw [← hp.sub_zsmul_eq k, ← hp.sub_zsmul_eq (x := b) k]
  have hab' := abs_le.1 (hab.trans (min_le_right _ _))
  have hab2 : |a - b| ≤ ρ0 / 2 := hab.trans (min_le_left _ _)
  have e : (a - k • (2 * Real.pi)) - (b - k • (2 * Real.pi)) = a - b := sub_sub_sub_cancel_right _ _ _
  have := huc (a - k • (2 * Real.pi)) ⟨by linarith [ha.1], by linarith [ha.2]⟩ (b - k • (2 * Real.pi))
    ⟨by linarith [ha.1, hab'.2], by linarith [ha.2, hab'.1]⟩ (by rw [Real.dist_eq, e]; linarith)
  rw [dist_eq_norm] at this; exact this.le

theorem seg_mem_uIcc {a b x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : a + x * (b - a) ∈ uIcc a b := by
  rw [mem_uIcc]
  rcases le_total a b with h | h
  · left; constructor <;> nlinarith [hx.1, hx.2]
  · right; constructor <;> nlinarith [hx.1, hx.2]

/-- Two increasing sections of `g` over `[Y₀, Y₁]` coincide when `g < Y₁` between their base points
(`U1P.ray_core` with the segment between the base points as the "arm"). -/
theorem sec_unique_mono {g ϑa ϑb : ℝ → ℝ} {Y₀ Y₁ : ℝ} (hY : Y₀ ≤ Y₁)
    (hac : ContinuousOn ϑa (Icc Y₀ Y₁)) (hbc : ContinuousOn ϑb (Icc Y₀ Y₁))
    (ham : MonotoneOn ϑa (Icc Y₀ Y₁)) (hbm : MonotoneOn ϑb (Icc Y₀ Y₁))
    (hga : ∀ y ∈ Icc Y₀ Y₁, g (ϑa y) = y) (hgb : ∀ y ∈ Icc Y₀ Y₁, g (ϑb y) = y)
    (harm : ∀ θ ∈ uIcc (ϑa Y₀) (ϑb Y₀), g θ < Y₁) : ∀ y ∈ Icc Y₀ Y₁, ϑa y = ϑb y :=
  ray_core (θ := fun x => ϑa Y₀ + x * (ϑb Y₀ - ϑa Y₀)) (L := 1) (xa := 0) (xb := 1) hY hac hbc ham hbm
    hga hgb (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by ring) (by ring) fun x hx => harm _ (seg_mem_uIcc hx)

/-- **Uniqueness of sections without a link**: two sections of `g` over `[Y₀, Y₁]`, monotone in the same
direction, coincide when `g < Y₁` on the segment between their base points. -/
theorem sec_unique {g ϑa ϑb : ℝ → ℝ} {Y₀ Y₁ : ℝ} (hY : Y₀ ≤ Y₁)
    (hac : ContinuousOn ϑa (Icc Y₀ Y₁)) (hbc : ContinuousOn ϑb (Icc Y₀ Y₁))
    (hdir : (MonotoneOn ϑa (Icc Y₀ Y₁) ∧ MonotoneOn ϑb (Icc Y₀ Y₁)) ∨
      (AntitoneOn ϑa (Icc Y₀ Y₁) ∧ AntitoneOn ϑb (Icc Y₀ Y₁)))
    (hga : ∀ y ∈ Icc Y₀ Y₁, g (ϑa y) = y) (hgb : ∀ y ∈ Icc Y₀ Y₁, g (ϑb y) = y)
    (harm : ∀ θ ∈ uIcc (ϑa Y₀) (ϑb Y₀), g θ < Y₁) : ∀ y ∈ Icc Y₀ Y₁, ϑa y = ϑb y := by
  rcases hdir with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact sec_unique_mono hY hac hbc ha hb hga hgb harm
  · have e := sec_unique_mono (g := fun θ => g (-θ)) (ϑa := fun y => -ϑa y) (ϑb := fun y => -ϑb y) hY
      hac.neg hbc.neg (fun x hx y hy hxy => neg_le_neg (ha hx hy hxy))
      (fun x hx y hy hxy => neg_le_neg (hb hx hy hxy))
      (fun y hy => by simp only [neg_neg]; exact hga y hy) (fun y hy => by simp only [neg_neg]; exact hgb y hy)
      (fun θ hθ => by
        show g (-θ) < Y₁
        apply harm
        rw [mem_uIcc] at hθ ⊢
        rcases hθ with h | h
        · right; constructor <;> linarith [h.1, h.2]
        · left; constructor <;> linarith [h.1, h.2])
    exact fun y hy => neg_inj.1 (e y hy)

theorem mul_pos_trans' {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hb', hc⟩ | ⟨hb', hc⟩
  · exact mul_pos ha hc
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg ha hc

end generic

/-! ### (ii) The window construction on the whole moving interval -/

section window

/-- **The window construction with the moving top (layer A2-ii).** A curve `cₙ`, `ε`-close to `c` in `C¹`, with a
ray chart `(hₙ, ϑₙ)` on `[14, Yₙ]`, `|hₙ′| ≤ ½`, `|Yₙ − Y| ≤ ε`, gives a ray chart of `c` on `[14, Y]` whose
parameter is within `12ε/c₀` of `ϑₙ(min(y, Yₙ))`. -/
theorem ray_near (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {c0 ρ ε Y Yn : ℝ}
    (hc0 : 0 < c0) (hlow : ∀ θ, c0 ≤ ‖deriv c θ‖) (hρ : 0 < ρ)
    (huc : ∀ a b : ℝ, |a - b| ≤ ρ → ‖deriv c a - deriv c b‖ ≤ c0 / 12)
    (hε : 0 < ε) (hε1 : ε ≤ c0 / 12) (hε2 : 12 * ε / c0 ≤ ρ / 4)
    (hYn : yG0 < Yn) (hY : yG0 < Y) (hYY : |Yn - Y| ≤ ε)
    {cn : ℝ → ℂ} (hcn : Differentiable ℝ cn)
    (hcl : ∀ θ, ‖cn θ - c θ‖ ≤ ε ∧ ‖deriv cn θ - deriv c θ‖ ≤ ε)
    {hn ϑn : ℝ → ℝ} (hr : IsRayChart S cn yG0 Yn hn ϑn)
    (hf : ∀ y ∈ Icc yG0 Yn, |derivWithin hn (Icc yG0 Yn) y| ≤ 1 / 2) :
    ∃ h ϑ : ℝ → ℝ, IsRayChart S c yG0 Y h ϑ ∧
      ∀ y ∈ Icc yG0 Y, |ϑ y - ϑn (min y Yn)| ≤ 12 * ε / c0 := by
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hδ0 : 0 < 12 * ε / c0 := by positivity
  have hϑnd : DifferentiableOn ℝ ϑn (Icc yG0 Yn) := hr.ϑ_contDiffOn.differentiableOn one_ne_zero
  have hhnd : DifferentiableOn ℝ hn (Icc yG0 Yn) := hr.h_contDiffOn.differentiableOn one_ne_zero
  have hmin : ∀ y ∈ Icc yG0 Y, min y Yn ∈ Icc yG0 Yn := fun y hy => ⟨le_min hy.1 hYn.le, min_le_right _ _⟩
  have hpc : ContinuousOn (fun y => ϑn (min y Yn)) (Icc yG0 Y) :=
    hr.ϑ_contDiffOn.continuousOn.comp (continuous_id.min continuous_const).continuousOn hmin
  -- (1) the ray component of `cₙ′` along its chart
  have hcnl : ∀ θ, c0 / 2 ≤ ‖deriv cn θ‖ := fun θ => by
    have h1 := hlow θ
    have h2 := (hcl θ).2
    have h3 := norm_sub_norm_le (deriv c θ) (deriv c θ - deriv cn θ)
    rw [sub_sub_cancel, norm_sub_rev] at h3
    linarith
  have hX : ∀ y' ∈ Icc yG0 Yn, c0 / 3 ≤ |S.rayY (deriv cn (ϑn y'))| := by
    intro y' hy'
    obtain ⟨h1, -, h3⟩ := ray_vec S hYn hhnd hϑnd hr.graph hy' (hcn (ϑn y')).hasDerivAt
    have h4 := hcnl (ϑn y')
    have h5 := hf y' hy'
    have hd : |derivWithin ϑn (Icc yG0 Yn) y'| * (c0 / 2) ≤ 3 / 2 :=
      (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans (h3.trans (by linarith))
    have h6 : |derivWithin ϑn (Icc yG0 Yn) y'| * |S.rayY (deriv cn (ϑn y'))| = 1 := by
      rw [← abs_mul, h1, abs_one]
    have hd0 : derivWithin ϑn (Icc yG0 Yn) y' ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have hdpos : 0 < |derivWithin ϑn (Icc yG0 Yn) y'| := abs_pos.2 hd0
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hdpos
    nlinarith
  -- (2) the slope of `rayY ∘ c` in the window
  have hslope : ∀ y ∈ Icc yG0 Y, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ θ, |θ - ϑn (min y Yn)| ≤ ρ → c0 / 6 ≤ s * S.rayY (deriv c θ) := by
    intro y hy
    have hX0 : c0 / 3 ≤ |S.rayY (deriv cn (ϑn (min y Yn)))| := hX _ (hmin y hy)
    have hcl' : ∀ θ, |θ - ϑn (min y Yn)| ≤ ρ →
        |S.rayY (deriv c θ) - S.rayY (deriv cn (ϑn (min y Yn)))| ≤ c0 / 6 := by
      intro θ hθ
      rw [← rayY_sub']
      refine (abs_rayY_le S _).trans ?_
      have e : deriv c θ - deriv cn (ϑn (min y Yn)) = (deriv c θ - deriv c (ϑn (min y Yn))) +
          (deriv c (ϑn (min y Yn)) - deriv cn (ϑn (min y Yn))) := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 := huc θ (ϑn (min y Yn)) hθ
      have h2 : ‖deriv c (ϑn (min y Yn)) - deriv cn (ϑn (min y Yn))‖ ≤ ε := by
        rw [norm_sub_rev]; exact (hcl _).2
      linarith
    rcases lt_or_ge 0 (S.rayY (deriv cn (ϑn (min y Yn)))) with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun θ hθ => ?_⟩
      have h1 := abs_le.1 (hcl' θ hθ); rw [abs_of_pos hpos] at hX0; linarith
    · refine ⟨-1, Or.inr rfl, fun θ hθ => ?_⟩
      have h1 := abs_le.1 (hcl' θ hθ); rw [abs_of_nonpos hneg] at hX0; linarith
  -- (3) the root equation `F(y, θ) = rayY(c(θ)) − y`
  have hFd : ∀ y θ, HasDerivAt (fun z => S.rayY (c z) - y) (S.rayY (deriv c θ)) θ := fun y θ => by
    have := ((rayYL S).hasFDerivAt.comp_hasDerivAt θ (hcd θ).hasDerivAt).sub_const y
    simpa [rayYL_apply, Function.comp_def] using this
  have hFc : ∀ y, Continuous (fun z => S.rayY (c z) - y) := fun y =>
    continuous_iff_continuousAt.2 fun θ => (hFd y θ).continuousAt
  have hFa : ∀ y ∈ Icc yG0 Y, |S.rayY (c (ϑn (min y Yn))) - y| ≤ 2 * ε := by
    intro y hy
    have e1 : S.rayY (cn (ϑn (min y Yn))) = min y Yn := by
      rw [hr.graph _ (hmin y hy), S.rayY_rayPt S.norm_rayDir]
    have e : S.rayY (c (ϑn (min y Yn))) - y =
        S.rayY (c (ϑn (min y Yn)) - cn (ϑn (min y Yn))) + (min y Yn - y) := by
      rw [rayY_sub', e1]; ring
    rw [e]
    have h1 : |S.rayY (c (ϑn (min y Yn)) - cn (ϑn (min y Yn)))| ≤ ε :=
      (abs_rayY_le S _).trans (by rw [norm_sub_rev]; exact (hcl _).1)
    have h2 : |min y Yn - y| ≤ ε := by
      rcases le_total y Yn with h | h
      · rw [min_eq_left h, sub_self, abs_zero]; exact hε.le
      · rw [min_eq_right h, abs_le]
        have := abs_le.1 hYY
        constructor <;> linarith [hy.2]
    calc _ ≤ |S.rayY (c (ϑn (min y Yn)) - cn (ϑn (min y Yn)))| + |min y Yn - y| := abs_add_le _ _
      _ ≤ 2 * ε := by linarith
  -- (4) existence and uniqueness of the window root
  have hroot : ∀ y ∈ Icc yG0 Y,
      (∃ θ ∈ Icc (ϑn (min y Yn) - 12 * ε / c0) (ϑn (min y Yn) + 12 * ε / c0), S.rayY (c θ) - y = 0) ∧
      ∀ θ₁ θ₂, |θ₁ - ϑn (min y Yn)| ≤ ρ → |θ₂ - ϑn (min y Yn)| ≤ ρ → S.rayY (c θ₁) - y = 0 →
        S.rayY (c θ₂) - y = 0 → θ₁ = θ₂ := by
    intro y hy
    obtain ⟨s, hs, hsl⟩ := hslope y hy
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    set p0 := ϑn (min y Yn) with hp0
    set δ := 12 * ε / c0 with hδ
    set F : ℝ → ℝ := fun z => S.rayY (c z) - y with hFdef
    have hmono : ∀ a ∈ Icc (p0 - ρ) (p0 + ρ), ∀ b ∈ Icc (p0 - ρ) (p0 + ρ), a ≤ b →
        c0 / 6 * (b - a) ≤ s * F b - s * F a := by
      refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ((continuous_const.mul (hFc y)).continuousOn)
        (fun θ _ => ((hFd y θ).const_mul s).differentiableAt.differentiableWithinAt) fun θ hθ => ?_
      rw [show deriv ((fun _ => s) * fun z => S.rayY (c z) - y) θ = s * S.rayY (deriv c θ) from
        ((hFd y θ).const_mul s).deriv]
      have hθW := interior_subset hθ
      exact hsl θ (abs_le.2 ⟨by linarith [hθW.1], by linarith [hθW.2]⟩)
    have hFa' := hFa y hy
    have hδρ : δ ≤ ρ := by linarith
    have hW1 : p0 - δ ∈ Icc (p0 - ρ) (p0 + ρ) := ⟨by linarith, by linarith⟩
    have hW2 : p0 + δ ∈ Icc (p0 - ρ) (p0 + ρ) := ⟨by linarith, by linarith⟩
    have hWc : p0 ∈ Icc (p0 - ρ) (p0 + ρ) := ⟨by linarith, by linarith⟩
    have hup := hmono _ hWc _ hW2 (by linarith)
    have hdn := hmono _ hW1 _ hWc (by linarith)
    have hcδ : c0 / 6 * δ = 2 * ε := by rw [hδ]; field_simp; try ring
    have hsF : |s * F p0| ≤ 2 * ε := by
      have hFp : |F p0| ≤ 2 * ε := hFa'
      rw [abs_mul]; rcases hs with rfl | rfl <;> simpa using hFp
    refine ⟨?_, fun θ₁ θ₂ h1 h2 hz1 hz2 => ?_⟩
    · have hcont : Continuous fun z => s * F z := continuous_const.mul (hFc y)
      have hiv := intermediate_value_Icc (f := fun z => s * F z)
        (show p0 - δ ≤ p0 + δ by linarith) hcont.continuousOn
      have h0m : (0 : ℝ) ∈ Icc (s * F (p0 - δ)) (s * F (p0 + δ)) := by
        have := abs_le.1 hsF
        constructor <;> nlinarith
      obtain ⟨θ, hθ, hθ0⟩ := hiv h0m
      refine ⟨θ, hθ, ?_⟩
      have : s * F θ = 0 := hθ0
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hs0
      · exact h
    · have hm1 : θ₁ ∈ Icc (p0 - ρ) (p0 + ρ) :=
        ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
      have hm2 : θ₂ ∈ Icc (p0 - ρ) (p0 + ρ) :=
        ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
      have hz1' : F θ₁ = 0 := hz1
      have hz2' : F θ₂ = 0 := hz2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hmono θ₁ hm1 θ₂ hm2 hlt.le
        rw [hz1', hz2', mul_zero, sub_zero] at this
        nlinarith
      · have := hmono θ₂ hm2 θ₁ hm1 hlt.le
        rw [hz1', hz2', mul_zero, sub_zero] at this
        nlinarith
  -- (5) the root function
  set ϑ : ℝ → ℝ := rootIn (fun y z => S.rayY (c z) - y) (fun y => ϑn (min y Yn)) ρ with hϑdef
  have hϑs : ∀ y ∈ Icc yG0 Y, S.rayY (c (ϑ y)) - y = 0 ∧ |ϑ y - ϑn (min y Yn)| ≤ 12 * ε / c0 ∧
      ∀ θ, |θ - ϑn (min y Yn)| ≤ ρ → S.rayY (c θ) - y = 0 → θ = ϑ y := by
    intro y hy
    obtain ⟨⟨θ0, hθ0, hz0⟩, huniq⟩ := hroot y hy
    have hex : ∃ θ ∈ Icc (ϑn (min y Yn) - ρ) (ϑn (min y Yn) + ρ), S.rayY (c θ) - y = 0 :=
      ⟨θ0, ⟨by linarith [hθ0.1], by linarith [hθ0.2]⟩, hz0⟩
    obtain ⟨hmem, hz⟩ := rootIn_spec (F := fun y z => S.rayY (c z) - y) (θa := fun y => ϑn (min y Yn)) hex
    have hmem' : |ϑ y - ϑn (min y Yn)| ≤ ρ := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have h0' : |θ0 - ϑn (min y Yn)| ≤ ρ := abs_le.2 ⟨by linarith [hθ0.1], by linarith [hθ0.2]⟩
    have he := huniq θ0 (ϑ y) h0' hmem' hz0 hz
    refine ⟨hz, ?_, fun θ hθ hzθ => huniq θ (ϑ y) hθ hmem' hzθ hz⟩
    rw [← he]; exact abs_le.2 ⟨by linarith [hθ0.1], by linarith [hθ0.2]⟩
  have hnear : ∀ y ∈ Icc yG0 Y, |ϑ y - ϑn (min y Yn)| ≤ ρ := fun y hy => (hϑs y hy).2.1.trans (by linarith)
  have hslopes : ∀ y ∈ Icc yG0 Y, S.rayY (deriv c (ϑ y)) ≠ 0 := by
    intro y hy h
    obtain ⟨s, -, hsl⟩ := hslope y hy
    have := hsl (ϑ y) (hnear y hy)
    rw [h, mul_zero] at this; linarith
  -- (6) regularity of the root function (1-D IFT)
  have hG : ContDiff ℝ ∞ (fun q : ℝ × ℝ => S.rayY (c q.2) - q.1) := by
    have e : (fun q : ℝ × ℝ => S.rayY (c q.2) - q.1) = fun q => rayYL S (c q.2) - q.1 := by
      funext q; rw [rayYL_apply]
    rw [e]
    exact ((rayYL S).contDiff.comp (hc.comp contDiff_snd)).sub contDiff_fst
  have hϑC : ContDiffOn ℝ ∞ ϑ (Icc yG0 Y) := by
    intro y0 hy0
    have hpz : pz (fun q : ℝ × ℝ => S.rayY (c q.2) - q.1) (y0, ϑ y0) ≠ 0 := by
      have h1 := hasDerivAt_slice (G := fun q : ℝ × ℝ => S.rayY (c q.2) - q.1) (p := y0) (θ := ϑ y0)
        ((hG.contDiffAt).differentiableAt (by simp))
      rw [h1.unique (hFd y0 (ϑ y0))]; exact hslopes y0 hy0
    obtain ⟨φ, hφ, hφ0, hφe⟩ := exists_implicit_E (E := ℝ) isOpen_univ hG.contDiffOn (mem_univ _) hpz
    have hφc : ContinuousAt φ y0 := hφ.continuousAt
    have e1 : ∀ᶠ y in 𝓝[Icc yG0 Y] y0, |φ y - φ y0| < ρ / 4 := by
      have := hφc.tendsto.eventually (Metric.ball_mem_nhds (φ y0) (show 0 < ρ / 4 by linarith))
      exact eventually_nhdsWithin_of_eventually_nhds (this.mono fun y hy => by
        rw [Real.dist_eq] at hy; exact hy)
    have e2 : ∀ᶠ y in 𝓝[Icc yG0 Y] y0, |ϑn (min y Yn) - ϑn (min y0 Yn)| < ρ / 4 := by
      have := (hpc y0 hy0).tendsto.eventually
        (Metric.ball_mem_nhds (ϑn (min y0 Yn)) (show 0 < ρ / 4 by linarith))
      exact this.mono fun y hy => by rw [Real.dist_eq] at hy; exact hy
    have e3 : ∀ᶠ y in 𝓝[Icc yG0 Y] y0, S.rayY (c (φ y)) - y = 0 := by
      have := eventually_nhdsWithin_of_eventually_nhds hφe (s := Icc yG0 Y)
      refine this.mono fun y hy => ?_
      simp only at hy; rw [hy]; exact (hϑs y0 hy0).1
    have hev : ϑ =ᶠ[𝓝[Icc yG0 Y] y0] φ := by
      filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with y h1 h2 h3 hy
      have h4 := (hϑs y0 hy0).2.1
      have : |φ y - ϑn (min y Yn)| ≤ ρ := by
        rw [hφ0] at h1
        have := abs_sub_le (φ y) (ϑ y0) (ϑn (min y Yn))
        have := abs_sub_le (ϑ y0) (ϑn (min y0 Yn)) (ϑn (min y Yn))
        rw [abs_sub_comm (ϑn (min y0 Yn)) (ϑn (min y Yn))] at this
        linarith
      exact ((hϑs y hy).2.2 (φ y) this h3).symm
    exact (hφ.contDiffWithinAt).congr_of_eventuallyEq hev (by rw [hφ0])
  -- (7) the ray chart
  have hrY : ∀ y ∈ Icc yG0 Y, S.rayY (c (ϑ y)) = y := fun y hy => by
    have := (hϑs y hy).1; linarith
  have hHl : ContDiff ℝ ∞ (fun z : ℂ => S.rayH z) := by
    have e : (fun z : ℂ => S.rayH z) = fun z => rayHL S z := funext fun z => (rayHL_apply S z).symm
    rw [e]; exact (rayHL S).contDiff
  have hhC : ContDiffOn ℝ ∞ (fun y => S.rayH (c (ϑ y))) (Icc yG0 Y) :=
    hHl.comp_contDiffOn (hc.comp_contDiffOn hϑC)
  have hgraph : ∀ y ∈ Icc yG0 Y, c (ϑ y) = S.rayPt y (S.rayH (c (ϑ y))) := fun y hy => by
    calc c (ϑ y) = S.rayPt (S.rayY (c (ϑ y))) (S.rayH (c (ϑ y))) := (rayPt_rayY_rayH S _).symm
      _ = S.rayPt y (S.rayH (c (ϑ y))) := by rw [hrY y hy]
  have hϑd : DifferentiableOn ℝ ϑ (Icc yG0 Y) := hϑC.differentiableOn (by simp)
  have hhd : DifferentiableOn ℝ (fun y => S.rayH (c (ϑ y))) (Icc yG0 Y) := hhC.differentiableOn (by simp)
  refine ⟨fun y => S.rayH (c (ϑ y)), ϑ, ⟨hhC.of_le (by simp), hϑC.of_le (by simp), ?_, ?_, hgraph⟩,
    fun y hy => (hϑs y hy).2.1⟩
  · intro a ha b hb hab
    rw [← hrY a ha, ← hrY b hb, hab]
  · intro y hy h0
    obtain ⟨h1, -, -⟩ := ray_vec S hY hhd hϑd hgraph hy (hcd (ϑ y)).hasDerivAt
    rw [h0, zero_mul] at h1; exact zero_ne_one h1

end window

/-! ### (i) GS-4 tip-chart closeness (from `chart_near` + `tipChart_unique`) -/

section tipclose

/-- **Tip-chart closeness (GS-4, quantitative).** If `(us, θs)` is a (GS) chart of `c`, every (GS) chart `(uₙ, θₙ)`
of a curve `ε`-close to `c` in `C¹` (`ε ≤ ε₁`) has `|θs − θₙ| ≤ 40ε/c₀` on `[−60, 60]` (the constants and the
argument of `U1P.gs_limit_curve`: `chart_near` gives a close chart of `c`, `tipChart_unique` identifies it with
`(us, θs)`). -/
theorem tip_close (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {c0 : ℝ} (hc0 : 0 < c0)
    (hlow : ∀ θ, c0 ≤ ‖deriv c θ‖) {θtip : ℝ} {us θs : ℝ → ℝ} (hGSc : GSOf S c θtip (1 / 2) 1 us θs) :
    ∃ ε1 > 0, ∀ ε, 0 < ε → ε ≤ ε1 → ∀ (cn : ℝ → ℂ) (un θn : ℝ → ℝ), Differentiable ℝ cn →
      (∀ θ, ‖cn θ - c θ‖ ≤ ε ∧ ‖deriv cn θ - deriv c θ‖ ≤ ε) → GSOf S cn θtip (1 / 2) 1 un θn →
      ∀ x ∈ Icc (-XS) XS, |θs x - θn x| ≤ 40 * ε / c0 := by
  obtain ⟨hchs, h0s, hkus, -⟩ := hGSc
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by norm_num [XS], by norm_num [XS]⟩
  have htip : (c θtip).im = 0 := by
    rw [← h0s, hchs.graph 0 h0I]
    simp [Shrinker.Psi, S.Γ_zero_im]
  set Ic : Set ℝ := Icc (-XS) XS with hIc
  have hdc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((NormalChart.contDiff_k S).continuous.continuousOn (s := Ic))
  have hKb' : ∀ x ∈ Ic, |S.k x| ≤ Kb := fun x hx => by simpa [Real.norm_eq_abs] using hKb x hx
  set R : ℝ := 300 / c0 + 1 with hR
  set J : Set ℝ := Icc (θtip - R) (θtip + R) with hJ
  have hR0 : 0 < R := by positivity
  have hθJ : θtip ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn ((continuous_norm.comp hdc).continuousOn (s := J))
  have hC1' : ∀ θ ∈ J, ‖deriv c θ‖ ≤ C1 := fun θ hθ => by simpa using hC1 θ hθ
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1' θtip hθJ)
  have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb' 0 h0I)
  obtain ⟨δ0, hδ0, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hdc.continuousOn (s := J)) (c0 / 40) (by positivity)
  set ρ : ℝ := min (δ0 / 2) 1 with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have huc' : ∀ a ∈ J, ∀ b ∈ J, |a - b| ≤ ρ → ‖deriv c a - deriv c b‖ ≤ c0 / 40 := fun a ha b hb hab => by
    have h := huc a ha b hb (by rw [Real.dist_eq]; linarith [min_le_left (δ0 / 2) 1])
    rw [dist_eq_norm] at h; exact h.le
  set A : ℝ := (C1 + 1) * (40 / c0) + 1 with hA
  have hA0 : 0 < A := by positivity
  set ε0 : ℝ := min (c0 / 40) (min (c0 * ρ / 160) (1 / (4 * (Kb + 1) * A))) with hε0
  have hε0p : 0 < ε0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hadm : ∀ ε, 0 < ε → ε ≤ ε0 → ε ≤ c0 / 40 ∧ 40 * ε / c0 ≤ ρ / 4 ∧
      Kb * (C1 * (40 * ε / c0) + ε) ≤ 1 / 4 := by
    intro ε hε hεle
    have e1 : ε ≤ c0 / 40 := hεle.trans (min_le_left _ _)
    have e2 : ε ≤ c0 * ρ / 160 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have e3 : ε ≤ 1 / (4 * (Kb + 1) * A) := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨e1, ?_, ?_⟩
    · rw [div_le_iff₀ hc0]; nlinarith
    · have h1 : C1 * (40 * ε / c0) + ε ≤ A * ε := by
        have : C1 * (40 * ε / c0) = C1 * (40 / c0) * ε := by ring
        rw [this, hA]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 40 / c0 by positivity) hε.le]
      have h2 : (Kb + 1) * (A * ε) ≤ 1 / 4 := by
        rw [le_div_iff₀ (by positivity)] at e3; nlinarith
      calc Kb * (C1 * (40 * ε / c0) + ε) ≤ (Kb + 1) * (A * ε) :=
            mul_le_mul (by linarith) h1 (by positivity) (by linarith)
        _ ≤ 1 / 4 := h2
  refine ⟨ε0, hε0p, fun ε hε hεle cn un θn hcn hcl hGSn x hx => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hadm ε hε hεle
  obtain ⟨h1, h2, h3, h4⟩ := hGSn
  obtain ⟨u', θ', hch', h0', -, hb⟩ :=
    chart_near S hc htip hc0 hlow hKb' hρ0 hρ1 hC1' huc' hε e1 e2 e3 hcn hcl h1 h2 h3 h4
  obtain ⟨eθ, -⟩ := tipChart_unique S c XS us θs u' θ' hchs hch' (h0s.trans h0'.symm)
    (fun z hz => (hkus z hz).trans_lt (by norm_num)) x hx
  rw [eθ]; exact (hb x hx).1

end tipclose

/-! ### (iii)–(iv) The ray-chart limit for one limit curve -/

section limit

/-- **The ray-chart limit with a moving top, one limit curve (layer A2).** `c` is a `C^∞`, `2π`-periodic regular
curve with a (GS) chart `(us, θs)`; curves `cₙ → c` in `C¹` uniformly carry (GS) charts `(uₙ, θₙ)` and linked ray
charts `(hₙ, ϑₙ)` on `[14, Yₙ]` with `|fₙ| ≤ ½`, and `Yₙ → Y ≥ 700`. Then `c` has a ray chart on `[14, Y]` with
`|f| ≤ ½`, linked (`link`, `dir`) to the **given** tip chart `(us, θs)`.
Premises: `hN` — shrinker numerics (`k(0) ≥ 3/2`, `‖S₁(0)‖ ≤ 3`, for the arm bound `rayY ≤ 184` on the tip arc);
the rest are hypotheses on the curves (supplied by the flow and the members in `ray_limit_frame`). No hypothesis
concerns a ray chart of `c`. -/
theorem ray_limit_curve (S : Shrinker) (hN : Hairclip.Num.TipS S) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) (hreg : ∀ θ, deriv c θ ≠ 0) {θtip : ℝ}
    {us θs : ℝ → ℝ} (hGSc : GSOf S c θtip (1 / 2) 1 us θs) {cs : ℕ → ℝ → ℂ}
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, Differentiable ℝ (cs n) ∧
      ∀ θ, ‖cs n θ - c θ‖ ≤ ε ∧ ‖deriv (cs n) θ - deriv c θ‖ ≤ ε)
    {Ys : ℕ → ℝ} {Y : ℝ} (hYs : Tendsto Ys atTop (𝓝 Y)) (hY : 700 ≤ Y)
    {un θn hn ϑn : ℕ → ℝ → ℝ}
    (hGS : ∀ n, GSOf S (cs n) θtip (1 / 2) 1 (un n) (θn n))
    (hG : ∀ n, IsCharts S (cs n) θtip (Ys n) (un n) (θn n) (hn n) (ϑn n))
    (hf : ∀ n, ∀ y ∈ Icc yG0 (Ys n), |slopeOf (Ys n) (hn n) y| ≤ 1 / 2) :
    ∃ h ϑ : ℝ → ℝ, IsCharts S c θtip Y us θs h ϑ ∧ ∀ y ∈ Icc yG0 Y, |slopeOf Y h y| ≤ 1 / 2 := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have hY14 : yG0 < Y := by unfold yG0; linarith
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hdc : Continuous (deriv c) := hc.continuous_deriv (by simp)
  obtain ⟨c0, hc0, hlow⟩ := exists_lower_bound_deriv hc hper hreg
  obtain ⟨C1, hC1⟩ := periodic_bound_deriv hc hper
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC1p : 0 < C1 + 1 := by linarith
  obtain ⟨ρ0, hρ0, huc0⟩ := periodic_uc_deriv hc hper (c0 / 12) (by positivity)
  have hρp : 0 < min ρ0 1 := lt_min hρ0 one_pos
  have huc : ∀ a b : ℝ, |a - b| ≤ min ρ0 1 → ‖deriv c a - deriv c b‖ ≤ c0 / 12 :=
    fun a b hab => huc0 a b (hab.trans (min_le_left _ _))
  obtain ⟨ε1, hε1, htc⟩ := tip_close S hc hc0 hlow hGSc
  obtain ⟨hchs, h0s, hkus, hdus⟩ := hGSc
  -- the tip arc `θs([0, 60])`
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by linarith, hXS.le⟩
  have hXI : XS ∈ Icc (-XS) XS := ⟨by linarith, le_rfl⟩
  have hθsc : ContinuousOn θs (Icc 0 XS) := hchs.θ_contDiffOn.continuousOn.mono hsub
  have hgap : θs XS - θs 0 ≠ 0 := sub_ne_zero.2 fun e => by
    have := hchs.θ_injOn hXI h0I e; linarith
  have hgap' : 0 < |θs XS - θs 0| := abs_pos.2 hgap
  have harmA : ∀ x ∈ Icc (0 : ℝ) XS, θs x ∈ Icc (θs 0 ⊓ θs XS) (θs 0 ⊔ θs XS) := by
    intro x hx
    rcases hθsc.strictMonoOn_of_injOn_Icc' hXS.le (hchs.θ_injOn.mono hsub) with hmo | han
    · have a1 := hmo.monotoneOn ⟨le_rfl, hXS.le⟩ hx hx.1
      have a2 := hmo.monotoneOn hx ⟨hXS.le, le_rfl⟩ hx.2
      exact ⟨inf_le_left.trans a1, a2.trans le_sup_right⟩
    · have a1 := han.antitoneOn ⟨le_rfl, hXS.le⟩ hx hx.1
      have a2 := han.antitoneOn hx ⟨hXS.le, le_rfl⟩ hx.2
      exact ⟨inf_le_right.trans a2, a1.trans le_sup_left⟩
  have hIVT : ∀ a ∈ Icc (θs 0 ⊓ θs XS) (θs 0 ⊔ θs XS), ∃ x ∈ Icc (0 : ℝ) XS, θs x = a := by
    intro a ha
    have hc' : ContinuousOn θs (uIcc 0 XS) := by rw [uIcc_of_le hXS.le]; exact hθsc
    obtain ⟨x, hx, hxa⟩ := intermediate_value_uIcc hc' (show a ∈ uIcc (θs 0) (θs XS) from ha)
    exact ⟨x, by rwa [uIcc_of_le hXS.le] at hx, hxa⟩
  have harm : ∀ Y1 : ℝ, 4 + 3 * XS < Y1 → ∀ x ∈ Icc (0 : ℝ) XS, S.rayY (c (θs x)) < Y1 := fun Y1 hY1 =>
    arm_rayY_lt S hXS hchs ((hkus 0 h0I).trans_lt (by norm_num)) (tipS_k0 hN)
      (fun x hx => (hdus x hx).trans (by norm_num)) (tipS_D hN) hY1
  -- `rayY ∘ c < Y` on the `d`-thickening of the tip arc
  have hthick : ∀ d : ℝ, 0 ≤ d → C1 * d + 4 + 3 * XS < Y →
      ∀ θ ∈ Icc (θs 0 ⊓ θs XS - d) (θs 0 ⊔ θs XS + d), S.rayY (c θ) < Y := by
    intro d hd hdY θ hθ
    have hmM : θs 0 ⊓ θs XS ≤ θs 0 ⊔ θs XS := inf_le_sup
    have ha : max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS)) ∈ Icc (θs 0 ⊓ θs XS) (θs 0 ⊔ θs XS) :=
      ⟨le_max_left _ _, max_le hmM (min_le_right _ _)⟩
    have hda : |θ - max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS))| ≤ d := by
      have h1 : max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS)) ≤ θ + d :=
        max_le (by linarith [hθ.1]) ((min_le_left _ _).trans (by linarith))
      have h2 : θ - d ≤ max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS)) :=
        le_max_of_le_right (le_min (by linarith) (by linarith [hθ.2]))
      rw [abs_le]; constructor <;> linarith
    obtain ⟨x, hx, hxa⟩ := hIVT _ ha
    have h1 := harm (Y - C1 * d) (by linarith) x hx
    rw [hxa] at h1
    have h2 : ‖c θ - c (max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS)))‖ ≤
        C1 * ‖θ - max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS))‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hcd z) (fun z _ => hC1 z) (mem_univ _)
        (mem_univ _)
    rw [Real.norm_eq_abs] at h2
    have h3 : S.rayY (c θ) - S.rayY (c (max (θs 0 ⊓ θs XS) (min θ (θs 0 ⊔ θs XS)))) ≤ C1 * d := by
      rw [← rayY_sub']
      exact (rayY_le_norm S _).trans (h2.trans (mul_le_mul_of_nonneg_left hda hC10))
    linarith
  -- admissible accuracies
  set ε0 : ℝ := min ε1 (min (c0 / 12) (min (c0 * min ρ0 1 / 48) (min 1 (min (c0 * |θs XS - θs 0| / 160)
    (c0 / (52 * (C1 + 1))))))) with hε0
  have hε0p : 0 < ε0 := lt_min hε1 (lt_min (by positivity) (lt_min (by positivity)
    (lt_min one_pos (lt_min (by positivity) (by positivity)))))
  have hadm : ∀ ε, 0 < ε → ε ≤ ε0 → ε ≤ ε1 ∧ ε ≤ c0 / 12 ∧ 12 * ε / c0 ≤ min ρ0 1 / 4 ∧ ε ≤ 1 ∧
      80 * ε / c0 ≤ |θs XS - θs 0| / 2 ∧ 52 * ε / c0 * (C1 + 1) ≤ 1 := by
    intro ε hε hle
    have a1 : ε ≤ ε1 := hle.trans (min_le_left _ _)
    have r1 := hle.trans (min_le_right _ _)
    have a2 : ε ≤ c0 / 12 := r1.trans (min_le_left _ _)
    have r2 := r1.trans (min_le_right _ _)
    have a3 : ε ≤ c0 * min ρ0 1 / 48 := r2.trans (min_le_left _ _)
    have r3 := r2.trans (min_le_right _ _)
    have a4 : ε ≤ 1 := r3.trans (min_le_left _ _)
    have r4 := r3.trans (min_le_right _ _)
    have a5 : ε ≤ c0 * |θs XS - θs 0| / 160 := r4.trans (min_le_left _ _)
    have a6 : ε ≤ c0 / (52 * (C1 + 1)) := r4.trans (min_le_right _ _)
    refine ⟨a1, a2, ?_, a4, ?_, ?_⟩
    · rw [div_le_iff₀ hc0]; nlinarith
    · rw [div_le_iff₀ hc0]; nlinarith
    · rw [le_div_iff₀ (by positivity)] at a6
      rw [div_mul_eq_mul_div, div_le_one hc0]; nlinarith
  have hevn : ∀ ε > 0, ∀ᶠ n in atTop, (Differentiable ℝ (cs n) ∧
      ∀ θ, ‖cs n θ - c θ‖ ≤ ε ∧ ‖deriv (cs n) θ - deriv c θ‖ ≤ ε) ∧ |Ys n - Y| ≤ ε := by
    intro ε hε
    filter_upwards [hconv ε hε, hYs.eventually (Metric.closedBall_mem_nhds Y hε)] with n h1 h2
    exact ⟨h1, by rw [← Real.dist_eq]; exact h2⟩
  -- one admissible member: the window chart, its closeness, its direction, its base near the tip arc
  have hpack : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ n, ((Differentiable ℝ (cs n) ∧
      ∀ θ, ‖cs n θ - c θ‖ ≤ ε ∧ ‖deriv (cs n) θ - deriv c θ‖ ≤ ε) ∧ |Ys n - Y| ≤ ε) →
      ∃ h ϑ : ℝ → ℝ, IsRayChart S c yG0 Y h ϑ ∧
        (∀ y ∈ Icc yG0 Y, |ϑ y - ϑn n (min y (Ys n))| ≤ 12 * ε / c0) ∧
        0 < (ϑ Y - ϑ yG0) * (θs XS - θs 0) ∧
        ϑ yG0 ∈ Icc (θs 0 ⊓ θs XS - 52 * ε / c0) (θs 0 ⊔ θs XS + 52 * ε / c0) := by
    intro ε hε hεle n hadmn
    obtain ⟨⟨hcn, hcl⟩, hYY⟩ := hadmn
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hadm ε hε hεle
    have hYn : yG0 < Ys n := by have := abs_le.1 hYY; unfold yG0; linarith
    have hYn' : Y - 1 ≤ Ys n := by have := abs_le.1 hYY; linarith
    have hr := (hG n).ray
    obtain ⟨h, ϑ, hrc, hcls⟩ := ray_near S hc hc0 hlow hρp huc hε a2 a3 hYn hY14 hYY hcn hcl hr (hf n)
    have hθcl := htc ε hε a1 (cs n) (un n) (θn n) hcn hcl (hGS n)
    refine ⟨h, ϑ, hrc, hcls, ?_, ?_⟩
    · -- direction
      have hb : min Y (Ys n) ∈ Icc yG0 (Ys n) := ⟨le_min hY14.le hYn.le, min_le_right _ _⟩
      have hbY : Y - 1 ≤ min Y (Ys n) := le_min (by linarith) hYn'
      have h14 : yG0 ∈ Icc yG0 (Ys n) := ⟨le_rfl, hYn.le⟩
      have c1 := hcls yG0 ⟨le_rfl, hY14.le⟩
      have c2 := hcls Y ⟨hY14.le, le_rfl⟩
      rw [min_eq_left hYn.le] at c1
      have hLip : ∀ a b : ℝ, ‖cs n a - cs n b‖ ≤ (C1 + 1) * |a - b| := by
        intro a b
        have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hcn z)
          (fun z _ => show ‖deriv (cs n) z‖ ≤ C1 + 1 by
            have h1 := (hcl z).2
            have h2 := norm_le_insert' (deriv (cs n) z) (deriv c z)
            linarith [hC1 z]) (mem_univ b) (mem_univ a)
        rwa [Real.norm_eq_abs] at this
      have hD : min Y (Ys n) - yG0 ≤ (C1 + 1) * |ϑn n (min Y (Ys n)) - ϑn n yG0| := by
        have e1 := rayY_eq_of_ray hr _ hb
        have e2 := rayY_eq_of_ray hr _ h14
        have := (abs_rayY_le S (cs n (ϑn n (min Y (Ys n))) - cs n (ϑn n yG0))).trans (hLip _ _)
        rw [rayY_sub', e1, e2, abs_of_nonneg (by linarith [hb.1])] at this
        exact this
      have hδ1 : 12 * ε / c0 * (C1 + 1) ≤ 1 := by
        have e : 12 * ε / c0 * (C1 + 1) = 12 / 52 * (52 * ε / c0 * (C1 + 1)) := by ring
        rw [e]; linarith
      have hDbig : 2 * (12 * ε / c0) < |ϑn n (min Y (Ys n)) - ϑn n yG0| := by
        by_contra hcon
        push Not at hcon
        have : (C1 + 1) * |ϑn n (min Y (Ys n)) - ϑn n yG0| ≤ (C1 + 1) * (2 * (12 * ε / c0)) :=
          mul_le_mul_of_nonneg_left hcon hC1p.le
        have hY' : (700 : ℝ) - 1 - 14 ≤ min Y (Ys n) - yG0 := by unfold yG0; linarith
        nlinarith
      have hδ0 : 0 < 12 * ε / c0 := by positivity
      have hprod : 0 < (ϑ Y - ϑ yG0) * (ϑn n (min Y (Ys n)) - ϑn n yG0) := by
        have e1 := abs_le.1 c1
        have e2 := abs_le.1 c2
        rcases lt_or_gt_of_ne (show ϑn n (min Y (Ys n)) - ϑn n yG0 ≠ 0 from fun h0 => by
          rw [h0, abs_zero] at hDbig; linarith) with hneg | hpos
        · rw [abs_of_neg hneg] at hDbig
          exact mul_pos_of_neg_of_neg (by linarith) hneg
        · rw [abs_of_pos hpos] at hDbig
          exact mul_pos (by linarith) hpos
      have hYnI : Ys n ∈ Icc yG0 (Ys n) := ⟨hYn.le, le_rfl⟩
      have hp2 : 0 < (ϑn n (min Y (Ys n)) - ϑn n yG0) * (ϑn n (Ys n) - ϑn n yG0) := by
        have hb14 : yG0 < min Y (Ys n) := lt_min hY14 hYn
        rcases hr.ϑ_contDiffOn.continuousOn.strictMonoOn_of_injOn_Icc' hYn.le hr.ϑ_injOn with hmo | han
        · have q1 := hmo h14 hb hb14
          have q2 := hmo h14 hYnI hYn
          exact mul_pos (by linarith) (by linarith)
        · have q1 := han h14 hb hb14
          have q2 := han h14 hYnI hYn
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hθnne : θn n XS - θn n 0 ≠ 0 := sub_ne_zero.2 fun e => by
        have := (hGS n).1.θ_injOn hXI h0I e; linarith
      have hϑnne : ϑn n (Ys n) - ϑn n yG0 ≠ 0 := sub_ne_zero.2 fun e => by
        have := hr.ϑ_injOn hYnI h14 e; linarith
      have hp3 : 0 < (ϑn n (Ys n) - ϑn n yG0) * (θn n XS - θn n 0) := by
        have hd := (hG n).dir
        rcases lt_or_eq_of_le hd with h' | h'
        · rw [mul_comm]; exact h'
        · exact absurd h'.symm (mul_ne_zero hθnne hϑnne)
      have hp4 : 0 < (θn n XS - θn n 0) * (θs XS - θs 0) := by
        have e0 := abs_le.1 (hθcl 0 h0I)
        have eX := abs_le.1 (hθcl XS hXI)
        have h80 : 40 * ε / c0 + 40 * ε / c0 = 80 * ε / c0 := by ring
        rcases lt_or_gt_of_ne hgap with hneg | hpos
        · rw [abs_of_neg hneg] at a5
          exact mul_pos_of_neg_of_neg (by linarith) hneg
        · rw [abs_of_pos hpos] at a5
          exact mul_pos (by linarith) hpos
      exact mul_pos_trans' (mul_pos_trans' (mul_pos_trans' hprod hp2) hp3) hp4
    · -- the base point is near the tip arc
      obtain ⟨x0, hx0, e0⟩ := (hG n).link
      have h1 := hcls yG0 ⟨le_rfl, hY14.le⟩
      rw [min_eq_left hYn.le, e0] at h1
      have h2 := abs_le.1 (hθcl x0 (hsub hx0))
      have h1' := abs_le.1 h1
      have h3 := harmA x0 hx0
      have hδ : 12 * ε / c0 + 40 * ε / c0 = 52 * ε / c0 := by ring
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  -- the reference chart
  obtain ⟨N0, hN0⟩ := (hevn ε0 hε0p).exists
  obtain ⟨H, Θ, hrs, -, hdirs, hbase0⟩ := hpack ε0 hε0p le_rfl N0 hN0
  have hdirOf : ∀ (ϑ' h' : ℝ → ℝ), IsRayChart S c yG0 Y h' ϑ' → 0 < (ϑ' Y - ϑ' yG0) * (θs XS - θs 0) →
      (0 < θs XS - θs 0 → MonotoneOn ϑ' (Icc yG0 Y)) ∧ (θs XS - θs 0 < 0 → AntitoneOn ϑ' (Icc yG0 Y)) := by
    intro ϑ' h' hr' hd'
    have hc' := hr'.ϑ_contDiffOn.continuousOn
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩
    · have : ϑ' yG0 ≤ ϑ' Y := by nlinarith
      exact (hc'.strictMonoOn_of_injOn_Icc hY14.le this hr'.ϑ_injOn).monotoneOn
    · have : ϑ' Y ≤ ϑ' yG0 := by nlinarith
      exact (hc'.strictAntiOn_of_injOn_Icc hY14.le this hr'.ϑ_injOn).antitoneOn
  have hd0 : C1 * (52 * ε0 / c0) + 4 + 3 * XS < Y := by
    have := (hadm ε0 hε0p le_rfl).2.2.2.2.2
    have h52 : 0 ≤ 52 * ε0 / c0 := by positivity
    norm_num [XS]; nlinarith
  -- every admissible window chart is the reference chart
  have hsame : ∀ ε, 0 < ε → ε ≤ ε0 → ∀ n, ((Differentiable ℝ (cs n) ∧
      ∀ θ, ‖cs n θ - c θ‖ ≤ ε ∧ ‖deriv (cs n) θ - deriv c θ‖ ≤ ε) ∧ |Ys n - Y| ≤ ε) →
      (∀ y ∈ Icc yG0 Y, |Θ y - ϑn n (min y (Ys n))| ≤ 12 * ε / c0) ∧
        Θ yG0 ∈ Icc (θs 0 ⊓ θs XS - 52 * ε / c0) (θs 0 ⊔ θs XS + 52 * ε / c0) := by
    intro ε hε hεle n hadmn
    obtain ⟨h', ϑ', hr', hcl', hd', hb'⟩ := hpack ε hε hεle n hadmn
    have hd52 : 52 * ε / c0 ≤ 52 * ε0 / c0 := div_le_div_of_nonneg_right (by linarith) hc0.le
    have heq : ∀ y ∈ Icc yG0 Y, ϑ' y = Θ y := by
      refine sec_unique (g := fun z => S.rayY (c z)) hY14.le hr'.ϑ_contDiffOn.continuousOn
        hrs.ϑ_contDiffOn.continuousOn ?_ (rayY_eq_of_ray hr') (rayY_eq_of_ray hrs) ?_
      · rcases lt_or_gt_of_ne hgap with hneg | hpos
        · exact Or.inr ⟨(hdirOf _ _ hr' hd').2 hneg, (hdirOf _ _ hrs hdirs).2 hneg⟩
        · exact Or.inl ⟨(hdirOf _ _ hr' hd').1 hpos, (hdirOf _ _ hrs hdirs).1 hpos⟩
      · intro θ hθ
        refine hthick (52 * ε0 / c0) (by positivity) hd0 θ ?_
        have hJ1 : ϑ' yG0 ∈ Icc (θs 0 ⊓ θs XS - 52 * ε0 / c0) (θs 0 ⊔ θs XS + 52 * ε0 / c0) :=
          ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
        exact uIcc_subset_Icc hJ1 hbase0 hθ
    refine ⟨fun y hy => by rw [← heq y hy]; exact hcl' y hy, ?_⟩
    rw [← heq yG0 ⟨le_rfl, hY14.le⟩]; exact hb'
  -- `link`: the base point lies on the tip arc (closedness)
  have hbase : Θ yG0 ∈ Icc (θs 0 ⊓ θs XS) (θs 0 ⊔ θs XS) := by
    have key : ∀ η > 0, Θ yG0 ∈ Icc (θs 0 ⊓ θs XS - η) (θs 0 ⊔ θs XS + η) := by
      intro η hη
      have hε : 0 < min ε0 (c0 * η / 52) := lt_min hε0p (by positivity)
      have hεη : 52 * min ε0 (c0 * η / 52) / c0 ≤ η := by
        rw [div_le_iff₀ hc0]; have := min_le_right ε0 (c0 * η / 52); nlinarith
      obtain ⟨n, hn'⟩ := (hevn _ hε).exists
      have := (hsame _ hε (min_le_left _ _) n hn').2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    exact ⟨le_of_forall_pos_le_add fun η hη => by linarith [(key η hη).1],
      le_of_forall_pos_le_add fun η hη => by linarith [(key η hη).2]⟩
  obtain ⟨x0, hx0, hx0e⟩ := hIVT _ hbase
  -- convergence of the chart parameters below the top
  have hϑlim : ∀ y ∈ Ico yG0 Y, Tendsto (fun n => ϑn n y) atTop (𝓝 (Θ y)) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro η hη
    have hε : 0 < min ε0 (c0 * η / 24) := lt_min hε0p (by positivity)
    have hεη : 12 * min ε0 (c0 * η / 24) / c0 < η := by
      rw [div_lt_iff₀ hc0]; have := min_le_right ε0 (c0 * η / 24)
      have : 0 < c0 * η := by positivity
      nlinarith
    filter_upwards [hevn _ hε, hYs.eventually (Ioi_mem_nhds hy.2)] with n hn' hyn
    have h1 := (hsame _ hε (min_le_left _ _) n hn').1 y ⟨hy.1, hy.2.le⟩
    rw [min_eq_left (le_of_lt hyn)] at h1
    rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt h1 hεη
  have hdlim : ∀ y ∈ Ico yG0 Y, Tendsto (fun n => deriv (cs n) (ϑn n y)) atTop (𝓝 (deriv c (Θ y))) := by
    intro y hy
    have h1 : Tendsto (fun n => deriv c (ϑn n y)) atTop (𝓝 (deriv c (Θ y))) :=
      (hdc.tendsto _).comp (hϑlim y hy)
    have h2 : Tendsto (fun n => deriv (cs n) (ϑn n y) - deriv c (ϑn n y)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hconv (η / 2) (by positivity)] with n hn'
      rw [dist_zero_right]; exact lt_of_le_of_lt (hn'.2 _).2 (by linarith)
    simpa using h2.add h1
  -- the slope bound below the top, as a limit
  have hΘd : DifferentiableOn ℝ Θ (Icc yG0 Y) := hrs.ϑ_contDiffOn.differentiableOn one_ne_zero
  have hHd : DifferentiableOn ℝ H (Icc yG0 Y) := hrs.h_contDiffOn.differentiableOn one_ne_zero
  have hslIco : ∀ y ∈ Ico yG0 Y, |derivWithin H (Icc yG0 Y) y| ≤ 1 / 2 := by
    intro y hy
    have hyI : y ∈ Icc yG0 Y := ⟨hy.1, hy.2.le⟩
    obtain ⟨e1, e2, -⟩ := ray_vec S hY14 hHd hΘd hrs.graph hyI (hcd (Θ y)).hasDerivAt
    have hR : S.rayY (deriv c (Θ y)) ≠ 0 := fun h0 => by rw [h0, mul_zero] at e1; exact zero_ne_one e1
    have hform : derivWithin H (Icc yG0 Y) y = S.rayH (deriv c (Θ y)) / S.rayY (deriv c (Θ y)) := by
      rw [eq_div_iff hR, ← e2]; linear_combination (S.rayH (deriv c (Θ y))) * e1
    have hlim : Tendsto (fun n => S.rayH (deriv (cs n) (ϑn n y)) / S.rayY (deriv (cs n) (ϑn n y))) atTop
        (𝓝 (derivWithin H (Icc yG0 Y) y)) := by
      rw [hform]
      have hl := hdlim y hy
      have hY' : Tendsto (fun n => S.rayY (deriv (cs n) (ϑn n y))) atTop (𝓝 (S.rayY (deriv c (Θ y)))) := by
        have := ((rayYL S).continuous.tendsto _).comp hl
        simpa [Function.comp_def, rayYL_apply] using this
      have hH' : Tendsto (fun n => S.rayH (deriv (cs n) (ϑn n y))) atTop (𝓝 (S.rayH (deriv c (Θ y)))) := by
        have := ((rayHL S).continuous.tendsto _).comp hl
        simpa [Function.comp_def, rayHL_apply] using this
      exact hH'.div hY' hR
    have hev : ∀ᶠ n in atTop,
        |S.rayH (deriv (cs n) (ϑn n y)) / S.rayY (deriv (cs n) (ϑn n y))| ≤ 1 / 2 := by
      filter_upwards [hconv 1 one_pos, hYs.eventually (Ioi_mem_nhds hy.2)] with n hn' hyn
      have hyn' : y ∈ Icc yG0 (Ys n) := ⟨hy.1, le_of_lt hyn⟩
      have hrn := (hG n).ray
      obtain ⟨f1, f2, -⟩ := ray_vec S (lt_of_le_of_lt hy.1 hyn)
        (hrn.h_contDiffOn.differentiableOn one_ne_zero) (hrn.ϑ_contDiffOn.differentiableOn one_ne_zero)
        hrn.graph hyn' (hn'.1 (ϑn n y)).hasDerivAt
      have hRn : S.rayY (deriv (cs n) (ϑn n y)) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at f1; exact zero_ne_one f1
      have e : derivWithin (hn n) (Icc yG0 (Ys n)) y =
          S.rayH (deriv (cs n) (ϑn n y)) / S.rayY (deriv (cs n) (ϑn n y)) := by
        rw [eq_div_iff hRn, ← f2]; linear_combination (S.rayH (deriv (cs n) (ϑn n y))) * f1
      rw [← e]; exact hf n y hyn'
    exact le_of_tendsto ((continuous_abs.tendsto _).comp hlim) hev
  -- the slope bound at the moving top, by continuity of `f` on the closed interval
  have hslope : ∀ y ∈ Icc yG0 Y, |slopeOf Y H y| ≤ 1 / 2 := by
    intro y hy
    show |derivWithin H (Icc yG0 Y) y| ≤ 1 / 2
    rcases hy.2.lt_or_eq with hlt | heq
    · exact hslIco y ⟨hy.1, hlt⟩
    · rw [heq]
      have hcd' : ContinuousOn (derivWithin H (Icc yG0 Y)) (Icc yG0 Y) :=
        hrs.h_contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hY14) le_rfl
      have hcl : Y ∈ closure (Ico yG0 Y) := by rw [closure_Ico hY14.ne]; exact ⟨hY14.le, le_rfl⟩
      exact ContinuousWithinAt.closure_le (f := fun z => |derivWithin H (Icc yG0 Y) z|) (g := fun _ => 1 / 2)
        hcl (continuous_abs.continuousAt.comp_continuousWithinAt
          ((hcd' Y ⟨hY14.le, le_rfl⟩).mono Ico_subset_Icc_self)) continuousWithinAt_const hslIco
  refine ⟨H, Θ, ⟨hchs, h0s, hrs, ⟨x0, hx0, hx0e.symm⟩, ?_⟩, hslope⟩
  rw [mul_comm]; exact hdirs.le

end limit

/-! ### The ray-chart limit for frame points -/

section frame

/-- **The ray-chart limit at a limit frame point (layer A2, frame form).** If `qₙ → q*` with `t* ∈ I`, `λ* ≠ 0`,
`Γ_{q*}` has a (GS) chart `(us, θs)`, and `Γ_{qₙ}` carry (GS) charts with linked ray charts on `[14, Yₙ]`,
`|fₙ| ≤ ½`, `Yₙ → Y ≥ 700`, then `Γ_{q*}` has a ray chart on `[14, Y]`, `|f| ≤ ½`, linked to `(us, θs)`.
Premises: `hγ` — flow `IsCDF` (G6a); `hN` — shrinker numerics; the rest are about the frame sequence (supplied by
the modulation path and the members in `regClosed_bsCanon`). The `C¹` convergence `Γ_{qₙ} → Γ_{q*}` is the argument
of `U1P.gs_limit_frame`. -/
theorem ray_limit_frame (S : Shrinker) (hN : Hairclip.Num.TipS S) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) {q : ℕ → ℝ × ℝ × ℝ} {qs : ℝ × ℝ × ℝ} (hq : Tendsto q atTop (𝓝 qs))
    (hI : qs.1 ∈ I) (hl : qs.2.1 ≠ 0) {us θs : ℝ → ℝ}
    (hGSc : GSOf S (fun θ => frameFam γ (qs, θ)) θtip (1 / 2) 1 us θs)
    {Ys : ℕ → ℝ} {Y : ℝ} (hYs : Tendsto Ys atTop (𝓝 Y)) (hY : 700 ≤ Y)
    {un θn hn ϑn : ℕ → ℝ → ℝ}
    (hGS : ∀ n, GSOf S (fun θ => frameFam γ (q n, θ)) θtip (1 / 2) 1 (un n) (θn n))
    (hG : ∀ n, IsCharts S (fun θ => frameFam γ (q n, θ)) θtip (Ys n) (un n) (θn n) (hn n) (ϑn n))
    (hf : ∀ n, ∀ y ∈ Icc yG0 (Ys n), |slopeOf (Ys n) (hn n) y| ≤ 1 / 2) :
    ∃ h ϑ : ℝ → ℝ, IsCharts S (fun θ => frameFam γ (qs, θ)) θtip Y us θs h ϑ ∧
      ∀ y ∈ Icc yG0 Y, |slopeOf Y h y| ≤ 1 / 2 := by
  obtain ⟨hDo, hDs⟩ := frameFam_smooth hγ
  set D' : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ I ∧ p.2.1 ≠ 0} with hD'
  have hD'o : IsOpen D' :=
    (hγ.isOpen.preimage continuous_fst).inter (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)
  have hsl : ∀ p ∈ D', ContDiff ℝ ∞ (fun θ => frameFam γ (p, θ)) := fun p hp =>
    contDiffOn_univ.1 (hDs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun θ _ => (show (p, θ) ∈ frameDom I
      from hp))
  have hqs : qs ∈ D' := ⟨hI, hl⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD'o qs hqs
  have hcb : closedBall qs (r / 2) ⊆ D' := (closedBall_subset_ball (half_lt_self hr)).trans hrD
  set K : Set ((ℝ × ℝ × ℝ) × ℝ) := closedBall qs (r / 2) ×ˢ Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKD : K ⊆ frameDom I := fun p hp => hcb hp.1
  have huc1 := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous (hDs.continuousOn.mono hKD))
  have huc2 := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous
    ((continuousOn_pzF hDo hDs).mono hKD))
  have hder : ∀ p ∈ D', ∀ θ, deriv (fun θ' => frameFam γ (p, θ')) θ = pzF (frameFam γ) (p, θ) := fun p hp θ =>
    (frameFam_slice_hasDerivAt hγ hp θ).deriv
  refine ray_limit_curve S hN (hsl qs hqs) (frameFam_periodic hγ qs) (fun θ => ?_) hGSc
    (cs := fun n θ => frameFam γ (q n, θ)) (fun ε hε => ?_) hYs hY hGS hG hf
  · -- regularity of the limit curve
    have h1 : HasDerivAt (fun θ' => γ (qs.1, θ')) (deriv (fun θ' => γ (qs.1, θ')) θ) θ :=
      (((hγ.smooth.contDiffAt (hγ.isOpen.prod isOpen_univ |>.mem_nhds ⟨hI, mem_univ _⟩)).comp θ
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun θ' => frameFam γ (qs, θ')) (deriv (fun θ' => γ (qs.1, θ')) θ / (qs.2.1 : ℂ)) θ := by
      have := (h1.sub_const (qs.2.2 : ℂ)).div_const (qs.2.1 : ℂ)
      simpa [frameFam] using this
    rw [h2.deriv]
    exact div_ne_zero (hγ.reg qs.1 hI θ) (by exact_mod_cast hl)
  · obtain ⟨η1, hη1, h1⟩ := huc1 ε hε
    obtain ⟨η2, hη2, h2⟩ := huc2 ε hε
    have hball : ball qs (min (r / 2) (min η1 η2)) ∈ 𝓝 qs := ball_mem_nhds _ (lt_min (by linarith) (lt_min hη1 hη2))
    filter_upwards [hq hball] with n hn
    show Differentiable ℝ (fun θ => frameFam γ (q n, θ)) ∧ ∀ θ, ‖frameFam γ (q n, θ) - frameFam γ (qs, θ)‖ ≤ ε ∧
      ‖deriv (fun θ' => frameFam γ (q n, θ')) θ - deriv (fun θ' => frameFam γ (qs, θ')) θ‖ ≤ ε
    have hn' : dist (q n) qs < min (r / 2) (min η1 η2) := hn
    have hqn : q n ∈ closedBall qs (r / 2) := (le_of_lt (lt_of_lt_of_le hn' (min_le_left _ _)))
    have hqD := hcb hqn
    have hmemK : ∀ p ∈ closedBall qs (r / 2), ∀ θ ∈ Icc 0 (2 * Real.pi), (p, θ) ∈ K := fun p hp θ hθ => ⟨hp, hθ⟩
    have hqsK : qs ∈ closedBall qs (r / 2) := mem_closedBall_self (by linarith)
    have hdist : ∀ θ, dist ((q n, θ) : (ℝ × ℝ × ℝ) × ℝ) (qs, θ) = dist (q n) qs := fun θ => by
      simp [Prod.dist_eq]
    refine ⟨(hsl _ hqD).differentiable (by simp), fun θ => ?_⟩
    have hp1 : Function.Periodic (fun θ => ‖frameFam γ (q n, θ) - frameFam γ (qs, θ)‖) (2 * Real.pi) := fun θ => by
      simp only [frameFam_periodic hγ]
    have hp2 : Function.Periodic (fun θ => ‖deriv (fun θ' => frameFam γ (q n, θ')) θ -
        deriv (fun θ' => frameFam γ (qs, θ')) θ‖) (2 * Real.pi) := fun θ => by
      simp only [deriv_frameFam_periodic hγ]
    obtain ⟨y1, hy1, e1⟩ := hp1.exists_mem_Ico₀ (by positivity) θ
    obtain ⟨y2, hy2, e2⟩ := hp2.exists_mem_Ico₀ (by positivity) θ
    refine ⟨?_, ?_⟩
    · rw [show ‖frameFam γ (q n, θ) - frameFam γ (qs, θ)‖ = ‖frameFam γ (q n, y1) - frameFam γ (qs, y1)‖ from e1]
      have := h1 _ (hmemK _ hqn y1 (Ico_subset_Icc_self hy1)) _ (hmemK _ hqsK y1 (Ico_subset_Icc_self hy1))
        (by rw [hdist]; exact lt_of_lt_of_le hn' ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at this; exact this.le
    · rw [show ‖deriv (fun θ' => frameFam γ (q n, θ')) θ - deriv (fun θ' => frameFam γ (qs, θ')) θ‖ =
        ‖deriv (fun θ' => frameFam γ (q n, θ')) y2 - deriv (fun θ' => frameFam γ (qs, θ')) y2‖ from e2,
        hder _ hqD, hder _ hqs]
      have := h2 _ (hmemK _ hqn y2 (Ico_subset_Icc_self hy2)) _ (hmemK _ hqsK y2 (Ico_subset_Icc_self hy2))
        (by rw [hdist]; exact lt_of_lt_of_le hn' ((min_le_right _ _).trans (min_le_right _ _)))
      rw [dist_eq_norm] at this; exact this.le

end frame

/-! ### (v) The field `reg_closed` for `bsCanon` -/

section field

open M1

/-- **The bootstrap field `reg_closed` for the canonical chart family (rows A1–A4).** For `B = bsCanon …` on the
`modulation_bc` solution path, `reg_closed_statement` holds: all members on `[τ₁, σ)` give `MemReg σ`.
Premises (all global; none asserts a chart, `MemReg`, `MemGS` or `MemG` at `σ`; no `…Hyp` structure):
* `hN : Num.TipS S` — shrinker numerics (`k(0) ≥ 3/2`, `‖S₁(0)‖ ≤ 3`, used for the arm bound `rayY ≤ 184` that makes
  the ray chart of the tip arc unique);
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow facts (G6a; `flowIend_of_maxCDF` / `flowIend_of_gamma0`);
* `hτm`, `hsol` — the solution clause of `U1P.modulation_bc` on `[τ₁, τm)` (G4/G5), identical to
  `regClosed_gs_oMembers_bsCanon`, `contLeft_field_bsOfMod`, `lateClosed_field_bsOfMod`.
The member premises on `[τ₁, σ)` are those of `reg_closed_statement` itself; used: `MemGS`, `MemG` (charts and
`|f| ≤ ½`), `MemB4` (via `regClosed_gs_oMembers_bsCanon`), `MemF2` (`a ≤ ¼`, hence `λ ≤ λ₁`, `Ymax ≥ 700`). -/
theorem regClosed_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ : ℝ) (τm : EReal)
    (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    reg_closed_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) := by
  intro σ hσ' hστ hM
  have hσ : τ₁ < σ := hσ'
  obtain ⟨hGSσ, hO⟩ := regClosed_gs_oMembers_bsCanon S D I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K hτm hsol σ
    hσ' hστ hM
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hw := hsol_window hτm hsol hστ
  have hBP : ∀ τ ∈ Icc τ₁ σ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have hσI : σ ∈ Icc τ₁ σ := ⟨hσ.le, le_rfl⟩
  have hO' := (hw σ hσI).1
  -- continuity of the frame path
  have hPc : ContinuousOn P (Icc τ₁ σ) := path_continuousOn_of_sol fun τ hτ => (hw τ hτ).2
  have h3 : ContinuousOn (fun τ => ((P τ).1, (P τ).2.1, (P τ).2.2.1)) (Icc τ₁ σ) :=
    (continuous_fst.comp_continuousOn hPc).prodMk
      (((continuous_fst.comp continuous_snd).comp_continuousOn hPc).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hPc))
  have hg : ContinuousOn (fun τ => ((B.P τ).t, (B.P τ).lam, (B.P τ).xi)) (Icc τ₁ σ) := by
    refine h3.congr fun τ hτ => ?_
    simp only [hBP τ hτ, toFP]
  have hlc : ContinuousOn (fun τ => (P τ).2.1) (Icc τ₁ σ) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hPc
  have hBlam : ∀ τ ∈ Icc τ₁ σ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hBP τ hτ]; rfl
  have hYc : ContinuousOn B.Ymax (Icc τ₁ σ) :=
    ymax_continuousOn hlc (fun τ hτ => (hw τ hτ).1.1.2.1) hBlam
  -- `Ymax ≥ 700` before `σ` (from (F2): `a ≤ ¼`, so `λ ≤ λ₁`)
  have hY700' : ∀ τ' ∈ Ico τ₁ σ, 700 ≤ B.Ymax τ' := by
    intro τ' hτ'
    have hsub' : Icc τ₁ τ' ⊆ Icc τ₁ σ := Icc_subset_Icc_right hτ'.2.le
    have hd : ∀ τ ∈ Icc τ₁ τ', HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ τ') τ := by
      intro τ hτ
      have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ τ') τ :=
        (hw τ (hsub' hτ)).2.mono fun z hz => hz.1
      have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
      exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hpos : ∀ τ ∈ Icc τ₁ τ', 0 < (P τ).2.1 := fun τ hτ => (hw τ (hsub' hτ)).1.1.2.1
    have hA : ∀ τ ∈ Icc τ₁ τ', AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := by
      intro τ hτ
      have hF2 : MemF2 B τ := (hM τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hτ'.2⟩).2.1.2.1
      have := a_le_quarter_of_F2 hF2
      change AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 ≤ 1 / 4 at this
      rwa [extPath_of_le hτ.1] at this
    have hl := lam_le_of_path hd hpos hA τ' ⟨hτ'.1, le_rfl⟩
    have hτ'I : τ' ∈ Icc τ₁ σ := ⟨hτ'.1, hτ'.2.le⟩
    have hτ1 : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hσ.le⟩
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam τ' hτ'I]; exact hpos τ' ⟨hτ'.1, le_rfl⟩
    · show B.lam τ' ≤ B.lam τ₁
      rw [hBlam τ' hτ'I, hBlam τ₁ hτ1]; exact hl
  -- the sequence `τₙ ↑ σ`
  have hxmem : ∀ n : ℕ, σ - (σ - τ₁) * (1 / ((n : ℝ) + 1)) ∈ Ico τ₁ σ := by
    intro n
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h3 : 0 < σ - τ₁ := by linarith
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have hlim : Tendsto (fun n : ℕ => σ - (σ - τ₁) * (1 / ((n : ℝ) + 1))) atTop (𝓝 σ) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (σ - τ₁)).const_sub σ
    rwa [mul_zero, sub_zero] at h
  have hxt : Tendsto (fun n : ℕ => σ - (σ - τ₁) * (1 / ((n : ℝ) + 1))) atTop (𝓝[Icc τ₁ σ] σ) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => Ico_subset_Icc_self (hxmem n)⟩
  have hq := (hg σ hσI).tendsto.comp hxt
  have hYs := (hYc σ hσI).tendsto.comp hxt
  have hY : 700 ≤ B.Ymax σ := ge_of_tendsto hYs (Eventually.of_forall fun n => hY700' _ (hxmem n))
  obtain ⟨us, θs, hGSc⟩ := hGSσ
  have hMn : ∀ n : ℕ, Step3.Mem S D.toSlowData γ θtip B K (σ - (σ - τ₁) * (1 / ((n : ℝ) + 1))) :=
    fun n => hM _ (hxmem n)
  obtain ⟨H, Θ, hch, hsl⟩ := ray_limit_frame S hN hγ hq
    (by show (B.P σ).t ∈ I; rw [hBP σ hσI]; exact hO'.1.1)
    (by show (B.P σ).lam ≠ 0; rw [hBP σ hσI]; exact hO'.1.2.1.ne') hGSc hYs hY
    (un := fun n => B.uAt (σ - (σ - τ₁) * (1 / ((n : ℝ) + 1))))
    (θn := fun n x => B.θ (σ - (σ - τ₁) * (1 / ((n : ℝ) + 1)), x))
    (hn := fun n y => B.h (σ - (σ - τ₁) * (1 / ((n : ℝ) + 1)), y))
    (ϑn := fun n y => B.ϑ (σ - (σ - τ₁) * (1 / ((n : ℝ) + 1)), y))
    (fun n => (hMn n).1.1) (fun n => (hMn n).1.2.1) (fun n => (hMn n).1.2.2.1)
  exact memReg_bsCanon_of_wit (ne_of_gt hσ) ⟨(us, θs, H, Θ), hGSc, hch, hsl⟩ hO

end field

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.ray_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_near

/-- info: 'CWFlow.Hairclip.Glue.tip_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_close

/-- info: 'CWFlow.Hairclip.Glue.ray_limit_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_limit_curve

/-- info: 'CWFlow.Hairclip.Glue.ray_limit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_limit_frame

/-- info: 'CWFlow.Hairclip.Glue.regClosed_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regClosed_bsCanon

end CWFlow.Hairclip.Glue
