import CWFlow.Hairclip.Glue.RegOpenZone3

/-!
# Coverage of zone III by member arcs (`Zone3Cover`, layer (2) of A7c)

**STATUS: see PROGRESS_LOG §38.** `Zone3Cover` is PROVED at the hand-off time `σ = τ₁` (for every `B` identified with
the hand-off, in particular `bsCanon`), and with it the zone-III strict slope `|f(τ₁)| ≤ 0.453` without the `hcov`
premise. For `σ > τ₁` only the generic tool (`mem_arc_of_preconnected`) is here; what is missing is listed in
PROGRESS_LOG §38.

`NOTE_ZONE3_SLOPE.md` §3 (coverage via the whole cylinder); PROGRESS_LOG §36 (A7c items 2–3), §37 (`Zone3Cover`).

## The identification argument (no monotonicity, no embeddedness)
A graph arc `J(t) = [u₋(t), u₊(t)]` over a cylinder `C` has `ξ_C(γ(t, u₋(t))) = −XL`, `ξ_C(γ(t, u₊(t))) = XL`
(`MonoArc.left/right`). If a continuous parameter family `Φ` on a preconnected set `K` starts inside `J` and never
reaches `|ξ_C| = XL`, then `Φ − u₋∘T` and `u₊∘T − Φ` never vanish on `K`, so they keep their sign
(`mem_arc_of_preconnected`). The 1-D form along a chart segment is `mem_arc_of_chart`.

## σ = τ₁ (`zone3Cover_τ₁`)
At `t₁` the centre parameter `θc = ϑ₁(y_c)` is a hand-off ray-chart parameter and lies on every arc through the
centre, so the base point is free. Along the hand-off ray chart from `y_c` to `y`:
`ξ_C(γ(t₁, ϑ₁(y′))) = λ₁ Re(rayDir ē ((y′ − y_c) + i(h₁(y′) − h₁(y_c))))`, and with the axis angle
`|Im(e·conj(±rayDir))| ≤ 0.182 Re(…)` (`axis_angle_handOff` + `abs_Uprof_le_sharp`, layer (1)) and the mean value
bound `|h₁(y′) − h₁(y_c)| ≤ 0.182|y′ − y_c|` (`sup_v_τ₁`): `|ξ_C| ≤ λ₁(1 + 0.182²)|y′ − y_c|` (`xi_chart_handOff`).
Two centres suffice (fixed numbers):
* `y ∈ [253, 420]`: the cone member with centre `y_c = 300` (`|y′ − 300| ≤ 120`, `1.0332·120 < 150 = X L/λ₁`);
* `y ∈ (420, 700]`: the far member with centre `y_c = 490 = farR0` (`|y′ − 490| ≤ 210`, `1.0332·210 < 226`).
(The far centre `ϑ₁(490)` is an end point of `farCentres = uIcc (ϑ₁ 490) θend`, so no fact about `θend` is needed.)

## Premises (no `…Hyp` structure)
* `hγ : IsCDF I γ`, `ht : P₁.t ∈ I` — flow (G6a);
* `H : HandOffWith …` — the hand-off (fields used: `lam_pos`, `charts.ray`, `h1_alpha`, and `h2`, `h2f` via
  `sup_v_τ₁`);
* `hid : HandOffId B P₁ u θ h ϑ θend` — the hand-off identification (G6b; `handOffId_bsCanon` from `toFP (P τ₁) = P₁`);
* for the slope corollary: the premises of `zone3_slope_bsCanon` at `σ = τ₁` (modulation solution clause, `BS τ₁`).
-/

open Set Filter Topology Metric Real
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

/-! ### The identification lemma -/

section generic

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **Arc membership persists along a connected family that stays strictly inside the cylinder.** Let `J` be a
graph arc over `C` on `[ta, tb]`, `K` preconnected, `T, Φ` continuous on `K` with `T(K) ⊆ [ta, tb]`, and
`|ξ_C(γ(T p, Φ p))| < XL` on `K`. If `Φ p₀ ∈ J(T p₀)` for one `p₀ ∈ K`, then `Φ p ∈ J(T p)` for every `p ∈ K`.
Pure topology plus `MonoArc.left/right`; no hypothesis on the flow. -/
theorem mem_arc_of_preconnected {γ : ℝ × ℝ → ℂ} {C : Gauge.Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hJ : Gauge.GraphArc γ C ta tb um up) {K : Set (ℝ × ℝ)} (hK : IsPreconnected K)
    {T Φ : ℝ × ℝ → ℝ} (hT : ContinuousOn T K) (hTK : ∀ p ∈ K, T p ∈ Icc ta tb)
    (hΦ : ContinuousOn Φ K) (hlt : ∀ p ∈ K, |C.xi (γ (T p, Φ p))| < C.X * C.L)
    {p₀ p₁ : ℝ × ℝ} (hp₀ : p₀ ∈ K) (hp₁ : p₁ ∈ K)
    (h₀ : Φ p₀ ∈ Icc (um (T p₀)) (up (T p₀))) :
    Φ p₁ ∈ Icc (um (T p₁)) (up (T p₁)) := by
  have hXL : 0 < C.X * C.L := mul_pos C.X_pos C.L_pos
  have hm : ContinuousOn (fun p => um (T p)) K := hJ.cont_m.comp hT fun p hp => hTK p hp
  have hp : ContinuousOn (fun p => up (T p)) K := hJ.cont_p.comp hT fun p hp => hTK p hp
  have hne_m : ∀ p ∈ K, Φ p - um (T p) ≠ 0 := by
    intro p hpK h0
    have e : Φ p = um (T p) := by linarith
    have h1 := hlt p hpK
    have hl : C.xi (γ (T p, um (T p))) = -(C.X * C.L) := hJ.left (T p) (hTK p hpK)
    rw [e, hl, abs_neg, abs_of_pos hXL] at h1
    exact lt_irrefl _ h1
  have hne_p : ∀ p ∈ K, up (T p) - Φ p ≠ 0 := by
    intro p hpK h0
    have e : Φ p = up (T p) := by linarith
    have h1 := hlt p hpK
    have hr : C.xi (γ (T p, up (T p))) = C.X * C.L := hJ.right (T p) (hTK p hpK)
    rw [e, hr, abs_of_pos hXL] at h1
    exact lt_irrefl _ h1
  have sign : ∀ F : ℝ × ℝ → ℝ, ContinuousOn F K → (∀ p ∈ K, F p ≠ 0) → 0 ≤ F p₀ → 0 ≤ F p₁ := by
    intro F hF hne h0
    by_contra hneg
    obtain ⟨p, hpK, hp0⟩ := hK.intermediate_value hp₁ hp₀ hF ⟨(not_le.1 hneg).le, h0⟩
    exact hne p hpK hp0
  have s1 : 0 ≤ Φ p₁ - um (T p₁) :=
    sign (fun p => Φ p - um (T p)) (hΦ.sub hm) hne_m (sub_nonneg.2 h₀.1)
  have s2 : 0 ≤ up (T p₁) - Φ p₁ :=
    sign (fun p => up (T p) - Φ p) (hp.sub hΦ) hne_p (sub_nonneg.2 h₀.2)
  exact ⟨by linarith, by linarith⟩

/-- **The 1-D form (one time slice, a parameter segment).** If `φ` is continuous on `uIcc s₀ s₁`,
`φ s₀ ∈ J(t)` and `|ξ_C(γ(t, φ s))| < XL` on the segment, then `φ s₁ ∈ J(t)`. -/
theorem mem_arc_of_chart {γ : ℝ × ℝ → ℂ} {C : Gauge.Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hJ : Gauge.GraphArc γ C ta tb um up) {t : ℝ} (ht : t ∈ Icc ta tb) {φ : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hφ : ContinuousOn φ (uIcc s₀ s₁)) (hlt : ∀ s ∈ uIcc s₀ s₁, |C.xi (γ (t, φ s))| < C.X * C.L)
    (h₀ : φ s₀ ∈ Icc (um t) (up t)) : φ s₁ ∈ Icc (um t) (up t) := by
  have hK : IsPreconnected (({t} : Set ℝ) ×ˢ uIcc s₀ s₁) :=
    isPreconnected_singleton.prod isPreconnected_uIcc
  have hT : ∀ p ∈ ({t} : Set ℝ) ×ˢ uIcc s₀ s₁, p.1 = t := fun p hp => mem_singleton_iff.1 (mem_prod.1 hp).1
  exact mem_arc_of_preconnected hJ hK (T := Prod.fst) (Φ := fun p => φ p.2) continuousOn_fst
    (fun p hp => by rw [hT p hp]; exact ht)
    (hφ.comp continuousOn_snd fun p hp => (mem_prod.1 hp).2)
    (fun p hp => by rw [hT p hp]; exact hlt _ (mem_prod.1 hp).2)
    (p₀ := (t, s₀)) (p₁ := (t, s₁)) ⟨mem_singleton t, left_mem_uIcc⟩ ⟨mem_singleton t, right_mem_uIcc⟩ h₀

/-- **Axial coordinate of a ray displacement.** If `e` makes slope `≤ κ` with `±D` (`|D| = |e| = 1`), then
`|Re(D(a + ib)·ē)| ≤ |a| + κ|b|`. -/
theorem re_rot_le {D e : ℂ} (hD : ‖D‖ = 1) (he : ‖e‖ = 1) {s κ : ℝ} (hs : s = 1 ∨ s = -1)
    (hq : |(e * conj ((s : ℂ) * D)).im| ≤ κ * (e * conj ((s : ℂ) * D)).re) (hκ : 0 ≤ κ) (a b : ℝ) :
    |((D * ((a : ℂ) + (b : ℂ) * Complex.I)) * conj e).re| ≤ |a| + κ * |b| := by
  set w := D * conj e with hwdef
  have hw : ‖w‖ = 1 := by rw [hwdef, norm_mul, Complex.norm_conj, hD, he, one_mul]
  have hre : |w.re| ≤ 1 := by have := Complex.abs_re_le_norm w; rwa [hw] at this
  set q := e * conj ((s : ℂ) * D) with hqdef
  have hqn : ‖q‖ = 1 := by
    rw [hqdef, norm_mul, Complex.norm_conj, norm_mul, he, hD]
    rcases hs with rfl | rfl <;> simp
  have hqre : q.re ≤ 1 := by have := Complex.re_le_norm q; rwa [hqn] at this
  have hqw : q.im = -(s * w.im) := by
    rw [hqdef, hwdef]
    rcases hs with rfl | rfl <;>
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hqa : |q.im| = |w.im| := by
    rw [hqw, abs_neg, abs_mul]
    rcases hs with rfl | rfl <;> simp
  have hwim : |w.im| ≤ κ := by
    rw [← hqa]
    exact hq.trans (mul_le_of_le_one_right hκ hqre)
  have e1 : ((D * ((a : ℂ) + (b : ℂ) * Complex.I)) * conj e).re = a * w.re - b * w.im := by
    rw [hwdef]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [e1]
  have h3 := abs_add_le (a * w.re) (-(b * w.im))
  rw [abs_neg, ← sub_eq_add_neg, abs_mul, abs_mul] at h3
  have h4 : |a| * |w.re| ≤ |a| := mul_le_of_le_one_right (abs_nonneg a) hre
  have h5 : |b| * |w.im| ≤ |b| * κ := mul_le_mul_of_nonneg_left hwim (abs_nonneg b)
  linarith

end generic

/-! ### The axial coordinate along the hand-off ray chart -/

section handoff

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **Axial coordinate along the hand-off chart.** For a member cylinder `C` with centre parameter `ϑ(y_c)`,
`y_c ∈ [14, 700]`, of the curve `γ(t₁, ·)`: for every `y ∈ [14, 700]`,
`|ξ_C(γ(t₁, ϑ(y)))| ≤ λ₁ (1 + 0.182²) |y − y_c|`.
Premises: `hγ`, `ht` — flow (G6a); `H` — hand-off (via `axis_angle_handOff`, `sup_v_τ₁`, `abs_Uprof_le_sharp`). -/
theorem xi_chart_handOff {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt}
    {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hγ : IsCDF I γ) (ht : P₁.t ∈ I)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) {yc : ℝ} (hyc : yc ∈ Icc yG0 700) {L X : ℝ}
    {C : Gauge.Cyl} (hC : IsMemberCyl (fun θ' => γ (P₁.t, θ')) (ϑ yc) L X C) :
    ∀ y ∈ Icc yG0 700, |C.xi (γ (P₁.t, ϑ y))| ≤ P₁.lam * ((1 + 0.182 * 0.182) * |y - yc|) := by
  intro y hy
  obtain ⟨s, hs, hq, hqs⟩ := axis_angle_handOff hγ ht H hyc hC
  have hU := abs_Uprof_le_sharp H.h1_alpha (lt_of_lt_of_le (by norm_num [yG0]) hyc.1) hyc.2
  have hqs' : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ 0.182 * (C.e * conj ((s : ℂ) * S.rayDir)).re :=
    hqs.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)
  have hf : ∀ y' ∈ Icc yG0 700, ‖derivWithin h (Icc yG0 700) y'‖ ≤ 0.182 := by
    intro y' hy'
    have h1 := sup_v_τ₁ hγ ht H y' hy'
    have hU' := abs_Uprof_le_sharp H.h1_alpha (lt_of_lt_of_le (by norm_num [yG0]) hy'.1) hy'.2
    have h2 := abs_add_le (slopeOf 700 h y' - Uprof P₁.alpha y') (Uprof P₁.alpha y')
    rw [sub_add_cancel] at h2
    rw [Real.norm_eq_abs]
    show |slopeOf 700 h y'| ≤ _
    linarith
  have hr := H.charts.ray
  have hmv : |h y - h yc| ≤ 0.182 * |y - yc| := by
    have := (convex_Icc yG0 700).norm_image_sub_le_of_norm_derivWithin_le
      (hr.h_contDiffOn.differentiableOn one_ne_zero) hf hyc hy
    simpa [Real.norm_eq_abs] using this
  have hl := H.lam_pos
  have hl' : (P₁.lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hpos : ∀ θ', γ (P₁.t, θ') = (P₁.lam : ℂ) * P₁.curve γ θ' + (P₁.xi : ℂ) := by
    intro θ'
    unfold FramePt.curve
    field_simp
    ring
  have hz0 : C.z0 = γ (P₁.t, ϑ yc) := hC.1
  have hz : γ (P₁.t, ϑ y) - C.z0 =
      (P₁.lam : ℂ) * (S.rayDir * (((y - yc : ℝ) : ℂ) + ((h y - h yc : ℝ) : ℂ) * Complex.I)) := by
    rw [hz0, hpos (ϑ y), hpos (ϑ yc), hr.graph y hy, hr.graph yc hyc]
    unfold Shrinker.rayPt
    push_cast
    ring
  have hxi : C.xi (γ (P₁.t, ϑ y)) =
      P₁.lam * ((S.rayDir * (((y - yc : ℝ) : ℂ) + ((h y - h yc : ℝ) : ℂ) * Complex.I)) * conj C.e).re := by
    unfold Gauge.Cyl.xi
    rw [hz, mul_assoc, Complex.re_ofReal_mul]
  have hb := re_rot_le S.norm_rayDir C.norm_e hs hqs' (by norm_num) (y - yc) (h y - h yc)
  rw [hxi, abs_mul, abs_of_pos hl]
  apply mul_le_mul_of_nonneg_left _ hl.le
  have h6 : (0.182 : ℝ) * |h y - h yc| ≤ 0.182 * (0.182 * |y - yc|) :=
    mul_le_mul_of_nonneg_left hmv (by norm_num)
  linarith

/-- Segment bound: `y′ ∈ uIcc y_c y`, `y_c, y ∈ [lo, hi]` gives `|y′ − y_c| ≤ max (hi − y_c) (y_c − lo)`; used with
explicit numbers. -/
theorem abs_sub_le_of_uIcc {yc y y' lo hi : ℝ} (h : y' ∈ uIcc yc y) (_hyc : yc ∈ Icc lo hi) (hy : y ∈ Icc lo hi) :
    |y' - yc| ≤ max (hi - yc) (yc - lo) := by
  rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith)]; exact le_max_of_le_left (by linarith [hy.2])
  · rw [abs_of_nonpos (by linarith)]; exact le_max_of_le_right (by linarith [hy.1])

end handoff

/-! ### Layer (2) at `σ = τ₁` -/

section cover

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **`Zone3Cover` at the hand-off time.** For bootstrap data identified with the hand-off (`HandOffId`), every
zone-III point `y ∈ [253, 700]` of the ray chart at `τ₁` lies on the arc at `t₁` of the cone member with centre
`ϑ₁(300)` (`y ≤ 420`) or of the far member with centre `ϑ₁(490)` (`y > 420`), for every graph arc through the
centre.
Premises: `hγ`, `ht` — flow (G6a); `hid` — hand-off identification (G6b); `H` — hand-off. -/
theorem zone3Cover_τ₁ {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} (hγ : IsCDF I γ) (ht : P₁.t ∈ I)
    (hid : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    Zone3Cover γ B B.τ₁ := by
  obtain ⟨hP1, -, -, -, hϑ, hϑ1, -⟩ := hid
  have hl1 : B.lam1 = P₁.lam := by unfold BSData.lam1; rw [hP1]
  have hl : 0 < B.lam1 := hl1 ▸ H.lam_pos
  have hY : B.Ymax B.τ₁ = 700 := by
    show 700 * B.lam1 / B.lam1 = 700
    field_simp
  have et : B.t1 = P₁.t := by unfold BSData.t1; rw [hP1]
  have h14 : (14 : ℝ) = yG0 := rfl
  intro y hy hz
  rw [hY] at hy
  have hz2 : rChi * B.lam1 ≤ B.lam1 * y := hz
  have hy253 : 253 ≤ y := by
    have : rChi * B.lam1 ≤ y * B.lam1 := by rw [mul_comm y]; exact hz2
    have := le_of_mul_le_mul_right this hl
    simpa [rChi] using this
  -- the common tail: membership from the chart estimate
  have tail : ∀ (yc : ℝ) (Fm : OFamily), yc ∈ Icc yG0 700 → 0 < Fm.Lrel →
      (∀ y' ∈ uIcc yc y, (1 + 0.182 * 0.182) * |y' - yc| < Fm.X * Fm.Lrel) →
      ∀ C : Gauge.Cyl, IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) (Fm.Lrel * B.lam1) Fm.X C →
      ∀ um up : ℝ → ℝ, Gauge.GraphArc γ C B.t1 (B.P B.τ₁).t um up → B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1) →
        B.ϑ (B.τ₁, y) ∈ Icc (um (B.P B.τ₁).t) (up (B.P B.τ₁).t) := by
    intro yc Fm hyc hLr hnum C hC um up hJ hθ
    rw [hϑ1] at hC hθ
    rw [et] at hC hθ
    rw [hϑ]
    have hJ' : Gauge.GraphArc γ C P₁.t P₁.t um up := by rw [← et]; exact hJ
    show ϑ y ∈ Icc (um B.t1) (up B.t1)
    rw [et]
    have hX := xi_chart_handOff hγ ht H hyc hC
    have hCX : C.X * C.L = Fm.X * Fm.Lrel * P₁.lam := by rw [hC.2.2.2, hC.2.2.1, hl1]; ring
    refine mem_arc_of_chart hJ' ⟨le_rfl, le_rfl⟩ (φ := ϑ) (s₀ := yc) (s₁ := y) ?_ ?_ hθ
    · exact H.charts.ray.ϑ_contDiffOn.continuousOn.mono (uIcc_subset_Icc hyc hy)
    · intro s hs
      have hs' : s ∈ Icc yG0 700 := uIcc_subset_Icc hyc hy hs
      have h1 := hX s hs'
      have h2 := hnum s hs
      have hl' : 0 < P₁.lam := hl1 ▸ hl
      rw [hCX]
      calc |C.xi (γ (P₁.t, ϑ s))| ≤ P₁.lam * ((1 + 0.182 * 0.182) * |s - yc|) := h1
        _ < P₁.lam * (Fm.X * Fm.Lrel) := mul_lt_mul_of_pos_left h2 hl'
        _ = Fm.X * Fm.Lrel * P₁.lam := by ring
  rcases le_or_gt y 420 with hyl | hyg
  · -- cone member, centre `y_c = 300`
    have hmem : B.ϑ₁ 300 ∈ coneCentres B.ϑ₁ := by
      show B.ϑ₁ 300 ∈ B.ϑ₁ '' Icc coneR0 coneR1
      exact mem_image_of_mem _ ⟨by norm_num [coneR0], by norm_num [coneR1]⟩
    refine ⟨300, ⟨by norm_num [yG0], by norm_num⟩, coneFam, Or.inl ⟨rfl, hmem⟩, ?_⟩
    refine tail 300 coneFam ⟨by norm_num [yG0], by norm_num⟩ (by norm_num [coneFam]) ?_
    intro y' hy'
    have := abs_sub_le_of_uIcc (lo := 253) (hi := 420) hy' ⟨by norm_num, by norm_num⟩ ⟨hy253, hyl⟩
    have hmx : max ((420 : ℝ) - 300) (300 - 253) = 120 := by norm_num
    rw [hmx] at this
    have : (1 + 0.182 * 0.182) * |y' - 300| ≤ (1 + 0.182 * 0.182) * 120 :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    norm_num [coneFam] at this ⊢
    linarith
  · -- far member, centre `y_c = 490 = farR0`
    have hmem : B.ϑ₁ 490 ∈ farCentres B.ϑ₁ B.θend := by
      show B.ϑ₁ farR0 ∈ uIcc (B.ϑ₁ farR0) B.θend
      exact left_mem_uIcc
    refine ⟨490, ⟨by norm_num [yG0], by norm_num⟩, farFam, Or.inr ⟨rfl, hmem⟩, ?_⟩
    refine tail 490 farFam ⟨by norm_num [yG0], by norm_num⟩ (by norm_num [farFam]) ?_
    intro y' hy'
    have := abs_sub_le_of_uIcc (lo := 420) (hi := 700) hy' ⟨by norm_num, by norm_num⟩ ⟨hyg.le, hy.2⟩
    have hmx : max ((700 : ℝ) - 490) (490 - 420) = 210 := by norm_num
    rw [hmx] at this
    have : (1 + 0.182 * 0.182) * |y' - 490| ≤ (1 + 0.182 * 0.182) * 210 :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    norm_num [farFam] at this ⊢
    linarith

/-- **`Zone3Cover` at `τ₁` for `bsCanon`** (hand-off identification `handOffId_bsCanon` from `toFP (P τ₁) = P₁`).
Premises: `hγ`, `ht` — flow (G6a); `hP` — `modulation_bc` initial condition; `H` — hand-off. -/
theorem zone3Cover_τ₁_bsCanon (S : Shrinker) (D : SlowData) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (P : ℝ → U1.P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) {P₁ : FramePt}
    (hP : U1.toFP (P τ₁) = P₁) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θtip P₁ u θ h ϑ θend) :
    Zone3Cover γ (bsCanon S D γ θtip τ₁ P u θ h ϑ θend) τ₁ :=
  zone3Cover_τ₁ hγ ht (handOffId_bsCanon hP) H

end cover

/-! ### The zone-III strict slope at `τ₁` without `hcov` -/

section field

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift M1

/-- **Zone-III strict slope at `σ = τ₁` for `bsCanon`, without the coverage premise**: `|f(τ₁, y)| ≤ 0.453 < ½` on
`{14 ≤ y ≤ Ymax(τ₁), r_χλ₁ ≤ λ(τ₁) y}` (the premise `hA7c` of `slope_strict_of_parts` at `σ = τ₁`).
Premises: those of `zone3_slope_bsCanon` at `σ = τ₁` minus `hcov` (which is `zone3Cover_τ₁_bsCanon`). -/
theorem zone3_slope_τ₁_bsCanon (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hτ : (τ₁ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ₁) :
    ∀ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ₁),
      rChi * (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ₁ * y →
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).f τ₁ y| ≤ 0.453 := by
  have hw := hsol_window hτm hsol hτ
  have ht1 : P₁.t ∈ I := by rw [← hP]; exact (hw τ₁ ⟨le_rfl, le_rfl⟩).1.1.1
  exact zone3_slope_bsCanon S D I γ θtip hγ τ₁ τm P u θ h ϑ θend K hτm hsol hP H τ₁ le_rfl hτ hBS
    (zone3Cover_τ₁_bsCanon S D.toSlowData I γ θtip hγ τ₁ P u θ h ϑ θend hP ht1 H)

end field

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.mem_arc_of_preconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_arc_of_preconnected

/-- info: 'CWFlow.Hairclip.Glue.mem_arc_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_arc_of_chart

/-- info: 'CWFlow.Hairclip.Glue.re_rot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms re_rot_le

/-- info: 'CWFlow.Hairclip.Glue.xi_chart_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xi_chart_handOff

/-- info: 'CWFlow.Hairclip.Glue.zone3Cover_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3Cover_τ₁

/-- info: 'CWFlow.Hairclip.Glue.zone3Cover_τ₁_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3Cover_τ₁_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.zone3_slope_τ₁_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3_slope_τ₁_bsCanon

end CWFlow.Hairclip.Glue
