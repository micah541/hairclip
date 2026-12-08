import CWFlow.Hairclip.Glue.BootstrapInst

/-!
# G1: the `Late` fields `init_late` and `late_closed` of the step-3 bootstrap

`Late := MemF1 ∧ MemB3Ua ∧ MemB4` (`Glue/BootstrapInst.lean`). Results:

* (F1) at `τ₁` (`memF1_τ₁`): windows of length `0`, needs only `0 ≤ C0_k` (certified numbers).
* B4 at `τ₁` from (H5) (`memB4_τ₁_of_H5`): the hand-off thresholds `s₀ ≤ ¼`, `m₂ ≤ K`, `n₃ ≤ K`.
* B3U(a) at `τ₁` reduces to the bounds for `ρ ∈ [56λ₁, r_χλ₁]` (`memB3Ua_τ₁_of`).
* (F1) is closed **unconditionally** (`memF1_closed`): left-continuity of a primitive, or the integral is `0`.
* B3U(a) is closed given joint left-continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)` and left-continuity of `λ`
  (`memB3Ua_closed`; `lemmaU_v44.tex:462`).
* B4 is closed given left-continuity of `t(τ)` and of the end slice of the graph functions (`memB4_closed`);
  the identification of the arcs over different horizons is proved (`monoArc_eq`, uniqueness of graph arcs).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Chart CWFlow.Hairclip.Gauge CWFlow.Hairclip.LemmaO

/-! ### Uniqueness of graph arcs through a common point -/

theorem MonoArc.mono' {F : ℝ × ℝ → ℝ} {A B ta tb tb' : ℝ} {um up : ℝ → ℝ}
    (h : MonoArc F A B ta tb um up) (hb : tb' ≤ tb) : MonoArc F A B ta tb' um up where
  cont_m := h.cont_m.mono (Icc_subset_Icc_right hb)
  cont_p := h.cont_p.mono (Icc_subset_Icc_right hb)
  le t ht := h.le t (Icc_subset_Icc_right hb ht)
  pos t ht := h.pos t (Icc_subset_Icc_right hb ht)
  left t ht := h.left t (Icc_subset_Icc_right hb ht)
  right t ht := h.right t (Icc_subset_Icc_right hb ht)

/-- Two arcs whose intervals at time `t` share a point have the same interval at `t`. -/
theorem MonoArc.slice_eq {F : ℝ × ℝ → ℝ} {A B ta T : ℝ} {um up um' up' : ℝ → ℝ}
    (h : MonoArc F A B ta T um up) (h' : MonoArc F A B ta T um' up') {t c : ℝ} (ht : t ∈ Icc ta T)
    (hc : c ∈ Icc (um t) (up t)) (hc' : c ∈ Icc (um' t) (up' t)) : um t = um' t ∧ up t = up' t := by
  have hpos : ∀ u ∈ Icc (min (um t) (um' t)) (max (up t) (up' t)), 0 < CWFlow.Curve.pθ F (t, u) := by
    intro u hu
    rcases le_total u c with huc | huc
    · rcases min_le_iff.1 hu.1 with h1 | h1
      · exact h.pos t ht u ⟨h1, huc.trans hc.2⟩
      · exact h'.pos t ht u ⟨h1, huc.trans hc'.2⟩
    · rcases le_max_iff.1 hu.2 with h1 | h1
      · exact h.pos t ht u ⟨hc.1.trans huc, h1⟩
      · exact h'.pos t ht u ⟨hc'.1.trans huc, h1⟩
  have hm := strictMonoOn_slice hpos
  have mm : um t ∈ Icc (min (um t) (um' t)) (max (up t) (up' t)) :=
    ⟨min_le_left _ _, (h.le t ht).trans (le_max_left _ _)⟩
  have mm' : um' t ∈ Icc (min (um t) (um' t)) (max (up t) (up' t)) :=
    ⟨min_le_right _ _, (h'.le t ht).trans (le_max_right _ _)⟩
  have mp : up t ∈ Icc (min (um t) (um' t)) (max (up t) (up' t)) :=
    ⟨(min_le_left _ _).trans (h.le t ht), le_max_left _ _⟩
  have mp' : up' t ∈ Icc (min (um t) (um' t)) (max (up t) (up' t)) :=
    ⟨(min_le_right _ _).trans (h'.le t ht), le_max_right _ _⟩
  exact ⟨hm.injOn mm mm' (by simp only [h.left t ht, h'.left t ht]),
    hm.injOn mp mp' (by simp only [h.right t ht, h'.right t ht])⟩

/-- **Uniqueness of graph arcs**: two arcs (from `A < B`) on `[ta, T]` whose intervals at `ta` share a point
coincide on `[ta, T]` (connectedness of `[ta, T]`). -/
theorem monoArc_eq {F : ℝ × ℝ → ℝ} {A B ta T : ℝ} {um up um' up' : ℝ → ℝ} (hAB : A < B)
    (h : MonoArc F A B ta T um up) (h' : MonoArc F A B ta T um' up') {c : ℝ}
    (hc : c ∈ Icc (um ta) (up ta)) (hc' : c ∈ Icc (um' ta) (up' ta)) (hT : ta ≤ T) :
    ∀ t ∈ Icc ta T, um t = um' t ∧ up t = up' t := by
  let s : Set ℝ := {t | um t = um' t ∧ up t = up' t}
  have hcl : IsClosed (s ∩ Icc ta T) := by
    have := ((h.cont_m.sub h'.cont_m).prodMk (h.cont_p.sub h'.cont_p)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_singleton (x := ((0 : ℝ), (0 : ℝ))))
    convert this using 1
    ext t
    simp only [s, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk.injEq,
      Pi.sub_apply, sub_eq_zero]
    tauto
  have ha : ta ∈ s := MonoArc.slice_eq h h' ⟨le_rfl, hT⟩ hc hc'
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hcl ha ?_
  rintro x ⟨⟨hm, hp⟩, hx⟩
  have hxI : x ∈ Icc ta T := Ico_subset_Icc_self hx
  have hlt : um x < up x := lt_of_le_of_ne (h.le x hxI) fun e => by
    have h1 := h.left x hxI
    rw [e, h.right x hxI] at h1
    exact absurd h1 hAB.ne'
  have hI : Icc ta T ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
  have e1 := ((h.cont_m x hxI).mono_of_mem_nhdsWithin hI).tendsto.eventually
    (Iio_mem_nhds (show um x < (um x + up x) / 2 by linarith))
  have e2 := ((h'.cont_m x hxI).mono_of_mem_nhdsWithin hI).tendsto.eventually
    (Iio_mem_nhds (show um' x < (um x + up x) / 2 by rw [← hm]; linarith))
  have e3 := ((h.cont_p x hxI).mono_of_mem_nhdsWithin hI).tendsto.eventually
    (Ioi_mem_nhds (show (um x + up x) / 2 < up x by linarith))
  have e4 := ((h'.cont_p x hxI).mono_of_mem_nhdsWithin hI).tendsto.eventually
    (Ioi_mem_nhds (show (um x + up x) / 2 < up' x by rw [← hp]; linarith))
  filter_upwards [hI, e1, e2, e3, e4] with t ht e1 e2 e3 e4
  exact MonoArc.slice_eq h h' ht (c := (um x + up x) / 2) ⟨le_of_lt e1, le_of_lt e3⟩ ⟨le_of_lt e2, le_of_lt e4⟩

theorem invCoord_congr {F : ℝ × ℝ → ℝ} {um up um' up' : ℝ → ℝ} {t y : ℝ} (hm : um t = um' t)
    (hp : up t = up' t) : invCoord F um up t y = invCoord F um' up' t y := by
  unfold invCoord
  rw [hm, hp]

/-! ### (F1) -/

section F1

variable {B : BSData} {K : BSConsts}

/-- The (F1) integrand in `τ'` is nonnegative. -/
theorem f1_inner_nonneg (k : ℕ) (τ' : ℝ) :
    0 ≤ ∫ s in Real.log 28..Real.log 350,
      Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ') s ^ 2 :=
  intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num))
    fun u _ => by positivity

/-- **(F1) at `τ₁`**: all windows have length `0`. -/
theorem memF1_τ₁ (hC0 : 0 ≤ K.C0 1 ∧ 0 ≤ K.C0 2) : MemF1 B K B.τ₁ := by
  intro k hk τa T h1 hT h2
  obtain rfl : T = 0 := by linarith
  simp only [add_zero, intervalIntegral.integral_same, mul_zero]
  rcases hk with rfl | rfl <;> linarith [hC0.1, hC0.2]

/-- **(F1) is closed** (no hypothesis): a window ending at `σ` is the limit of windows ending before `σ`
(continuity of the primitive), or, if the integrand is not integrable, its integral is `0`. -/
theorem memF1_closed {σ : ℝ} (hσ : B.τ₁ < σ) (hprev : ∀ τ ∈ Ico B.τ₁ σ, MemF1 B K τ) : MemF1 B K σ := by
  intro k hk τa T h1 hT h2
  rcases h2.lt_or_eq with hlt | heq
  · exact hprev (τa + T) ⟨by linarith, hlt⟩ k hk τa T h1 hT le_rfl
  obtain rfl : T = σ - τa := by linarith
  rw [show τa + (σ - τa) = σ by ring]
  set g : ℝ → ℝ := fun τ' => ∫ s in Real.log 28..Real.log 350,
    Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ') s ^ 2 with hg
  rcases hT.lt_or_eq with hT0 | hT0
  · have hτσ : τa < σ := by linarith
    have hbound : ∀ x ∈ Ico τa σ, ∫ τ' in τa..x, g τ' ≤ 2 * (K.C0 k + K.C1 k * (x - τa)) := by
      intro x hx
      have := hprev x ⟨h1.trans hx.1, hx.2⟩ k hk τa (x - τa) h1 (by linarith [hx.1]) (by linarith)
      rwa [show τa + (x - τa) = x by ring] at this
    have hR : Tendsto (fun x => 2 * (K.C0 k + K.C1 k * (x - τa))) (𝓝[Ico τa σ] σ)
        (𝓝 (2 * (K.C0 k + K.C1 k * (σ - τa)))) :=
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul (continuous_id.sub continuous_const)))).tendsto σ).mono_left
        nhdsWithin_le_nhds
    have hne : (𝓝[Ico τa σ] σ).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hτσ]; infer_instance
    by_cases hint : IntervalIntegrable g MeasureTheory.volume τa σ
    · have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      rw [uIcc_of_le hτσ.le] at hc
      have hφ := ((hc σ ⟨hτσ.le, le_rfl⟩).mono Ico_subset_Icc_self).tendsto
      exact le_of_tendsto_of_tendsto hφ hR (eventually_nhdsWithin_of_forall hbound)
    · rw [intervalIntegral.integral_undef hint]
      refine ge_of_tendsto hR (eventually_nhdsWithin_of_forall fun x hx => ?_)
      exact (intervalIntegral.integral_nonneg hx.1 fun u _ => f1_inner_nonneg k u).trans (hbound x hx)
  · have h0 := hprev B.τ₁ ⟨le_rfl, hσ⟩ k hk B.τ₁ 0 le_rfl le_rfl (by simp)
    have hστ : σ = τa := by linarith
    rw [← hT0, hστ]
    simp only [add_zero, intervalIntegral.integral_same, mul_zero] at h0 ⊢
    exact h0

end F1

/-! ### B3U(a) -/

section B3Ua

variable {B : BSData} {K : BSConsts}

/-- At `τ₁` the launched centres are `ρ ∈ [56λ₁, r_χλ₁]`, so B3U(a) at `τ₁` is the bound there. -/
theorem memB3Ua_τ₁_of
    (h : ∀ ρ ∈ Icc (56 * B.lam1) (rChi * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ 2 * K.Bh j) : MemB3Ua B K B.τ₁ := by
  rintro ρ ⟨_, h1, h2 | ⟨τρ, hτρ, rfl⟩⟩ j hj
  · exact h ρ ⟨h2, h1⟩ j hj
  · obtain rfl : τρ = B.τ₁ := le_antisymm hτρ.2 hτρ.1
    exact h _ ⟨le_rfl, h1⟩ j hj

/-- **B3U(a) is closed**, given (i) `λ₁ > 0`, (ii) left-continuity of `λ` at `σ` (from `FrameLaw`), (iii) joint
left-continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)` at `(σ, ρ)`, `ρ > 0` (`lemmaU_v44.tex:462`). A centre launched exactly at
`σ` (`ρ = 56λ(σ)`) is approached along the launch curve `τ ↦ 56λ(τ)`. -/
theorem memB3Ua_closed {σ : ℝ} (hσ : B.τ₁ < σ) (hl1 : 0 < B.lam1)
    (hlam : ContinuousWithinAt B.lam (Iio σ) σ)
    (hE : ∀ ρ, 0 < ρ → ∀ j < 3, ContinuousWithinAt
      (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) (Iio σ ×ˢ univ) (σ, ρ))
    (hprev : ∀ τ ∈ Ico B.τ₁ σ, MemB3Ua B K τ) : MemB3Ua B K σ := by
  intro ρ hρ j hj
  obtain ⟨h0, h1, h2⟩ := hρ
  have key : ∃ c : ℝ → ℝ, Tendsto c (𝓝[<] σ) (𝓝 ρ) ∧
      ∀ᶠ τ in 𝓝[<] σ, τ ∈ Ico B.τ₁ σ ∧ Launched B.lam1 B.lam B.τ₁ τ (c τ) := by
    by_cases hp : 56 * B.lam1 ≤ ρ
    · refine ⟨fun _ => ρ, tendsto_const_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hσ] with τ hτ
      exact ⟨⟨hτ.1.le, hτ.2⟩, h0, h1, Or.inl hp⟩
    obtain ⟨τρ, hτρ, rfl⟩ := h2.resolve_left hp
    by_cases hlt : τρ < σ
    · refine ⟨fun _ => 56 * B.lam τρ, tendsto_const_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (max_lt hσ hlt)] with τ hτ
      exact ⟨⟨(le_max_left _ _).trans hτ.1.le, hτ.2⟩, h0, h1,
        Or.inr ⟨τρ, ⟨hτρ.1, (le_max_right _ _).trans hτ.1.le⟩, rfl⟩⟩
    obtain rfl : τρ = σ := le_antisymm hτρ.2 (not_lt.1 hlt)
    have hc : Tendsto (fun τ => 56 * B.lam τ) (𝓝[<] τρ) (𝓝 (56 * B.lam τρ)) := hlam.tendsto.const_mul 56
    refine ⟨fun τ => 56 * B.lam τ, hc, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hσ, hc.eventually (Ioo_mem_nhds h0 (not_le.1 hp))] with τ hτ hτ'
    refine ⟨⟨hτ.1.le, hτ.2⟩, hτ'.1, ?_, Or.inr ⟨τ, ⟨hτ.1.le, le_rfl⟩, rfl⟩⟩
    have := hτ'.2
    unfold rChi
    linarith
  obtain ⟨c, hc, hev⟩ := key
  have ht : Tendsto (fun τ => (τ, c τ)) (𝓝[<] σ) (𝓝[Iio σ ×ˢ univ] (σ, ρ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds hc,
      eventually_nhdsWithin_of_forall fun τ hτ => ⟨hτ, mem_univ _⟩⟩
  refine le_of_tendsto ((hE ρ h0 j hj).tendsto.comp ht) ?_
  filter_upwards [hev] with τ hτ
  exact hprev τ hτ.1 (c τ) hτ.2 j hj

end B3Ua

/-! ### B4 -/

/-- **Left-continuity of the end slice** of a graph function `h` at cylinder time `T`: `s ↦ ∂ₓᵏh(s, x)`
(`k = 1, 2`, each `x ∈ [−X, X]`) and `s ↦ ∫ (∂ₓ³h)²` are left-continuous at `T`. An analytic fact about the
flow (smoothness of `γ` up to the horizon + the IFT of `Chart/IFT1D.lean`); not a bound. -/
def EndSliceCont (X T : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ x ∈ Icc (-X) X, ContinuousWithinAt (fun s => dx X h k s x) (Iio T) T) ∧
    ContinuousWithinAt (fun s => ∫ x in (-X)..X, dx X h 3 s x ^ 2) (Iio T) T

/-- `EndSliceCont` for every graph arc on `[t₁, t]` through a centre of the family `Fm`. -/
def ArcEndCont (Fm : OFamily) (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (Θ : Set ℝ) (t : ℝ) : Prop :=
  ∀ θc ∈ Θ, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (Fm.Lrel * lam1) Fm.X C →
    ∀ um up : ℝ → ℝ, GraphArc γ C t₁ t um up → θc ∈ Icc (um t₁) (up t₁) →
      EndSliceCont C.X ((t - t₁) / C.L ^ 4) (graphFn γ C t₁ um up)

/-- **The Lemma O a-priori bounds are closed in time** (one family). The arc at `ts σ` is the one of (G); on
`[0, T)` it agrees with the arcs of B4 at earlier times (`monoArc_eq`), at `T` the bounds pass to the limit. -/
theorem oApriori_closed {Fm : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ lam1 : ℝ} {Θ : Set ℝ} {ts : ℝ → ℝ} {τ₁ σ : ℝ}
    (hσ : τ₁ < σ) (h1 : ts τ₁ = t₁) (hts : ContinuousWithinAt ts (Iio σ) σ)
    (hG : OGraph Fm γ t₁ lam1 Θ (ts σ)) (hprev : ∀ τ ∈ Ico τ₁ σ, OApriori Fm γ t₁ lam1 Θ (ts τ))
    (hcont : ArcEndCont Fm γ t₁ lam1 Θ (ts σ)) : OApriori Fm γ t₁ lam1 Θ (ts σ) := by
  intro θc hθ C hC
  obtain ⟨um, up, hArc, hθ0⟩ := hG θc hθ C hC
  refine ⟨um, up, hArc, hθ0, ?_⟩
  have hL : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have hAB : -(C.X * C.L) < C.X * C.L := by have := mul_pos C.X_pos C.L_pos; linarith
  have step : ∀ s, 0 ≤ s → s ≤ (ts σ - t₁) / C.L ^ 4 → ∀ τ ∈ Ico τ₁ σ, s ≤ (ts τ - t₁) / C.L ^ 4 →
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 s x| ≤ 1 / 4) ∧
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 2 s x| ≤ Fm.K) ∧
      ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2 ≤ Fm.K ^ 2 := by
    intro s hs0 hsT τ hτ hsτ
    obtain ⟨um', up', hArc', hθ', hA'⟩ := hprev τ hτ θc hθ C hC
    have ht1 : t₁ ≤ t₁ + C.L ^ 4 * s := le_add_of_nonneg_right (mul_nonneg hL.le hs0)
    have hσ' : t₁ + C.L ^ 4 * s ≤ ts σ := by have := (le_div_iff₀ hL).1 hsT; linarith
    have hτ' : t₁ + C.L ^ 4 * s ≤ ts τ := by have := (le_div_iff₀ hL).1 hsτ; linarith
    have heq := monoArc_eq hAB (MonoArc.mono' hArc hσ') (MonoArc.mono' hArc' hτ') hθ0 hθ' ht1
      _ ⟨ht1, le_rfl⟩
    have hsl : (fun y => graphFn γ C t₁ um up (s, y)) = fun y => graphFn γ C t₁ um' up' (s, y) := by
      funext y
      have hp : stdParam γ C t₁ um up (s, y) = stdParam γ C t₁ um' up' (s, y) :=
        invCoord_congr (F := stdXi γ C t₁) heq.1 heq.2
      show (stdCurve γ C t₁ (s, stdParam γ C t₁ um up (s, y))).im =
        (stdCurve γ C t₁ (s, stdParam γ C t₁ um' up' (s, y))).im
      rw [hp]
    have hdx : ∀ k, dx C.X (graphFn γ C t₁ um up) k s = dx C.X (graphFn γ C t₁ um' up') k s := by
      intro k; funext x; unfold dx; rw [hsl]
    have hs' : s ∈ Icc 0 ((ts τ - t₁) / C.L ^ 4) := ⟨hs0, hsτ⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [hdx]; exact hA'.slope s hs' x hx
    · rw [hdx]; exact hA'.curv s hs' x hx
    · rw [hdx]; exact hA'.l2 s hs'
  have good_lt : ∀ s, 0 ≤ s → s < (ts σ - t₁) / C.L ^ 4 →
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 s x| ≤ 1 / 4) ∧
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 2 s x| ≤ Fm.K) ∧
      ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2 ≤ Fm.K ^ 2 := by
    intro s hs0 hsT
    have hlt : t₁ + C.L ^ 4 * s < ts σ := by have := (lt_div_iff₀ hL).1 hsT; linarith
    obtain ⟨τ, hτ1, hτ2⟩ := ((hts.tendsto.eventually (Ioi_mem_nhds hlt)).and (Ioo_mem_nhdsLT hσ)).exists
    exact step s hs0 hsT.le τ ⟨hτ2.1.le, hτ2.2⟩ (by rw [le_div_iff₀ hL]; have : t₁ + C.L ^ 4 * s < ts τ := hτ1; linarith)
  have good : ∀ s ∈ Icc 0 ((ts σ - t₁) / C.L ^ 4),
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 s x| ≤ 1 / 4) ∧
      (∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 2 s x| ≤ Fm.K) ∧
      ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ um up) 3 s x ^ 2 ≤ Fm.K ^ 2 := by
    rintro s ⟨hs0, hsT⟩
    rcases hsT.lt_or_eq with hlt | heq
    · exact good_lt s hs0 hlt
    rcases hs0.lt_or_eq with hT0 | hT0
    · subst heq
      have hev := Ico_mem_nhdsLT hT0
      obtain ⟨hc12, hc3⟩ := hcont θc hθ C hC um up hArc hθ0
      refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
      · exact le_of_tendsto (hc12 1 (Or.inl rfl) x hx).tendsto.abs
          (by filter_upwards [hev] with s' hs' using (good_lt s' hs'.1 hs'.2).1 x hx)
      · exact le_of_tendsto (hc12 2 (Or.inr rfl) x hx).tendsto.abs
          (by filter_upwards [hev] with s' hs' using (good_lt s' hs'.1 hs'.2).2.1 x hx)
      · exact le_of_tendsto hc3.tendsto
          (by filter_upwards [hev] with s' hs' using (good_lt s' hs'.1 hs'.2).2.2)
    · subst hT0
      exact step 0 le_rfl hsT τ₁ ⟨le_rfl, hσ⟩ (by rw [h1, sub_self, zero_div])
  exact ⟨fun s hs x hx => (good s hs).1 x hx, fun s hs x hx => (good s hs).2.1 x hx,
    fun s hs => (good s hs).2.2⟩

section B4

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}

/-- **B4 at `τ₁` from (H5)** (`HandOffWith.h5`): the hand-off thresholds are inside the a-priori bounds. -/
theorem memB4_τ₁_of_H5 (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) : MemB4 γ B B.τ₁ := by
  have gen : ∀ (Fm : OFamily) (Θ : Set ℝ), Fm.s0 ≤ 1 / 4 → Fm.m2 ≤ Fm.K → 0 ≤ Fm.n3 → Fm.n3 ≤ Fm.K →
      OHandOff Fm γ B.t1 B.lam1 Θ → OApriori Fm γ B.t1 B.lam1 Θ B.t1 := by
    intro Fm Θ hs hm hn0 hn h θc hθ C hC
    obtain ⟨a, b, ⟨hArc, hab⟩, hD⟩ := h θc hθ C hC
    refine ⟨fun _ => a, fun _ => b, hArc, hab, ?_⟩
    have h0 : ∀ t ∈ Icc (0 : ℝ) ((B.t1 - B.t1) / C.L ^ 4), t = 0 := fun t ht => by
      rw [sub_self, zero_div] at ht; exact le_antisymm ht.2 ht.1
    refine ⟨fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht => ?_⟩
    · rw [h0 t ht]; exact (hD.slope x hx).trans hs
    · rw [h0 t ht]; exact (hD.curv x hx).trans hm
    · rw [h0 t ht]; exact hD.l2.trans (pow_le_pow_left₀ hn0 hn 2)
  exact ⟨gen coneFam _ (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
      (by norm_num [coneFam]) h5.1,
    gen farFam _ (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam])
      (by norm_num [farFam]) h5.2⟩

/-- **B4 is closed**, given left-continuity of `t(τ)` at `σ` (from `FrameLaw`) and `ArcEndCont` for both
families at `t(σ)`. The arcs at `t(σ)` come from `Reg σ` (`MemG ⊇ OMembersAt`). -/
theorem memB4_closed {σ : ℝ} (hσ : B.τ₁ < σ) (ht : ContinuousWithinAt (fun τ => (B.P τ).t) (Iio σ) σ)
    (hArc : ArcEndCont coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) (B.P σ).t ∧
      ArcEndCont farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) (B.P σ).t)
    (hR : MemReg S γ θ₀ B σ) (hprev : ∀ τ ∈ Ico B.τ₁ σ, MemB4 γ B τ) : MemB4 γ B σ :=
  ⟨oApriori_closed hσ rfl ht hR.2.2.2.1 (fun τ hτ => (hprev τ hτ).1) hArc.1,
    oApriori_closed hσ rfl ht hR.2.2.2.2 (fun τ hτ => (hprev τ hτ).2) hArc.2⟩

end B4

/-! ### The two fields -/

section fields

variable {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {τmod : WithTop ℝ}

/-- **`init_late` reduced** to: `0 ≤ C0_k` (numbers), the B3U(a) bounds at `τ₁` for `ρ ∈ [56λ₁, r_χλ₁]`
(Lemma launch (a) + (K2), `lemmaU_v44.tex:460`; G2), and (H5) at the hand-off (`HandOffWith.h5`). -/
theorem init_late_of (hC0 : 0 ≤ K.C0 1 ∧ 0 ≤ K.C0 2)
    (hU : ∀ ρ ∈ Icc (56 * B.lam1) (rChi * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ 2 * K.Bh j)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) : init_late_statement γ B K :=
  ⟨memF1_τ₁ hC0, memB3Ua_τ₁_of hU, memB4_τ₁_of_H5 h5⟩

/-- **`late_closed` reduced** to: the frame law at `σ` (G4; gives continuity of `t`, `λ`), `λ₁ > 0` (hand-off),
joint left-continuity of the Lemma U energies (`lemmaU_v44.tex:462`, needs U-1/(P1)), and left-continuity of
the end slice of the Lemma O graph functions (`ArcEndCont`; needs smoothness of `γ` at `t(σ)`, G6). (F1) needs
nothing. -/
theorem late_closed_of
    (hFL : ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod → FrameLaw B σ) (hl1 : 0 < B.lam1)
    (hE : ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod →
      (∀ τ ∈ Ico B.τ₁ σ, Step3.Mem S Ds γ θ₀ B K τ) → (∀ τ ∈ Icc B.τ₁ σ, MemReg S γ θ₀ B τ) →
      ∀ ρ, 0 < ρ → ∀ j < 3, ContinuousWithinAt
      (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) (Iio σ ×ˢ univ) (σ, ρ))
    (hArc : ∀ σ : ℝ, B.τ₁ < σ → (σ : WithTop ℝ) < τmod →
      ArcEndCont coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) (B.P σ).t ∧
      ArcEndCont farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) (B.P σ).t) :
    late_closed_statement S Ds γ θ₀ B K τmod := by
  intro σ h1 h2 hM hR
  have hF := hFL σ h1 h2
  refine ⟨memF1_closed h1 fun τ hτ => (hM τ hτ).2.2.1.1,
    memB3Ua_closed h1 hl1 hF.lam_deriv.continuousAt.continuousWithinAt (hE σ h1 h2 hM hR)
      fun τ hτ => (hM τ hτ).2.2.1.2,
    memB4_closed h1 hF.t_deriv.continuousAt.continuousWithinAt (hArc σ h1 h2) (hR σ ⟨h1.le, le_rfl⟩)
      fun τ hτ => (hM τ hτ).2.1.2.2.2.2⟩

end fields

/-- info: 'CWFlow.Hairclip.Glue.monoArc_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms monoArc_eq

/-- info: 'CWFlow.Hairclip.Glue.memF1_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memF1_closed

/-- info: 'CWFlow.Hairclip.Glue.memB3Ua_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB3Ua_closed

/-- info: 'CWFlow.Hairclip.Glue.memB4_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB4_closed

/-- info: 'CWFlow.Hairclip.Glue.init_late_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_late_of

/-- info: 'CWFlow.Hairclip.Glue.late_closed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms late_closed_of

end CWFlow.Hairclip.Glue
