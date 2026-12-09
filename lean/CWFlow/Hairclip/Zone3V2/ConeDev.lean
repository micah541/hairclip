import CWFlow.Hairclip.Zone3V2.ConeT1

/-!
# Zone III v2, unit Z5a (cone regime), part 2: Lemma O in the members without a horizon premise

Unit Z5AP. Inputs from (F2) only (`Glue.frame_bounds`: `(1 − 4·10⁻⁶)(t − t₁) ≤ λ₁⁴`), no certified `ā`:

* `memberDev_cone'`, `memberDev_far'`: the deviations `devC`, `devF` (`H6.memberDev_of` applied to the same
  cylinders described with the unit `(1 + 10⁻⁵)λ₁`, `Glue.coneFam'`, `Glue.farFam'`, `ā = 0`; as `Glue.eta_cone`);
* `member_C0`: Lemma O's `C⁰` bound `|h(τ, y) − h(0, y)| ≤ d₀` on `|y| ≤ 1` for a B4 arc (`LemmaO.C0_bound`),
  and `member_h_le`: `|h(τ, y)| ≤ s₀|y| + d₀`;
* `meet_of_overlap_H`: `H6.meet_and_mem_of_handoff_overlap` with the arc height `H` and the end-face gap as
  premises (in place of the horizon; the proof is the same).
-/

open Set Real MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.H6

open CWFlow.Curve CWFlow.Hairclip.Chart Step3
open Gauge (Cyl GraphArc graphFn xiOf)
open LemmaO (dx HypA HypI Params coneP farP S11 B0 rr)

theorem meet_of_overlap_H {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c m : Cyl}
    {t₁ lam1 θc θm ac bc am bm t u₀ H : ℝ} {umc upc umm upm : ℝ → ℝ} {Fc Fm : OFamily}
    (hs0c : Fc.s0 ≤ 0.08) (hs0m : Fm.s0 ≤ 0.08)
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t)
    (hc_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θc (Fc.Lrel * lam1) Fc.X c)
    (hArc_c : ArcAt γ c t₁ θc ac bc) (hDc : OData Fc γ c t₁ ac bc)
    (hArc_m : ArcAt γ m t₁ θm am bm) (hDm : OData Fm γ m t₁ am bm)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hJm : GraphArc γ m t₁ t umm upm) (hθm : θm ∈ Icc (umm t₁) (upm t₁))
    (hAc : HypA c.X ((t - t₁) / c.L ^ 4) Fc.K Fc.K (graphFn γ c t₁ umc upc))
    (hu₀c : u₀ ∈ Icc (umc t₁) (upc t₁)) (hu₀m : u₀ ∈ Icc (umm t₁) (upm t₁))
    (hmxi : |m.xi (γ (t₁, u₀))| ≤ 3 / 2 * m.L)
    (hH_eta : ∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s), |c.eta (γ (s, u))| ≤ H)
    (hgap : (H + (0.08 * c.X) * c.L) * 0.16 < m.X * m.L - 3 / 2 * m.L) :
    0 < (c.e * (starRingEnd ℂ) m.e).re ∧
      |(c.e * (starRingEnd ℂ) m.e).im| ≤ 0.16 ∧
      |(c.e * (starRingEnd ℂ) m.e).im| < 4 * (c.e * (starRingEnd ℂ) m.e).re ∧
      (∀ s ∈ Icc t₁ t, max (umc s) (umm s) ≤ min (upc s) (upm s)) ∧
      (∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s),
        |m.xi (γ (s, u))| ≤ m.X * m.L → u ∈ Icc (umm s) (upm s)) := by
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hmac, hpbc⟩ := arcAt_unique (graphArc_slice hJc hht1) hArc_c.1 hθc hArc_c.2
  obtain ⟨hmam, hpbm⟩ := arcAt_unique (graphArc_slice hJm hht1) hArc_m.1 hθm hArc_m.2
  have hu₀c' : u₀ ∈ Icc ac bc := by simpa [hmac, hpbc] using hu₀c
  have hu₀m' : u₀ ∈ Icc am bm := by simpa [hmam, hpbm] using hu₀m
  obtain ⟨hcos, hsin, hang⟩ := axis_angle_of_common_pt hγ (hsub hht1) hArc_c.1 hArc_m.1 hDc hDm
    hu₀c' hu₀m' hs0c hs0m
  have h0 : max (umc t₁) (umm t₁) ≤ min (upc t₁) (upm t₁) :=
    max_le (le_min (hu₀c.1.trans hu₀c.2) (hu₀c.1.trans hu₀m.2))
      (le_min (hu₀m.1.trans hu₀c.2) (hu₀m.1.trans hu₀m.2))
  rcases eq_or_lt_of_le htt with hteq | hlt
  · refine ⟨hcos, hsin, hang, fun s hs => ?_, fun s hs u hu hxi => ?_⟩
    · have hs_eq : s = t₁ := le_antisymm (hs.2.trans hteq.ge) hs.1
      rw [hs_eq]
      exact h0
    · have hs_eq : s = t₁ := le_antisymm (hs.2.trans hteq.ge) hs.1
      rw [hs_eq] at hu hxi ⊢
      have hposc : ∀ v ∈ Icc (umc t₁) (upc t₁), 0 < pθ (xiOf m γ) (t₁, v) := by
        intro v hv
        have hv' : v ∈ Icc ac bc := by simpa [hmac, hpbc] using hv
        obtain ⟨hw, hws⟩ := slope_ratio_at_t1 hγ (hsub hht1) hArc_c.1 hDc.slope hv'
        have hws' : |((pθ γ (t₁, v) * (starRingEnd ℂ) c.e).im)| ≤
            (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re / 4 := by
          have h008 : Fc.s0 ≤ 1 / 4 := hs0c.trans (by norm_num)
          calc |(pθ γ (t₁, v) * (starRingEnd ℂ) c.e).im|
              ≤ Fc.s0 * (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re := hws
            _ ≤ 1 / 4 * (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re :=
                mul_le_mul_of_nonneg_right h008 hw.le
            _ = (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re / 4 := by ring
        rw [Gauge.pθ_xiOf hγ (hsub hht1) v]
        have he : pθ γ (t₁, v) * (starRingEnd ℂ) m.e =
            (pθ γ (t₁, v) * (starRingEnd ℂ) c.e) * (c.e * (starRingEnd ℂ) m.e) := by
          have h1 : (starRingEnd ℂ) c.e * c.e = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, c.norm_e]; simp
          calc pθ γ (t₁, v) * (starRingEnd ℂ) m.e =
                pθ γ (t₁, v) * ((starRingEnd ℂ) c.e * c.e) * (starRingEnd ℂ) m.e := by rw [h1, mul_one]
            _ = _ := by ring
        rw [he]
        exact re_mul_pos hw hws' hang
      have hxi' := abs_le.1 hxi
      exact mem_of_meet (F := xiOf m γ) hposc (hJm.pos t₁ hht1) (hJm.le t₁ hht1) h0 hu
        (by rw [hJm.left t₁ hht1]; exact hxi'.1) (by rw [hJm.right t₁ hht1]; exact hxi'.2)
  · have hcxi : |c.xi (γ (t₁, u₀))| ≤ c.X * c.L := by
      have hFu : xiOf c γ (t₁, u₀) ∈ Icc (-(c.X * c.L)) (c.X * c.L) := by
        rw [← MonoArc.image_eq hJc hht1]; exact ⟨u₀, hu₀c, rfl⟩
      exact abs_le.2 hFu
    have hceta : |c.eta (γ (t₁, u₀))| ≤ (0.08 * c.X) * c.L := by
      have hx : c.xi (γ (t₁, u₀)) / c.L ∈ Icc (-c.X) c.X := by
        have := abs_le.1 hcxi
        exact ⟨by rw [le_div_iff₀ c.L_pos]; linarith, by rw [div_le_iff₀ c.L_pos]; linarith⟩
      have hsp := Gauge.graphFn_spec hArc_c.1 (τ := 0) (x := c.xi (γ (t₁, u₀)) / c.L)
        (by rw [sub_self, zero_div]; exact ⟨le_rfl, le_rfl⟩) hx
      obtain ⟨u', hu', hxi', heta', huniq⟩ := hsp
      have hu_eq : u₀ = u' := huniq u₀ (by simpa [mul_zero, add_zero] using hu₀c')
        (by rw [mul_zero, add_zero, mul_div_cancel₀ _ c.L_pos.ne'])
      have heq0 : c.eta (γ (t₁, u₀)) / c.L = h0Fn γ c t₁ ac bc (0, c.xi (γ (t₁, u₀)) / c.L) := by
        unfold h0Fn; rw [heta', ← hu_eq, mul_zero, add_zero]
      have h0b := h0Fn_abs_le hγ (hsub hht1) hc_mem.1 hArc_c hDc hx
      have h1 : |c.eta (γ (t₁, u₀))| / c.L ≤ Fc.s0 * |c.xi (γ (t₁, u₀)) / c.L| := by
        calc |c.eta (γ (t₁, u₀))| / c.L = |c.eta (γ (t₁, u₀)) / c.L| := by rw [abs_div, abs_of_pos c.L_pos]
          _ = |h0Fn γ c t₁ ac bc (0, c.xi (γ (t₁, u₀)) / c.L)| := by rw [heq0]
          _ ≤ Fc.s0 * |c.xi (γ (t₁, u₀)) / c.L| := h0b
      have h2 : |c.xi (γ (t₁, u₀)) / c.L| ≤ c.X := by
        rw [abs_div, abs_of_pos c.L_pos, div_le_iff₀ c.L_pos]; exact hcxi
      have h3 : Fc.s0 * |c.xi (γ (t₁, u₀)) / c.L| ≤ 0.08 * c.X :=
        mul_le_mul hs0c h2 (abs_nonneg _) (by norm_num)
      rw [div_le_iff₀ c.L_pos] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 c.L_pos.le)
    have hfaces := endFaces_disjoint_of_common_pt hcxi hceta hmxi hcos.le hsin (by norm_num) hgap
    have hnoend := noEndMeet_of_faces hJc hJm hfaces hH_eta
    have hmeet := lemmaO4_meet hJc hJm h0 hnoend
    refine ⟨hcos, hsin, hang, hmeet, fun s hs u hu hxi =>
      lemmaO4_mem hγ hsub hlt hJc hJm hAc.slope hang hs (hmeet s hs) hu hxi⟩
end CWFlow.Hairclip.H6

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t : ℝ}

/-- The cylinder time of `[t₁, t]` from (F2). -/
theorem tratio {L Lr : ℝ} (hl : 0 < lam1) (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (hL : L = Lr * lam1) (hLr : 0 < Lr) : (t - t₁) / L ^ 4 ≤ 1 / (Lr ^ 4 * (1 - 4 / 1000000)) := by
  have hL4 : 0 < L ^ 4 := by rw [hL]; positivity
  rw [div_le_div_iff₀ hL4 (by positivity), hL, mul_pow]
  have h4 : 0 < Lr ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left htime h4.le
  nlinarith

theorem tratio_cone {L : ℝ} (hl : 0 < lam1) (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (hL : L = 50 * lam1) : (t - t₁) / L ^ 4 ≤ 1.6001e-7 :=
  (tratio hl htime hL (by norm_num)).trans (by norm_num)

theorem tratio_far {L : ℝ} (hl : 0 < lam1) (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (hL : L = 113 * lam1) : (t - t₁) / L ^ 4 ≤ 6.134e-9 :=
  (tratio hl htime hL (by norm_num)).trans (by norm_num)

/-! ### The deviations from (F2) -/

theorem memberDev_cone' {Θ : Set ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4) (h5 : OHandOff coneFam γ t₁ lam1 Θ)
    (hB : OApriori coneFam γ t₁ lam1 Θ t) : MemberDev coneFam γ t₁ lam1 Θ t devC := by
  set l' := lam1 * (100001 / 100000)
  have hc : ∀ θc C, IsMemberCyl (fun θ => γ (t₁, θ)) θc (Glue.coneFam'.Lrel * l') Glue.coneFam'.X C ↔
      IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X C := by
    intro θc C
    have e : Glue.coneFam'.Lrel * l' = coneFam.Lrel * lam1 := by
      simp only [l', Glue.coneFam', coneFam]; ring
    rw [e]; rfl
  have h5' : OHandOff Glue.coneFam' γ t₁ l' Θ := fun θc hθ C hC => by
    obtain ⟨a, b, hA, hD⟩ := h5 θc hθ C ((hc θc C).1 hC)
    exact ⟨a, b, hA, ⟨hD.hI, hD.slope, hD.curv, hD.l2⟩⟩
  have hB' : OApriori Glue.coneFam' γ t₁ l' Θ t := fun θc hθ C hC => hB θc hθ C ((hc θc C).1 hC)
  have h := memberDev_of (c1 := 1870 / 100) (c2 := 9887 / 100) (c3 := 3574) (ρ := 1.6001e-7)
    (q := 4.0002e-4) (d3 := 0.023915) LemmaO.coneP hγ hsub htt (Glue.horizon_shift hl htime) h5' hB'
    (by norm_num [Glue.coneFam']) LemmaO.lemmaO_numbers_cone.1 LemmaO.cone_adm
    (by norm_num [Glue.coneFam', LemmaO.coneP]) (by norm_num [Glue.coneFam', LemmaO.coneP]) rfl
    (by norm_num [Glue.coneFam', LemmaO.coneP])
    LemmaO.lemmaO_numbers_cone.2.1 LemmaO.lemmaO_numbers_cone.2.2.1 LemmaO.lemmaO_numbers_cone.2.2.2.1
    (by norm_num) (by unfold timeRatio Glue.coneFam'; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro θc hθ C hC
  obtain ⟨um, up, h1, h2, h3, h4⟩ := h θc hθ C ((hc θc C).2 hC)
  refine ⟨um, up, h1, h2, h3, fun τ hτ => ?_⟩
  obtain ⟨hp, hi⟩ := h4 τ hτ
  exact ⟨fun x hx => ⟨(hp x hx).1.trans (by norm_num [devC]), (hp x hx).2.trans (by norm_num [devC])⟩,
    hi.trans (by norm_num [devC])⟩

theorem memberDev_far' {Θ : Set ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4) (h5 : OHandOff farFam γ t₁ lam1 Θ)
    (hB : OApriori farFam γ t₁ lam1 Θ t) : MemberDev farFam γ t₁ lam1 Θ t devF := by
  set l' := lam1 * (100001 / 100000)
  have hc : ∀ θc C, IsMemberCyl (fun θ => γ (t₁, θ)) θc (Glue.farFam'.Lrel * l') Glue.farFam'.X C ↔
      IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X C := by
    intro θc C
    have e : Glue.farFam'.Lrel * l' = farFam.Lrel * lam1 := by
      simp only [l', Glue.farFam', farFam]; ring
    rw [e]; rfl
  have h5' : OHandOff Glue.farFam' γ t₁ l' Θ := fun θc hθ C hC => by
    obtain ⟨a, b, hA, hD⟩ := h5 θc hθ C ((hc θc C).1 hC)
    exact ⟨a, b, hA, ⟨hD.hI, hD.slope, hD.curv, hD.l2⟩⟩
  have hB' : OApriori Glue.farFam' γ t₁ l' Θ t := fun θc hθ C hC => hB θc hθ C ((hc θc C).1 hC)
  have h := memberDev_of (c1 := 5583 / 100) (c2 := 48639 / 100) (c3 := 134945) (ρ := 6.134e-9)
    (q := 7.8321e-5) (d3 := 0.028771) LemmaO.farP hγ hsub htt (Glue.horizon_shift hl htime) h5' hB'
    (by norm_num [Glue.farFam']) LemmaO.lemmaO_numbers_far.1 LemmaO.far_adm
    (by norm_num [Glue.farFam', LemmaO.farP]) (by norm_num [Glue.farFam', LemmaO.farP]) rfl
    (by norm_num [Glue.farFam', LemmaO.farP])
    LemmaO.lemmaO_numbers_far.2.1 LemmaO.lemmaO_numbers_far.2.2.1 LemmaO.lemmaO_numbers_far.2.2.2.1
    (by norm_num) (by unfold timeRatio Glue.farFam'; norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro θc hθ C hC
  obtain ⟨um, up, h1, h2, h3, h4⟩ := h θc hθ C ((hc θc C).2 hC)
  refine ⟨um, up, h1, h2, h3, fun τ hτ => ?_⟩
  obtain ⟨hp, hi⟩ := h4 τ hτ
  exact ⟨fun x hx => ⟨(hp x hx).1.trans (by norm_num [devF]), (hp x hx).2.trans (by norm_num [devF])⟩,
    hi.trans (by norm_num [devF])⟩

/-! ### Lemma O's `C⁰` bound in a member -/

theorem member_C0 {Fc : OFamily} {P : Params} {ρ d0 : ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I)
    (htt : t₁ ≤ t) {c : Cyl} {θc ac bc : ℝ} {umc upc : ℝ → ℝ}
    (hArc : ArcAt γ c t₁ θc ac bc) (hD : OData Fc γ c t₁ ac bc)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hAc : HypA c.X ((t - t₁) / c.L ^ 4) Fc.K Fc.K (graphFn γ c t₁ umc upc))
    (hadm : P.Admissible) (hX : c.X = P.X) (hFK : Fc.K = P.K2) (hK3 : P.K3 = P.K2) (hFM : Fc.M = P.M)
    (hT : (t - t₁) / c.L ^ 4 ≤ ρ) (hd0 : P.C0 ρ * √ρ ≤ d0) (hd0n : 0 ≤ d0) :
    ∀ τ ∈ Icc 0 ((t - t₁) / c.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |graphFn γ c t₁ umc upc (τ, y) - graphFn γ c t₁ umc upc (0, y)| ≤ d0 := by
  intro τ hτ y hy
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJc hht1) hArc.1 hθc hArc.2
  rcases eq_or_lt_of_le htt with he | hlt
  · have hτ0 : τ = 0 := by
      apply le_antisymm _ hτ.1
      have := hτ.2; rw [← he, sub_self, zero_div] at this; exact this
    rw [hτ0, sub_self, abs_zero]; exact hd0n
  · have hI0 := hypI_cast hD.hI hX hFM
    have hI : HypI P.X P.M (graphFn γ c t₁ umc upc) :=
      ⟨fun j h1j hj4 z hz => (dx_zero hma hpb j z).symm ▸ hI0.jets j h1j hj4 z hz,
        by simp only [dx_zero hma hpb]; exact hI0.fifth⟩
    have hA' : HypA P.X ((t - t₁) / c.L ^ 4) P.K2 P.K3 (graphFn γ c t₁ umc upc) := by
      rw [hK3]; exact hypA_cast hAc hX hFK
    have hcdf := Gauge.graphGauge I γ c t₁ t umc upc hγ hsub hlt hJc
    rw [hX] at hcdf
    have hO : LemmaO.OHyp P ((t - t₁) / c.L ^ 4) (graphFn γ c t₁ umc upc) := ⟨hadm, hcdf, hA', hI⟩
    have hC0_mono : P.C0 ((t - t₁) / c.L ^ 4) ≤ P.C0 ρ := by
      unfold Params.C0 Params.Gam Params.lam LemmaO.B0 LemmaO.rr
      have hK3_nn : 0 ≤ P.K3 := hadm.2.2.2
      have hsqt : √((t - t₁) / c.L ^ 4) ≤ √ρ := Real.sqrt_le_sqrt hT
      gcongr
    have hb := LemmaO.C0_bound hO hτ hy
    have hC0_nn : 0 ≤ P.C0 ((t - t₁) / c.L ^ 4) := by
      unfold Params.C0 Params.Gam Params.lam LemmaO.B0 LemmaO.rr
      have hK3_nn : 0 ≤ P.K3 := hadm.2.2.2
      positivity
    calc _ ≤ P.C0 ((t - t₁) / c.L ^ 4) * √τ := hb
      _ ≤ P.C0 ρ * √ρ :=
          mul_le_mul hC0_mono (Real.sqrt_le_sqrt (hτ.2.trans hT)) (Real.sqrt_nonneg _)
            (hC0_nn.trans hC0_mono)
      _ ≤ d0 := hd0

/-- `|h(τ, y)| ≤ s₀|y| + d₀` on `|y| ≤ 1` (data slope at `t₁` and the `C⁰` bound). -/
theorem member_h_le {Fc : OFamily} {d0 : ℝ} (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I)
    (htt : t₁ ≤ t) {c : Cyl} {θc ac bc : ℝ} {umc upc : ℝ → ℝ} (hcz : c.z0 = γ (t₁, θc))
    (hArc : ArcAt γ c t₁ θc ac bc) (hD : OData Fc γ c t₁ ac bc)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁)) (hX1 : 1 ≤ c.X)
    (hC0 : ∀ τ ∈ Icc 0 ((t - t₁) / c.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |graphFn γ c t₁ umc upc (τ, y) - graphFn γ c t₁ umc upc (0, y)| ≤ d0) :
    ∀ τ ∈ Icc 0 ((t - t₁) / c.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |graphFn γ c t₁ umc upc (τ, y)| ≤ Fc.s0 * |y| + d0 := by
  intro τ hτ y hy
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJc hht1) hArc.1 hθc hArc.2
  have hyX : y ∈ Icc (-c.X) c.X := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h0 := h0Fn_abs_le hγ (hsub hht1) hcz hArc hD hyX
  have h0' : |graphFn γ c t₁ umc upc (0, y)| ≤ Fc.s0 * |y| := by
    rw [graphFn_zero hma hpb y]; exact h0
  have h1 := hC0 τ hτ y hy
  calc |graphFn γ c t₁ umc upc (τ, y)|
      = |(graphFn γ c t₁ umc upc (τ, y) - graphFn γ c t₁ umc upc (0, y)) +
          graphFn γ c t₁ umc upc (0, y)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ d0 + Fc.s0 * |y| := add_le_add h1 h0'
    _ = _ := by ring

end CWFlow.Hairclip.Zone3V2.Cone
