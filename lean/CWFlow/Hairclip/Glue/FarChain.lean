import CWFlow.Hairclip.Glue.FarRayEnd

/-!
# Far/energy M5: the far-arc chain covers the far arm

`SCOPE_FAR_ENERGY.md` §4, module M5 (planned name `FarEnergy/FarChain.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §55.

**STATUS: compiled 2026-12-08** (`lake build CWFlow.Hairclip.Glue.FarChain`, LEAN_NUM_THREADS=1; axiom guards below).

## Feasibility (the risk flagged in §54)
`H6.meet_and_mem_of_handoff_overlap` takes `H6.Horizon` (`ā ≤ 2.14·10⁻⁷`) and the literal families. Its proof uses
the horizon ONLY for the arc-height bound (`arc_eta_le_of_C0`). Along the bootstrap, (F2) gives
`(1 − 4·10⁻⁶)(t − t₁) ≤ λ₁⁴` (`frame_bounds`), and `Zone3CoverLate.eta_far` already turns this into
`|η_c| ≤ 56.606 λ₁` for a far member (time ratio `(1/113)⁴/(1 − 4·10⁻⁶) ≈ 6.1332·10⁻⁹ ≤ 6.134·10⁻⁹`).
So `far_arcs_meet` below is a copy of the meeting half for far–far pairs, with `eta_far` in place of the horizon.
End-face margin, with shared point `u₀ = θm` (so `ξ_m(γ(t₁, u₀)) = 0`):
`(56.606 + 0.08·2·113)·0.16 λ₁ = 11.95 λ₁ < 2·113 λ₁ = 226 λ₁` (margin ×18.9; ×4.7 even with `|ξ_m| ≤ 1.5 L_m`).

## The chain
* `mem_arc_near`: if `|γ(t₁, φ) − γ(t₁, θc)| < X L` along `[θc, θm]`, then `θm ∈ J_c(t₁)`.
* Continuity of `γ(t₁, ·)` at `θc` gives a `δ` with this, so centres `m` with `|m − θc| < δ` have arcs meeting
  `J_c(s)` for all `s ∈ [t₁, t]` (`far_arcs_meet`).
* `cover_of_locally_meeting` (pure topology): a family of intervals indexed by a preconnected set with locally
  meeting members covers `uIcc p q` whenever `p` and `q` lie in members. Proof: otherwise `c ↦ (hi c < x)` is locally
  constant, hence constant on the connected index set, contradicting the two ends.
* `farArm_cover`: generic statement (H5 far + B4 far + F2 time bound).
* `farArm_cover_of`, `farArm_kfar_of`: bootstrap form, ends `ϑ(σ, Ymax σ)` (M6, `rayEnd_farArc_of`) and `θend` (M4).
  The mirror arm comes from `FarSym.abs_curv_reflect`.
* `farArm_kfar_bsCanon`: for `bsCanon`, premises those of `zone3Cover_bsCanon` (+ `hK`).

No new hypothesis, no certificate, no `def … : Prop`.
-/

open Set Filter Topology Real
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue.FarChain

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart CWFlow.Hairclip.Gauge Step3 U1P

/-! ### 1. Pure topology: a locally meeting family of intervals covers -/

/-- **A family of closed intervals `[lo c, hi c]` over a preconnected index set whose members meet their
neighbours covers `uIcc p q`** whenever `p` and `q` lie in members. -/
theorem cover_of_locally_meeting {Θ : Set ℝ} (hΘ : IsPreconnected Θ) {lo hi : ℝ → ℝ}
    (hloc : ∀ c ∈ Θ, ∃ δ > 0, ∀ m ∈ Θ, |m - c| < δ → max (lo c) (lo m) ≤ min (hi c) (hi m))
    {c₀ c₁ p q : ℝ} (hc₀ : c₀ ∈ Θ) (hc₁ : c₁ ∈ Θ) (hp : p ∈ Icc (lo c₀) (hi c₀))
    (hq : q ∈ Icc (lo c₁) (hi c₁)) :
    ∀ x ∈ uIcc p q, ∃ c ∈ Θ, x ∈ Icc (lo c) (hi c) := by
  intro x hx
  by_contra hno
  have hno' : ∀ c ∈ Θ, x ∉ Icc (lo c) (hi c) := fun c hc hxc => hno ⟨c, hc, hxc⟩
  have hside : ∀ c ∈ Θ, ∀ m ∈ Θ, max (lo c) (lo m) ≤ min (hi c) (hi m) → (hi c < x ↔ hi m < x) := by
    intro c hc m hm hmeet
    have a1 : lo c ≤ hi m := (le_max_left _ _).trans (hmeet.trans (min_le_right _ _))
    have a2 : lo m ≤ hi c := (le_max_right _ _).trans (hmeet.trans (min_le_left _ _))
    constructor
    · intro hcx
      by_contra hmx
      exact hno' m hm ⟨by linarith, not_lt.1 hmx⟩
    · intro hmx
      by_contra hcx
      exact hno' c hc ⟨by linarith, not_lt.1 hcx⟩
  set f : ℝ → Bool := fun c => decide (hi c < x) with hfdef
  have hf : ContinuousOn f Θ := by
    intro c hc
    show Filter.Tendsto f (𝓝[Θ] c) (𝓝 (f c))
    rw [nhds_discrete, Filter.tendsto_pure]
    obtain ⟨δ, hδ, hδ'⟩ := hloc c hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun m hmd hm => ?_⟩
    rw [Real.dist_eq] at hmd
    simp only [hfdef, decide_eq_decide]
    exact (hside c hc m hm (hδ' m hm hmd)).symm
  have hconst : f c₀ = f c₁ := hΘ.constant hf hc₀ hc₁
  simp only [hfdef, decide_eq_decide] at hconst
  rcases mem_uIcc.1 hx with ⟨hpx, hxq⟩ | ⟨hqx, hxp⟩
  · have a : hi c₀ < x := by
      by_contra h; exact hno' c₀ hc₀ ⟨hp.1.trans hpx, not_lt.1 h⟩
    exact (not_lt.2 (hxq.trans hq.2)) (hconst.1 a)
  · have a : hi c₁ < x := by
      by_contra h; exact hno' c₁ hc₁ ⟨hq.1.trans hqx, not_lt.1 h⟩
    exact (not_lt.2 (hxp.trans hp.2)) (hconst.2 a)

/-! ### 2. Nearby centres lie on the arc at `t₁` -/

/-- `|ξ_C(z)| ≤ |z − z₀|`. -/
theorem abs_xi_le (C : Cyl) (z : ℂ) : |C.xi z| ≤ ‖z - C.z0‖ := by
  have h := Complex.abs_re_le_norm ((z - C.z0) * (starRingEnd ℂ) C.e)
  rwa [norm_mul, Complex.norm_conj, C.norm_e, mul_one] at h

/-- If the curve at `t₁` stays within `X L` of the centre point along `[θc, θm]`, then `θm ∈ J(t₁)`. -/
theorem mem_arc_near {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb t₁ θc θm : ℝ} {um up : ℝ → ℝ}
    (hJ : GraphArc γ C ta tb um up) (ht₁ : t₁ ∈ Icc ta tb) (hz0 : C.z0 = γ (t₁, θc))
    (hθc : θc ∈ Icc (um t₁) (up t₁))
    (hnear : ∀ φ ∈ uIcc θc θm, ‖γ (t₁, φ) - γ (t₁, θc)‖ < C.X * C.L) :
    θm ∈ Icc (um t₁) (up t₁) :=
  mem_arc_of_preconnected' (T := fun _ => t₁) (Φ := fun φ => φ) hJ isPreconnected_uIcc continuousOn_const
    (fun _ _ => ht₁) continuousOn_id
    (fun φ hφ _ => lt_of_le_of_lt ((abs_xi_le C _).trans_eq (by rw [hz0])) (hnear φ hφ))
    left_mem_uIcc right_mem_uIcc hθc

/-! ### 3. Two far arcs sharing a point at `t₁` meet on `[t₁, t]` (bootstrap time bound) -/

/-- **Generalised `H6.meet_and_mem_of_handoff_overlap` (meeting half), far–far, with the (F2) time bound**
`(1 − 4·10⁻⁶)(t − t₁) ≤ λ₁⁴` instead of `H6.Horizon`. The shared point is the centre `θm` of `m`. -/
theorem far_arcs_meet {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c m : Cyl}
    {t₁ lam1 θc θm ac bc am bm t : ℝ} {umc upc umm upm : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (hc_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X c)
    (hm_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θm (farFam.Lrel * lam1) farFam.X m)
    (hArc_c : ArcAt γ c t₁ θc ac bc) (hDc : OData farFam γ c t₁ ac bc)
    (hArc_m : ArcAt γ m t₁ θm am bm) (hDm : OData farFam γ m t₁ am bm)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hJm : GraphArc γ m t₁ t umm upm) (hθm : θm ∈ Icc (umm t₁) (upm t₁))
    (hAc : LemmaO.HypA c.X ((t - t₁) / c.L ^ 4) farFam.K farFam.K (graphFn γ c t₁ umc upc))
    (hmc : θm ∈ Icc (umc t₁) (upc t₁)) :
    ∀ s ∈ Icc t₁ t, max (umc s) (umm s) ≤ min (upc s) (upm s) := by
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hmac, hpbc⟩ := H6.arcAt_unique (H6.graphArc_slice hJc hht1) hArc_c.1 hθc hArc_c.2
  obtain ⟨hmam, hpbm⟩ := H6.arcAt_unique (H6.graphArc_slice hJm hht1) hArc_m.1 hθm hArc_m.2
  have hu₀c' : θm ∈ Icc ac bc := by simpa [hmac, hpbc] using hmc
  have hu₀m' : θm ∈ Icc am bm := by simpa [hmam, hpbm] using hθm
  have hs0 : farFam.s0 ≤ 0.08 := by norm_num [farFam]
  obtain ⟨hcos, hsin, -⟩ := H6.axis_angle_of_common_pt hγ (hsub hht1) hArc_c.1 hArc_m.1 hDc hDm
    hu₀c' hu₀m' hs0 hs0
  have h0 : max (umc t₁) (umm t₁) ≤ min (upc t₁) (upm t₁) :=
    max_le (le_min (hmc.1.trans hmc.2) (hmc.1.trans hθm.2))
      (le_min (hθm.1.trans hmc.2) (hθm.1.trans hθm.2))
  rcases eq_or_lt_of_le htt with hteq | _
  · intro s hs
    have hs_eq : s = t₁ := le_antisymm (hs.2.trans hteq.ge) hs.1
    rw [hs_eq]; exact h0
  · have hcxi : |c.xi (γ (t₁, θm))| ≤ c.X * c.L := by
      have hFu : xiOf c γ (t₁, θm) ∈ Icc (-(c.X * c.L)) (c.X * c.L) := by
        rw [← MonoArc.image_eq hJc hht1]; exact ⟨θm, hmc, rfl⟩
      exact abs_le.2 hFu
    have hceta : |c.eta (γ (t₁, θm))| ≤ (0.08 * c.X) * c.L := by
      have hx : c.xi (γ (t₁, θm)) / c.L ∈ Icc (-c.X) c.X := by
        have := abs_le.1 hcxi
        exact ⟨by rw [le_div_iff₀ c.L_pos]; linarith, by rw [div_le_iff₀ c.L_pos]; linarith⟩
      have hsp := Gauge.graphFn_spec hArc_c.1 (τ := 0) (x := c.xi (γ (t₁, θm)) / c.L)
        (by rw [sub_self, zero_div]; exact ⟨le_rfl, le_rfl⟩) hx
      obtain ⟨u', hu', hxi', heta', huniq⟩ := hsp
      have hu_eq : θm = u' := huniq θm (by simpa [mul_zero, add_zero] using hu₀c')
        (by rw [mul_zero, add_zero, mul_div_cancel₀ _ c.L_pos.ne'])
      have heq0 : c.eta (γ (t₁, θm)) / c.L = h0Fn γ c t₁ ac bc (0, c.xi (γ (t₁, θm)) / c.L) := by
        unfold h0Fn; rw [heta', ← hu_eq, mul_zero, add_zero]
      have h0b := H6.h0Fn_abs_le hγ (hsub hht1) hc_mem.1 hArc_c hDc hx
      have h1 : |c.eta (γ (t₁, θm))| / c.L ≤ farFam.s0 * |c.xi (γ (t₁, θm)) / c.L| := by
        calc |c.eta (γ (t₁, θm))| / c.L = |c.eta (γ (t₁, θm)) / c.L| := by
              rw [abs_div, abs_of_pos c.L_pos]
          _ = |h0Fn γ c t₁ ac bc (0, c.xi (γ (t₁, θm)) / c.L)| := by rw [heq0]
          _ ≤ farFam.s0 * |c.xi (γ (t₁, θm)) / c.L| := h0b
      have h2 : |c.xi (γ (t₁, θm)) / c.L| ≤ c.X := by
        rw [abs_div, abs_of_pos c.L_pos, div_le_iff₀ c.L_pos]; exact hcxi
      have h3 : farFam.s0 * |c.xi (γ (t₁, θm)) / c.L| ≤ 0.08 * c.X :=
        mul_le_mul hs0 h2 (abs_nonneg _) (by norm_num)
      rw [div_le_iff₀ c.L_pos] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 c.L_pos.le)
    have hmz : m.z0 = γ (t₁, θm) := hm_mem.1
    have hmxi : |m.xi (γ (t₁, θm))| ≤ 0 := by
      show |((γ (t₁, θm) - m.z0) * (starRingEnd ℂ) m.e).re| ≤ 0
      rw [hmz, sub_self, zero_mul, Complex.zero_re, abs_zero]
    have heta := eta_far hγ hsub htt hl htime hc_mem hArc_c hDc hJc hθc hAc
    have hcL : c.L = 113 * lam1 := by rw [hc_mem.2.2.1]; norm_num [farFam]
    have hcX : c.X = 2 := hc_mem.2.2.2
    have hmL : m.L = 113 * lam1 := by rw [hm_mem.2.2.1]; norm_num [farFam]
    have hmX : m.X = 2 := hm_mem.2.2.2
    have hgap : (56.606 * lam1 + (0.08 * c.X) * c.L) * 0.16 < m.X * m.L - 0 := by
      rw [hcL, hcX, hmL, hmX]; nlinarith
    have hfaces := H6.endFaces_disjoint_of_common_pt hcxi hceta hmxi hcos.le hsin (by norm_num) hgap
    have hnoend := H6.noEndMeet_of_faces hJc hJm hfaces heta
    exact H6.lemmaO4_meet hJc hJm h0 hnoend

/-! ### 4. The generic far-arm cover -/

/-- **M5, generic form.** Under (H5) and B4 for the far family on `[t₁, t]` and the (F2) time bound: if `p` lies on
the B4 arc of a far centre `c₀` at `t` and `q` on that of a far centre `c₁`, then every parameter between `p` and `q`
lies on the B4 arc at `t` of some far centre. -/
theorem farArm_cover {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ t lam1 θend : ℝ} {ϑ₁ : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (h5 : OHandOff farFam γ t₁ lam1 (farCentres ϑ₁ θend))
    (hB : OApriori farFam γ t₁ lam1 (farCentres ϑ₁ θend) t)
    {c₀ c₁ p q : ℝ} (hc₀ : c₀ ∈ farCentres ϑ₁ θend) (hc₁ : c₁ ∈ farCentres ϑ₁ θend)
    (hp : ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) c₀ (farFam.Lrel * lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ c₀ ∈ Icc (um t₁) (up t₁) ∧ p ∈ Icc (um t) (up t))
    (hq : ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) c₁ (farFam.Lrel * lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ c₁ ∈ Icc (um t₁) (up t₁) ∧ q ∈ Icc (um t) (up t)) :
    ∀ x ∈ uIcc p q, ∃ θc ∈ farCentres ϑ₁ θend, ∃ C : Cyl,
      IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X C ∧
      ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
        LemmaO.HypA C.X ((t - t₁) / C.L ^ 4) farFam.K farFam.K (graphFn γ C t₁ um up) ∧
        x ∈ Icc (um t) (up t) := by
  have ht₁I : t₁ ∈ I := hsub ⟨le_rfl, htt⟩
  have hLpos : 0 < farFam.Lrel * lam1 := mul_pos (by norm_num [farFam]) hl
  have hXpos : (0 : ℝ) < farFam.X := by norm_num [farFam]
  have hCyl : ∀ c : ℝ, ∃ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) c (farFam.Lrel * lam1) farFam.X C :=
    fun c => FarEndArc.exists_memberCyl (hγ.reg t₁ ht₁I c) hLpos hXpos
  choose Cf hCf using hCyl
  have hArcs : ∀ c ∈ farCentres ϑ₁ θend, ∃ um up : ℝ → ℝ, GraphArc γ (Cf c) t₁ t um up ∧
      c ∈ Icc (um t₁) (up t₁) ∧
      LemmaO.HypA (Cf c).X ((t - t₁) / (Cf c).L ^ 4) farFam.K farFam.K (graphFn γ (Cf c) t₁ um up) :=
    fun c hc => hB c hc (Cf c) (hCf c)
  choose! umf upf hJf hθf hAf using hArcs
  have hData : ∀ c ∈ farCentres ϑ₁ θend, ∃ a b : ℝ, ArcAt γ (Cf c) t₁ c a b ∧ OData farFam γ (Cf c) t₁ a b :=
    fun c hc => h5 c hc (Cf c) (hCf c)
  choose! af bf hArcf hDf using hData
  have hloc : ∀ c ∈ farCentres ϑ₁ θend, ∃ δ > 0, ∀ m ∈ farCentres ϑ₁ θend, |m - c| < δ →
      max (umf c t) (umf m t) ≤ min (upf c t) (upf m t) := by
    intro c hc
    have hcont : ContinuousAt (fun φ => γ (t₁, φ)) c := (hγ.slice_contDiff ht₁I).continuous.continuousAt
    have hXL : 0 < (Cf c).X * (Cf c).L := mul_pos (Cf c).X_pos (Cf c).L_pos
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont _ hXL
    refine ⟨δ, hδ, fun m hm hmc => ?_⟩
    have hnear : ∀ φ ∈ uIcc c m, ‖γ (t₁, φ) - γ (t₁, c)‖ < (Cf c).X * (Cf c).L := by
      intro φ hφ
      have h1 : |φ - c| < δ := (abs_sub_left_of_mem_uIcc hφ).trans_lt hmc
      have h2 := hδ' (x := φ) (by rwa [Real.dist_eq])
      rwa [dist_eq_norm] at h2
    have hmc' : m ∈ Icc (umf c t₁) (upf c t₁) :=
      mem_arc_near (hJf c hc) ⟨le_rfl, htt⟩ (hCf c).1 (hθf c hc) hnear
    exact far_arcs_meet hγ hsub htt hl htime (hCf c) (hCf m) (hArcf c hc) (hDf c hc) (hArcf m hm)
      (hDf m hm) (hJf c hc) (hθf c hc) (hJf m hm) (hθf m hm) (hAf c hc) hmc' t ⟨htt, le_rfl⟩
  obtain ⟨um0, up0, hJ0, hθ0, hp0⟩ := hp (Cf c₀) (hCf c₀)
  have hp' : p ∈ Icc (umf c₀ t) (upf c₀ t) :=
    mem_arc_transfer hγ hsub htt (hJf c₀ hc₀) hJ0 (hθf c₀ hc₀) hθ0 hp0
  obtain ⟨um1, up1, hJ1, hθ1, hq1⟩ := hq (Cf c₁) (hCf c₁)
  have hq' : q ∈ Icc (umf c₁ t) (upf c₁ t) :=
    mem_arc_transfer hγ hsub htt (hJf c₁ hc₁) hJ1 (hθf c₁ hc₁) hθ1 hq1
  have hpre : IsPreconnected (farCentres ϑ₁ θend) := by
    unfold farCentres; exact isPreconnected_uIcc
  intro x hx
  obtain ⟨c, hc, hxc⟩ :=
    cover_of_locally_meeting (lo := fun c => umf c t) (hi := fun c => upf c t) hpre hloc hc₀ hc₁ hp' hq' x hx
  exact ⟨c, hc, Cf c, hCf c, umf c, upf c, hJf c hc, hθf c hc, hAf c hc, hxc⟩

/-! ### 5. Bootstrap form -/

section Boot

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
  {σ : ℝ}

/-- **M5 (`SCOPE_FAR_ENERGY.md`), bootstrap form**: at `t(σ)`, every parameter between the ray-chart end
`ϑ(σ, Ymax σ)` and the far end `θend` lies on the B4 arc of some far centre.
Premises: those of `FarRayEnd.rayEnd_farArc_of` and the symmetry `U1.SymAbout` (for M4). -/
theorem farArm_cover_of {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwin : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ σ yG0 B.Ymax)) :
    ∀ x ∈ uIcc (B.ϑ (σ, B.Ymax σ)) B.θend, ∃ θc ∈ farCentres B.ϑ₁ B.θend, ∃ C : Cyl,
      IsMemberCyl (fun θ' => γ (B.t1, θ')) θc (farFam.Lrel * B.lam1) farFam.X C ∧
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P σ).t um up ∧ θc ∈ Icc (um B.t1) (up B.t1) ∧
        LemmaO.HypA C.X (((B.P σ).t - B.t1) / C.L ^ 4) farFam.K farFam.K (graphFn γ C B.t1 um up) ∧
        x ∈ Icc (um (B.P σ).t) (up (B.P σ).t) := by
  have hσI : σ ∈ Icc B.τ₁ σ := ⟨hστ, le_rfl⟩
  have hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ := fun τ hτ => (hBS τ hτ).2.1.2.1
  obtain ⟨htm, -, -, hhor⟩ := frame_bounds hστ hFL hlam hF2
  have hl : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have htt : B.t1 ≤ (B.P σ).t := (htm σ hσI).1
  have h5 := h5_of_handOff hid H
  have hB4 : MemB4 γ B σ := (hBS σ hσI).2.1.2.2.2.2
  have he : B.θend = θ₀ + π ∨ B.θend = θ₀ - π := by rw [hid.2.2.2.2.2.2]; exact H.far_end.1
  have hmemE : B.θend ∈ farCentres B.ϑ₁ B.θend := right_mem_uIcc
  obtain ⟨hmem0, hray⟩ := FarRayEnd.rayEnd_farArc_of (Kfar := 0.0036 / B.lam1) hγ ht hid H hστ hwin hFL hlam
    hBS hϑc le_rfl
  refine farArm_cover hγ hwin htt hl hhor h5.2 hB4.2 hmem0 hmemE ?_ ?_
  · intro C hC
    obtain ⟨um, up, hJ, hθ, -, hp, -⟩ := hray C hC
    exact ⟨um, up, hJ, hθ, hp⟩
  · intro C hC
    obtain ⟨um, up, hJ, hθ, -⟩ := hB4.2 _ hmemE C hC
    exact ⟨um, up, hJ, hθ, FarEndArc.farEnd_mem_arc hγ hs hwin he hC hJ hθ _ ⟨htt, le_rfl⟩⟩

/-- **The `Kfar` disjunct of `far_cover` on the whole far arm and its mirror** at `t(σ)`:
for `x` between `ϑ(σ, Ymax σ)` and `θend`, `|κ(x)| ≤ Kfar` and `|κ(2θ₀ − x)| ≤ Kfar` (any `Kfar ≥ 0.0036/λ₁`). -/
theorem farArm_kfar_of {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hγ : IsCDF I γ) (hs : U1.SymAbout I γ θ₀) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwin : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ σ yG0 B.Ymax)) {Kfar : ℝ}
    (hK : 0.0036 / B.lam1 ≤ Kfar) :
    ∀ x ∈ uIcc (B.ϑ (σ, B.Ymax σ)) B.θend,
      |curv (fun θ' => γ ((B.P σ).t, θ')) x| ≤ Kfar ∧
      |curv (fun θ' => γ ((B.P σ).t, θ')) (2 * θ₀ - x)| ≤ Kfar := by
  have hσI : σ ∈ Icc B.τ₁ σ := ⟨hστ, le_rfl⟩
  have hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ := fun τ hτ => (hBS τ hτ).2.1.2.1
  obtain ⟨htm, -, -, -⟩ := frame_bounds hστ hFL hlam hF2
  have hl : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have htt : B.t1 ≤ (B.P σ).t := (htm σ hσI).1
  have htI : (B.P σ).t ∈ I := hwin ⟨htt, le_rfl⟩
  intro x hx
  obtain ⟨θc, -, C, hC, um, up, hJ, -, hA, hxm⟩ :=
    farArm_cover_of hγ hs ht hid H hστ hwin hFL hlam hBS hϑc x hx
  have h1 := FarCurvArc.abs_curv_le_of_arc hγ htt htI hJ hA x hxm
  rw [hC.2.2.1] at h1
  have hk := h1.trans (FarEndArc.farFam_bound hl hK)
  refine ⟨hk, ?_⟩
  have hr := (FarSym.abs_curv_reflect hs htI (x - θ₀)).1
  rw [show θ₀ - (x - θ₀) = 2 * θ₀ - x by ring, show θ₀ + (x - θ₀) = x by ring] at hr
  rw [hr]; exact hk

end Boot

/-! ### 6. The canonical bootstrap data -/

section Canon

open U1 M1

/-- **M5 for `bsCanon`** at every `σ ≥ τ₁` of the solution window: the `Kfar` bound on the far arm
`uIcc (ϑ(σ, Ymax σ)) θend` and its mirror. Premises: those of `zone3Cover_bsCanon` and `Kfar ≥ 0.0036/λ₁`. -/
theorem farArm_kfar_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {Kfar : ℝ} (hK : 0.0036 / (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤ Kfar) :
    ∀ x ∈ uIcc ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).ϑ
        (σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ))
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).θend,
      |curv (fun θ' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).t, θ')) x| ≤ Kfar ∧
      |curv (fun θ' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).t, θ'))
        (2 * θtip - x)| ≤ Kfar := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hB
  have hid : HandOffId B P₁ u θ h ϑ θend := handOffId_bsCanon hP
  have hw := hsol_window hτm hsol hστ
  have h1I : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hσ⟩
  have hPτ : ∀ τ ∈ Icc τ₁ σ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have ht1 : P₁.t ∈ I := by
    rw [← hid.1]
    show (B.P τ₁).t ∈ I
    rw [hPτ τ₁ h1I]; exact (hw τ₁ h1I).1.1.1
  have hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ := fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hw τ hτ).2
  have hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ := fun τ hτ => by
    show 0 < (B.P τ).lam
    rw [hPτ τ hτ]; exact (hw τ hτ).1.1.2.1
  rcases hσ.lt_or_eq with hlt | heq
  · have hwin : Icc B.t1 (B.P σ).t ⊆ I :=
      (tWindow_bsOfMod S D I γ θtip τ₁ σ P B.u B.θ B.h B.ϑ B.ϑ₁ B.θend hlt hw).2
    have hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ σ yG0 B.Ymax) :=
      contOn_ϑ_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P (u := B.u) (θ := B.θ) (hy := B.h) (ϑ := B.ϑ)
        (ϑ₁ := B.ϑ₁) (θend := B.θend) hlt hw
        (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
    exact farArm_kfar_of hγ hsym ht1 hid H hσ hwin hFL hlam hBS hϑc hK
  · subst heq
    have hwin : Icc B.t1 (B.P τ₁).t ⊆ I := by
      intro s hs
      have e : s = B.t1 := le_antisymm hs.2 hs.1
      rw [e, hid.t1_eq]; exact ht1
    have hY1 : B.Ymax B.τ₁ = 700 := Ymax_τ₁_of_handOff hid H
    have hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ τ₁ yG0 B.Ymax) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => p.2) (regionV B.τ₁ τ₁ yG0 B.Ymax) (Icc yG0 700) := by
        intro p hp
        have hp1 : p.1 = B.τ₁ := le_antisymm hp.1.2 hp.1.1
        have h2 := hp.2.2
        rw [hp1, hY1] at h2
        exact ⟨hp.2.1, h2⟩
      refine ((H.charts.ray.ϑ_contDiffOn.continuousOn).comp continuousOn_snd hmaps).congr fun p hp => ?_
      have hp1 : p.1 = B.τ₁ := le_antisymm hp.1.2 hp.1.1
      show B.ϑ p = ϑ p.2
      have hpe : p = (B.τ₁, p.2) := Prod.ext hp1 rfl
      exact (congrArg B.ϑ hpe).trans (hid.2.2.2.2.1 p.2)
    exact farArm_kfar_of hγ hsym ht1 hid H le_rfl hwin hFL hlam hBS hϑc hK

end Canon

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarChain.cover_of_locally_meeting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_of_locally_meeting

/-- info: 'CWFlow.Hairclip.Glue.FarChain.mem_arc_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_arc_near

/-- info: 'CWFlow.Hairclip.Glue.FarChain.far_arcs_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_arcs_meet

/-- info: 'CWFlow.Hairclip.Glue.FarChain.farArm_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farArm_cover

/-- info: 'CWFlow.Hairclip.Glue.FarChain.farArm_cover_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farArm_cover_of

/-- info: 'CWFlow.Hairclip.Glue.FarChain.farArm_kfar_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farArm_kfar_of

/-- info: 'CWFlow.Hairclip.Glue.FarChain.farArm_kfar_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farArm_kfar_bsCanon

end CWFlow.Hairclip.Glue.FarChain
