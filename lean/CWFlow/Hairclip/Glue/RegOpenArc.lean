import CWFlow.Hairclip.Glue.RegOpenRay

/-!
# The bootstrap field `reg_open`: uniform arc extension for the Lemma O clause (layer A9)

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.RegOpenArc` succeeds; all axiom guards pass;
PROGRESS_LOG §36). Layer A9 is DONE. Layer A7c is OPEN; only its last pointwise step (angle composition,
`axis_slope_compose`, explicit `κc = (4κ₁ + 1)/(4 − κ₁)`) is here. See PROGRESS_LOG §36 for what A7c still needs.

`SCOPE_REG_CONT_SLOPE.md` §1 (Block A, row A9; §1.1 item 4); `PROGRESS_LOG.md` §33–§35.

`reg_open_statement` needs, for `B = bsCanon …` and `τ ∈ [σ, σ + δ]`, the chart-free Lemma O clause
`OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t` (the third conjunct of `MemG τ`, the component that
`memReg_bsCanon_of_wit` asks for). `OMembersAt` quantifies over a continuum of members (`coneCentres`, `farCentres`,
every cylinder through every centre), so `δ` must be uniform in the member. `Gauge.arcExtend` is pointwise.

**The uniformity** (no compactness of the member family is needed). `Chart.MonoArc.step` extends an arc from time
`t₀` by the step `stepLen c M₁ M₂ M₃`, which depends only on a lower bound `c` of `∂_u ξ` on `J(t₀)` and on bounds
`M₁, M₂, M₃` of `∂_t ξ`, `∂_u² ξ`, `∂_t∂_u ξ` on `[t₀, t_b] × ℝ`. For the coordinate `ξ = Re((γ − z₀) ē)` of any
cylinder (`|e| = 1`) these are bounded by `sup|γ_t|`, `sup|γ_uu|`, `sup|γ_tu|` (`xi_bounds`): uniform in the member.
The lower bound comes from B4 **at `σ`**: on the end slice `|∂ₓh| ≤ ¼` (the **non-strict** bound of `HypA.slope` at
cylinder time `(t(σ) − t₁)/L⁴`, which lies in the closed interval of `HypA`), hence `ξ_u ≥ (4/√17)|γ_u| ≥ m₀/2`,
with `m₀` the minimum speed of `γ` on `[t₁, t_b]` (`pos_of_slope`, the computation of `Gauge.arcPersist`). So
`c = m₀/2` is uniform as well. **No strictness is needed** (any positive lower bound for `ξ_u` suffices), and **B4 is
used only at `σ`** (no time beyond `σ`; not circular with `late_open`).

Main results:
* `oGraph_open_uniform` (generic, one family): `OApriori` at `t₀` ⇒ `∃ ε > 0, ∀ t ≤ t₀ + ε, OGraph` at `t`.
* `oMembers_open_bsOfMod` / `oMembers_open_bsCanon` (field level): from `BS σ` and the `modulation_bc` solution
  clause, `∃ δ > 0, ∀ τ ∈ [σ, σ + δ], OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t`.

## Premises (all global or the premise of `reg_open_statement`; no `…Hyp` structure)
* `hγ : IsCDF I γ` — flow fact (G6a);
* `hτm`, `hsol` — the solution clause of `U1P.modulation_bc` (G4/G5), as in `rayTube_bsOfMod`;
* `hBS : Step3.BS … σ` — the premise of `reg_open_statement`; used: `MemB4` **at `σ` only**.
-/

open Set Filter Topology Metric Real
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

/-! ### A9, generic: uniform bounds and the uniform step -/

section arcs

open CWFlow.Curve CWFlow.Hairclip.Step3 CWFlow.Hairclip.Chart CWFlow.Hairclip.Gauge CWFlow.Hairclip.LemmaO

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

theorem pt_re_sub_mul {G : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hG : DifferentiableAt ℝ G q) (z0 w : ℂ) :
    pt (fun q => ((G q - z0) * w).re) q = (pt G q * w).re := by
  obtain ⟨t, u⟩ := q
  exact (hasDerivAt_re (((hasDerivAt_pt hG).sub_const z0).mul_const w)).deriv

theorem pθ_re_sub_mul {G : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hG : DifferentiableAt ℝ G q) (z0 w : ℂ) :
    pθ (fun q => ((G q - z0) * w).re) q = (pθ G q * w).re := by
  obtain ⟨t, u⟩ := q
  exact (hasDerivAt_re (((hasDerivAt_pθ hG).sub_const z0).mul_const w)).deriv

theorem re_mul_conj_le (v : ℂ) (C : Cyl) : |(v * conj C.e).re| ≤ ‖v‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, C.norm_e, mul_one]

theorem pθ_periodic_c {G : ℝ × ℝ → ℂ} (hG : ∀ t u, G (t, u + 2 * π) = G (t, u)) (t u : ℝ) :
    pθ G (t, u + 2 * π) = pθ G (t, u) := by
  show deriv (fun θ => G (t, θ)) (u + 2 * π) = deriv (fun θ => G (t, θ)) u
  rw [← deriv_comp_add_const]
  congr 1
  funext θ
  exact hG t θ

theorem pt_periodic_c {G : ℝ × ℝ → ℂ} (hG : ∀ t u, G (t, u + 2 * π) = G (t, u)) (t u : ℝ) :
    pt G (t, u + 2 * π) = pt G (t, u) := by
  show deriv (fun s => G (s, u + 2 * π)) t = deriv (fun s => G (s, u)) t
  simp only [hG]

/-- **Bounds of the derivatives of `ξ ∘ γ`, uniform over all cylinders.** On `[ta, tb] × ℝ ⊆ I × ℝ`, for every
cylinder `C`: `|∂_t ξ| ≤ M₁`, `|∂_u² ξ| ≤ M₂`, `|∂_t∂_u ξ| ≤ M₃`, with `M_i` the sups of `|γ_t|`, `|γ_uu|`, `|γ_tu|`
(`ξ = Re((γ − z₀) ē)`, `|e| = 1`). Premise: `hγ` — flow (G6a). -/
theorem xi_bounds (hγ : IsCDF I γ) {ta tb : ℝ} (hsub : Icc ta tb ⊆ I) :
    ∃ M1 M2 M3 : ℝ, 0 ≤ M1 ∧ 0 ≤ M2 ∧ 0 ≤ M3 ∧ ∀ C : Cyl,
      (∀ t ∈ Icc ta tb, ∀ u, |pt (xiOf C γ) (t, u)| ≤ M1) ∧
      (∀ t ∈ Icc ta tb, ∀ u, |pθ (pθ (xiOf C γ)) (t, u)| ≤ M2) ∧
      (∀ t ∈ Icc ta tb, ∀ u, |pt (pθ (xiOf C γ)) (t, u)| ≤ M3) := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := isOpen_U hγ.isOpen
  have hG1 : ContDiffOn ℝ ∞ (pθ γ) (I ×ˢ univ) := contDiffOn_pθ hU hγ.smooth
  have perγ : ∀ t u, γ (t, u + 2 * π) = γ (t, u) := hγ.periodic
  have perP : ∀ t u, pθ γ (t, u + 2 * π) = pθ γ (t, u) := pθ_periodic_c perγ
  obtain ⟨M1, h10, h11⟩ := exists_bound_periodic (G := fun q => ‖pt γ q‖)
    ((contDiffOn_pt hU hγ.smooth).continuousOn.norm.mono (sub_prod hsub))
    (fun t u => by show ‖pt γ (t, u + 2 * π)‖ = ‖pt γ (t, u)‖; rw [pt_periodic_c perγ])
  obtain ⟨M2, h20, h21⟩ := exists_bound_periodic (G := fun q => ‖pθ (pθ γ) q‖)
    ((contDiffOn_pθ hU hG1).continuousOn.norm.mono (sub_prod hsub))
    (fun t u => by show ‖pθ (pθ γ) (t, u + 2 * π)‖ = ‖pθ (pθ γ) (t, u)‖; rw [pθ_periodic_c perP])
  obtain ⟨M3, h30, h31⟩ := exists_bound_periodic (G := fun q => ‖pt (pθ γ) q‖)
    ((contDiffOn_pt hU hG1).continuousOn.norm.mono (sub_prod hsub))
    (fun t u => by show ‖pt (pθ γ) (t, u + 2 * π)‖ = ‖pt (pθ γ) (t, u)‖; rw [pt_periodic_c perP])
  refine ⟨M1, M2, M3, h10, h20, h30, fun C => ⟨?_, ?_, ?_⟩⟩
  · intro t ht u
    have hq : ((t, u) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨hsub ht, trivial⟩
    have e : xiOf C γ = fun q => ((γ q - C.z0) * conj C.e).re := rfl
    rw [e, pt_re_sub_mul (hγ.smooth.differentiableAt' hU hq)]
    have := h11 t ht u
    rw [abs_norm] at this
    exact (re_mul_conj_le _ C).trans this
  · intro t ht u
    have hq : ((t, u) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨hsub ht, trivial⟩
    have hpx : ∀ q ∈ I ×ˢ (univ : Set ℝ),
        pθ (xiOf C γ) q = (fun q => ((pθ γ q - 0) * conj C.e).re) q := by
      rintro ⟨t', u'⟩ hq'
      simp only [sub_zero]
      exact Gauge.pθ_xiOf hγ hq'.1 u'
    rw [pθ_congr hU hpx hq, pθ_re_sub_mul (hG1.differentiableAt' hU hq)]
    have := h21 t ht u
    rw [abs_norm] at this
    exact (re_mul_conj_le _ C).trans this
  · intro t ht u
    have hq : ((t, u) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨hsub ht, trivial⟩
    have hpx : ∀ q ∈ I ×ˢ (univ : Set ℝ),
        pθ (xiOf C γ) q = (fun q => ((pθ γ q - 0) * conj C.e).re) q := by
      rintro ⟨t', u'⟩ hq'
      simp only [sub_zero]
      exact Gauge.pθ_xiOf hγ hq'.1 u'
    rw [pt_congr hU hpx hq, pt_re_sub_mul (hG1.differentiableAt' hU hq)]
    have := h31 t ht u
    rw [abs_norm] at this
    exact (re_mul_conj_le _ C).trans this

/-- **Slope bound ⇒ lower bound for `∂_u ξ`, at one time slice.** If `J` is a graph arc on `[ta, tb]`
(`ta < tb`) and the graph function satisfies `|∂ₓh| ≤ ¼` on the slice of cylinder time `(s − ta)/L⁴`, then
`∂_u ξ ≥ m₀/2` on `J(s)`, where `m₀ ≤ |γ_u(s, ·)|`. (The computation of `Gauge.arcPersist`, at an arbitrary slice.) -/
theorem pos_of_slope (hγ : IsCDF I γ) {C : Cyl} {ta s tb : ℝ} (hsub : Icc ta tb ⊆ I) (hab : ta < tb)
    (hs : s ∈ Icc ta tb) {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up)
    (hsl : ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C ta um up) 1 ((s - ta) / C.L ^ 4) x| ≤ 1 / 4)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hspeed : ∀ u, m₀ ≤ ‖pθ γ (s, u)‖) :
    ∀ u ∈ Icc (um s) (up s), m₀ / 2 ≤ pθ (xiOf C γ) (s, u) := by
  intro u hu
  set F := xiOf C γ with hFdef
  have hL : 0 < C.L := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  set τ := (s - ta) / C.L ^ 4 with hτdef
  have hτs : ta + C.L ^ 4 * τ = s := by rw [hτdef]; field_simp; ring
  have hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4) :=
    ⟨div_nonneg (by linarith [hs.1]) hL4.le, div_le_div_of_nonneg_right (by linarith [hs.2]) hL4.le⟩
  set x := C.xi (γ (s, u)) / C.L with hxdef
  have hFu : F (s, u) ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
    rw [← MonoArc.image_eq hJ hs]
    exact ⟨u, hu, rfl⟩
  have hx : x ∈ Icc (-C.X) C.X := by
    obtain ⟨h1, h2⟩ := hFu
    constructor
    · have h1' : -(C.X * C.L) ≤ C.xi (γ (s, u)) := h1
      rw [hxdef, le_div_iff₀ hL]; linarith
    · have h2' : C.xi (γ (s, u)) ≤ C.X * C.L := h2
      rw [hxdef, div_le_iff₀ hL]; linarith
  have hM := monoArc_std C hJ
  have hpar : stdParam γ C ta um up (τ, x) = u := by
    symm
    apply hM.eq_invCoord hτ hx
    · show u ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ))
      rw [hτs]; exact hu
    · rw [congrFun (stdXi_slice C τ) u, hτs]
      rfl
  have hslope := hsl x hx
  rw [dx_one_graphFn hγ hsub hab hJ hτ hx, hpar, pθ_stdCurve hγ (by rw [hτs]; exact hsub hs), hτs]
    at hslope
  set w := pθ γ (s, u) * (starRingEnd ℂ) C.e with hw
  have hwF : w.re = pθ F (s, u) := (Gauge.pθ_xiOf hγ (hsub hs) u).symm
  have hwpos : 0 < w.re := by rw [hwF]; exact hJ.pos s hs u hu
  have hratio : (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).im /
      (pθ γ (s, u) * ((starRingEnd ℂ) C.e / (C.L : ℂ))).re = w.im / w.re := by
    rw [← mul_div_assoc, Complex.div_ofReal_im, Complex.div_ofReal_re, ← hw]
    field_simp
  rw [hratio, abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at hslope
  have hnorm : ‖w‖ = ‖pθ γ (s, u)‖ := by rw [hw, norm_mul, Complex.norm_conj, C.norm_e, mul_one]
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hm : m₀ ≤ ‖w‖ := hnorm ▸ hspeed u
  have him : w.im ^ 2 ≤ (w.re / 4) ^ 2 := by
    have := abs_le.1 hslope
    nlinarith [abs_nonneg w.im, sq_abs w.im]
  have hge : m₀ / 2 ≤ w.re := by
    by_contra hcon
    push Not at hcon
    have h1 : m₀ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hm₀.le hm 2
    nlinarith
  rw [← hwF]
  exact hge

/-- **Uniform arc extension (layer A9, one family).** If the a-priori bounds of B4 hold for the family `Fm` at the
single time `t₀ ≥ t₁` (`OApriori … t₀`) and `[t₁, t₀] ⊆ I`, then there is `ε > 0`, **independent of the member**, such
that every member's arc through its centre continues as a graph arc up to every `t ≤ t₀ + ε` (`OGraph … t`).
Proof: the step of `MonoArc.step` depends only on `c = m₀/2` (`pos_of_slope` on the end slice, where B4 gives the
non-strict `|∂ₓh| ≤ ¼`; `∂ₓh` is evaluated through a pointwise extension `Gauge.arcExtend`, which only serves to
apply `dx_one_graphFn`) and on the member-independent bounds `xi_bounds`; glue with `MonoArc.glue`.
Premises: `hγ` — flow (G6a); `ht`, `hsub` — the time window of the path; `hB4` — B4 at `t₀ = t(σ)` (member of
`BS σ`). B4 is not used at any time beyond `t₀`. -/
theorem oGraph_open_uniform {Fm : OFamily} (hγ : IsCDF I γ) {t₁ lam1 t₀ : ℝ} {Θ : Set ℝ}
    (ht : t₁ ≤ t₀) (hsub : Icc t₁ t₀ ⊆ I) (hB4 : OApriori Fm γ t₁ lam1 Θ t₀) :
    ∃ ε > 0, ∀ t ≤ t₀ + ε, OGraph Fm γ t₁ lam1 Θ t := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := isOpen_U hγ.isOpen
  have ht0I : t₀ ∈ I := hsub ⟨ht, le_rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hγ.isOpen t₀ ht0I
  have ht0b : t₀ < t₀ + r / 2 := by linarith
  have hsubb : Icc t₁ (t₀ + r / 2) ⊆ I := by
    intro t htt
    rcases le_or_gt t t₀ with h | h
    · exact hsub ⟨htt.1, h⟩
    · apply hball
      rw [Real.ball_eq_Ioo]
      constructor <;> linarith [htt.2]
  obtain ⟨m₀, hm₀, hspeed⟩ := exists_min_speed hγ hsubb (ht.trans ht0b.le)
  have hsub0 : Icc t₀ (t₀ + r / 2) ⊆ I := fun t htt => hsubb ⟨ht.trans htt.1, htt.2⟩
  obtain ⟨M1, M2, M3, h1, h2, h3, hb⟩ := xi_bounds hγ hsub0
  have hc : 0 < m₀ / 2 := by linarith
  have hst := stepLen_pos hc h1 h2 h3
  have hend : min (t₀ + stepLen (m₀ / 2) M1 M2 M3) (t₀ + r / 2) =
      t₀ + min (stepLen (m₀ / 2) M1 M2 M3) (r / 2) := min_add_add_left _ _ _
  refine ⟨min (stepLen (m₀ / 2) M1 M2 M3) (r / 2), lt_min hst (by linarith),
    fun t htε θc hθ C hC => ?_⟩
  obtain ⟨um, up, hJ, hθJ, hA⟩ := hB4 θc hθ C hC
  have hL4 : 0 < C.L ^ 4 := pow_pos C.L_pos 4
  have ht0J : t₀ ∈ Icc t₁ t₀ := ⟨ht, le_rfl⟩
  -- a pointwise extension, used only to evaluate `∂ₓh` on the end slice
  obtain ⟨s', hs', um', up', hJ', hag⟩ :=
    Gauge.arcExtend I γ C t₁ t₀ (t₀ + r / 2) um up hγ hsubb ht ht0b hJ
  have hsub' : Icc t₁ s' ⊆ I := fun t htt => hsubb ⟨htt.1, htt.2.trans hs'.2⟩
  have hag0 := hag t₀ ht0J
  have hT : t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4) = t₀ := by
    rw [mul_comm, div_mul_cancel₀ _ hL4.ne']; ring
  have hsl : ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C t₁ um' up') 1 ((t₀ - t₁) / C.L ^ 4) x| ≤ 1 / 4 := by
    intro x hx
    have hsl' : (fun y => graphFn γ C t₁ um' up' ((t₀ - t₁) / C.L ^ 4, y)) =
        fun y => graphFn γ C t₁ um up ((t₀ - t₁) / C.L ^ 4, y) := by
      funext y
      have e1 : um' (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) =
          um (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) := by rw [hT]; exact hag0.1
      have e2 : up' (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) =
          up (t₁ + C.L ^ 4 * ((t₀ - t₁) / C.L ^ 4)) := by rw [hT]; exact hag0.2
      have hpar : stdParam γ C t₁ um' up' ((t₀ - t₁) / C.L ^ 4, y) =
          stdParam γ C t₁ um up ((t₀ - t₁) / C.L ^ 4, y) :=
        invCoord_congr (F := stdXi γ C t₁) e1 e2
      show (stdCurve γ C t₁ ((t₀ - t₁) / C.L ^ 4, stdParam γ C t₁ um' up' ((t₀ - t₁) / C.L ^ 4, y))).im =
        (stdCurve γ C t₁ ((t₀ - t₁) / C.L ^ 4, stdParam γ C t₁ um up ((t₀ - t₁) / C.L ^ 4, y))).im
      rw [hpar]
    have hdx : dx C.X (graphFn γ C t₁ um' up') 1 ((t₀ - t₁) / C.L ^ 4) =
        dx C.X (graphFn γ C t₁ um up) 1 ((t₀ - t₁) / C.L ^ 4) := by
      funext z; unfold dx; rw [hsl']
    rw [hdx]
    exact hA.slope _ ⟨div_nonneg (by linarith) hL4.le, le_rfl⟩ x hx
  have hpos' := pos_of_slope hγ hsub' (by linarith [hs'.1]) ⟨ht, hs'.1.le⟩ hJ' hsl hm₀
    (hspeed t₀ ⟨ht, ht0b.le⟩)
  have hpos : ∀ u ∈ Icc (um t₀) (up t₀), m₀ / 2 ≤ pθ (xiOf C γ) (t₀, u) := by
    intro u hu
    rw [← hag0.1, ← hag0.2] at hu
    exact hpos' u hu
  -- the uniform step from `t₀` and the glued arc
  obtain ⟨vm, vp, hJ2, hm2, hp2⟩ := MonoArc.step hU (sub_prod hsub0) (contDiffOn_xiOf hγ) hc h1 h2 h3
    (hb C).1 (hb C).2.1 (hb C).2.2 ⟨le_rfl, ht0b.le⟩ (hJ.le t₀ ht0J) (hJ.left t₀ ht0J)
    (hJ.right t₀ ht0J) hpos
  have hG := MonoArc.glue hJ hJ2 ht (le_min (by linarith) ht0b.le) hm2 hp2
  have hle : t ≤ min (t₀ + stepLen (m₀ / 2) M1 M2 M3) (t₀ + r / 2) := by rw [hend]; exact htε
  refine ⟨_, _, MonoArc.mono' hG hle, ?_⟩
  show θc ∈ Icc (if t₁ ≤ t₀ then um t₁ else vm t₁) (if t₁ ≤ t₀ then up t₁ else vp t₁)
  rw [if_pos ht, if_pos ht]
  exact hθJ

end arcs

/-! ### A9 along the modulation path -/

section field

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift M1

/-- **Layer A9 along the modulation path.** For `B = bsOfMod …` (hence `bsCanon`), `σ ≥ τ₁` below `τmod` with
`BS σ`, there is `δ > 0` such that the Lemma O clause `OMembersAt γ B.t1 B.lam1 B.ϑ₁ B.θend (B.P τ).t` (the third
conjunct of `MemG τ`, as consumed by `memReg_bsCanon_of_wit`) holds for every `τ ∈ [σ, σ + δ]`.
Premises: `hγ` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution clause (G4/G5); `hBS` — the premise of
`reg_open_statement` (used: `MemB4` at `σ` only, both families; non-strict). -/
theorem oMembers_open_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ σ : ℝ, τ₁ ≤ σ → (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K σ →
      ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ),
        OMembersAt γ (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).t1
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).lam1
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).ϑ₁
          (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).θend
          ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).t := by
  intro σ hσ hστ hBS
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hw := hsol_window hτm hsol hστ
  have hσI : σ ∈ Icc τ₁ σ := ⟨hσ, le_rfl⟩
  -- B4 at `σ` (member of `BS σ`)
  have hB4 : MemB4 γ B σ := (hBS σ hσI).2.1.2.2.2.2
  -- the time window `[t₁, t(σ)] ⊆ I`
  have hwin : B.t1 ≤ (B.P σ).t ∧ Icc B.t1 (B.P σ).t ⊆ I := by
    rcases hσ.lt_or_eq with hlt | heq
    · obtain ⟨h1, h2⟩ := tWindow_bsOfMod S D I γ θtip τ₁ σ P u θ hy ϑ ϑ₁ θend hlt hw
      exact ⟨h1.le, h2⟩
    · subst heq
      have hI1 : (B.P τ₁).t ∈ I := by
        rw [hB, bsOfMod_P_of_le le_rfl]; exact (hw τ₁ hσI).1.1.1
      refine ⟨le_rfl, fun t ht => ?_⟩
      have : t = (B.P τ₁).t := le_antisymm ht.2 ht.1
      rw [this]; exact hI1
  obtain ⟨ε1, hε1, H1⟩ := oGraph_open_uniform hγ hwin.1 hwin.2 hB4.1
  obtain ⟨ε2, hε2, H2⟩ := oGraph_open_uniform hγ hwin.1 hwin.2 hB4.2
  -- right continuity of `t` at `σ` (`FrameLaw`: `t′ = λ⁴`)
  have hcont : ContinuousAt (fun τ => (B.P τ).t) σ :=
    (frameLaw_bsOfMod_of (u := u) (θ := θ) (hy := hy) (ϑ := ϑ) (ϑ₁ := ϑ₁) (θend := θend) hσ
      (hw σ hσI).2).t_deriv.continuousAt
  obtain ⟨δ, hδ, Hδ⟩ := Metric.continuousAt_iff.1 hcont (min ε1 ε2) (lt_min hε1 hε2)
  refine ⟨δ / 2, by linarith, fun τ hτ => ?_⟩
  have hd : dist τ σ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
  have ht := Hδ hd
  rw [Real.dist_eq] at ht
  have ht' := (abs_lt.1 ht).2
  exact ⟨H1 _ (by linarith [min_le_left ε1 ε2]), H2 _ (by linarith [min_le_right ε1 ε2])⟩

/-- **`bsCanon` corollary** of `oMembers_open_bsOfMod` (same premises; `bsCanon` is `bsOfMod` with specific chart
parameters and `ϑ₁ := ϑ`). This is exactly the `OMembersAt` input of `memReg_bsCanon_of_wit` on `[σ, σ + δ]`. -/
theorem oMembers_open_bsCanon (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ∀ σ : ℝ, τ₁ ≤ σ → (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ),
        OMembersAt γ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).ϑ₁
          (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).θend
          ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).t :=
  oMembers_open_bsOfMod S D I γ θtip hγ τ₁ τm P _ _ _ _ ϑ θend K hτm hsol

end field

/-! ### A7c, sub-step: composing the axis angle with the cylinder slope (arithmetic only)

This is NOT layer A7c; it is the last (pointwise) step of it. With `v` the tangent of `Γ` at a point of a member's
arc at time `t(σ)`, `e` the member's axis (unit tangent at the centre at `t₁`) and `d` the ray direction, B4 at `σ`
gives `|Im(v ē)| ≤ Re(v ē)/4` (`H6.TwoArcs.slope_ratio`), and an axis-angle bound `|Im(e d̄)| ≤ κ₁ Re(e d̄)` gives
`|Im(v d̄)| ≤ κc Re(v d̄)` with `κc = (4κ₁ + 1)/(4 − κ₁)`; `κc < ½` iff `κ₁ < 2/9`. For `κ₁ ≤ 1/5`, `κc ≤ 9/19`. -/

section angle

/-- **Angle composition.** `‖e‖ = 1`, `0 ≤ κ₁ < 4`; if `v` makes slope `≤ ¼` with the axis `e` and `e` makes slope
`≤ κ₁` with the direction `d`, then `v` makes slope `≤ (4κ₁ + 1)/(4 − κ₁)` with `d` (in the form
`(4 − κ₁)|Im(v d̄)| ≤ (4κ₁ + 1) Re(v d̄)`). Hypotheses on complex numbers only. -/
theorem axis_slope_compose {v e d : ℂ} (he : ‖e‖ = 1) {κ₁ : ℝ} (hκ0 : 0 ≤ κ₁) (hκ1 : κ₁ < 4)
    (hw : 0 < (v * conj e).re) (hws : |(v * conj e).im| ≤ (v * conj e).re / 4)
    (hq : 0 < (e * conj d).re) (hqs : |(e * conj d).im| ≤ κ₁ * (e * conj d).re) :
    0 < (v * conj d).re ∧ (4 - κ₁) * |(v * conj d).im| ≤ (4 * κ₁ + 1) * (v * conj d).re := by
  have hprod : v * conj d = (v * conj e) * (e * conj d) := by
    have h1 : conj e * e = 1 := by
      rw [Complex.conj_mul', he]; norm_num
    calc v * conj d = v * (conj e * e) * conj d := by rw [h1, mul_one]
      _ = (v * conj e) * (e * conj d) := by ring
  rw [hprod]
  set w := v * conj e with hwdef
  set q := e * conj d with hqdef
  rw [Complex.mul_re, Complex.mul_im]
  have hP : 0 < w.re * q.re := mul_pos hw hq
  have a1 : |w.im * q.im| ≤ w.re / 4 * (κ₁ * q.re) := by
    rw [abs_mul]; exact mul_le_mul hws hqs (abs_nonneg _) (by positivity)
  have a2 : |w.re * q.im| ≤ w.re * (κ₁ * q.re) := by
    rw [abs_mul, abs_of_pos hw]; exact mul_le_mul_of_nonneg_left hqs hw.le
  have a3 : |w.im * q.re| ≤ w.re / 4 * q.re := by
    rw [abs_mul, abs_of_pos hq]; exact mul_le_mul_of_nonneg_right hws hq.le
  have b1 := (abs_le.1 a1).2
  have hpos2 : 0 < w.re * q.re * (4 - κ₁) := mul_pos hP (by linarith)
  have k : w.re * q.re * (4 - κ₁) / 4 ≤ w.re * q.re - w.im * q.im := by
    have e : w.re * q.re * (4 - κ₁) / 4 = w.re * q.re - w.re / 4 * (κ₁ * q.re) := by ring
    rw [e]; exact sub_le_sub_left b1 _
  refine ⟨lt_of_lt_of_le (div_pos hpos2 (by norm_num)) k, ?_⟩
  have h1 : |w.re * q.im + w.im * q.re| ≤ w.re * (κ₁ * q.re) + w.re / 4 * q.re :=
    (abs_add_le _ _).trans (add_le_add a2 a3)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 - κ₁)
  have h3 : (4 * κ₁ + 1) * (w.re * q.re - w.re / 4 * (κ₁ * q.re)) ≤
      (4 * κ₁ + 1) * (w.re * q.re - w.im * q.im) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : (4 - κ₁) * (w.re * (κ₁ * q.re) + w.re / 4 * q.re) =
      (4 * κ₁ + 1) * (w.re * q.re - w.re / 4 * (κ₁ * q.re)) := by ring
  calc (4 - κ₁) * |w.re * q.im + w.im * q.re|
      ≤ (4 - κ₁) * (w.re * (κ₁ * q.re) + w.re / 4 * q.re) := h2
    _ = (4 * κ₁ + 1) * (w.re * q.re - w.re / 4 * (κ₁ * q.re)) := e3
    _ ≤ (4 * κ₁ + 1) * (w.re * q.re - w.im * q.im) := h3

/-- `κ₁ ≤ 1/5` gives the explicit `κc = 9/19 < ½`. -/
theorem axis_slope_compose_fifth {v e d : ℂ} (he : ‖e‖ = 1) {κ₁ : ℝ} (hκ0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ 1 / 5)
    (hw : 0 < (v * conj e).re) (hws : |(v * conj e).im| ≤ (v * conj e).re / 4)
    (hq : 0 < (e * conj d).re) (hqs : |(e * conj d).im| ≤ κ₁ * (e * conj d).re) :
    0 < (v * conj d).re ∧ |(v * conj d).im| ≤ 9 / 19 * (v * conj d).re := by
  obtain ⟨hre, him⟩ := axis_slope_compose he hκ0 (by linarith) hw hws hq hqs
  refine ⟨hre, ?_⟩
  have k1 : 0 ≤ (1 / 5 - κ₁) * |(v * conj d).im| := mul_nonneg (by linarith) (abs_nonneg _)
  have k2 : 0 ≤ (1 / 5 - κ₁) * (v * conj d).re := mul_nonneg (by linarith) hre.le
  nlinarith

end angle

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.xi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xi_bounds

/-- info: 'CWFlow.Hairclip.Glue.pos_of_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pos_of_slope

/-- info: 'CWFlow.Hairclip.Glue.oGraph_open_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oGraph_open_uniform

/-- info: 'CWFlow.Hairclip.Glue.oMembers_open_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oMembers_open_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.oMembers_open_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oMembers_open_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.axis_slope_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axis_slope_compose

/-- info: 'CWFlow.Hairclip.Glue.axis_slope_compose_fifth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axis_slope_compose_fifth

end CWFlow.Hairclip.Glue
