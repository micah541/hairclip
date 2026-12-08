import CWFlow.Hairclip.Glue.FarCurvRay
import CWFlow.Hairclip.Gauge.Gauge
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Far/energy M2: curvature on a graph arc of a Lemma O member

`SCOPE_FAR_ENERGY.md` §4, module M2 (planned name `FarEnergy/ArcCurv.lean`; placed in `Glue/`).
`PROGRESS_LOG.md` §53.

* `abs_curv_le_of_arc` (the M2 statement): for a graph arc `J(s) = [um s, up s]` over the cylinder `C` on `[t₁, t]`
  (`Gauge.GraphArc`) whose graph function satisfies hypothesis (A) of Lemma O with `|h_xx| ≤ K₂` in cylinder units,
  `|κ(γ(t, ·))(u)| ≤ K₂ / L` for every `u ∈ J(t)`, endpoints included.
* `curv_le_of_member`, `curv_le_of_B4`, `kfar_of_mem`: the member form, and the `Kfar` disjunct of
  `Zone3M1Hyp.far_cover` on every cone/far member arc at `t(τ)` for any `Kfar ≥ 0.0036/λ₁`
  (cone `0.18/(50λ₁) = 0.0036/λ₁`, far `0.3/(113λ₁) ≤ 0.00266/λ₁`).

Proof. In cylinder units the slice is `c = (γ(t, ·) − z₀) ē / L` (`curv c = L · κ`, `Gauge.curv_affine`); on `J(t)`
`Re c` is strictly increasing onto `[−X, X]` and the graph function is `k(x) = Im c(φ x)`, `φ = invCoord` the inverse
(`monoArc_std`). `φ` is continuous (monotone with interval image), so `FarCurvRay.curv_graph_inv` gives
`|curv c (φ x)| ≤ |k″(x)| = |dx X h 2 T x| ≤ K₂` at interior `x`; the endpoints of `J(t)` follow by continuity of
`κ` (`closure_Ioo`). No hypothesis beyond the scope's: only `t₁ ≤ t`, `t ∈ I` (the scope's `Icc t₁ t ⊆ I` is not
needed), the arc and (A).
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.Glue.FarCurvArc

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Gauge CWFlow.Hairclip.Chart Step3

theorem iteratedDerivWithin_Icc_eq' {g : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n g (Icc a b) x = iteratedDeriv n g x := by
  have e : iteratedDerivWithin n g (Icc a b) x = iteratedDerivWithin n g (Icc a b ∩ Ioo a b) x := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_inter_open isOpen_Ioo hx]
  rw [e, inter_eq_right.2 Ioo_subset_Icc_self]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

theorem continuous_curv {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hreg : ∀ θ, deriv g θ ≠ 0) :
    Continuous (curv g) := by
  have hg1 : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hg2 : Continuous (deriv (deriv g)) :=
    (contDiff_infty_iff_deriv.mp hg).2.continuous_deriv (by simp)
  show Continuous fun θ => ⟪deriv (deriv g) θ, Complex.I * deriv g θ⟫ / ‖deriv g θ‖ ^ 3
  have hin : Continuous fun θ => ⟪deriv (deriv g) θ, Complex.I * deriv g θ⟫ :=
    hg2.inner (continuous_const.mul hg1)
  exact hin.div (hg1.norm.pow 3)
    fun θ => pow_ne_zero 3 (norm_ne_zero_iff.2 (hreg θ))

/-- **M2 (`SCOPE_FAR_ENERGY.md`): curvature on a graph arc.** -/
theorem abs_curv_le_of_arc {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {C : Cyl} {t₁ t : ℝ}
    {um up : ℝ → ℝ} (ht : t₁ ≤ t) (htI : t ∈ I) (hJ : GraphArc γ C t₁ t um up) {K₂ K₃ : ℝ}
    (hA : LemmaO.HypA C.X ((t - t₁) / C.L ^ 4) K₂ K₃ (graphFn γ C t₁ um up)) :
    ∀ u ∈ Icc (um t) (up t), |curv (fun θ => γ (t, θ)) u| ≤ K₂ / C.L := by
  have hL : 0 < C.L := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  have hX : 0 < C.X := C.X_pos
  set T := (t - t₁) / C.L ^ 4 with hT
  have hTt : t₁ + C.L ^ 4 * T = t := by rw [hT]; field_simp; ring
  have hTmem : T ∈ Icc 0 ((t - t₁) / C.L ^ 4) := ⟨div_nonneg (by linarith) hL4.le, le_rfl⟩
  have hM := monoArc_std C hJ
  -- the slice and its cylinder-unit version
  set g : ℝ → ℂ := fun θ => γ (t, θ) with hg
  have hgs : ContDiff ℝ ∞ g := hγ.slice_contDiff htI
  have hreg : ∀ θ, deriv g θ ≠ 0 := hγ.reg t htI
  set c : ℝ → ℂ := fun θ => (g θ - C.z0) * ((starRingEnd ℂ) C.e / (C.L : ℂ)) with hc
  have hcs : ContDiff ℝ ∞ c := (hgs.sub contDiff_const).mul contDiff_const
  have hcd : Differentiable ℝ c := hcs.differentiable (by simp)
  have hcurv : ∀ θ, curv c θ = curv g θ * C.L := fun θ => by
    rw [hc, curv_affine C.z0 hgs hreg (mult_ne_zero C) θ, norm_mult, div_inv_eq_mul]
  have hstd : ∀ θ, stdCurve γ C t₁ (T, θ) = c θ := fun θ => by
    simp only [stdCurve, hc, hg, hTt, mul_div_assoc]
  have hXi : ∀ θ, stdXi γ C t₁ (T, θ) = (c θ).re := fun θ => by
    show (stdCurve γ C t₁ (T, θ)).re = _
    rw [hstd]
  have hea : stdEnd C t₁ um T = um t := by simp only [stdEnd, hTt]
  have heb : stdEnd C t₁ up T = up t := by simp only [stdEnd, hTt]
  have hpθ : ∀ θ, pθ (stdXi γ C t₁) (T, θ) = (deriv c θ).re := fun θ => by
    have e : (fun θ' => stdXi γ C t₁ (T, θ')) = fun θ' => (c θ').re := funext hXi
    show deriv (fun θ' => stdXi γ C t₁ (T, θ')) θ = _
    rw [e]
    exact (FarCurvRay.hasDerivAt_re_comp (hcd θ).hasDerivAt).deriv
  have hpos : ∀ v ∈ Icc (um t) (up t), 0 < (deriv c v).re := fun v hv => by
    have := hM.pos T hTmem v (by rw [hea, heb]; exact hv)
    rwa [hpθ] at this
  have hSM : StrictMonoOn (fun v => (c v).re) (Icc (um t) (up t)) := by
    have := hM.strictMonoOn hTmem
    rwa [hea, heb, show (fun u => stdXi γ C t₁ (T, u)) = fun v => (c v).re from funext hXi] at this
  have hleft : (c (um t)).re = -C.X := by
    have := hM.left T hTmem
    rwa [hea, hXi] at this
  have hright : (c (up t)).re = C.X := by
    have := hM.right T hTmem
    rwa [heb, hXi] at this
  have hle : um t ≤ up t := by
    have := hM.le T hTmem
    rwa [hea, heb] at this
  have hab : um t < up t := by
    refine lt_of_le_of_ne hle fun h => ?_
    have h' := hright
    rw [← h, hleft] at h'
    linarith
  -- the inverse `φ` and the graph function `k`
  set φ : ℝ → ℝ := fun x => invCoord (stdXi γ C t₁) (stdEnd C t₁ um) (stdEnd C t₁ up) T x with hφ
  set k : ℝ → ℝ := fun x => graphFn γ C t₁ um up (T, x) with hk
  have hkφ : ∀ x, (c (φ x)).im = k x := fun x => by
    show (c (φ x)).im = (stdCurve γ C t₁ (T, φ x)).im
    rw [hstd]
  have hφmem : ∀ x ∈ Icc (-C.X) C.X, φ x ∈ Icc (um t) (up t) := fun x hx => by
    have := hM.invCoord_mem hTmem hx
    rwa [hea, heb] at this
  have hφeq : ∀ x ∈ Icc (-C.X) C.X, (c (φ x)).re = x := fun x hx => by
    have := hM.invCoord_eq hTmem hx
    rwa [hXi] at this
  have hφinv : ∀ v ∈ Icc (um t) (up t), (c v).re ∈ Icc (-C.X) C.X ∧ φ ((c v).re) = v := by
    intro v hv
    have h1 : (c (um t)).re ≤ (c v).re := hSM.monotoneOn ⟨le_rfl, hle⟩ hv hv.1
    have h2 : (c v).re ≤ (c (up t)).re := hSM.monotoneOn hv ⟨hle, le_rfl⟩ hv.2
    have hx : (c v).re ∈ Icc (-C.X) C.X := ⟨by rw [← hleft]; exact h1, by rw [← hright]; exact h2⟩
    refine ⟨hx, ?_⟩
    exact (hM.eq_invCoord hTmem hx (by rw [hea, heb]; exact hv) (hXi v)).symm
  have hφmono : MonotoneOn φ (Icc (-C.X) C.X) := by
    intro x1 hx1 x2 hx2 h12
    by_contra hcon
    rw [not_le] at hcon
    have := hSM (hφmem x2 hx2) (hφmem x1 hx1) hcon
    simp only [hφeq x1 hx1, hφeq x2 hx2] at this
    linarith
  have himg : φ '' Icc (-C.X) C.X = Icc (um t) (up t) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hφmem x hx
    · intro v hv
      exact ⟨(c v).re, (hφinv v hv).1, (hφinv v hv).2⟩
  have hφIoo : ∀ x ∈ Ioo (-C.X) C.X, φ x ∈ Ioo (um t) (up t) := by
    intro x hx
    have hm := hφmem x (Ioo_subset_Icc_self hx)
    have he := hφeq x (Ioo_subset_Icc_self hx)
    refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, lt_of_le_of_ne hm.2 fun h => ?_⟩
    · rw [← h, hleft] at he; linarith [hx.1]
    · rw [h, hright] at he; linarith [hx.2]
  have hφc : ∀ x ∈ Ioo (-C.X) C.X, ContinuousAt φ x := fun x hx =>
    continuousAt_of_monotoneOn_of_image_mem_nhds hφmono (Icc_mem_nhds hx.1 hx.2)
      (by rw [himg]; exact Icc_mem_nhds (hφIoo x hx).1 (hφIoo x hx).2)
  -- interior points
  have hint : ∀ v ∈ Ioo (um t) (up t), |curv g v| ≤ K₂ / C.L := by
    intro v hv
    obtain ⟨hx, hφv⟩ := hφinv v (Ioo_subset_Icc_self hv)
    have hxo : (c v).re ∈ Ioo (-C.X) C.X := by
      refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
      · have := hSM ⟨le_rfl, hle⟩ (Ioo_subset_Icc_self hv) hv.1
        simp only [hleft] at this; linarith
      · have := hSM (Ioo_subset_Icc_self hv) ⟨hle, le_rfl⟩ hv.2
        simp only [hright] at this; linarith
    obtain ⟨D, hD, hDle⟩ := FarCurvRay.curv_graph_inv hcs isOpen_Ioo hφc
      (fun x hx => hφeq x (Ioo_subset_Icc_self hx)) (fun x _ => hkφ x)
      (fun x hx => (hpos _ (hφmem x (Ioo_subset_Icc_self hx))).ne') hxo
    have hdx : LemmaO.dx C.X (graphFn γ C t₁ um up) 2 T ((c v).re) = D := by
      show iteratedDerivWithin 2 k (Icc (-C.X) C.X) ((c v).re) = D
      have e2 : iteratedDeriv 2 k = deriv (deriv k) := by rw [iteratedDeriv_eq_iterate]; rfl
      rw [iteratedDerivWithin_Icc_eq' 2 hxo, e2, hD.deriv]
    have hK := hA.curv T hTmem ((c v).re) hx
    rw [hdx] at hK
    rw [hφv, hcurv, abs_mul, abs_of_pos hL] at hDle
    rw [le_div_iff₀ hL]
    linarith
  -- endpoints by continuity
  have hclosed : IsClosed {v | |curv g v| ≤ K₂ / C.L} :=
    isClosed_le (continuous_curv hgs hreg).abs continuous_const
  have hsub : closure (Ioo (um t) (up t)) ⊆ {v | |curv g v| ≤ K₂ / C.L} :=
    hclosed.closure_subset_iff.2 hint
  rw [closure_Ioo hab.ne] at hsub
  exact hsub

/-- The member form: every member arc of `OApriori` carries `|κ| ≤ K/(L_rel λ₁)` at `t`. -/
theorem curv_le_of_member {F : OFamily} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {t₁ lam1 t : ℝ}
    {Θ : Set ℝ} (ht : t₁ ≤ t) (htI : t ∈ I) (hB : OApriori F γ t₁ lam1 Θ t) {θc : ℝ} (hθ : θc ∈ Θ)
    {C : Cyl} (hC : IsMemberCyl (fun θ => γ (t₁, θ)) θc (F.Lrel * lam1) F.X C) :
    ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
      ∀ u ∈ Icc (um t) (up t), |curv (fun θ => γ (t, θ)) u| ≤ F.K / (F.Lrel * lam1) := by
  obtain ⟨um, up, hJ, hc, hA⟩ := hB θc hθ C hC
  refine ⟨um, up, hJ, hc, fun u hu => ?_⟩
  have := abs_curv_le_of_arc hγ ht htI hJ hA u hu
  rwa [hC.2.2.1] at this

/-- **B4 ⇒ the `Kfar` disjunct on every member arc**, both families, for any `Kfar ≥ 0.0036/λ₁`. -/
theorem curv_le_of_B4 {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {t₁ lam1 t θend Kfar : ℝ}
    {ϑ₁ : ℝ → ℝ} (hl : 0 < lam1) (ht : t₁ ≤ t) (htI : t ∈ I) (hK : 0.0036 / lam1 ≤ Kfar)
    (hB : B4 γ t₁ lam1 ϑ₁ θend t) :
    (∀ θc ∈ coneCentres ϑ₁, ∀ C : Cyl,
      IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
        ∀ u ∈ Icc (um t) (up t), |curv (fun θ => γ (t, θ)) u| ≤ Kfar) ∧
    (∀ θc ∈ farCentres ϑ₁ θend, ∀ C : Cyl,
      IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C t₁ t um up ∧ θc ∈ Icc (um t₁) (up t₁) ∧
        ∀ u ∈ Icc (um t) (up t), |curv (fun θ => γ (t, θ)) u| ≤ Kfar) := by
  have hcone : coneFam.K / (coneFam.Lrel * lam1) ≤ Kfar := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right (by norm_num [coneFam]) hl.le).trans hK
  have hfar : farFam.K / (farFam.Lrel * lam1) ≤ Kfar := by
    rw [← div_div]
    exact (div_le_div_of_nonneg_right (by norm_num [farFam]) hl.le).trans hK
  refine ⟨fun θc hθ C hC => ?_, fun θc hθ C hC => ?_⟩
  · obtain ⟨um, up, hJ, hc, hb⟩ := curv_le_of_member hγ ht htI hB.1 hθ hC
    exact ⟨um, up, hJ, hc, fun u hu => (hb u hu).trans hcone⟩
  · obtain ⟨um, up, hJ, hc, hb⟩ := curv_le_of_member hγ ht htI hB.2 hθ hC
    exact ⟨um, up, hJ, hc, fun u hu => (hb u hu).trans hfar⟩

/-- The bootstrap form: with the members at `τ`, `t₁ ≤ t(τ) ∈ I`, every cone/far member arc at `t(τ)` satisfies the
`Kfar` disjunct of `Zone3M1Hyp.far_cover` (`|curv (fun θ' => γ ((B.P τ).t, θ')) u| ≤ Kfar`). -/
theorem kfar_of_mem {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {τ Kfar : ℝ} (hγ : IsCDF I γ) (hM : Mem S D γ θ₀ B K τ) (hl : 0 < B.lam1)
    (ht : B.t1 ≤ (B.P τ).t) (htI : (B.P τ).t ∈ I) (hK : 0.0036 / B.lam1 ≤ Kfar) :
    (∀ θc ∈ coneCentres B.ϑ₁, ∀ C : Cyl,
      IsMemberCyl (fun θ => γ (B.t1, θ)) θc (coneFam.Lrel * B.lam1) coneFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P τ).t um up ∧ θc ∈ Icc (um B.t1) (up B.t1) ∧
        ∀ u ∈ Icc (um (B.P τ).t) (up (B.P τ).t), |curv (fun θ' => γ ((B.P τ).t, θ')) u| ≤ Kfar) ∧
    (∀ θc ∈ farCentres B.ϑ₁ B.θend, ∀ C : Cyl,
      IsMemberCyl (fun θ => γ (B.t1, θ)) θc (farFam.Lrel * B.lam1) farFam.X C →
      ∃ um up : ℝ → ℝ, GraphArc γ C B.t1 (B.P τ).t um up ∧ θc ∈ Icc (um B.t1) (up B.t1) ∧
        ∀ u ∈ Icc (um (B.P τ).t) (up (B.P τ).t), |curv (fun θ' => γ ((B.P τ).t, θ')) u| ≤ Kfar) := by
  obtain ⟨_, ⟨_, _, _, _, hB4⟩, _⟩ := hM
  exact curv_le_of_B4 hγ hl ht htI hK hB4

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.FarCurvArc.abs_curv_le_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_curv_le_of_arc

/-- info: 'CWFlow.Hairclip.Glue.FarCurvArc.curv_le_of_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_le_of_member

/-- info: 'CWFlow.Hairclip.Glue.FarCurvArc.curv_le_of_B4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_le_of_B4

/-- info: 'CWFlow.Hairclip.Glue.FarCurvArc.kfar_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kfar_of_mem

end CWFlow.Hairclip.Glue.FarCurvArc
