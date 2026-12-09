import CWFlow.Hairclip.Zone3V2.ConeLocal

/-!
# Zone III v2, unit Z5a (cone regime), part 4: covering a base point by a member arc

Unit Z5AP. Generic in an auxiliary cylinder `E` (used with `E = dCyl s`, whose `ξ` is `s λ₁ Yh`):

* `posE_on_arc`: on an arc with slope `≤ ¼` whose axis makes `tan ω < 4` with `E`, `∂_u ξ_E > 0`;
* `cover_mem`: on two meeting arcs `J_K(σ)`, `J_M(σ)` with `∂_u ξ_E > 0`, a parameter of `J_K(σ)` whose `ξ_E`
  lies between the `ξ_E` of two parameters `q₋ ≤ q₊`-points of `J_M(σ)` lies on `J_M(σ)`, between them;
* `qpm_exists`, `xiE_at`: the points of `J_M(σ)` at `ξ_M = ±L_M` and their `ξ_E`;
* `covered`: **a point of `J_K(σ)` with `|ξ_E(p) − ξ_E(z_M)| ≤ L_M (c_M − b₁ a_M)` lies on `J_M(σ)` with
  `|ξ_M(p)| ≤ L_M`** (`|h_M(±1)| ≤ b₁`, `Re(e_M ē_E) ≥ c_M`, `|Im(e_M ē_E)| ≤ a_M`);
* `xiE_range`: `|ξ_E(p) − ξ_E(z_K)| ≤ |ξ_K(p)| + |η_K(p)| |Im(e_K ē_E)|`.
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {ta tb : ℝ}

theorem conj_mul_self_unit (K : Cyl) : conj K.e * K.e = 1 := by
  rw [mul_comm]; exact mul_conj_unit K.norm_e

/-- `∂_u ξ_E > 0` on an arc with slope `≤ ¼` whose axis makes `tan ω < 4` with `E`. -/
theorem posE_on_arc (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb) {K E : Cyl} {um up : ℝ → ℝ}
    (hJ : GraphArc γ K ta tb um up)
    (hsl : ∀ τ ∈ Icc 0 ((tb - ta) / K.L ^ 4), ∀ x ∈ Icc (-K.X) K.X,
      |dx K.X (graphFn γ K ta um up) 1 τ x| ≤ 1 / 4)
    (hang : |(K.e * conj E.e).im| < 4 * (K.e * conj E.e).re) {σ : ℝ} (hσ : σ ∈ Icc ta tb) :
    ∀ u ∈ Icc (um σ) (up σ), 0 < pθ (xiOf E γ) (σ, u) := by
  intro v hv
  obtain ⟨hw, hws⟩ := slope_ratio hγ hsub hab hJ hsl hσ hv
  rw [Gauge.pθ_xiOf hγ (hsub hσ) v]
  have he : pθ γ (σ, v) * conj E.e = (pθ γ (σ, v) * conj K.e) * (K.e * conj E.e) := by
    calc pθ γ (σ, v) * conj E.e = pθ γ (σ, v) * (conj K.e * K.e) * conj E.e := by
          rw [conj_mul_self_unit, mul_one]
      _ = _ := by ring
  rw [he]
  exact re_mul_pos hw hws hang

/-- **Covering on the union of two meeting arcs.** -/
theorem cover_mem {E M : Cyl} {umK upK umM upM : ℝ → ℝ} (hJM : GraphArc γ M ta tb umM upM) {σ : ℝ}
    (hσ : σ ∈ Icc ta tb)
    (hposK : ∀ u ∈ Icc (umK σ) (upK σ), 0 < pθ (xiOf E γ) (σ, u))
    (hposM : ∀ u ∈ Icc (umM σ) (upM σ), 0 < pθ (xiOf E γ) (σ, u))
    (hmeet : max (umK σ) (umM σ) ≤ min (upK σ) (upM σ)) {u qm qp : ℝ}
    (hu : u ∈ Icc (umK σ) (upK σ)) (hqm : qm ∈ Icc (umM σ) (upM σ)) (hqp : qp ∈ Icc (umM σ) (upM σ))
    (hlo : E.xi (γ (σ, qm)) ≤ E.xi (γ (σ, u))) (hhi : E.xi (γ (σ, u)) ≤ E.xi (γ (σ, qp))) :
    u ∈ Icc (umM σ) (upM σ) ∧ M.xi (γ (σ, qm)) ≤ M.xi (γ (σ, u)) ∧ M.xi (γ (σ, u)) ≤ M.xi (γ (σ, qp)) := by
  have hU := pos_union (G := fun v => pθ (xiOf E γ) (σ, v)) hposK hposM hmeet
  have hmono := strictMonoOn_slice (F := xiOf E γ) (t := σ) hU
  have mem : ∀ v, v ∈ Icc (umK σ) (upK σ) ∨ v ∈ Icc (umM σ) (upM σ) →
      v ∈ Icc (min (umK σ) (umM σ)) (max (upK σ) (upM σ)) := by
    rintro v (hv | hv)
    · exact ⟨(min_le_left _ _).trans hv.1, hv.2.trans (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans hv.1, hv.2.trans (le_max_right _ _)⟩
  have hu' := mem u (Or.inl hu)
  have hqm' := mem qm (Or.inr hqm)
  have hqp' := mem qp (Or.inr hqp)
  have h1 : qm ≤ u := by
    by_contra h; push Not at h
    have := hmono hu' hqm' h
    simp only [xiOf] at this; linarith
  have h2 : u ≤ qp := by
    by_contra h; push Not at h
    have := hmono hqp' hu' h
    simp only [xiOf] at this; linarith
  have huM : u ∈ Icc (umM σ) (upM σ) := ⟨hqm.1.trans h1, h2.trans hqp.2⟩
  have hmM := (strictMonoOn_slice (F := xiOf M γ) (t := σ) (hJM.pos σ hσ)).monotoneOn
  exact ⟨huM, hmM hqm huM h1, hmM huM hqp h2⟩

/-- The points of `J_M(σ)` at `ξ_M = ∓L_M`. -/
theorem qpm_exists {M : Cyl} {um up : ℝ → ℝ} (hJ : GraphArc γ M ta tb um up) {σ : ℝ} (hσ : σ ∈ Icc ta tb)
    (hX : 1 ≤ M.X) :
    (∃ qm ∈ Icc (um σ) (up σ), M.xi (γ (σ, qm)) = -M.L) ∧ ∃ qp ∈ Icc (um σ) (up σ), M.xi (γ (σ, qp)) = M.L := by
  have himg := MonoArc.image_eq hJ hσ
  have hL := M.L_pos
  have h1 : -M.L ∈ Icc (-(M.X * M.L)) (M.X * M.L) := ⟨by nlinarith, by nlinarith⟩
  have h2 : M.L ∈ Icc (-(M.X * M.L)) (M.X * M.L) := ⟨by nlinarith, by nlinarith⟩
  rw [← himg] at h1 h2
  obtain ⟨qm, hqm, e1⟩ := h1
  obtain ⟨qp, hqp, e2⟩ := h2
  exact ⟨⟨qm, hqm, e1⟩, ⟨qp, hqp, e2⟩⟩

/-- The frame identity relative to the origin of `M`. -/
theorem xiE_sub (E M : Cyl) (z : ℂ) :
    E.xi z - E.xi M.z0 = M.xi z * (M.e * conj E.e).re - M.eta z * (M.e * conj E.e).im := by
  have h := xi_sub_eq_of_cyl M E z M.z0
  have h0 : M.xi M.z0 = 0 := by simp [Cyl.xi]
  have h1 : M.eta M.z0 = 0 := by simp [Cyl.eta]
  rw [h0, h1, sub_zero, sub_zero] at h
  exact h

/-- `|ξ_E(p) − ξ_E(z_K)| ≤ |ξ_K(p)| + |η_K(p)| |Im(e_K ē_E)|` (`|e_K ē_E| = 1`). -/
theorem xiE_range (E K : Cyl) (z : ℂ) :
    |E.xi z - E.xi K.z0| ≤ |K.xi z| + |K.eta z| * |(K.e * conj E.e).im| := by
  rw [xiE_sub]
  have hn : ‖K.e * conj E.e‖ = 1 := by rw [norm_mul, Complex.norm_conj, K.norm_e, E.norm_e, one_mul]
  have hre : |(K.e * conj E.e).re| ≤ 1 := by
    have := Complex.abs_re_le_norm (K.e * conj E.e); rwa [hn] at this
  calc _ ≤ |K.xi z * (K.e * conj E.e).re| + |K.eta z * (K.e * conj E.e).im| := abs_sub _ _
    _ ≤ |K.xi z| * 1 + |K.eta z| * |(K.e * conj E.e).im| := by
        rw [abs_mul, abs_mul]
        gcongr
    _ = _ := by ring

/-- `η_M` at a parameter of `J_M(σ)` with `ξ_M = L_M y` is `L_M h_M(τ, y)`. -/
theorem eta_at {M : Cyl} {um up : ℝ → ℝ} (hJ : GraphArc γ M ta tb um up) {σ q y : ℝ} (hσ : σ ∈ Icc ta tb)
    (hq : q ∈ Icc (um σ) (up σ)) (hy : M.xi (γ (σ, q)) = M.L * y) :
    M.eta (γ (σ, q)) = M.L * graphFn γ M ta um up ((σ - ta) / M.L ^ 4, y) := by
  obtain ⟨-, -, -, -, hG⟩ := pt_on_arc hJ hσ hq
  have hx : M.xi (γ (σ, q)) / M.L = y := by rw [hy]; field_simp [M.L_pos.ne']
  rw [hx] at hG
  rw [hG]; field_simp [M.L_pos.ne']

/-- **A point covered by a member.** -/
theorem covered (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb) {E K M : Cyl}
    {umK upK umM upM : ℝ → ℝ} (hJK : GraphArc γ K ta tb umK upK) (hJM : GraphArc γ M ta tb umM upM)
    (hslK : ∀ τ ∈ Icc 0 ((tb - ta) / K.L ^ 4), ∀ x ∈ Icc (-K.X) K.X,
      |dx K.X (graphFn γ K ta umK upK) 1 τ x| ≤ 1 / 4)
    (hslM : ∀ τ ∈ Icc 0 ((tb - ta) / M.L ^ 4), ∀ x ∈ Icc (-M.X) M.X,
      |dx M.X (graphFn γ M ta umM upM) 1 τ x| ≤ 1 / 4)
    (hangK : |(K.e * conj E.e).im| < 4 * (K.e * conj E.e).re)
    (hangM : |(M.e * conj E.e).im| < 4 * (M.e * conj E.e).re)
    {σ : ℝ} (hσ : σ ∈ Icc ta tb) (hmeet : max (umK σ) (umM σ) ≤ min (upK σ) (upM σ)) (hX : 1 ≤ M.X)
    {b1 cM aM : ℝ} (hb1 : ∀ y ∈ ({-1, 1} : Set ℝ), |graphFn γ M ta umM upM ((σ - ta) / M.L ^ 4, y)| ≤ b1)
    (hcM : cM ≤ (M.e * conj E.e).re) (haM : |(M.e * conj E.e).im| ≤ aM) (hb10 : 0 ≤ b1)
    {u : ℝ} (hu : u ∈ Icc (umK σ) (upK σ))
    (hY : |E.xi (γ (σ, u)) - E.xi M.z0| ≤ M.L * (cM - b1 * aM)) :
    u ∈ Icc (umM σ) (upM σ) ∧ |M.xi (γ (σ, u))| ≤ M.L := by
  have hL := M.L_pos
  obtain ⟨⟨qm, hqm, eqm⟩, ⟨qp, hqp, eqp⟩⟩ := qpm_exists hJM hσ hX
  have hetam := eta_at hJM hσ hqm (y := -1) (by rw [eqm]; ring)
  have hetap := eta_at hJM hσ hqp (y := 1) (by rw [eqp]; ring)
  have hbm := hb1 (-1) (by simp)
  have hbp := hb1 1 (by simp)
  set r := M.e * conj E.e
  have hp : M.L * (cM - b1 * aM) ≤ E.xi (γ (σ, qp)) - E.xi M.z0 := by
    rw [xiE_sub, eqp, hetap]
    have : |M.L * graphFn γ M ta umM upM ((σ - ta) / M.L ^ 4, 1) * r.im| ≤ M.L * (b1 * aM) := by
      rw [abs_mul, abs_mul, abs_of_pos hL, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hbp haM (abs_nonneg _) hb10) hL.le
    have := (abs_le.1 this).2
    nlinarith
  have hm : E.xi (γ (σ, qm)) - E.xi M.z0 ≤ -(M.L * (cM - b1 * aM)) := by
    rw [xiE_sub, eqm, hetam]
    have : |M.L * graphFn γ M ta umM upM ((σ - ta) / M.L ^ 4, -1) * r.im| ≤ M.L * (b1 * aM) := by
      rw [abs_mul, abs_mul, abs_of_pos hL, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hbm haM (abs_nonneg _) hb10) hL.le
    have := (abs_le.1 this).1
    nlinarith
  obtain ⟨hY1, hY2⟩ := abs_le.1 hY
  obtain ⟨huM, h1, h2⟩ := cover_mem hJM hσ (posE_on_arc hγ hsub hab hJK hslK hangK hσ)
    (posE_on_arc hγ hsub hab hJM hslM hangM hσ) hmeet hu hqm hqp (by linarith) (by linarith)
  refine ⟨huM, abs_le.2 ⟨?_, ?_⟩⟩
  · rw [← eqm]; exact h1
  · rw [← eqp]; exact h2

end CWFlow.Hairclip.Zone3V2.Cone
