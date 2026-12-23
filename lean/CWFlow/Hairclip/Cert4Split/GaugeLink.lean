import CWFlow.Hairclip.Cert4Split.GaugeGeom

/-!
# Link A2: the flow in step 4's gauge solves the P1 equations (unit GAUGEL)

`gaugeLink : GaugeLink` (`C1:lem:gauge`). With `r = L/2π`, `p` the inverse of the normalised arclength and `th = ∫₀^p κ v - α`:
`1 + th' = r κ(p)`, `th'' = r² κ_s(p)`, `th''' = r³ κ_ss(p)`, `th'''' = r⁴ κ_sss(p)`; the time derivative of `th` is the left side of
`kinematic_angle_eq_P1RHS` times `r⁻⁴`.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1

namespace SymFlow

variable {T : ℝ} {γ : ℝ × ℝ → ℂ} (h : SymFlow T γ)

/-- `κ_s`, `κ_ss`, `κ_sss`. -/
abbrev k1 (γ : ℝ × ℝ → ℂ) := cDs γ (cKap γ)
abbrev k2 (γ : ℝ × ℝ → ℂ) := cDs γ (k1 γ)
abbrev k3 (γ : ℝ × ℝ → ℂ) := cDs γ (k2 γ)
/-- Clamped speed, `κ v`, `v_t`. -/
abbrev vc (T : ℝ) (γ : ℝ × ℝ → ℂ) := clp T (cSpd γ)
abbrev qc (T : ℝ) (γ : ℝ × ℝ → ℂ) := clp T (qO γ)
abbrev ec (T : ℝ) (γ : ℝ × ℝ → ℂ) := clp T (evO γ)

variable {b2 : ℝ} (h0 : ∀ θ, γ (0, θ) = X0Curve b2 θ)
include h h0

/-- Differentiation along the normalised arclength. -/
theorem comp_p {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) (α : ℝ) :
    HasDerivAt (fun x => f (t, pF (vc T γ) (t, x)))
      (ellF (vc T γ) t / (2 * π) * cDs γ f (t, pF (vc T γ) (t, α))) α := by
  have hc := h.core h0
  have h1 := (hasDerivAt_slice_closed hf ht (pF (vc T γ) (t, α))).differentiableAt.hasDerivAt
  refine (HasDerivAt.comp (h₂ := fun y => f (t, y)) (h := fun x => pF (vc T γ) (t, x)) α h1 (hc.p_deriv t α)).congr_deriv ?_
  rw [inv_div, clp_eq _ ht]
  have e : cDs γ f (t, pF (vc T γ) (t, α)) = pθ f (t, pF (vc T γ) (t, α)) / cSpd γ (t, pF (vc T γ) (t, α)) := rfl
  rw [e]
  change pθ f (t, pF (vc T γ) (t, α)) * (ellF (vc T γ) t / (2 * π) * (cSpd γ (t, pF (vc T γ) (t, α)))⁻¹) = _
  ring

theorem Th_1 {t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun x => ThF (vc T γ) (qc T γ) (t, x)) =
      fun α => ellF (vc T γ) t / (2 * π) * cKap γ (t, pF (vc T γ) (t, α)) - 1 := by
  have hc := h.core h0
  funext α
  have h1 := HasDerivAt.comp (h₂ := fun y => PF (qc T γ) (t, y)) (h := fun x => pF (vc T γ) (t, x)) α
    (PF_deriv hc.q_c t (pF (vc T γ) (t, α))) (hc.p_deriv t α)
  refine (h1.sub (hasDerivAt_id α)).deriv.trans ?_
  have hv := (h.v_pos ht (pF (vc T γ) (t, α))).ne'
  rw [inv_div, clp_eq _ ht, clp_eq _ ht]
  unfold qO
  field_simp

theorem Th_2 {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDeriv 2 (fun x => ThF (vc T γ) (qc T γ) (t, x)) =
      fun α => (ellF (vc T γ) t / (2 * π)) ^ 2 * k1 γ (t, pF (vc T γ) (t, α)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, h.Th_1 h0 ht]
  funext α
  rw [(((h.comp_p h0 h.k_cd ht α).const_mul _).sub_const 1).deriv]
  ring

theorem Th_3 {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDeriv 3 (fun x => ThF (vc T γ) (qc T γ) (t, x)) =
      fun α => (ellF (vc T γ) t / (2 * π)) ^ 3 * k2 γ (t, pF (vc T γ) (t, α)) := by
  rw [iteratedDeriv_succ, h.Th_2 h0 ht]
  funext α
  rw [((h.comp_p h0 (h.Ds_cd h.k_cd) ht α).const_mul _).deriv]
  ring

theorem Th_4 {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDeriv 4 (fun x => ThF (vc T γ) (qc T γ) (t, x)) =
      fun α => (ellF (vc T γ) t / (2 * π)) ^ 4 * k3 γ (t, pF (vc T γ) (t, α)) := by
  rw [iteratedDeriv_succ, h.Th_3 h0 ht]
  funext α
  rw [((h.comp_p h0 (h.Ds_cd (h.Ds_cd h.k_cd)) ht α).const_mul _).deriv]
  ring

omit h h0 in
theorem Vs_eq (x : ℝ × ℝ) : cDs γ (Vn γ) x = -k3 γ x := by
  unfold k3
  conv_lhs => unfold cDs
  conv_rhs => unfold cDs
  rw [← neg_div]
  congr 1
  exact deriv.fun_neg

/-- `F(α) = ∫₀^α (1 + th') th'''` and the primitive of `v_t = -κ V v`: `∫₀^p v_t = r⁻³ F`. -/
theorem F_eq {t : ℝ} (ht : t ∈ Icc 0 T) (α : ℝ) :
    (ellF (vc T γ) t / (2 * π)) ^ 3 * PF (ec T γ) (t, pF (vc T γ) (t, α)) =
      ∫ u in (0 : ℝ)..α, (1 + deriv (fun x => ThF (vc T γ) (qc T γ) (t, x)) u) *
        iteratedDeriv 3 (fun x => ThF (vc T γ) (qc T γ) (t, x)) u := by
  have hc := h.core h0
  have hs := SC.slice hc.Th_sc t
  have hcont : Continuous fun u => (1 + deriv (fun x => ThF (vc T γ) (qc T γ) (t, x)) u) *
      iteratedDeriv 3 (fun x => ThF (vc T γ) (qc T γ) (t, x)) u :=
    (continuous_const.add (contDiff_infty_iff_deriv.mp hs).2.continuous).mul
      ((contDiff_infty.1 hs 3).continuous_iteratedDeriv 3 le_rfl)
  have hd : ∀ u, HasDerivAt (fun x => (ellF (vc T γ) t / (2 * π)) ^ 3 * PF (ec T γ) (t, pF (vc T γ) (t, x)))
      ((1 + deriv (fun x => ThF (vc T γ) (qc T γ) (t, x)) u) *
        iteratedDeriv 3 (fun x => ThF (vc T γ) (qc T γ) (t, x)) u) u := fun u => by
    have h1 := (HasDerivAt.comp (h₂ := fun y => PF (ec T γ) (t, y)) (h := fun x => pF (vc T γ) (t, x)) u
      (PF_deriv hc.ev_c t (pF (vc T γ) (t, u))) (hc.p_deriv t u)).const_mul ((ellF (vc T γ) t / (2 * π)) ^ 3)
    refine h1.congr_deriv ?_
    have hv := (h.v_pos ht (pF (vc T γ) (t, u))).ne'
    rw [h.Th_1 h0 ht, h.Th_3 h0 ht, inv_div, clp_eq _ ht, clp_eq _ ht]
    show _ * (-(cKap γ _ * -k2 γ _ * cSpd γ _) * _) = _
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hcont.intervalIntegrable _ _), hc.p_zero, PF_zero, mul_zero, sub_zero]

/-- `F(2π) = -2π ⟨(th'')²⟩`. -/
theorem F_two_pi (t : ℝ) :
    (∫ u in (0 : ℝ)..(2 * π), (1 + deriv (fun x => ThF (vc T γ) (qc T γ) (t, x)) u) *
        iteratedDeriv 3 (fun x => ThF (vc T γ) (qc T γ) (t, x)) u) =
      -(2 * π * meanPer (fun α => iteratedDeriv 2 (fun x => ThF (vc T γ) (qc T γ) (t, x)) α ^ 2)) := by
  have hc := h.core h0
  set th := fun x => ThF (vc T γ) (qc T γ) (t, x) with hth
  have hs : ContDiff ℝ ∞ th := SC.slice hc.Th_sc t
  have h2 : Continuous (iteratedDeriv 2 th) := (contDiff_infty.1 hs 2).continuous_iteratedDeriv 2 le_rfl
  have h3 : Continuous (iteratedDeriv 3 th) := (contDiff_infty.1 hs 3).continuous_iteratedDeriv 3 le_rfl
  have h1 : Continuous (deriv th) := (contDiff_infty_iff_deriv.mp hs).2.continuous
  have hp : Periodic th (2 * π) := fun x => hc.Th_period t x
  have hp1 : Periodic (deriv th) (2 * π) := periodic_deriv hp
  have hp2 : Periodic (iteratedDeriv 2 th) (2 * π) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact periodic_deriv hp1
  have hA : Continuous fun u => (1 + deriv th u) * iteratedDeriv 3 th u := (continuous_const.add h1).mul h3
  have h22 : Continuous fun u => iteratedDeriv 2 th u ^ 2 := h2.pow 2
  have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
    (fun u _ => hasDerivAt_one_add_v_mul_w (by exact_mod_cast contDiff_infty.1 hs 3) u)
    ((hA.add h22).intervalIntegrable _ _)
  rw [integral_add (hA.intervalIntegrable _ _) (h22.intervalIntegrable _ _)] at key
  have e1 : deriv th (2 * π) = deriv th 0 := by simpa using hp1 0
  have e2 : iteratedDeriv 2 th (2 * π) = iteratedDeriv 2 th 0 := by simpa using hp2 0
  rw [e1, e2, sub_self] at key
  have hm : 2 * π * meanPer (fun α => iteratedDeriv 2 th α ^ 2) = ∫ u in (0 : ℝ)..(2 * π), iteratedDeriv 2 th u ^ 2 := by
    unfold meanPer
    have := Real.pi_ne_zero
    field_simp
  rw [hm]
  linarith

/-- `r³ L_t = -2π ⟨(th'')²⟩`. -/
theorem F_len {t : ℝ} (ht : t ∈ Icc 0 T) :
    (ellF (vc T γ) t / (2 * π)) ^ 3 * PF (ec T γ) (t, 2 * π) =
      -(2 * π * meanPer (fun α => iteratedDeriv 2 (fun x => ThF (vc T γ) (qc T γ) (t, x)) α ^ 2)) := by
  rw [← h.F_two_pi h0 t, ← h.F_eq h0 ht, (h.core h0).p_two_pi]

/-- **The angle equation** in physical time. -/
theorem Th_eq {t : ℝ} (ht : t ∈ Ioo 0 T) (α : ℝ) :
    HasDerivAt (fun s => ThF (vc T γ) (qc T γ) (s, α))
      ((2 * π / ellF (vc T γ) t) ^ 4 * P1RHS (fun x => ThF (vc T γ) (qc T γ) (t, x)) α) t := by
  have hc := h.core h0
  have ht' := Ioo_subset_Icc_self ht
  have hs : ContDiff ℝ ∞ (fun x => ThF (vc T γ) (qc T γ) (t, x)) := SC.slice hc.Th_sc t
  refine (hc.Th_t ht α).congr_deriv ?_
  rw [← kinematic_angle_eq_P1RHS (by exact_mod_cast contDiff_infty.1 hs 4) (fun x => hc.Th_period t x) (fun x => hc.Th_odd t x) α]
  have hF := h.F_eq h0 ht' α
  have hL := h.F_len h0 ht'
  rw [← hF, h.Th_4 h0 ht', h.Th_1 h0 ht']
  have hv := (h.v_pos ht' (pF (vc T γ) (t, α))).ne'
  rw [clp_eq _ ht', clp_eq _ ht', clp_eq _ ht', Vs_eq]
  unfold qO
  set W := meanPer (fun α => iteratedDeriv 2 (fun x => ThF (vc T γ) (qc T γ) (t, x)) α ^ 2) with hW
  set l := ellF (vc T γ) t with hl
  have hl0 : l ≠ 0 := (hc.ell_pos t).ne'
  have hpi := Real.pi_ne_zero
  have hW' : W = -((l / (2 * π)) ^ 3 * PF (ec T γ) (t, 2 * π)) / (2 * π) := by
    rw [hL]; field_simp
  rw [hW']
  field_simp
  ring

/-- The length equation in physical time. -/
theorem ell_eq {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (ellF (vc T γ)) ((2 * π / ellF (vc T γ) t) ^ 4 *
      -(ellF (vc T γ) t * meanPer (fun α => iteratedDeriv 2 (fun x => ThF (vc T γ) (qc T γ) (t, x)) α ^ 2))) t := by
  have hc := h.core h0
  have ht' := Ioo_subset_Icc_self ht
  refine (hc.ell_t ht).congr_deriv ?_
  have hL := h.F_len h0 ht'
  set W := meanPer (fun α => iteratedDeriv 2 (fun x => ThF (vc T γ) (qc T γ) (t, x)) α ^ 2) with hW
  set l := ellF (vc T γ) t with hl
  have hl0 : l ≠ 0 := (hc.ell_pos t).ne'
  have hpi := Real.pi_ne_zero
  have hW' : W = -((l / (2 * π)) ^ 3 * PF (ec T γ) (t, 2 * π)) / (2 * π) := by
    rw [hL]; field_simp
  rw [hW']
  field_simp

/-! ### Initial data -/

theorem init_len : ellF (vc T γ) 0 = (L0_q : ℝ) := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.T_pos.le⟩
  unfold ellF
  rw [PF_clp h00, integral_congr (g := fun _ => (L0_q : ℝ) / (2 * π)) fun u _ => v_init h0 u]
  have hpi := Real.pi_ne_zero
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem init_a (θ : ℝ) : aF (vc T γ) (0, θ) = θ := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.T_pos.le⟩
  unfold aF
  simp only [h.init_len h0]
  rw [PF_clp h00, integral_congr (g := fun _ => (L0_q : ℝ) / (2 * π)) fun u _ => v_init h0 u]
  have hpi := Real.pi_ne_zero
  have hL := L0_pos.ne'
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem init_Th (α : ℝ) : ThF (vc T γ) (qc T γ) (0, α) = th0 b2 α := by
  have hp : pF (vc T γ) (0, α) = α := by
    conv_lhs => rw [← h.init_a h0 α]
    exact (h.core h0).p_a 0 α
  unfold ThF
  simp only [hp, h.Q_init h0]
  ring

/-! ### The gauge -/

theorem gauge {t : ℝ} (ht : t ∈ Icc 0 T) :
    P1Gauge (fun θ => γ (t, θ)) (ellF (vc T γ) t) (fun α => ThF (vc T γ) (qc T γ) (t, α)) (fun θ => aF (vc T γ) (t, θ)) where
  L_pos := (h.core h0).ell_pos t
  a_smooth := SC.slice (h.core h0).a_sc t
  a_pos θ := by
    rw [((h.core h0).a_deriv t θ).deriv]
    exact mul_pos ((h.core h0).r_pos t) ((h.core h0).v_pos _)
  a_odd := (h.core h0).a_odd t
  a_period := (h.core h0).a_period t
  th_smooth := SC.slice (h.core h0).Th_sc t
  th_odd := (h.core h0).Th_odd t
  th_periodic := (h.core h0).Th_period t
  tangent θ := by
    have hd : HasDerivAt (fun θ => γ (t, θ)) (pθ γ (t, θ)) θ := ((h.slice_cd ht).differentiable (by simp) θ).hasDerivAt
    refine hd.congr_deriv ?_
    have hl := ((h.core h0).ell_pos t).ne'
    have hpi := Real.pi_ne_zero
    rw [h.tangent_eq h0 ht θ, (h.core h0).a_add_Th, ((h.core h0).a_deriv t θ).deriv, clp_eq _ ht]
    congr 2
    field_simp

end SymFlow

/-- **Link A2** (`C1:lem:gauge`): a smooth symmetric curve diffusion flow from `Γ₀(b₂)`, read in its normalised arclength and in the
clock `S`, solves the P1 gauge equations. -/
theorem gaugeLink : GaugeLink := by
  intro b2 _ T γ h h0
  have hc := h.core h0
  set v := SymFlow.vc T γ with hv
  set q := SymFlow.qc T γ with hq
  have htau : ∀ t, tauF v (clk v t) = t := hc.tau_clk
  have hTS : ∀ n, SC n (fun x : ℝ × ℝ => ThF v q (tauF v x.1, x.2)) := fun n => (hc.Th_sc n).retime hc.tau_cont
  refine ⟨fun x => ThF v q (tauF v x.1, x.2), fun σ => ellF v (tauF v σ), clk v, aF v, Core.clk_zero, hc.clk_cont.continuousOn, ?_, ?_, ?_⟩
  · intro t _
    simp only [htau]
    exact hc.clk_deriv t
  · have hS0 : tauF v 0 = 0 := by
      have := hc.tau_clk 0
      rwa [Core.clk_zero] at this
    refine
      { s_pos := by
          have := hc.clk_mono h.T_pos
          rwa [Core.clk_zero] at this
        slice_smooth := fun σ _ => SC.slice hTS σ
        jets_cont := fun k => (SC.jets hTS k).continuousOn
        odd := fun σ _ α => hc.Th_odd _ α
        periodic := fun σ _ α => hc.Th_period _ α
        init := fun α => ?_
        eq := fun σ hσ α => ?_
        L_pos := fun σ _ => hc.ell_pos _
        L_cont := (hc.ell_cont.comp hc.tau_cont).continuousOn
        L_init := ?_
        L_eq := fun σ hσ => ?_ }
    · simp only [hS0]; exact h.init_Th h0 α
    · have h1 := HasDerivAt.comp (h₂ := fun s => ThF v q (s, α)) (h := tauF v) σ
        (h.Th_eq h0 (hc.tau_mem_Ioo hσ) α) (hc.tau_deriv σ)
      refine h1.congr_deriv ?_
      have hr := (pow_pos (hc.r_pos (tauF v σ)) 4).ne'
      rw [mul_right_comm, mul_inv_cancel₀ hr, one_mul]
    · simp only [hS0]; exact h.init_len h0
    · have h1 := HasDerivAt.comp (h₂ := ellF v) (h := tauF v) σ (h.ell_eq h0 (hc.tau_mem_Ioo hσ)) (hc.tau_deriv σ)
      refine h1.congr_deriv ?_
      have hr := (pow_pos (hc.r_pos (tauF v σ)) 4).ne'
      rw [mul_right_comm, mul_inv_cancel₀ hr, one_mul]
  · intro t ht
    simp only [htau]
    exact h.gauge h0 ht

/-- info: 'CWFlow.Hairclip.Cert4Split.gaugeLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gaugeLink

end CWFlow.Hairclip.Cert4Split
