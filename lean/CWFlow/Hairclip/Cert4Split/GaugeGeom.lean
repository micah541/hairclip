import CWFlow.Hairclip.Cert4Split.GaugeCore
import CWFlow.Hairclip.Cert4Split.Sanity

/-!
# A symmetric flow from `Γ₀` gives the data of the core (unit GAUGEL)

For `SymFlow T γ` with `γ(0,·) = X0Curve b₂`: speed `v`, `q = κ v`, `ev = -κ V v`, `qt = ∂_s V`, `V = -κ_ss`, with the time clamped to
`[0, T]`, satisfy `Core`; and the tangent is `v exp(i(-π/2 + ∫₀^θ κ v))` (`tangent_eq`): no lift of the angle is needed.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology ComplexConjugate RealInnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.C1

/-! ### Parity of derivatives -/

theorem deriv_neg_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) : deriv f (-x) = -deriv f x := by
  have h := deriv_comp_neg f x
  rw [show (fun x => f (-x)) = f from funext hf] at h
  linarith

theorem deriv_neg_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (x : ℝ) : deriv f (-x) = deriv f x := by
  have h := deriv_comp_neg f x
  rw [show (fun x => f (-x)) = fun x => -f x from funext hf, deriv.fun_neg] at h
  linarith

theorem deriv_conj_neg {f : ℝ → ℂ} (hd : Differentiable ℝ f) (hf : ∀ x, f (-x) = conj (f x)) (x : ℝ) :
    deriv f (-x) = -conj (deriv f x) := by
  have h1 : HasDerivAt (fun y => f (-y)) (-deriv f (-x)) x :=
    (HasDerivAt.scomp (g₁ := f) (h := fun y => -y) x (hd (-x)).hasDerivAt (hasDerivAt_neg x)).congr_deriv (neg_one_smul ℝ _)
  have h2 : HasDerivAt (fun y => conj (f y)) (conj (deriv f x)) x :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp_hasDerivAt x (hd x).hasDerivAt
  rw [show (fun y => f (-y)) = fun y => conj (f y) from funext hf] at h1
  rw [← h1.unique h2, neg_neg]

theorem deriv_neg_conj_neg {f : ℝ → ℂ} (hd : Differentiable ℝ f) (hf : ∀ x, f (-x) = -conj (f x)) (x : ℝ) :
    deriv f (-x) = conj (deriv f x) := by
  have h1 : HasDerivAt (fun y => f (-y)) (-deriv f (-x)) x :=
    (HasDerivAt.scomp (g₁ := f) (h := fun y => -y) x (hd (-x)).hasDerivAt (hasDerivAt_neg x)).congr_deriv (neg_one_smul ℝ _)
  have h2 : HasDerivAt (fun y => -conj (f y)) (-conj (deriv f x)) x :=
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := f x)).comp_hasDerivAt x (hd x).hasDerivAt).neg
  rw [show (fun y => f (-y)) = fun y => -conj (f y) from funext hf] at h1
  exact neg_injective (h1.unique h2)

/-- The curvature of an axis-symmetric curve is even. -/
theorem curv_even {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hs : ∀ x, c (-x) = conj (c x)) (x : ℝ) : curv c (-x) = curv c x := by
  have hd1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have e1 := deriv_conj_neg (hc.differentiable (by simp)) hs
  have e2 := deriv_neg_conj_neg (hd1.differentiable (by simp)) e1 x
  unfold curv
  rw [e1 x, e2, norm_neg, Complex.norm_conj]
  congr 1
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-! ### The functions -/

/-- `V = -κ_ss`. -/
abbrev Vn (γ : ℝ × ℝ → ℂ) : ℝ × ℝ → ℝ := IsCDF.nspd γ
def qO (γ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ := cKap γ x * cSpd γ x
def evO (γ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℝ := -(cKap γ x * Vn γ x * cSpd γ x)

namespace SymFlow

variable {T : ℝ} {γ : ℝ × ℝ → ℂ} (h : SymFlow T γ)
include h

omit h in
theorem Ioo_sub : Ioo 0 T ×ˢ (univ : Set ℝ) ⊆ Icc 0 T ×ˢ univ := prod_mono Ioo_subset_Icc_self subset_rfl

theorem reg' : ∀ x ∈ Icc 0 T ×ˢ (univ : Set ℝ), pθ γ x ≠ 0 := fun x hx => h.reg x.1 hx.1 x.2

theorem v_pos {t : ℝ} (ht : t ∈ Icc 0 T) (θ : ℝ) : 0 < cSpd γ (t, θ) := norm_pos_iff.2 (h.reg t ht θ)

theorem G1_cd : ContDiffOn ℝ ∞ (pθ γ) (Icc 0 T ×ˢ univ) := contDiffOn_pθ_closed h.T_pos h.smooth

theorem v_cd : ContDiffOn ℝ ∞ (cSpd γ) (Icc 0 T ×ˢ univ) := h.G1_cd.norm ℝ h.reg'

theorem k_cd : ContDiffOn ℝ ∞ (cKap γ) (Icc 0 T ×ˢ univ) :=
  ((contDiffOn_pθ_closed h.T_pos h.G1_cd).inner ℝ (contDiffOn_const.mul h.G1_cd)).div (h.v_cd.pow 3)
    fun x hx => pow_ne_zero 3 (h.v_pos hx.1 x.2).ne'

theorem Ds_cd {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) : ContDiffOn ℝ ∞ (cDs γ f) (Icc 0 T ×ˢ univ) :=
  (contDiffOn_pθ_closed h.T_pos hf).div h.v_cd fun x hx => (h.v_pos hx.1 x.2).ne'

theorem V_cd : ContDiffOn ℝ ∞ (Vn γ) (Icc 0 T ×ˢ univ) := (h.Ds_cd (h.Ds_cd h.k_cd)).neg

theorem q_cd : ContDiffOn ℝ ∞ (qO γ) (Icc 0 T ×ˢ univ) := h.k_cd.mul h.v_cd

theorem ev_cd : ContDiffOn ℝ ∞ (evO γ) (Icc 0 T ×ˢ univ) := ((h.k_cd.mul h.V_cd).mul h.v_cd).neg

theorem slice_cd {t : ℝ} (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (fun x => γ (t, x)) :=
  h.smooth.comp_contDiff (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => ((t, x) : ℝ × ℝ)) fun _ => ⟨ht, trivial⟩

/-! #### Symmetry -/

theorem sym' {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : γ (t, -x) = conj (γ (t, x)) := by
  have := h.sym t ht x
  rwa [zero_sub, zero_add] at this

theorem G1_neg {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : pθ γ (t, -x) = -conj (pθ γ (t, x)) :=
  deriv_conj_neg ((h.slice_cd ht).differentiable (by simp)) (h.sym' ht) x

theorem v_even {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : cSpd γ (t, -x) = cSpd γ (t, x) := by
  unfold cSpd; rw [h.G1_neg ht, norm_neg, Complex.norm_conj]

theorem k_even {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : cKap γ (t, -x) = cKap γ (t, x) :=
  curv_even (h.slice_cd ht) (h.sym' ht) x

theorem Ds_odd {t : ℝ} (ht : t ∈ Icc 0 T) {f : ℝ × ℝ → ℝ} (hf : ∀ x, f (t, -x) = f (t, x)) (x : ℝ) :
    cDs γ f (t, -x) = -cDs γ f (t, x) := by
  unfold cDs
  rw [h.v_even ht, show pθ f (t, -x) = -pθ f (t, x) from deriv_neg_of_even hf x, neg_div]

theorem Ds_even {t : ℝ} (ht : t ∈ Icc 0 T) {f : ℝ × ℝ → ℝ} (hf : ∀ x, f (t, -x) = -f (t, x)) (x : ℝ) :
    cDs γ f (t, -x) = cDs γ f (t, x) := by
  unfold cDs
  rw [h.v_even ht, show pθ f (t, -x) = pθ f (t, x) from deriv_neg_of_odd hf x]

theorem V_even {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : Vn γ (t, -x) = Vn γ (t, x) :=
  congrArg Neg.neg (h.Ds_even ht (h.Ds_odd ht (h.k_even ht)) x)

theorem Vs_zero {t : ℝ} (ht : t ∈ Icc 0 T) : cDs γ (Vn γ) (t, 0) = 0 := by
  have := h.Ds_odd ht (h.V_even ht) 0
  rw [neg_zero] at this
  linarith

/-! #### Periodicity -/

theorem G1_per (t x : ℝ) : pθ γ (t, x + 2 * π) = pθ γ (t, x) :=
  periodic_deriv (f := fun y => γ (t, y)) (h.cdf.periodic t) x

theorem v_per (t x : ℝ) : cSpd γ (t, x + 2 * π) = cSpd γ (t, x) := by unfold cSpd; rw [h.G1_per]

theorem k_per (t x : ℝ) : cKap γ (t, x + 2 * π) = cKap γ (t, x) := by
  unfold cKap
  rw [h.G1_per, h.v_per, show pθ (pθ γ) (t, x + 2 * π) = pθ (pθ γ) (t, x) from
    periodic_deriv (f := fun y => pθ γ (t, y)) (h.G1_per t) x]

theorem Ds_per {f : ℝ × ℝ → ℝ} {t : ℝ} (hf : ∀ x, f (t, x + 2 * π) = f (t, x)) (x : ℝ) :
    cDs γ f (t, x + 2 * π) = cDs γ f (t, x) := by
  unfold cDs
  rw [h.v_per, show pθ f (t, x + 2 * π) = pθ f (t, x) from periodic_deriv (f := fun y => f (t, y)) hf x]

theorem Vs_two_pi {t : ℝ} (ht : t ∈ Icc 0 T) : cDs γ (Vn γ) (t, 2 * π) = 0 := by
  have hV : ∀ x, Vn γ (t, x + 2 * π) = Vn γ (t, x) := fun x => congrArg Neg.neg (h.Ds_per (h.Ds_per (h.k_per t)) x)
  have := h.Ds_per hV 0
  rw [zero_add, h.Vs_zero ht] at this
  exact this

/-! #### Time derivatives of the primitives -/

omit h in
theorem PF_clp {f : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) (θ : ℝ) :
    PF (clp T f) (t, θ) = ∫ u in (0 : ℝ)..θ, f (t, u) := by
  unfold PF
  exact integral_congr fun u _ => clp_eq f ht u

theorem PF_t {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo 0 T) (θ : ℝ) :
    HasDerivAt (fun s => PF (clp T f) (s, θ)) (∫ u in (0 : ℝ)..θ, pt f (t, u)) t := by
  refine (hasDerivAt_integral_of_contDiffOn isOpen_Ioo (hf.mono (Ioo_sub (T := T))) ht 0 θ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact PF_clp (Ioo_subset_Icc_self hs) θ

theorem v_t {t : ℝ} (ht : t ∈ Ioo 0 T) (θ : ℝ) :
    HasDerivAt (fun s => PF (clp T (cSpd γ)) (s, θ)) (PF (clp T (evO γ)) (t, θ)) t := by
  have hI := h.cdf.isOpen
  rw [PF_clp (Ioo_subset_Icc_self ht)]
  refine (h.PF_t h.v_cd ht θ).congr_deriv (integral_congr fun u _ => ?_)
  exact pt_cSpd hI h.cdf.smooth h.cdf.reg' h.cdf.contDiffOn_nspd h.cdf.pt_eq ht

theorem pt_q {t : ℝ} (ht : t ∈ Ioo 0 T) (u : ℝ) : pt (qO γ) (t, u) = pθ (cDs γ (Vn γ)) (t, u) := by
  have hI := h.cdf.isOpen
  have hγ := h.cdf.smooth
  have hreg := h.cdf.reg'
  have hx : ((t, u) : ℝ × ℝ) ∈ Ioo 0 T ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
  have h1 := hasDerivAt_pt ((contDiffOn_cKap hI hγ hreg).differentiableAt' (isOpen_U hI) hx)
  have h2 := hasDerivAt_pt ((contDiffOn_cSpd hI hγ hreg).differentiableAt' (isOpen_U hI) hx)
  have e : pt (qO γ) (t, u) = pt (cKap γ) (t, u) * cSpd γ (t, u) + cKap γ (t, u) * pt (cSpd γ) (t, u) := (h1.mul h2).deriv
  rw [e, pt_cKap hI hγ hreg h.cdf.contDiffOn_nspd h.cdf.pt_eq ht, pt_cSpd hI hγ hreg h.cdf.contDiffOn_nspd h.cdf.pt_eq ht]
  have hv := (cSpd_pos hI hγ hreg hx).ne'
  have e2 : pθ (cDs γ (Vn γ)) (t, u) = cDs γ (cDs γ (Vn γ)) (t, u) * cSpd γ (t, u) := by
    conv_rhs => unfold cDs
    exact (div_mul_cancel₀ _ hv).symm
  rw [e2]
  ring

theorem q_t {t : ℝ} (ht : t ∈ Ioo 0 T) (θ : ℝ) :
    HasDerivAt (fun s => PF (clp T (qO γ)) (s, θ)) (clp T (cDs γ (Vn γ)) (t, θ)) t := by
  have ht' := Ioo_subset_Icc_self ht
  refine (h.PF_t h.q_cd ht θ).congr_deriv ?_
  rw [clp_eq _ ht', integral_congr (g := fun u => pθ (cDs γ (Vn γ)) (t, u)) fun u _ => h.pt_q ht u]
  have hcd := h.Ds_cd h.V_cd
  have hc : Continuous fun u => pθ (cDs γ (Vn γ)) (t, u) :=
    (contDiffOn_pθ_closed h.T_pos hcd).continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ht', trivial⟩
  have hd : ∀ u, HasDerivAt (fun u => cDs γ (Vn γ) (t, u)) (pθ (cDs γ (Vn γ)) (t, u)) u := fun u =>
    (hasDerivAt_slice_closed hcd ht' u).differentiableAt.hasDerivAt
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _), h.Vs_zero ht', sub_zero]

/-! #### Initial time -/

variable {b2 : ℝ} (h0 : ∀ θ, γ (0, θ) = X0Curve b2 θ)
include h0

omit h in
theorem v_init (θ : ℝ) : cSpd γ (0, θ) = (L0_q : ℝ) / (2 * π) := by
  rw [cSpd_eq, show (fun x => γ (0, x)) = X0Curve b2 from funext h0]
  exact norm_deriv_X0Curve b2 θ

theorem q_init (θ : ℝ) : qO γ (0, θ) = 1 + deriv (th0 b2) θ := by
  have h1 := ((gauge_X0Curve b2).curv_eq θ).1
  have hL := L0_pos.ne'
  have hp := Real.pi_ne_zero
  unfold qO
  rw [v_init h0, cKap_eq_curv, show (fun x => γ (0, x)) = X0Curve b2 from funext h0, h1]
  simp only [id]
  field_simp

theorem Q_init (θ : ℝ) : PF (clp T (qO γ)) (0, θ) = θ + th0 b2 θ := by
  have h00 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.T_pos.le⟩
  rw [PF_clp h00, integral_congr (g := fun u => 1 + deriv (th0 b2) u) fun u _ => h.q_init h0 u]
  have hc : Continuous (deriv (th0 b2)) := (contDiff_infty_iff_deriv.mp (contDiff_th0 b2)).2.continuous
  rw [integral_eq_sub_of_hasDerivAt (f := fun u => u + th0 b2 u)
    (fun u _ => (hasDerivAt_id u).add ((contDiff_th0 b2).differentiable (by simp) u).hasDerivAt)
    ((continuous_const.add hc).intervalIntegrable _ _)]
  have h2 : th0 b2 0 = 0 := by have := th0_neg b2 0; rw [neg_zero] at this; linarith
  rw [h2]; ring

theorem q_tot (t : ℝ) : PF (clp T (qO γ)) (t, 2 * π) = 2 * π := by
  have hc : Continuous fun s => PF (clp T (qO γ)) (s, 2 * π) :=
    (PF_cont (continuous_clp h.T_pos h.q_cd.continuousOn)).comp (continuous_id.prodMk continuous_const)
  have h00 : PF (clp T (qO γ)) (0, 2 * π) = 2 * π := by
    rw [h.Q_init h0]
    have h1 := th0_periodic b2 0
    have h2 : th0 b2 0 = 0 := by have := th0_neg b2 0; rw [neg_zero] at this; linarith
    rw [zero_add, h2] at h1
    rw [h1, add_zero]
  -- on `[0, T]`
  have key : ∀ s ∈ Icc 0 T, PF (clp T (qO γ)) (s, 2 * π) = 2 * π := by
    intro s hs
    rcases hs.1.lt_or_eq with hpos | hz
    · obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun s => PF (clp T (qO γ)) (s, 2 * π)) (fun _ => 0) hpos hc.continuousOn
        fun x hx => by
          have hx' : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le hs.2⟩
          have := h.q_t hx' (2 * π)
          rwa [clp_eq _ (Ioo_subset_Icc_self hx'), h.Vs_two_pi (Ioo_subset_Icc_self hx')] at this
      have := (div_eq_zero_iff.1 he.symm).resolve_right (by linarith)
      linarith
    · rw [← hz]; exact h00
  have e : PF (clp T (qO γ)) (t, 2 * π) = PF (clp T (qO γ)) (cl T t, 2 * π) := by
    unfold PF clp
    simp only [cl_eq (cl_mem h.T_pos t)]
  rw [e]
  exact key _ (cl_mem h.T_pos t)

/-- **The data of the core.** -/
theorem core : Core T (clp T (cSpd γ)) (clp T (qO γ)) (clp T (evO γ)) (clp T (cDs γ (Vn γ))) where
  v_sc n := SC.clp h.T_pos n h.v_cd
  vi_sc n := SC.clp h.T_pos n (h.v_cd.inv fun x hx => (h.v_pos hx.1 x.2).ne')
  q_sc n := SC.clp h.T_pos n h.q_cd
  v_pos x := h.v_pos (cl_mem h.T_pos x.1) x.2
  v_even t θ := h.v_even (cl_mem h.T_pos t) θ
  v_per t θ := h.v_per _ θ
  q_even t θ := by
    show qO γ (cl T t, -θ) = qO γ (cl T t, θ)
    unfold qO; rw [h.v_even (cl_mem h.T_pos t), h.k_even (cl_mem h.T_pos t)]
  q_per t θ := by
    show qO γ (cl T t, θ + 2 * π) = qO γ (cl T t, θ)
    unfold qO; rw [h.v_per, h.k_per]
  q_tot := h.q_tot h0
  ell_bdd := by
    have hc : Continuous (ellF (clp T (cSpd γ))) :=
      (PF_cont (continuous_clp h.T_pos h.v_cd.continuousOn)).comp (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
    refine ⟨M, fun t => ?_⟩
    have e : ellF (clp T (cSpd γ)) t = ellF (clp T (cSpd γ)) (cl T t) := by
      unfold ellF PF clp
      simp only [cl_eq (cl_mem h.T_pos t)]
    rw [e]
    exact (le_abs_self _).trans (hM _ (cl_mem h.T_pos t))
  ev_c := continuous_clp h.T_pos h.ev_cd.continuousOn
  qt_c := continuous_clp h.T_pos (h.Ds_cd h.V_cd).continuousOn
  v_t t ht θ := h.v_t ht θ
  q_t t ht θ := h.q_t ht θ

/-! #### The tangent -/

/-- The tangent at the far axis point is `-i` for all times. -/
theorem G1_zero {t : ℝ} (ht : t ∈ Icc 0 T) : pθ γ (t, 0) = ((cSpd γ (t, 0) : ℝ) : ℂ) * (-Complex.I) := by
  have hre : ∀ s ∈ Icc 0 T, (pθ γ (s, 0)).re = 0 := fun s hs => by
    have := congrArg Complex.re (h.G1_neg hs 0)
    rw [neg_zero, Complex.neg_re, Complex.conj_re] at this
    linarith
  have hne : ∀ s ∈ Icc 0 T, (pθ γ (s, 0)).im ≠ 0 := fun s hs h1 => h.reg' (s, 0) ⟨hs, trivial⟩ (Complex.ext (hre s hs) h1)
  have hcon : ContinuousOn (fun s => (pθ γ (s, 0)).im) (Icc 0 T) :=
    Complex.continuous_im.comp_continuousOn (h.G1_cd.continuousOn.comp (by fun_prop) fun s hs => ⟨hs, trivial⟩)
  have h00 : (pθ γ (0, 0)).im < 0 := by
    have e : pθ γ (0, 0) = deriv (X0Curve b2) 0 := by
      show deriv (fun x => γ (0, x)) 0 = _
      rw [show (fun x => γ (0, x)) = X0Curve b2 from funext h0]
    have hp : 0 < (L0_q : ℝ) / (2 * π) := div_pos L0_pos Real.two_pi_pos
    rw [e, (gauge_X0Curve b2).tangent_zero, deriv_id, mul_one, Complex.im_ofReal_mul]
    simpa using hp
  have him : (pθ γ (t, 0)).im < 0 := by
    by_contra hcon'
    push Not at hcon'
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 (hcon.mono (Icc_subset_Icc_right ht.2)) ⟨h00.le, hcon'⟩
    exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  have hz : pθ γ (t, 0) = (((pθ γ (t, 0)).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre t ht]
    · simp
  have hv : cSpd γ (t, 0) = -(pθ γ (t, 0)).im := by
    unfold cSpd
    conv_lhs => rw [hz]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg him]
  rw [hv]
  conv_lhs => rw [hz]
  push_cast
  ring

/-- **The tangent**: `γ_θ = v exp(i(-π/2 + ∫₀^θ κ v))`. -/
theorem tangent_eq {t : ℝ} (ht : t ∈ Icc 0 T) (θ : ℝ) :
    pθ γ (t, θ) = ((cSpd γ (t, θ) : ℝ) : ℂ) *
      Complex.exp (((-(π / 2) + PF (clp T (qO γ)) (t, θ) : ℝ) : ℂ) * Complex.I) := by
  set Q : ℝ → ℝ := fun x => PF (clp T (qO γ)) (t, x) with hQ
  have hQd : ∀ x, HasDerivAt Q (qO γ (t, x)) x := fun x => by
    have := PF_deriv (continuous_clp h.T_pos h.q_cd.continuousOn) t x
    rwa [clp_eq _ ht] at this
  set Tn : ℝ → ℂ := fun x => pθ γ (t, x) / ((cSpd γ (t, x) : ℝ) : ℂ) with hTn
  have hTd : ∀ x, HasDerivAt Tn (Complex.I * Tn x * ((qO γ (t, x) : ℝ) : ℂ)) x := fun x =>
    hasDerivAt_unitTangent (h.slice_cd ht) (h.reg t ht) x
  have hEd : ∀ x, HasDerivAt (fun x => Complex.exp (-(((Q x : ℝ) : ℂ) * Complex.I)))
      (Complex.exp (-(((Q x : ℝ) : ℂ) * Complex.I)) * -(((qO γ (t, x) : ℝ) : ℂ) * Complex.I)) x := fun x =>
    (((hQd x).ofReal_comp.mul_const Complex.I).neg).cexp
  have hconst : ∀ x, Tn x * Complex.exp (-(((Q x : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    have hd : ∀ x, HasDerivAt (fun x => Tn x * Complex.exp (-(((Q x : ℝ) : ℂ) * Complex.I))) 0 x := fun x =>
      ((hTd x).mul (hEd x)).congr_deriv (by ring)
    intro x
    have h1 := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    refine h1.trans ?_
    have hv0 : ((cSpd γ (t, 0) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h.v_pos ht 0).ne'
    have hT0 : Tn 0 = -Complex.I := by
      simp only [hTn]
      rw [h.G1_zero h0 ht, mul_div_cancel_left₀ _ hv0]
    have hQ0 : Q 0 = 0 := PF_zero t
    rw [hT0, hQ0]
    simp
  have hv : ((cSpd γ (t, θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h.v_pos ht θ).ne'
  have hT : Tn θ = -Complex.I * Complex.exp (((Q θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hconst θ, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hI : Complex.exp (((-(π / 2) + Q θ : ℝ) : ℂ) * Complex.I) = -Complex.I * Complex.exp (((Q θ : ℝ) : ℂ) * Complex.I) := by
    have e1 : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]; simp
      · rw [Complex.exp_ofReal_mul_I_im]; simp
    rw [← e1, ← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [hI, ← hT]
  simp only [hTn]
  field_simp

end SymFlow

/-- info: 'CWFlow.Hairclip.Cert4Split.SymFlow.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SymFlow.core
/-- info: 'CWFlow.Hairclip.Cert4Split.SymFlow.tangent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SymFlow.tangent_eq

end CWFlow.Hairclip.Cert4Split
