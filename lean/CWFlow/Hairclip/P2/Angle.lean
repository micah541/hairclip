import CWFlow.Hairclip.P2.Defs
import CWFlow.Hairclip.U1P.PInt
import CWFlow.Hairclip.Cert4Split.GaugeGeom

/-!
# P2: the tangent angle of the flow as a function of arclength from the tip (unit P2L1)

`PROOF.md` §1, equation (T).  `γ` is a smooth curve diffusion flow on an open time set `I`, symmetric about the axis with the parameter
`p` on it (`IsCDF I γ`, `U1.SymAbout I γ p`).  No initial data and no closed time interval are used, so this is the flow of `Cert4P2`
(`p = π`; `symAbout_pi`).

`aLen` = arclength from `p`, `aTurn` = turning from `p`, `aInv` = inverse of `aLen` in the parameter, `ang(t, s)` = turning at arclength
`s`.  `ang` is `C^∞` on `I × ℝ`, `∂_s^{j+1} ang = ∂_s^j κ`, and
`ang_t = -ang_ssss - ang_s² ang_ss + ang_s ∫₀ˢ ang_ss²`; with `t(τ)`, `λ(τ)`, `t' = λ⁴`, `λ' = -cλ`, the function
`θ(τ, x) = ang(t(τ), λ(τ) x)` satisfies (T).
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Curve

/-- Primitive in the parameter from `p`. -/
def primP (p : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := ∫ u in p..q.2, f (q.1, u)
def aLen (γ : ℝ × ℝ → ℂ) (p : ℝ) : ℝ × ℝ → ℝ := primP p (cSpd γ)
def aTurn (γ : ℝ × ℝ → ℂ) (p : ℝ) : ℝ × ℝ → ℝ := primP p (fun q => cKap γ q * cSpd γ q)
def aInv (γ : ℝ × ℝ → ℂ) (p : ℝ) (q : ℝ × ℝ) : ℝ := invFun (fun θ => aLen γ p (q.1, θ)) q.2
/-- Tangent angle at arclength `s` from `p`, minus its value at `p`. -/
def ang (γ : ℝ × ℝ → ℂ) (p : ℝ) (q : ℝ × ℝ) : ℝ := aTurn γ p (q.1, aInv γ p q)
/-- The `s`-derivatives of `ang`: `κ, κ_s, κ_ss, …` at the point with arclength `s`. -/
def angJ (γ : ℝ × ℝ → ℂ) (p t : ℝ) : ℕ → ℝ → ℝ
  | 0, s => ang γ p (t, s)
  | j + 1, s => (cDs γ)^[j] (cKap γ) (t, aInv γ p (t, s))

section

variable {I : Set ℝ}

theorem slice_cont {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) : Continuous fun x => f (t, x) :=
  (contDiff_slice hf ht).continuous

theorem primP_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) (p : ℝ) {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    HasDerivAt (fun x => primP p f (t, x)) (f (t, θ)) θ :=
  integral_hasDerivAt_right ((slice_cont hf ht).intervalIntegrable _ _)
    ((slice_cont hf ht).stronglyMeasurableAtFilter _ _) (slice_cont hf ht).continuousAt

theorem primP_smooth (hI : IsOpen I) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) (p : ℝ) :
    ContDiffOn ℝ ∞ (primP p f) (I ×ˢ univ) := by
  have hF : ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => f (x.1.1, p + x.2 * (x.1.2 - p))) ((I ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
    hf.comp (by fun_prop : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => (x.1.1, p + x.2 * (x.1.2 - p))).contDiffOn
      fun x hx => ⟨hx.1.1, trivial⟩
  have h1 := U1P.contDiffOn_param_integral (zero_le_one (α := ℝ)) (g := fun _ => 1) continuousOn_const (isOpen_U hI) isOpen_univ
    (subset_univ _) hF
  refine ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - p).contDiffOn.mul h1).congr fun q _ => ?_
  have h2 := smul_integral_comp_add_mul (a := 0) (b := 1) (f := fun u => f (q.1, u)) (q.2 - p) p
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at h2
  unfold primP
  rw [← h2]
  congr 1
  exact intervalIntegral.integral_congr fun r _ => by simp only [one_mul]; ring_nf

end

section Flow

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ)
include h

theorem spd_cd : ContDiffOn ℝ ∞ (cSpd γ) (I ×ˢ univ) := contDiffOn_cSpd h.isOpen h.smooth h.reg'
theorem kap_cd : ContDiffOn ℝ ∞ (cKap γ) (I ×ˢ univ) := contDiffOn_cKap h.isOpen h.smooth h.reg'
theorem ds_cd {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) : ContDiffOn ℝ ∞ (cDs γ f) (I ×ˢ univ) :=
  contDiffOn_cDs h.isOpen h.smooth h.reg' hf
theorem dsn_cd (j : ℕ) : ContDiffOn ℝ ∞ ((cDs γ)^[j] (cKap γ)) (I ×ˢ univ) := by
  induction j with
  | zero => exact kap_cd h
  | succ j ih => rw [iterate_succ_apply']; exact ds_cd h ih
theorem spd_pos {t : ℝ} (ht : t ∈ I) (θ : ℝ) : 0 < cSpd γ (t, θ) := cSpd_pos h.isOpen h.smooth h.reg' ⟨ht, trivial⟩

theorem spd_lower {t : ℝ} (ht : t ∈ I) : ∃ m > 0, ∀ θ, m ≤ cSpd γ (t, θ) := by
  have hc := slice_cont (spd_cd h) ht
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 0 + 2 * π)).exists_isMinOn
    (nonempty_Icc.2 (by have := Real.pi_pos; linarith)) hc.continuousOn
  have hper : Periodic (fun θ => cSpd γ (t, θ)) (2 * π) := fun θ => by
    have : pθ γ (t, θ + 2 * π) = pθ γ (t, θ) := periodic_deriv (h.slice_periodic t) θ
    show ‖_‖ = ‖_‖
    rw [this]
  refine ⟨cSpd γ (t, x), spd_pos h ht x, fun θ => ?_⟩
  obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico Real.two_pi_pos θ 0
  rw [he]
  exact hx (Ico_subset_Icc_self hy)

theorem len_deriv (p : ℝ) {t : ℝ} (ht : t ∈ I) (θ : ℝ) : HasDerivAt (fun x => aLen γ p (t, x)) (cSpd γ (t, θ)) θ :=
  primP_deriv (spd_cd h) p ht θ

theorem len_mono (p : ℝ) {t : ℝ} (ht : t ∈ I) : StrictMono fun θ => aLen γ p (t, θ) :=
  strictMono_of_deriv_pos fun θ => by rw [(len_deriv h p ht θ).deriv]; exact spd_pos h ht θ

omit h in
theorem primP_self (p : ℝ) (f : ℝ × ℝ → ℝ) (t : ℝ) : primP p f (t, p) = 0 := integral_same

theorem len_surj (p : ℝ) {t : ℝ} (ht : t ∈ I) : Surjective fun θ => aLen γ p (t, θ) := by
  obtain ⟨m, hm, hmv⟩ := spd_lower h ht
  have hd : ∀ θ, HasDerivAt (fun x => aLen γ p (t, x) - m * (x - p)) (cSpd γ (t, θ) - m) θ := fun θ =>
    ((len_deriv h p ht θ).sub (((hasDerivAt_id θ).sub_const p).const_mul m)).congr_deriv (by ring)
  have hmono : Monotone fun x => aLen γ p (t, x) - m * (x - p) :=
    monotone_of_deriv_nonneg (fun θ => (hd θ).differentiableAt) fun θ => by rw [(hd θ).deriv]; linarith [hmv θ]
  have h0 : aLen γ p (t, p) = 0 := primP_self p _ t
  have hcont : Continuous fun θ => aLen γ p (t, θ) := continuous_iff_continuousAt.2 fun θ => (len_deriv h p ht θ).continuousAt
  refine hcont.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop (f₁ := fun x => m * (x - p)) ?_ ?_
    · filter_upwards [eventually_ge_atTop p] with x hx
      have := hmono hx
      simp only [h0, sub_self, mul_zero] at this
      linarith
    · exact Tendsto.const_mul_atTop hm (tendsto_atTop_add_const_right _ _ tendsto_id)
  · refine tendsto_atBot_mono' atBot (f₁ := fun x => m * (x - p)) ?_ ?_
    · filter_upwards [eventually_le_atBot p] with x hx
      have := hmono hx
      simp only [h0, sub_self, mul_zero] at this
      linarith
    · exact Tendsto.const_mul_atBot hm (tendsto_atBot_add_const_right _ _ tendsto_id)

theorem len_inv (p : ℝ) {t : ℝ} (ht : t ∈ I) (s : ℝ) : aLen γ p (t, aInv γ p (t, s)) = s := rightInverse_invFun (len_surj h p ht) s
theorem inv_len (p : ℝ) {t : ℝ} (ht : t ∈ I) (θ : ℝ) : aInv γ p (t, aLen γ p (t, θ)) = θ :=
  leftInverse_invFun (len_mono h p ht).injective θ
theorem inv_zero (p : ℝ) {t : ℝ} (ht : t ∈ I) : aInv γ p (t, 0) = p := by
  have := inv_len h p ht p
  rwa [show aLen γ p (t, p) = 0 from primP_self p _ t] at this

theorem len_smooth (p : ℝ) : ContDiffOn ℝ ∞ (aLen γ p) (I ×ˢ univ) := primP_smooth h.isOpen (spd_cd h) p

/-- The inverse of arclength is jointly smooth (inverse function theorem in `(t, θ)`). -/
theorem inv_smooth (p : ℝ) : ContDiffOn ℝ ∞ (aInv γ p) (I ×ˢ univ) := by
  rintro ⟨t, s⟩ ⟨ht, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  set θ := aInv γ p (t, s) with hθ
  have hU := isOpen_U h.isOpen
  have hq : ((t, θ) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
  have hL : ContDiffAt ℝ ∞ (aLen γ p) (t, θ) := (len_smooth h p).contDiffAt (hU.mem_nhds hq)
  have hΦ : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => (x.1, aLen γ p x)) (t, θ) := contDiffAt_fst.prodMk hL
  set b := fderiv ℝ (aLen γ p) (t, θ) (1, 0) with hb
  set c := fderiv ℝ (aLen γ p) (t, θ) (0, 1) with hc
  have hc' : c = cSpd γ (t, θ) := by
    rw [hc, ← pθ_eq_fderiv (hL.differentiableAt (by simp))]; exact (len_deriv h p ht θ).deriv
  have hc0 : c ≠ 0 := by rw [hc']; exact (spd_pos h ht θ).ne'
  let f1 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let f2 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have h12 : LeftInverse f2 f1 := fun x => by
    ext <;> simp [f1, f2]
    field_simp
  have h21 : RightInverse f2 f1 := fun x => by
    ext <;> simp [f1, f2]
    field_simp
    ring
  let E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse f1 f2 h12 h21
  have hD : HasFDerivAt (fun x : ℝ × ℝ => (x.1, aLen γ p x)) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t, θ) := by
    refine (hasFDerivAt_fst.prodMk (hL.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    show _ = f1
    ext <;> simp [f1, hb, hc]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hval : ((t, θ).1, aLen γ p (t, θ)) = (t, s) := by simp only [hθ, len_inv h p ht s]
  have hloc := hΦ.to_localInverse hD hn
  have hstr := hΦ.hasStrictFDerivAt' hD hn
  have hev := hstr.eventually_right_inverse
  have hcont := (hloc.continuousAt.eventually_mem (hU.mem_nhds (by
    have e : hΦ.localInverse hD hn ((t, θ).1, aLen γ p (t, θ)) = (t, θ) := hΦ.localInverse_apply_image hD hn
    rw [e]; exact hq)))
  rw [hval] at hloc hev hcont
  refine (contDiffAt_snd.comp (t, s) hloc).congr_of_eventuallyEq ?_
  filter_upwards [hev, hcont] with y hy hy2
  set z := hΦ.localInverse hD hn y with hz
  have hy' : ((z.1, aLen γ p z) : ℝ × ℝ) = y := hy
  have e1 : y = (z.1, aLen γ p (z.1, z.2)) := hy'.symm
  show aInv γ p y = z.2
  rw [e1]
  exact inv_len h p hy2.1 z.2

/-- Differentiation along arclength. -/
theorem comp_inv (p : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (s : ℝ) :
    HasDerivAt (fun x => f (t, aInv γ p (t, x))) (cDs γ f (t, aInv γ p (t, s))) s := by
  set θ := aInv γ p (t, s) with hθ
  have hv := (spd_pos h ht θ).ne'
  have hc : ContinuousAt (fun x => aInv γ p (t, x)) s := (slice_cont (inv_smooth h p) ht).continuousAt
  have hP : HasDerivAt (fun x => aInv γ p (t, x)) (cSpd γ (t, θ))⁻¹ s :=
    HasDerivAt.of_local_left_inverse hc (len_deriv h p ht θ) hv (Eventually.of_forall fun x => len_inv h p ht x)
  have hfd := hasDerivAt_pθ (hf.differentiableAt' (isOpen_U h.isOpen) (q := (t, θ)) ⟨ht, trivial⟩)
  exact (HasDerivAt.comp (h₂ := fun y => f (t, y)) (h := fun x => aInv γ p (t, x)) s hfd hP).congr_deriv (by
    rw [← div_eq_mul_inv]; rfl)

theorem turn_smooth (p : ℝ) : ContDiffOn ℝ ∞ (aTurn γ p) (I ×ˢ univ) := primP_smooth h.isOpen ((kap_cd h).mul (spd_cd h)) p

/-- `ang` is jointly smooth in `(t, s)`. -/
theorem ang_smooth (p : ℝ) : ContDiffOn ℝ ∞ (ang γ p) (I ×ˢ univ) :=
  (turn_smooth h p).comp (contDiffOn_fst.prodMk (inv_smooth h p)) fun _ hq => ⟨hq.1, trivial⟩

theorem ang_deriv (p : ℝ) {t : ℝ} (ht : t ∈ I) (s : ℝ) : HasDerivAt (fun x => ang γ p (t, x)) (cKap γ (t, aInv γ p (t, s))) s := by
  refine (comp_inv h p (turn_smooth h p) ht s).congr_deriv ?_
  have e : pθ (aTurn γ p) (t, aInv γ p (t, s)) = cKap γ (t, aInv γ p (t, s)) * cSpd γ (t, aInv γ p (t, s)) :=
    (primP_deriv ((kap_cd h).mul (spd_cd h)) p ht _).deriv
  unfold cDs
  rw [e, mul_div_cancel_right₀ _ (spd_pos h ht _).ne']

/-- `angJ` is the jet of `ang(t, ·)`. -/
theorem angJ_deriv (p : ℝ) {t : ℝ} (ht : t ∈ I) (j : ℕ) (s : ℝ) : HasDerivAt (angJ γ p t j) (angJ γ p t (j + 1) s) s := by
  cases j with
  | zero => exact ang_deriv h p ht s
  | succ j =>
    refine (comp_inv h p (dsn_cd h j) ht s).congr_deriv ?_
    show _ = (cDs γ)^[j + 1] (cKap γ) _
    rw [iterate_succ_apply']

theorem angJ_zero (p : ℝ) {t : ℝ} (ht : t ∈ I) : angJ γ p t 0 0 = 0 := by
  show aTurn γ p (t, aInv γ p (t, 0)) = 0
  rw [inv_zero h p ht]; exact primP_self p _ t

/-- `ang` is the angle of the unit tangent: `T(s) = T(0) e^{i ang(s)}`. -/
theorem ang_tangent (p : ℝ) {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    cTan γ (t, θ) = cTan γ (t, p) * Complex.exp (((aTurn γ p (t, θ) : ℝ) : ℂ) * Complex.I) := by
  have hd : ∀ x, HasDerivAt (fun x => cTan γ (t, x) * Complex.exp (-(((aTurn γ p (t, x) : ℝ) : ℂ) * Complex.I))) 0 x := fun x => by
    have h1 := hasDerivAt_pθ ((contDiffOn_cTan h.isOpen h.smooth h.reg').differentiableAt' (isOpen_U h.isOpen) (q := (t, x)) ⟨ht, trivial⟩)
    rw [pθ_cTan h.isOpen h.smooth h.reg' ht] at h1
    have h2 := (((primP_deriv ((kap_cd h).mul (spd_cd h)) p ht x).ofReal_comp).mul_const Complex.I).neg.cexp
    refine (h1.mul h2).congr_deriv ?_
    unfold cNor
    push_cast
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) θ p
  simp only [show aTurn γ p (t, p) = 0 from primP_self p _ t, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### Symmetry -/

variable {p : ℝ} (hs : U1.SymAbout I γ p)
include hs

theorem kap_sym {t : ℝ} (ht : t ∈ I) (x : ℝ) : cKap γ (t, p + -x) = cKap γ (t, p + x) := by
  have hc : ContDiff ℝ ∞ fun x => γ (t, p + x) := (h.slice_contDiff ht).comp (contDiff_const.add contDiff_id)
  have e : ∀ x, curv (fun x => γ (t, p + x)) x = cKap γ (t, p + x) := fun x => by
    have d1 : deriv (fun x => γ (t, p + x)) = fun x => deriv (fun y => γ (t, y)) (p + x) :=
      funext fun y => deriv_comp_const_add (fun y => γ (t, y)) p y
    rw [cKap_eq_curv]
    unfold curv
    rw [d1, deriv_comp_const_add (deriv fun y => γ (t, y)) p x]
  rw [← e, ← e]
  refine Cert4Split.curv_even hc (fun y => ?_) x
  have := hs t ht y
  rwa [sub_eq_add_neg] at this

theorem spd_sym {t : ℝ} (ht : t ∈ I) (x : ℝ) : cSpd γ (t, p + -x) = cSpd γ (t, p + x) := by
  have hc : ContDiff ℝ ∞ fun x => γ (t, p + x) := (h.slice_contDiff ht).comp (contDiff_const.add contDiff_id)
  have e : ∀ x, deriv (fun x => γ (t, p + x)) x = pθ γ (t, p + x) := fun y => deriv_comp_const_add (fun y => γ (t, y)) p y
  have e2 := Cert4Split.deriv_conj_neg (hc.differentiable (by simp)) (fun y => by
    have := hs t ht y
    rwa [sub_eq_add_neg] at this) x
  rw [e, e] at e2
  show ‖_‖ = ‖_‖
  rw [e2, norm_neg, Complex.norm_conj]

omit h hs in
theorem pθ_shift {f : ℝ × ℝ → ℝ} (t x : ℝ) : deriv (fun x => f (t, p + x)) x = pθ f (t, p + x) :=
  deriv_comp_const_add (fun y => f (t, y)) p x

theorem ds_odd {f : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ I) (hf : ∀ x, f (t, p + -x) = f (t, p + x)) (x : ℝ) :
    cDs γ f (t, p + -x) = -cDs γ f (t, p + x) := by
  have := Cert4Split.deriv_neg_of_even (f := fun x => f (t, p + x)) hf x
  rw [pθ_shift, pθ_shift] at this
  unfold cDs
  rw [this, spd_sym h hs ht, neg_div]

theorem ds_even {f : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ I) (hf : ∀ x, f (t, p + -x) = -f (t, p + x)) (x : ℝ) :
    cDs γ f (t, p + -x) = cDs γ f (t, p + x) := by
  have := Cert4Split.deriv_neg_of_odd (f := fun x => f (t, p + x)) hf x
  rw [pθ_shift, pθ_shift] at this
  unfold cDs
  rw [this, spd_sym h hs ht]

theorem ks_zero {t : ℝ} (ht : t ∈ I) : cDs γ (cKap γ) (t, p) = 0 := by
  have := ds_odd h hs ht (kap_sym h hs ht) 0
  simp only [neg_zero, add_zero] at this
  linarith

theorem Vs_zero' {t : ℝ} (ht : t ∈ I) : cDs γ (IsCDF.nspd γ) (t, p) = 0 := by
  have h2 := ds_even h hs ht (ds_odd h hs ht (kap_sym h hs ht))
  have := ds_odd h hs ht (f := IsCDF.nspd γ) (fun x => by unfold IsCDF.nspd; rw [h2]) 0
  simp only [neg_zero, add_zero] at this
  linarith

/-- `θ″(0) = κ_s(tip) = 0`. -/
theorem angJ_two_zero {t : ℝ} (ht : t ∈ I) : angJ γ p t 2 0 = 0 := by
  show cDs γ (cKap γ) (t, aInv γ p (t, 0)) = 0
  rw [inv_zero h p ht, ks_zero h hs ht]

/-! ### Time derivative -/

theorem turn_t {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    HasDerivAt (fun r => aTurn γ p (r, θ)) (cDs γ (IsCDF.nspd γ) (t, θ)) t := by
  have hI := h.isOpen
  have hγ := h.smooth
  have hreg := h.reg'
  have hV := h.contDiffOn_nspd
  refine (hasDerivAt_integral_of_contDiffOn hI ((kap_cd h).mul (spd_cd h)) ht p θ).congr_deriv ?_
  have e : ∀ u, pt (fun q => cKap γ q * cSpd γ q) (t, u) = pθ (cDs γ (IsCDF.nspd γ)) (t, u) := fun u => by
    have hx : ((t, u) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
    have h1 := hasDerivAt_pt ((kap_cd h).differentiableAt' (isOpen_U hI) hx)
    have h2 := hasDerivAt_pt ((spd_cd h).differentiableAt' (isOpen_U hI) hx)
    have e : pt (fun q => cKap γ q * cSpd γ q) (t, u) = pt (cKap γ) (t, u) * cSpd γ (t, u) + cKap γ (t, u) * pt (cSpd γ) (t, u) :=
      (h1.mul h2).deriv
    rw [e, pt_cKap hI hγ hreg hV h.pt_eq ht, pt_cSpd hI hγ hreg hV h.pt_eq ht]
    have e2 : pθ (cDs γ (IsCDF.nspd γ)) (t, u) = cDs γ (cDs γ (IsCDF.nspd γ)) (t, u) * cSpd γ (t, u) := by
      conv_rhs => unfold cDs
      exact (div_mul_cancel₀ _ (spd_pos h ht u).ne').symm
    rw [e2]; ring
  have hcd := ds_cd h hV
  rw [intervalIntegral.integral_congr (g := fun u => pθ (cDs γ (IsCDF.nspd γ)) (t, u)) fun u _ => e u,
    integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_pθ (hcd.differentiableAt' (isOpen_U hI) (q := (t, u)) ⟨ht, trivial⟩))
      ((slice_cont (contDiffOn_pθ (isOpen_U hI) hcd) ht).intervalIntegrable _ _), Vs_zero' h hs ht, sub_zero]

/-- `s_t = κ κ_s - ∫₀ˢ κ_s²` at fixed parameter. -/
theorem len_t {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    HasDerivAt (fun r => aLen γ p (r, θ))
      (cKap γ (t, θ) * cDs γ (cKap γ) (t, θ) - ∫ y in (0 : ℝ)..aLen γ p (t, θ), angJ γ p t 2 y ^ 2) t := by
  have hI := h.isOpen
  have hU := isOpen_U hI
  refine (hasDerivAt_integral_of_contDiffOn hI (spd_cd h) ht p θ).congr_deriv ?_
  have h2c : Continuous (angJ γ p t 2) := continuous_iff_continuousAt.2 fun s => (angJ_deriv h p ht 2 s).continuousAt
  have hG : ∀ u, HasDerivAt (fun u => cKap γ (t, u) * cDs γ (cKap γ) (t, u) - ∫ y in (0 : ℝ)..aLen γ p (t, u), angJ γ p t 2 y ^ 2)
      (pt (cSpd γ) (t, u)) u := fun u => by
    have hq : ((t, u) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨ht, trivial⟩
    have a1 := hasDerivAt_pθ ((kap_cd h).differentiableAt' hU hq)
    have a2 := hasDerivAt_pθ ((ds_cd h (kap_cd h)).differentiableAt' hU hq)
    have a3 : HasDerivAt (fun s => ∫ y in (0 : ℝ)..s, angJ γ p t 2 y ^ 2) (angJ γ p t 2 (aLen γ p (t, u)) ^ 2) (aLen γ p (t, u)) :=
      integral_hasDerivAt_right ((h2c.pow 2).intervalIntegrable _ _) ((h2c.pow 2).stronglyMeasurableAtFilter _ _) (h2c.pow 2).continuousAt
    have a4 := HasDerivAt.comp u a3 (len_deriv h p ht u)
    refine ((a1.mul a2).sub a4).congr_deriv ?_
    have hv := (spd_pos h ht u).ne'
    have e1 : pθ (cKap γ) (t, u) = cDs γ (cKap γ) (t, u) * cSpd γ (t, u) := (div_mul_cancel₀ _ hv).symm
    have e2 : pθ (cDs γ (cKap γ)) (t, u) = cDs γ (cDs γ (cKap γ)) (t, u) * cSpd γ (t, u) := (div_mul_cancel₀ _ hv).symm
    have e3 : angJ γ p t 2 (aLen γ p (t, u)) = cDs γ (cKap γ) (t, u) := by
      show cDs γ (cKap γ) (t, aInv γ p (t, aLen γ p (t, u))) = _
      rw [inv_len h p ht]
    rw [pt_cSpd hI h.smooth h.reg' h.contDiffOn_nspd h.pt_eq ht, e1, e2, e3]
    unfold IsCDF.nspd
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hG u)
    ((slice_cont (contDiffOn_pt hU (spd_cd h)) ht).intervalIntegrable _ _), ks_zero h hs ht,
    show aLen γ p (t, p) = 0 from primP_self p _ t, integral_same]
  ring

/-- **The angle equation in physical time and arclength**: (T) with `c = 0`. -/
theorem ang_eq {t : ℝ} (ht : t ∈ I) (s : ℝ) : HasDerivAt (fun r => ang γ p (r, s)) (angRHS (angJ γ p t) 0 s) t := by
  set θ := aInv γ p (t, s) with hθ
  have hU := isOpen_U h.isOpen
  have hLs : aLen γ p (t, θ) = s := len_inv h p ht s
  have hd := (ang_smooth h p).differentiableAt' hU (q := (t, s)) ⟨ht, trivial⟩
  have hF : HasFDerivAt (ang γ p) (fderiv ℝ (ang γ p) (t, s)) (t, aLen γ p (t, θ)) := by rw [hLs]; exact hd.hasFDerivAt
  have h1 := hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (len_t h hs ht θ))
  have h2 : HasDerivAt (fun r => aTurn γ p (r, θ)) (cDs γ (IsCDF.nspd γ) (t, θ)) t := turn_t h hs ht θ
  have he : (fun r => ang γ p (r, aLen γ p (r, θ))) =ᶠ[𝓝 t] fun r => aTurn γ p (r, θ) := by
    filter_upwards [h.isOpen.mem_nhds ht] with r hr
    unfold ang
    simp only [inv_len h p hr]
  have h3 := (h1.congr_of_eventuallyEq (f₁ := fun r => aTurn γ p (r, θ)) he.symm).unique h2
  rw [hLs] at h3
  set d := cKap γ (t, θ) * cDs γ (cKap γ) (t, θ) - ∫ y in (0 : ℝ)..s, angJ γ p t 2 y ^ 2 with hd'
  have hlin : fderiv ℝ (ang γ p) (t, s) ((1 : ℝ), d) = fderiv ℝ (ang γ p) (t, s) (1, 0) + d * fderiv ℝ (ang γ p) (t, s) (0, 1) := by
    have : ((1 : ℝ), d) = ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  rw [hlin, ← pt_eq_fderiv hd, ← pθ_eq_fderiv hd,
    show pθ (ang γ p) (t, s) = cKap γ (t, θ) from (ang_deriv h p ht s).deriv] at h3
  refine (hasDerivAt_pt hd).congr_deriv ?_
  have e4 : cDs γ (IsCDF.nspd γ) (t, θ) = -angJ γ p t 4 s := by
    show pθ (fun q => -cDs γ (cDs γ (cKap γ)) q) (t, θ) / _ = -(pθ (cDs γ (cDs γ (cKap γ))) (t, θ) / _)
    rw [← neg_div]
    congr 1
    exact deriv.fun_neg
  rw [e4] at h3
  unfold angRHS
  have e1 : angJ γ p t 1 s = cKap γ (t, θ) := rfl
  have e2 : angJ γ p t 2 s = cDs γ (cKap γ) (t, θ) := rfl
  rw [e1, e2]
  linear_combination h3 - cKap γ (t, θ) * hd'

/-- The scaled jet `∂_x^j θ(τ, x) = λ^j (∂_s^j ang)(t, λ x)`. -/
def scJ (γ : ℝ × ℝ → ℂ) (p t l : ℝ) (j : ℕ) (x : ℝ) : ℝ := l ^ j * angJ γ p t j (l * x)

omit hs in
theorem scJ_jet (t l : ℝ) (ht : t ∈ I) (n : ℕ) (X : ℝ) : Jet n X (scJ γ p t l) := by
  have hd : ∀ j x, HasDerivAt (scJ γ p t l j) (scJ γ p t l (j + 1) x) x := fun j x => by
    have h1 : HasDerivAt (fun y : ℝ => l * y) l x := by simpa using (hasDerivAt_id x).const_mul l
    exact ((HasDerivAt.comp x (angJ_deriv h p ht j (l * x)) h1).const_mul (l ^ j)).congr_deriv (by unfold scJ; ring)
  exact ⟨fun j _ x _ => hd j x, fun x _ => (hd n x).continuousAt.continuousWithinAt⟩

/-- **Equation (T).** Clock `t' = λ⁴`, scale `λ' = -c λ`: `θ(τ, x) = ang(t(τ), λ(τ) x)` satisfies
`θ_τ = -θ⁗ - c x θ′ - θ′² θ″ + θ′ ∫₀ˣ θ″²`, with `θ(τ, 0) = θ″(τ, 0) = 0`. -/
theorem flow_T {tc lam : ℝ → ℝ} {c τ : ℝ} (hτ : tc τ ∈ I) (ht : HasDerivAt tc (lam τ ^ 4) τ) (hl : HasDerivAt lam (-c * lam τ) τ) (x : ℝ) :
    HasDerivAt (fun σ => scJ γ p (tc σ) (lam σ) 0 x) (angRHS (scJ γ p (tc τ) (lam τ)) c x) τ ∧
      scJ γ p (tc τ) (lam τ) 0 0 = 0 ∧ scJ γ p (tc τ) (lam τ) 2 0 = 0 := by
  refine ⟨?_, by simp [scJ, angJ_zero h p hτ], by simp [scJ, angJ_two_zero h hs hτ]⟩
  have hd := (ang_smooth h p).differentiableAt' (isOpen_U h.isOpen) (q := (tc τ, lam τ * x)) ⟨hτ, trivial⟩
  have h1 := hd.hasFDerivAt.comp_hasDerivAt τ (ht.prodMk (hl.mul_const x))
  have e0 : (fun σ => scJ γ p (tc σ) (lam σ) 0 x) = ang γ p ∘ fun σ => (tc σ, lam σ * x) := by
    funext σ; simp only [scJ, pow_zero, one_mul]; rfl
  rw [e0]
  refine h1.congr_deriv ?_
  have hlin : ∀ a b : ℝ, fderiv ℝ (ang γ p) (tc τ, lam τ * x) (a, b) =
      a * fderiv ℝ (ang γ p) (tc τ, lam τ * x) (1, 0) + b * fderiv ℝ (ang γ p) (tc τ, lam τ * x) (0, 1) := fun a b => by
    have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlin, ← pt_eq_fderiv hd, ← pθ_eq_fderiv hd,
    show pt (ang γ p) (tc τ, lam τ * x) = _ from (ang_eq h hs hτ (lam τ * x)).deriv,
    show pθ (ang γ p) (tc τ, lam τ * x) = angJ γ p (tc τ) 1 (lam τ * x) from (ang_deriv h p hτ (lam τ * x)).deriv]
  have hint : (∫ y in (0 : ℝ)..x, scJ γ p (tc τ) (lam τ) 2 y ^ 2) = lam τ ^ 3 * ∫ y in (0 : ℝ)..lam τ * x, angJ γ p (tc τ) 2 y ^ 2 := by
    have h2 := mul_integral_comp_mul_left (a := 0) (b := x) (f := fun y => angJ γ p (tc τ) 2 y ^ 2) (lam τ)
    rw [mul_zero] at h2
    rw [← h2, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ => by unfold scJ; ring
  unfold angRHS
  rw [hint]
  unfold scJ
  ring

/-- The angle is odd in arclength from the tip. -/
theorem ang_odd {t : ℝ} (ht : t ∈ I) (s : ℝ) : ang γ p (t, -s) = -ang γ p (t, s) := by
  have hrefl : ∀ (f : ℝ × ℝ → ℝ), (∀ x, f (t, p + -x) = f (t, p + x)) → ∀ x, primP p f (t, p + -x) = -primP p f (t, p + x) := by
    intro f hf x
    unfold primP
    have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := -x) (fun u => f (t, u)) p
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := x) (fun u => f (t, u)) p
    have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun u => f (t, p + u))
    simp only [add_zero, neg_zero] at h1 h2 h3
    show ∫ u in p..p + -x, f (t, u) = -∫ u in p..p + x, f (t, u)
    rw [← h1, ← h2, intervalIntegral.integral_symm, ← h3]
    exact congrArg Neg.neg (intervalIntegral.integral_congr fun u _ => hf u)
  have hinv : aInv γ p (t, -s) = p + -(aInv γ p (t, s) - p) := by
    have h1 := hrefl (cSpd γ) (spd_sym h hs ht) (aInv γ p (t, s) - p)
    rw [add_sub_cancel] at h1
    have h2 : aLen γ p (t, p + -(aInv γ p (t, s) - p)) = -s := by
      show primP p (cSpd γ) _ = _
      rw [h1]; exact congrArg Neg.neg (len_inv h p ht s)
    rw [← h2, inv_len h p ht]
  have h4 := hrefl (fun q => cKap γ q * cSpd γ q) (fun x => by simp only [kap_sym h hs ht, spd_sym h hs ht]) (aInv γ p (t, s) - p)
  rw [add_sub_cancel] at h4
  unfold ang aTurn
  simp only [hinv]
  exact h4

omit hs in
/-- Symmetry about the parameter `0` gives symmetry about the tip parameter `π`. -/
theorem symAbout_pi (h0 : U1.SymAbout I γ 0) : U1.SymAbout I γ π := fun t ht θ => by
  have h1 := h0 t ht (θ - π)
  have h2 := h.periodic t (θ - π)
  rw [zero_sub, neg_sub, zero_add] at h1
  rw [h1, ← h2]
  congr 3
  ring

end Flow

/-- (T) is invariant under `θ → -θ` (reversal of the traversal direction). -/
theorem angRHS_neg (θ : ℕ → ℝ → ℝ) (c x : ℝ) : angRHS (fun j y => -θ j y) c x = -angRHS θ c x := by
  unfold angRHS
  simp only [neg_sq]
  ring

/-- info: 'CWFlow.Hairclip.P2.flow_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flow_T
/-- info: 'CWFlow.Hairclip.P2.ang_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ang_tangent
/-- info: 'CWFlow.Hairclip.P2.ang_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ang_odd

end CWFlow.Hairclip.P2
