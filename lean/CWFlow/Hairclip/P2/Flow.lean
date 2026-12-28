import CWFlow.Hairclip.P2.Slab0

/-!
# P2: the real flow is a `FlowSlab` (unit P2L1)

`flowSlab`: for a smooth closed curve diffusion flow `γ` on `I × ℝ`, symmetric about the parameter `p`, a clock `t′ = λ⁴` and a scale `λ′ = -c λ`,
the functions `θ(τ, j, x) = λ^j (∂_s^j ang)(t(τ), λ x)` satisfy every field of `FlowSlab`, with `ℓ = L(t)/(2λ)`, `E` = half of the total turning.
`turn_const`: the total turning does not depend on time.
-/

open Set Real MeasureTheory intervalIntegral Filter Function
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Curve

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) {p : ℝ}

/-- `∂_s^j ∂_t ang`. -/
def aT (γ : ℝ × ℝ → ℂ) (p : ℝ) (j : ℕ) : ℝ × ℝ → ℝ := pθ^[j] (pt (ang γ p))

/-- `∂_x^j ∂_τ θ`. -/
def scT (γ : ℝ × ℝ → ℂ) (p t l c : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  l ^ (4 + j) * aT γ p j (t, l * x) - c * (x * scJ γ p t l (j + 1) x + j * scJ γ p t l j x)

section
include h

theorem aT_smooth (p : ℝ) (j : ℕ) : ContDiffOn ℝ ∞ (aT γ p j) (I ×ˢ univ) := by
  induction j with
  | zero => exact contDiffOn_pt (isOpen_U h.isOpen) (ang_smooth h p)
  | succ j ih => unfold aT; rw [iterate_succ_apply']; exact contDiffOn_pθ (isOpen_U h.isOpen) ih

theorem angJ_smooth (p : ℝ) (j : ℕ) : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => angJ γ p q.1 j q.2) (I ×ˢ univ) := by
  cases j with
  | zero => exact ang_smooth h p
  | succ j => exact (dsn_cd h j).comp (contDiffOn_fst.prodMk (inv_smooth h p)) fun _ hq => ⟨hq.1, trivial⟩

/-- `∂_t ∂_s^j ang = ∂_s^j ∂_t ang`. -/
theorem pt_angJ (p : ℝ) (j : ℕ) : ∀ q ∈ I ×ˢ (univ : Set ℝ), pt (fun q : ℝ × ℝ => angJ γ p q.1 j q.2) q = aT γ p j q := by
  have hU := isOpen_U h.isOpen
  induction j with
  | zero => intro q _; rfl
  | succ j ih =>
    intro q hq
    have e : ∀ q ∈ I ×ˢ (univ : Set ℝ), angJ γ p q.1 (j + 1) q.2 = pθ (fun q : ℝ × ℝ => angJ γ p q.1 j q.2) q := fun q hq =>
      (angJ_deriv h p hq.1 j q.2).deriv.symm
    rw [pt_congr hU e hq, pt_pθ hU (angJ_smooth h p j) hq, pθ_congr hU ih hq]
    unfold aT; rw [iterate_succ_apply']

theorem scJ_der (t l : ℝ) (ht : t ∈ I) (j : ℕ) (x : ℝ) : HasDerivAt (scJ γ p t l j) (scJ γ p t l (j + 1) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => l * y) l x := by simpa using (hasDerivAt_id x).const_mul l
  exact ((HasDerivAt.comp x (angJ_deriv h p ht j (l * x)) h1).const_mul (l ^ j)).congr_deriv (by unfold scJ; ring)

theorem scT_der (t l c : ℝ) (ht : t ∈ I) (j : ℕ) (x : ℝ) : HasDerivAt (scT γ p t l c j) (scT γ p t l c (j + 1) x) x := by
  have hU := isOpen_U h.isOpen
  have h1 : HasDerivAt (fun y : ℝ => l * y) l x := by simpa using (hasDerivAt_id x).const_mul l
  have h2 : HasDerivAt (fun y => aT γ p j (t, y)) (aT γ p (j + 1) (t, l * x)) (l * x) := by
    have := hasDerivAt_pθ ((aT_smooth h p j).differentiableAt' hU (q := (t, l * x)) ⟨ht, trivial⟩)
    unfold aT; rw [iterate_succ_apply']; exact this
  have a := (HasDerivAt.comp x h2 h1).const_mul (l ^ (4 + j))
  have b := ((hasDerivAt_id x).mul (scJ_der h (p := p) t l ht (j + 1) x)).add ((scJ_der h (p := p) t l ht j x).const_mul (j : ℝ))
  refine (a.sub (b.const_mul c)).congr_deriv ?_
  unfold scT
  push_cast
  simp only [id_eq]
  ring

theorem scJ_time {tc lam : ℝ → ℝ} {c τ : ℝ} (hτ : tc τ ∈ I) (ht : HasDerivAt tc (lam τ ^ 4) τ) (hl : HasDerivAt lam (-c * lam τ) τ) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun σ => scJ γ p (tc σ) (lam σ) j x) (scT γ p (tc τ) (lam τ) c j x) τ := by
  have hU := isOpen_U h.isOpen
  have hd := (angJ_smooth h p j).differentiableAt' hU (q := (tc τ, lam τ * x)) ⟨hτ, trivial⟩
  have h1 := HasFDerivAt.comp_hasDerivAt τ (f := fun σ => (tc σ, lam σ * x)) hd.hasFDerivAt (ht.prodMk (hl.mul_const x))
  have h2 := (hl.pow j).mul h1
  refine h2.congr_deriv ?_
  have hlin : ∀ a b : ℝ, fderiv ℝ (fun q : ℝ × ℝ => angJ γ p q.1 j q.2) (tc τ, lam τ * x) (a, b) =
      a * aT γ p j (tc τ, lam τ * x) + b * angJ γ p (tc τ) (j + 1) (lam τ * x) := fun a b => by
    have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← pt_eq_fderiv hd, ← pθ_eq_fderiv hd, pt_angJ h p j _ ⟨hτ, trivial⟩]
    congr 2
    exact (angJ_deriv h p hτ j (lam τ * x)).deriv
  simp only [Function.comp, Pi.pow_apply]
  rw [hlin]
  unfold scT scJ
  rcases j with _ | j
  · simp; ring
  · simp only [Nat.add_sub_cancel]; push_cast; ring

end

section
include h
variable (hs : U1.SymAbout I γ p)
include hs

theorem kap_even {t : ℝ} (ht : t ∈ I) (s : ℝ) : ang γ p (t, -s) = -ang γ p (t, s) := ang_odd h hs ht s

/-- All even jets vanish at the tip. -/
theorem angJ_even_zero {t : ℝ} (ht : t ∈ I) (k : ℕ) : angJ γ p t (2 * k) 0 = 0 := by
  have par : ∀ j : ℕ, ∀ x, angJ γ p t j (-x) = (-1) ^ (j + 1) * angJ γ p t j x := by
    intro j
    induction j with
    | zero => intro x; simpa [angJ] using ang_odd h hs ht x
    | succ j ih =>
      intro x
      have h1 : HasDerivAt (fun y => angJ γ p t j (-y)) (-angJ γ p t (j + 1) (-x)) x :=
        (HasDerivAt.comp x (angJ_deriv h p ht j (-x)) (hasDerivAt_neg x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y => angJ γ p t j (-y)) ((-1) ^ (j + 1) * angJ γ p t (j + 1) x) x := by
        rw [show (fun y => angJ γ p t j (-y)) = fun y => (-1) ^ (j + 1) * angJ γ p t j y from funext ih]
        exact (angJ_deriv h p ht j x).const_mul _
      have := h1.unique h2
      rw [pow_succ]; linarith
  have := par (2 * k) 0
  rw [neg_zero, pow_succ, pow_mul] at this
  norm_num at this
  linarith

theorem aT_even_zero {t : ℝ} (ht : t ∈ I) (k : ℕ) : aT γ p (2 * k) (t, 0) = 0 := by
  have hU := isOpen_U h.isOpen
  rw [← pt_angJ h p (2 * k) (t, 0) ⟨ht, trivial⟩]
  have e : (fun s => angJ γ p s (2 * k) 0) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds ht] with s hs'
    exact angJ_even_zero h hs hs' k
  unfold pt
  rw [e.deriv_eq]; simp

end

/-! ### Total turning -/

/-- Length and total turning. -/
def Len (γ : ℝ × ℝ → ℂ) (p t : ℝ) : ℝ := aLen γ p (t, p + 2 * π)
def Tot (γ : ℝ × ℝ → ℂ) (p t : ℝ) : ℝ := aTurn γ p (t, p + 2 * π)

section
include h

theorem pθ_per (t θ : ℝ) : pθ γ (t, θ + 2 * π) = pθ γ (t, θ) := periodic_deriv (h.slice_periodic t) θ

theorem spd_per (t θ : ℝ) : cSpd γ (t, θ + 2 * π) = cSpd γ (t, θ) := by show ‖_‖ = ‖_‖; rw [pθ_per h]

theorem kap_per (t θ : ℝ) : cKap γ (t, θ + 2 * π) = cKap γ (t, θ) := by
  have h2 : pθ (pθ γ) (t, θ + 2 * π) = pθ (pθ γ) (t, θ) :=
    periodic_deriv (f := fun x => pθ γ (t, x)) (fun x => pθ_per h t x) θ
  unfold cKap
  rw [h2, pθ_per h, spd_per h]

theorem primP_per {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (hp : ∀ θ, f (t, θ + 2 * π) = f (t, θ)) (θ : ℝ) :
    primP p f (t, θ + 2 * π) = primP p f (t, θ) + primP p f (t, p + 2 * π) := by
  have ii := fun a b => (slice_cont hf ht).intervalIntegrable (μ := volume) a b
  unfold primP
  have e := (show Periodic (fun θ => f (t, θ)) (2 * π) from hp).intervalIntegral_add_eq θ p
  show ∫ u in p..θ + 2 * π, f (t, u) = (∫ u in p..θ, f (t, u)) + ∫ u in p..p + 2 * π, f (t, u)
  rw [← e, intervalIntegral.integral_add_adjacent_intervals (ii _ _) (ii _ _)]

theorem len_per {t : ℝ} (ht : t ∈ I) (θ : ℝ) : aLen γ p (t, θ + 2 * π) = aLen γ p (t, θ) + Len γ p t :=
  primP_per h (spd_cd h) ht (spd_per h t) θ

theorem turn_per {t : ℝ} (ht : t ∈ I) (θ : ℝ) : aTurn γ p (t, θ + 2 * π) = aTurn γ p (t, θ) + Tot γ p t :=
  primP_per h ((kap_cd h).mul (spd_cd h)) ht (fun θ => by simp only [kap_per h, spd_per h]) θ

/-- `ang(t, s + L) = ang(t, s) + Tot`. -/
theorem ang_per {t : ℝ} (ht : t ∈ I) (s : ℝ) : ang γ p (t, s + Len γ p t) = ang γ p (t, s) + Tot γ p t := by
  have e : aInv γ p (t, s + Len γ p t) = aInv γ p (t, s) + 2 * π := by
    apply (len_mono h p ht).injective
    show aLen γ p (t, _) = aLen γ p (t, _)
    rw [len_inv h p ht, len_per h ht, len_inv h p ht]
  unfold ang
  simp only [e]
  exact turn_per h ht _

theorem Len_pos {t : ℝ} (ht : t ∈ I) : 0 < Len γ p t := by
  unfold Len
  have := len_mono h p ht (show p < p + 2 * π by linarith [Real.pi_pos])
  simpa [show aLen γ p (t, p) = 0 from primP_self p _ t] using this

theorem Len_cont (p : ℝ) : ContinuousOn (Len γ p) I :=
  (len_smooth h p).continuousOn.comp (f := fun t => (t, p + 2 * π)) (by fun_prop) fun _ ht => ⟨ht, trivial⟩

/-- **The total turning is a multiple of `2π`**, hence constant on an interval of times. -/
theorem Tot_int {t : ℝ} (ht : t ∈ I) : ∃ n : ℤ, Tot γ p t = n * (2 * π) := by
  have h1 := ang_tangent h p ht (p + 2 * π)
  have h2 : cTan γ (t, p + 2 * π) = cTan γ (t, p) := by unfold cTan; rw [pθ_per h, spd_per h]
  have h3 : cTan γ (t, p) ≠ 0 := by
    have := norm_cTan h.isOpen h.smooth h.reg' (q := (t, p)) ⟨ht, trivial⟩
    intro h0; rw [h0] at this; simp at this
  rw [h2] at h1
  have h4 : Complex.exp (((aTurn γ p (t, p + 2 * π) : ℝ) : ℂ) * Complex.I) = 1 := by
    have := mul_left_cancel₀ h3 (h1.symm.trans (mul_one _).symm)
    exact this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
  refine ⟨n, ?_⟩
  have h5 : ((aTurn γ p (t, p + 2 * π) : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]; push_cast; ring
  exact_mod_cast h5

theorem Tot_const (hI : IsPreconnected I) {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) : Tot γ p t = Tot γ p t' := by
  have hc : ContinuousOn (fun t => Tot γ p t / (2 * π)) I :=
    ((turn_smooth h p).continuousOn.comp (f := fun t => (t, p + 2 * π)) (by fun_prop) fun _ ht => ⟨ht, trivial⟩).div_const _
  have hp : (2 * π) ≠ 0 := by positivity
  have hm : MapsTo (fun t => Tot γ p t / (2 * π)) I (range ((↑) : ℤ → ℝ)) := fun t ht => by
    obtain ⟨n, hn⟩ := Tot_int h (p := p) ht
    exact ⟨n, by dsimp only; rw [hn, mul_div_cancel_right₀ _ hp]⟩
  have hD : DiscreteTopology (range ((↑) : ℤ → ℝ)) := (Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding).discreteTopology
  have hq : Tot γ p t / (2 * π) = Tot γ p t' / (2 * π) := hI.constant_of_mapsTo ⟨hD⟩ hc hm ht ht'
  calc Tot γ p t = Tot γ p t / (2 * π) * (2 * π) := (div_mul_cancel₀ _ hp).symm
    _ = Tot γ p t' / (2 * π) * (2 * π) := by rw [hq]
    _ = Tot γ p t' := div_mul_cancel₀ _ hp

end

section
include h
variable (hs : U1.SymAbout I γ p)
include hs

/-- Reflection about the far tip. -/
theorem ang_refl {t : ℝ} (ht : t ∈ I) (s : ℝ) : ang γ p (t, Len γ p t - s) = Tot γ p t - ang γ p (t, s) := by
  rw [show Len γ p t - s = -s + Len γ p t by ring, ang_per h ht, ang_odd h hs ht]; ring

/-- **The real flow on one slab.** -/
theorem flowSlab (hI : IsPreconnected I) {a b : ℝ} {tc lam cf : ℝ → ℝ} {E : ℝ} (ct : ContinuousOn tc (Icc a b)) (cl : ContinuousOn lam (Icc a b))
    (cc : ContinuousOn cf (Icc a b)) (pos : ∀ τ ∈ Icc a b, 0 < lam τ) (mem : ∀ τ ∈ Icc a b, tc τ ∈ I)
    (dt : ∀ τ ∈ Ioo a b, HasDerivAt tc (lam τ ^ 4) τ) (dl : ∀ τ ∈ Ioo a b, HasDerivAt lam (-lam τ * cf τ) τ)
    {t0 : ℝ} (h0 : t0 ∈ I) (hE : E = Tot γ p t0 / 2) :
    FlowSlab a b (fun τ => scJ γ p (tc τ) (lam τ)) (fun τ => scT γ p (tc τ) (lam τ) (cf τ)) cf (fun τ => Len γ p (tc τ) / (2 * lam τ)) E := by
  have hU := isOpen_U h.isOpen
  have hz : ∀ τ (k : ℕ), tc τ ∈ I → scJ γ p (tc τ) (lam τ) (2 * k) 0 = 0 := fun τ k ht => by
    unfold scJ; rw [mul_zero, angJ_even_zero h hs ht k, mul_zero]
  have hzT : ∀ τ (k : ℕ), tc τ ∈ I → scT γ p (tc τ) (lam τ) (cf τ) (2 * k) 0 = 0 := fun τ k ht => by
    unfold scT; rw [mul_zero, aT_even_zero h hs ht k, hz τ k ht]; ring
  refine ⟨fun τ hτ => ⟨fun j _ x => scJ_der h _ _ (mem τ hτ) j x, ?_⟩, fun τ hτ => ⟨fun j _ x => scT_der h _ _ _ (mem τ hτ) j x, ?_⟩, fun τ hτ x => ?_,
    fun j _ => scJ_joint h ct mem cl j, fun j _ => ?_, fun j _ τ hτ x => ?_, ?_, fun τ hτ => hz τ 0 (mem τ hτ), fun τ hτ => hz τ 1 (mem τ hτ),
    fun τ hτ => hz τ 2 (mem τ hτ), fun τ hτ => hzT τ 0 (mem τ hτ), fun τ hτ => hzT τ 1 (mem τ hτ), fun τ hτ x => ?_⟩
  · exact continuous_iff_continuousAt.2 fun x => (scJ_der h _ _ (mem τ hτ) 6 x).continuousAt
  · exact continuous_iff_continuousAt.2 fun x => (scT_der h _ _ _ (mem τ hτ) 4 x).continuousAt
  · have hd := (ang_smooth h p).differentiableAt' hU (q := (tc τ, lam τ * x)) ⟨mem τ hτ, trivial⟩
    rw [angRHS_eq_fderiv h hs (mem τ hτ)]
    have : ((lam τ ^ 4, -cf τ * lam τ * x) : ℝ × ℝ) = lam τ ^ 4 • ((1 : ℝ), (0 : ℝ)) + (-cf τ * lam τ * x) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← pt_eq_fderiv hd, ← pθ_eq_fderiv hd,
      show pθ (ang γ p) (tc τ, lam τ * x) = angJ γ p (tc τ) 1 (lam τ * x) from (ang_deriv h p (mem τ hτ) (lam τ * x)).deriv]
    simp only [scT, scJ, aT, iterate_zero, id_eq]
    push_cast
    ring
  · have ct' : ContinuousOn (fun q : ℝ × ℝ => tc q.1) (Icc a b ×ˢ (univ : Set ℝ)) := ct.comp continuousOn_fst fun q hq => hq.1
    have cl' : ContinuousOn (fun q : ℝ × ℝ => lam q.1) (Icc a b ×ˢ (univ : Set ℝ)) := cl.comp continuousOn_fst fun q hq => hq.1
    have cc' : ContinuousOn (fun q : ℝ × ℝ => cf q.1) (Icc a b ×ˢ (univ : Set ℝ)) := cc.comp continuousOn_fst fun q hq => hq.1
    have c1 : ContinuousOn (fun q : ℝ × ℝ => aT γ p j (tc q.1, lam q.1 * q.2)) (Icc a b ×ˢ (univ : Set ℝ)) :=
      (aT_smooth h p j).continuousOn.comp (ct'.prodMk (cl'.mul continuousOn_snd)) fun q hq => ⟨mem _ hq.1, trivial⟩
    have c2 := scJ_joint h (p := p) ct mem cl j
    have c3 := scJ_joint h (p := p) ct mem cl (j + 1)
    show ContinuousOn (fun q : ℝ × ℝ => lam q.1 ^ (4 + j) * aT γ p j (tc q.1, lam q.1 * q.2) -
      cf q.1 * (q.2 * scJ γ p (tc q.1) (lam q.1) (j + 1) q.2 + j * scJ γ p (tc q.1) (lam q.1) j q.2)) _
    exact ((cl'.pow _).mul c1).sub (cc'.mul ((continuousOn_snd.mul c3).add (continuousOn_const.mul c2)))
  · exact scJ_time h (mem τ (Ioo_subset_Icc_self hτ)) (dt τ hτ) ((dl τ hτ).congr_deriv (by ring)) j x
  · exact ((Len_cont h p).comp ct mem).div (cl.const_mul 2) fun τ hτ => by have := pos τ hτ; positivity
  · have hl := (pos τ hτ).ne'
    have e : lam τ * (2 * (Len γ p (tc τ) / (2 * lam τ)) - x) = Len γ p (tc τ) - lam τ * x := by field_simp
    simp only [scJ, pow_zero, one_mul]
    rw [e]
    show ang γ p (tc τ, _) = 2 * E - ang γ p (tc τ, lam τ * x)
    rw [ang_refl h hs (mem τ hτ), hE, Tot_const h hI (mem τ hτ) h0]; ring

end

/-- info: 'CWFlow.Hairclip.P2.flowSlab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flowSlab

end CWFlow.Hairclip.P2
