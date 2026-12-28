import CWFlow.Hairclip.P1X.Chain
import CWFlow.Hairclip.Cert4Split.Statements

/-!
# P1X: a solution of the P1 gauge equations as a family of jets

`TAKEOVER/P1X/DESIGN.md` §7.  `jet th s j σ x`: the `x`-derivatives of `th (σ, ·)`, extended by constants outside `[0, s]`.  `sol_JF`, `sol_eq`:
the hypotheses of `run_bound`.  `L_formula`: the length.  `b2_loc`: the closing parameter.
-/

open Set Real MeasureTheory intervalIntegral Filter Function
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P1X

open CWFlow.Hairclip.C1 CWFlow.Hairclip.Cert4Split

/-! ### Derivatives of odd periodic functions -/

section
variable {f : ℝ → ℝ}

theorem iD_der (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt

theorem iD_neg (h : ∀ x, f (-x) = -f x) (j : ℕ) (x : ℝ) : iteratedDeriv j f (-x) = -((-1) ^ j * iteratedDeriv j f x) := by
  have h1 := iteratedDeriv_comp_neg j f x
  have h2 : (fun x => f (-x)) = -f := funext h
  rw [h2, iteratedDeriv_neg, smul_eq_mul] at h1
  have h3 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(-1 : ℝ) ^ j) * h1 - iteratedDeriv j f (-x) * h3

theorem iD_per (h : ∀ x, f (x + 2 * π) = f x) (j : ℕ) (x : ℝ) : iteratedDeriv j f (x + 2 * π) = iteratedDeriv j f x := by
  have h1 := congrFun (iteratedDeriv_comp_add_const j f (2 * π)) x
  rw [← h1]; exact congrArg (fun g => iteratedDeriv j g x) (funext h)

theorem iD_end (h : ∀ x, f (-x) = -f x) (hp : ∀ x, f (x + 2 * π) = f x) (i : ℕ) :
    iteratedDeriv (2 * i) f 0 = 0 ∧ iteratedDeriv (2 * i) f π = 0 := by
  have e : ∀ x, iteratedDeriv (2 * i) f (-x) = -iteratedDeriv (2 * i) f x := fun x => by rw [iD_neg h]; simp
  refine ⟨by have := e 0; rw [neg_zero] at this; linarith, ?_⟩
  have h1 := e π
  have h2 := iD_per hp (2 * i) (-π)
  rw [show -π + 2 * π = π by ring] at h2
  linarith

/-- A bound on `[0, π]` is a bound everywhere. -/
theorem iD_red (h : ∀ x, f (-x) = -f x) (hp : ∀ x, f (x + 2 * π) = f x) (j : ℕ) {B : ℝ} (hB : ∀ x ∈ Icc 0 π, |iteratedDeriv j f x| ≤ B) (α : ℝ) :
    |iteratedDeriv j f α| ≤ B := by
  have per : Periodic (iteratedDeriv j f) (2 * π) := iD_per hp j
  obtain ⟨y, hy, e⟩ := per.exists_mem_Ico₀ two_pi_pos α
  rw [e]
  rcases le_total y π with h1 | h1
  · exact hB y ⟨hy.1, h1⟩
  · have h2 := per (-y)
    have h3 := hB (-y + 2 * π) ⟨by linarith [hy.2], by linarith⟩
    rwa [h2, iD_neg h, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h3

theorem meanPer_even {g : ℝ → ℝ} (hg : Continuous g) (he : ∀ x, g (-x) = g x) (hp : Periodic g (2 * π)) : meanPer g = I0 g / π := by
  have h1 := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at h1
  have h2 := integral_add_adjacent_intervals (hg.intervalIntegrable (-π) 0) (hg.intervalIntegrable (μ := volume) 0 π)
  have h3 : (∫ x in (-π)..0, g x) = ∫ x in (0 : ℝ)..π, g x := by
    have := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := π)
    simp only [neg_zero, he] at this
    exact this.symm
  unfold meanPer I0
  rw [h1, ← h2, h3]
  field_simp; ring
end

/-! ### The jets -/

/-- The point of `[0, s]` nearest to `σ`. -/
def clp (s σ : ℝ) : ℝ := max 0 (min σ s)
theorem clp_mem {s : ℝ} (hs : 0 ≤ s) (σ : ℝ) : clp s σ ∈ Icc 0 s := ⟨le_max_left _ _, max_le hs (min_le_right _ _)⟩
theorem clp_eq {s σ : ℝ} (h : σ ∈ Icc 0 s) : clp s σ = σ := by rw [clp, min_eq_left h.2, max_eq_right h.1]

def jet (th : ℝ × ℝ → ℝ) (s : ℝ) (j : ℕ) (σ x : ℝ) : ℝ := iteratedDeriv j (fun β => th (clp s σ, β)) x

variable {b2 s : ℝ} {th : ℝ × ℝ → ℝ} {L : ℝ → ℝ}

theorem sol_JF (h : P1Sol b2 s th L) : JF (jet th s) := by
  have m := clp_mem h.s_pos.le
  refine ⟨fun σ j x => iD_der (h.slice_smooth _ (m σ)) j x, fun σ i => iD_end (h.odd _ (m σ)) (h.periodic _ (m σ)) i, fun j => ?_⟩
  exact (h.jets_cont j).comp_continuous (f := fun q : ℝ × ℝ => (clp s q.1, q.2)) (by unfold clp; fun_prop) fun q => ⟨m q.1, trivial⟩

theorem mm_eq (h : P1Sol b2 s th L) {σ : ℝ} (hσ : σ ∈ Icc 0 s) :
    meanPer (fun α => iteratedDeriv 2 (fun β => th (σ, β)) α ^ 2) = mm fun j => kj (jet th s) j σ := by
  have hu := sol_JF h
  have e : ∀ x, kj (jet th s) 1 σ x = iteratedDeriv 2 (fun β => th (σ, β)) x := fun x => by simp [kj, jet, clp_eq hσ]
  have hf := h.slice_smooth σ hσ
  have c : Continuous (iteratedDeriv 2 fun β => th (σ, β)) := continuous_iff_continuousAt.2 fun x => (iD_der hf 2 x).continuousAt
  rw [meanPer_even (g := fun α => iteratedDeriv 2 (fun β => th (σ, β)) α ^ 2) (c.pow 2) (fun x => by rw [iD_neg (h.odd σ hσ)]; norm_num) (fun x => by
    show iteratedDeriv 2 _ (x + 2 * π) ^ 2 = _; rw [iD_per (h.periodic σ hσ)])]
  simp only [mm, e]

/-- The gauge equation in the form `θ_σ = -θ'''' + F(θ)`. -/
theorem sol_eq (h : P1Sol b2 s th L) : ∀ σ ∈ Ioo 0 s, ∀ x, HasDerivAt (fun r => jet th s 0 r x) (Rj (jet th s) 0 σ x) σ := by
  intro σ hσ x
  have hI := Ioo_subset_Icc_self hσ
  have hf := h.slice_smooth σ hI
  set f : ℝ → ℝ := fun β => th (σ, β) with hf'
  have h1 : HasDerivAt (fun r => jet th s 0 r x) (P1RHS f x) σ :=
    (h.eq σ hσ x).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hσ] with r hr
      simp [jet, clp_eq (Ioo_subset_Icc_self hr)])
  refine h1.congr_deriv ?_
  have d : ∀ j x, HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := iD_der hf
  have c : ∀ j, Continuous (iteratedDeriv j f) := fun j => continuous_iff_continuousAt.2 fun x => (d j x).continuousAt
  have e0 : ∀ j x, kj (jet th s) j σ x = (if j = 0 then 1 else 0) + iteratedDeriv (j + 1) f x := fun j x => by simp only [kj, jet, clp_eq hI]; rfl
  have hm := mm_eq h hI
  set W := meanPer fun α => iteratedDeriv 2 f α ^ 2 with hW
  have A : antiZeroMean (fun β => iteratedDeriv 2 f β ^ 2 - W) x = Sx (fun j => kj (jet th s) j σ) x := by
    have hodd := h.odd σ hI
    have hper := h.periodic σ hI
    have hmean : meanPer (fun β => iteratedDeriv 2 f β ^ 2 - W) = 0 := meanPer_sub_meanPer ((c 2).pow 2)
    rw [antiZeroMean_eq_integral_of_even_zero_mean (g := fun β => iteratedDeriv 2 f β ^ 2 - W) (((c 2).pow 2).sub continuous_const)
      (fun x => by show iteratedDeriv 2 f (x + 2 * π) ^ 2 - W = _; rw [iD_per (f := f) hper])
      (fun x => by show iteratedDeriv 2 f (-x) ^ 2 - W = _; rw [iD_neg (f := f) hodd]; norm_num) hmean,
      intervalIntegral.integral_sub (f := fun β => iteratedDeriv 2 f β ^ 2) (((c 2).pow 2).intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [Sx, ← hm, e0, one_ne_zero, if_false, zero_add, Nat.reduceAdd, smul_eq_mul, sub_zero]
  have B : deriv (fun β => nlFlux (deriv f β)) x = (2 * deriv f x + deriv f x ^ 2) * iteratedDeriv 2 f x := by
    have h2 := d 1 x
    rw [iteratedDeriv_one] at h2
    have h3 := ((h2.pow 2).add ((h2.pow 3).div_const 3)).deriv
    simp only [nlFlux]
    refine Eq.trans ?_ (h3.trans ?_)
    · rfl
    · simp only [Nat.reduceAdd]; ring
  have e1 : iteratedDeriv 1 f x = deriv f x := by rw [iteratedDeriv_one]
  simp only [P1RHS, P1Nl, Rj, Fj, Ff, ← hW]
  rw [A, B]
  simp only [e0, jet, clp_eq hI, one_ne_zero, if_false, if_true, zero_add, Nat.reduceAdd, e1]
  ring

/-! ### The length -/

theorem L_formula (h : P1Sol b2 s th L) {σ : ℝ} (hσ : σ ∈ Icc 0 s) :
    L σ = (L0_q : ℝ) * exp (-∫ τ in (0 : ℝ)..σ, mm fun j => kj (jet th s) j τ) := by
  set m : ℝ → ℝ := fun τ => mm fun j => kj (jet th s) j τ with hm
  have cm : Continuous m := (int_joint (f := fun σ x => kj (jet th s) 1 σ x ^ 2) ((kj_joint (sol_JF h) 1).pow 2)).div_const π
  have dG : ∀ σ, HasDerivAt (fun σ => ∫ τ in (0 : ℝ)..σ, m τ) (m σ) σ := prim_der cm 0
  have cG : Continuous fun σ => ∫ τ in (0 : ℝ)..σ, m τ := continuous_iff_continuousAt.2 fun x => (dG x).continuousAt
  have key : ∀ σ ∈ Icc 0 s, L σ * exp (∫ τ in (0 : ℝ)..σ, m τ) = L 0 * exp (∫ τ in (0 : ℝ)..0, m τ) := by
    intro σ hσ
    rcases hσ.1.eq_or_lt with rfl | h0
    · rfl
    obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope (fun σ => L σ * exp (∫ τ in (0 : ℝ)..σ, m τ)) (fun _ => 0) h0
      ((h.L_cont.mono (Icc_subset_Icc_right hσ.2)).mul (continuous_exp.comp cG).continuousOn) fun r hr => by
        have hr' : r ∈ Ioo 0 s := ⟨hr.1, hr.2.trans_le hσ.2⟩
        have h1 := (h.L_eq r hr').mul (dG r).exp
        rw [mm_eq h (Ioo_subset_Icc_self hr')] at h1
        exact h1.congr_deriv (by simp only [hm]; ring)
    have h2 := (div_eq_zero_iff.1 e.symm).resolve_right (sub_pos.2 h0).ne'
    linarith
  have := key σ hσ
  rw [integral_same, exp_zero, mul_one, h.L_init] at this
  rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne', this]

/-! ### The closing parameter -/

theorem closure_der (b : ℝ) : HasDerivAt closureInt (-I0 fun α => sin (phi0 b α) * sin (2 * α)) b := by
  have c1 : Continuous fun q : ℝ × ℝ => phi0 q.1 q.2 := by
    unfold phi0 th0
    exact continuous_snd.add ((continuous_fst.mul (by fun_prop)).add ((contDiff_sinSum gamma0Modes).continuous.comp continuous_snd))
  have sl : ∀ b, Continuous (phi0 b) := fun b => c1.comp (continuous_const.prodMk continuous_id)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := π) (bound := fun _ => 1)
    (F := fun b α => cos (phi0 b α)) (F' := fun b α => -(sin (phi0 b α) * sin (2 * α))) (x₀ := b) univ_mem
    (Eventually.of_forall fun b => (continuous_cos.comp (sl b)).aestronglyMeasurable) ((continuous_cos.comp (sl b)).intervalIntegrable _ _)
    (((continuous_sin.comp (sl b)).mul (by fun_prop)).neg.aestronglyMeasurable)
    (Eventually.of_forall fun α _ b _ => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_sin_le_one _))
    intervalIntegrable_const
    (Eventually.of_forall fun α _ b _ => by
      have h1 : HasDerivAt (fun b => phi0 b α) (sin (2 * α)) b := by
        unfold phi0 th0
        simpa using (((hasDerivAt_id b).mul_const (sin (2 * α))).add_const (sinSum gamma0Modes α)).const_add α
      exact h1.cos.congr_deriv (by ring))).2
  refine h.congr_deriv ?_
  simp only [I0, intervalIntegral.integral_neg]

theorem closure_slope {b b' : ℝ} : |(I0 fun α => sin (phi0 b α) * sin (2 * α)) - I0 fun α => sin (phi0 b' α) * sin (2 * α)| ≤ π * |b - b'| := by
  have sl : ∀ b, Continuous (phi0 b) := fun b => by unfold phi0; exact continuous_id.add (contDiff_th0 b).continuous
  have c : ∀ b, Continuous fun α => sin (phi0 b α) * sin (2 * α) := fun b => (continuous_sin.comp (sl b)).mul (by fun_prop)
  rw [← I0_sub (c b) (c b')]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := |b - b'|)
    (f := fun α => sin (phi0 b α) * sin (2 * α) - sin (phi0 b' α) * sin (2 * α)) (fun α _ => by
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have h1 : |sin (phi0 b α) - sin (phi0 b' α)| ≤ |b - b'| := by
        refine (abs_sin_sub_sin_le _ _).trans ?_
        have : phi0 b α - phi0 b' α = (b - b') * sin (2 * α) := by unfold phi0 th0; ring
        rw [this, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
      exact (mul_le_mul h1 (abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _))
  rw [sub_zero, abs_of_pos pi_pos, Real.norm_eq_abs, mul_comm] at h
  exact h

/-- The zero of `closureInt` in an interval of length `≤ 1/10` lies within `e` of `m` if `|closureInt m| ≤ e` and the slope at `m` is at
least `3/2`. -/
theorem b2_loc {m b w e : ℝ} (hw : π * w ≤ 1 / 2) (hb : |b - m| ≤ w) (h1 : |closureInt m| ≤ e)
    (h2 : 3 / 2 ≤ I0 fun α => sin (phi0 m α) * sin (2 * α)) (h0 : closureInt b = 0) : |b - m| ≤ e := by
  rcases eq_or_ne b m with rfl | hne
  · rw [sub_self, abs_zero]; exact (abs_nonneg _).trans h1
  -- mean value theorem
  have mv : ∃ x, |x - m| ≤ w ∧ closureInt b - closureInt m = -(I0 fun α => sin (phi0 x α) * sin (2 * α)) * (b - m) := by
    have cont : Continuous closureInt := continuous_iff_continuousAt.2 fun x => (closure_der x).continuousAt
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope closureInt _ h cont.continuousOn fun x _ => closure_der x
      refine ⟨x, ?_, ?_⟩
      · rw [abs_sub_comm] at hb ⊢
        rw [abs_of_pos (by linarith)] at hb
        rw [abs_of_pos (by linarith [hx.2])]; linarith [hx.1]
      · rw [e]; field_simp [(sub_pos.2 h).ne']; ring
    · obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope closureInt _ h cont.continuousOn fun x _ => closure_der x
      refine ⟨x, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)] at hb
        rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
      · rw [e, div_mul_cancel₀ _ (sub_pos.2 h).ne']
  obtain ⟨x, hx, e1⟩ := mv
  have h3 := closure_slope (b := x) (b' := m)
  have h4 : π * |x - m| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hx pi_pos.le).trans hw
  have h5 : 1 ≤ I0 fun α => sin (phi0 x α) * sin (2 * α) := by have := abs_le.1 (h3.trans h4); linarith [this.1]
  rw [h0, zero_sub] at e1
  have h6 : |closureInt m| = (I0 fun α => sin (phi0 x α) * sin (2 * α)) * |b - m| := by
    rw [← abs_neg, e1, abs_mul, abs_neg, abs_of_pos (by linarith)]
  have := mul_le_mul_of_nonneg_right h5 (abs_nonneg (b - m))
  linarith

end CWFlow.Hairclip.P1X
