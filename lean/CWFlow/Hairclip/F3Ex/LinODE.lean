import CWFlow.Hairclip.S1Ex.Sys

/-!
# F3Ex 1: a linear equation of order 4 on the whole line

For continuous `c₀, …, c₃ : ℝ → ℝ` the companion system `y₀′ = y₁, y₁′ = y₂, y₂′ = y₃, y₃′ = Σ cᵢ yᵢ` has exactly one
solution on `ℝ` with given data at one point (`exists_global`, `unique_global`); it is `C^∞` if the `cᵢ` are (`smooth`).

Existence on `[t₀ − n, t₀ + n]`: Picard–Lindelöf for the field with the state clamped to `[−M, M]` (bounded, Lipschitz);
Gronwall shows that the clamp is not active. Then uniqueness glues the solutions for `n = 1, 2, …`.
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal

noncomputable section

namespace CWFlow.Hairclip.F3Ex

open CWFlow.Hairclip.S1Ex (E4 cl cl_eq abs_cl_le abs_cl_sub_le)

/-- The companion field. -/
def V (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) : E4 :=
  ![u 1, u 2, u 3, c 0 t * u 0 + c 1 t * u 1 + c 2 t * u 2 + c 3 t * u 3]

@[simp] theorem V_0 (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) : V c t u 0 = u 1 := rfl
@[simp] theorem V_1 (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) : V c t u 1 = u 2 := rfl
@[simp] theorem V_2 (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) : V c t u 2 = u 3 := rfl
@[simp] theorem V_3 (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) :
    V c t u 3 = c 0 t * u 0 + c 1 t * u 1 + c 2 t * u 2 + c 3 t * u 3 := rfl

/-- The growth constant at time `t`. -/
def kap (c : Fin 4 → ℝ → ℝ) (t : ℝ) : ℝ := 1 + (|c 0 t| + |c 1 t| + |c 2 t| + |c 3 t|)

theorem V_sub (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u w : E4) : V c t u - V c t w = V c t (u - w) := by
  funext j; fin_cases j <;> simp [V]; ring

theorem norm_V_le (c : Fin 4 → ℝ → ℝ) (t : ℝ) (u : E4) : ‖V c t u‖ ≤ kap c t * ‖u‖ := by
  have hu : ∀ j, |u j| ≤ ‖u‖ := fun j => by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
  have h0 := norm_nonneg u
  have hK : (1 : ℝ) ≤ kap c t := by
    unfold kap
    linarith [abs_nonneg (c 0 t), abs_nonneg (c 1 t), abs_nonneg (c 2 t), abs_nonneg (c 3 t)]
  have h1 : ‖u‖ ≤ kap c t * ‖u‖ := le_mul_of_one_le_left h0 hK
  have t1 : ∀ i j, |c i t * u j| ≤ |c i t| * ‖u‖ := fun i j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  fin_cases j
  · exact (hu 1).trans h1
  · exact (hu 2).trans h1
  · exact (hu 3).trans h1
  · show |c 0 t * u 0 + c 1 t * u 1 + c 2 t * u 2 + c 3 t * u 3| ≤ _
    have e1 := abs_add_le (c 0 t * u 0 + c 1 t * u 1 + c 2 t * u 2) (c 3 t * u 3)
    have e2 := abs_add_le (c 0 t * u 0 + c 1 t * u 1) (c 2 t * u 2)
    have e3 := abs_add_le (c 0 t * u 0) (c 1 t * u 1)
    have := t1 0 0; have := t1 1 1; have := t1 2 2; have := t1 3 3
    have e : kap c t * ‖u‖ = ‖u‖ + (|c 0 t| * ‖u‖ + |c 1 t| * ‖u‖ + |c 2 t| * ‖u‖ + |c 3 t| * ‖u‖) := by
      unfold kap; ring
    rw [e]; linarith

theorem lipschitz_V {c : Fin 4 → ℝ → ℝ} {t : ℝ} {K : ℝ≥0} (h : kap c t ≤ K) : LipschitzWith K (V c t) := by
  refine LipschitzWith.of_dist_le_mul fun u w => ?_
  rw [dist_eq_norm, dist_eq_norm, V_sub]
  exact (norm_V_le c t _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- `kap` is bounded on compact intervals. -/
theorem exists_K {c : Fin 4 → ℝ → ℝ} (hc : ∀ i, Continuous (c i)) (a b : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, kap c t ≤ K := by
  have hk : Continuous (kap c) := by
    unfold kap; have := hc 0; have := hc 1; have := hc 2; have := hc 3; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hk.continuousOn
  refine ⟨Real.toNNReal M, fun t ht => ?_⟩
  have := hM t ht
  exact ((le_abs_self _).trans this).trans (Real.le_coe_toNNReal M)

/-- **Uniqueness on an open interval.** -/
theorem unique_Ioo {c : Fin 4 → ℝ → ℝ} (hc : ∀ i, Continuous (c i)) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {f g : ℝ → E4}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (V c t (f t)) t) (hg : ∀ t ∈ Ioo a b, HasDerivAt g (V c t (g t)) t)
    (h : f t₀ = g t₀) : EqOn f g (Ioo a b) := by
  obtain ⟨K, hK⟩ := exists_K hc a b
  exact ODE_solution_unique_of_mem_Ioo (v := V c) (s := fun _ => univ) (K := K)
    (fun t ht => (lipschitz_V (hK t (Ioo_subset_Icc_self ht))).lipschitzOnWith) ht₀ (fun t ht => ⟨hf t ht, trivial⟩)
    (fun t ht => ⟨hg t ht, trivial⟩) h

theorem unique_global {c : Fin 4 → ℝ → ℝ} (hc : ∀ i, Continuous (c i)) {t₀ : ℝ} {f g : ℝ → E4}
    (hf : ∀ t, HasDerivAt f (V c t (f t)) t) (hg : ∀ t, HasDerivAt g (V c t (g t)) t) (h : f t₀ = g t₀) : f = g := by
  funext t
  exact unique_Ioo hc (a := min t t₀ - 1) (b := max t t₀ + 1)
    ⟨by linarith [min_le_right t t₀], by linarith [le_max_right t t₀]⟩ (fun t _ => hf t) (fun t _ => hg t) h
    ⟨by linarith [min_le_left t t₀], by linarith [le_max_left t t₀]⟩

/-! ### Existence on a compact interval -/

/-- The clamp of a state. -/
def clv (M : ℝ) (u : E4) : E4 := fun j => cl M (u j)

theorem norm_clv_le {M : ℝ} (hM : 0 ≤ M) (u : E4) : ‖clv M u‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).2 fun j => by simpa [clv, Real.norm_eq_abs] using abs_cl_le hM (u j)

theorem norm_clv_le' {M : ℝ} (hM : 0 ≤ M) (u : E4) : ‖clv M u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have h := abs_cl_sub_le M (u j) 0
  have h0 : cl M 0 = 0 := cl_eq (by simpa using hM)
  rw [h0, sub_zero, sub_zero] at h
  exact h.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j)

theorem clv_eq {M : ℝ} {u : E4} (h : ‖u‖ ≤ M) : clv M u = u := by
  funext j
  exact cl_eq ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j : |u j| ≤ ‖u‖).trans h)

theorem lipschitz_clv (M : ℝ) : LipschitzWith 1 (clv M) := by
  refine LipschitzWith.of_dist_le_mul fun u w => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro j
  exact (abs_cl_sub_le M (u j) (w j)).trans (by simpa [Real.dist_eq] using dist_le_pi_dist u w j)

/-- Gronwall on `[0, n]`, homogeneous form. -/
theorem gron {g g' : ℝ → E4} {K n : ℝ} (hg : ∀ s ∈ Icc 0 n, HasDerivWithinAt g (g' s) (Icc 0 n) s)
    (hb : ∀ s ∈ Icc 0 n, ‖g' s‖ ≤ K * ‖g s‖) : ∀ s ∈ Icc 0 n, ‖g s‖ ≤ ‖g 0‖ * Real.exp (K * s) := by
  intro s hs
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g 0‖) (K := K) (ε := 0)
    (fun x hx => (hg x hx).continuousWithinAt)
    (fun x hx => (hg x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)) le_rfl
    (fun x hx => by rw [add_zero]; exact hb x (Ico_subset_Icc_self hx)) s hs
  rwa [gronwallBound_ε0, sub_zero] at h

theorem exists_Icc {c : Fin 4 → ℝ → ℝ} (hc : ∀ i, Continuous (c i)) (t₀ : ℝ) (y₀ : E4) {n : ℝ} (hn : 0 < n) :
    ∃ y : ℝ → E4, y t₀ = y₀ ∧ ∀ t ∈ Ioo (t₀ - n) (t₀ + n), HasDerivAt y (V c t (y t)) t := by
  obtain ⟨K, hK⟩ := exists_K hc (t₀ - n) (t₀ + n)
  have hK0 : (0 : ℝ) ≤ K := K.2
  set M : ℝ := ‖y₀‖ * Real.exp (K * n) with hMdef
  have hM : 0 ≤ M := by positivity
  have hmem : t₀ ∈ Icc (t₀ - n) (t₀ + n) := ⟨by linarith, by linarith⟩
  have hP : IsPicardLindelof (fun t u => V c t (clv M u)) (⟨t₀, hmem⟩ : Icc (t₀ - n) (t₀ + n)) y₀
      (Real.toNNReal (K * M * n)) 0 (Real.toNNReal (K * M)) K := by
    refine ⟨fun t ht => ?_, fun u _ => ?_, fun t ht u _ => ?_, ?_⟩
    · have := (lipschitz_V (hK t ht)).comp (lipschitz_clv M)
      rw [mul_one] at this
      exact this.lipschitzOnWith
    · refine Continuous.continuousOn (continuous_pi fun j => ?_)
      have := hc 0; have := hc 1; have := hc 2; have := hc 3
      fin_cases j <;> simp [V] <;> fun_prop
    · rw [Real.coe_toNNReal _ (mul_nonneg hK0 hM)]
      exact (norm_V_le c t _).trans (mul_le_mul (hK t ht) (norm_clv_le hM u) (norm_nonneg _) hK0)
    · rw [Real.coe_toNNReal _ (mul_nonneg hK0 hM), Real.coe_toNNReal _ (by positivity)]
      simp
  obtain ⟨w, hw0, hw⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hw0' : w t₀ = y₀ := hw0
  have hb : ∀ t ∈ Icc (t₀ - n) (t₀ + n), ‖V c t (clv M (w t))‖ ≤ K * ‖w t‖ := fun t ht =>
    (norm_V_le c t _).trans (mul_le_mul (hK t ht) (norm_clv_le' hM _) (norm_nonneg _) hK0)
  have hexp : ∀ s ∈ Icc (0 : ℝ) n, ‖y₀‖ * Real.exp (K * s) ≤ M := fun s hs =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hK0)) (norm_nonneg _)
  -- forward and backward
  have hfw : ∀ s ∈ Icc (0 : ℝ) n, ‖w (t₀ + s)‖ ≤ M := by
    intro s hs
    have hmaps : MapsTo (fun s : ℝ => t₀ + s) (Icc 0 n) (Icc (t₀ - n) (t₀ + n)) := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h := gron (g := fun s => w (t₀ + s)) (g' := fun s => V c (t₀ + s) (clv M (w (t₀ + s)))) (K := K) (n := n)
      (fun r hr => by
        have h1 : HasDerivWithinAt (fun s : ℝ => t₀ + s) 1 (Icc 0 n) r := (hasDerivAt_id r).const_add t₀ |>.hasDerivWithinAt
        have := HasDerivWithinAt.scomp r (hw (t₀ + r) (hmaps hr)) h1 hmaps
        rwa [one_smul] at this) (fun r hr => hb _ (hmaps hr)) s hs
    simp only [add_zero, hw0'] at h
    exact h.trans (hexp s hs)
  have hbw : ∀ s ∈ Icc (0 : ℝ) n, ‖w (t₀ - s)‖ ≤ M := by
    intro s hs
    have hmaps : MapsTo (fun s : ℝ => t₀ - s) (Icc 0 n) (Icc (t₀ - n) (t₀ + n)) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h := gron (g := fun s => w (t₀ - s)) (g' := fun s => -V c (t₀ - s) (clv M (w (t₀ - s)))) (K := K) (n := n)
      (fun r hr => by
        have h1 : HasDerivWithinAt (fun s : ℝ => t₀ - s) (-1) (Icc 0 n) r :=
          (hasDerivAt_id r).const_sub t₀ |>.hasDerivWithinAt
        have := HasDerivWithinAt.scomp r (hw (t₀ - r) (hmaps hr)) h1 hmaps
        rwa [neg_one_smul] at this) (fun r hr => by rw [norm_neg]; exact hb _ (hmaps hr)) s hs
    simp only [sub_zero, hw0'] at h
    exact h.trans (hexp s hs)
  have hall : ∀ t ∈ Icc (t₀ - n) (t₀ + n), ‖w t‖ ≤ M := by
    intro t ht
    rcases le_total t₀ t with h | h
    · have := hfw (t - t₀) ⟨by linarith, by linarith [ht.2]⟩
      rwa [add_sub_cancel] at this
    · have := hbw (t₀ - t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [sub_sub_cancel] at this
  refine ⟨w, hw0', fun t ht => ?_⟩
  have h := (hw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [clv_eq (hall t (Ioo_subset_Icc_self ht))] at h

/-- **Global existence.** -/
theorem exists_global {c : Fin 4 → ℝ → ℝ} (hc : ∀ i, Continuous (c i)) (t₀ : ℝ) (y₀ : E4) :
    ∃ y : ℝ → E4, y t₀ = y₀ ∧ ∀ t, HasDerivAt y (V c t (y t)) t := by
  choose Y hY0 hY using fun n : ℕ => exists_Icc hc t₀ y₀ (n := (n : ℝ) + 1) (by positivity)
  set N : ℝ → ℕ := fun t => ⌈|t - t₀|⌉₊ with hN
  have hmem : ∀ t, |t - t₀| < (N t : ℝ) + 1 := fun t => (Nat.le_ceil _).trans_lt (lt_add_one _)
  have key : ∀ (m n : ℕ) (t : ℝ), |t - t₀| < (m : ℝ) + 1 → |t - t₀| < (n : ℝ) + 1 → Y m t = Y n t := by
    intro m n t hm hn
    set r : ℝ := min ((m : ℝ) + 1) ((n : ℝ) + 1) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have h1 : r ≤ (m : ℝ) + 1 := min_le_left _ _
    have h2 : r ≤ (n : ℝ) + 1 := min_le_right _ _
    have ht := abs_lt.1 (lt_min hm hn)
    refine unique_Ioo hc (a := t₀ - r) (b := t₀ + r) (t₀ := t₀) ⟨by linarith, by linarith⟩
      (fun s hs => hY m s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => hY n s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by rw [hY0, hY0])
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun t => Y (N t) t, hY0 _, fun t => ?_⟩
  have ht := abs_lt.1 (hmem t)
  have hO : Ioo (t₀ - ((N t : ℝ) + 1)) (t₀ + ((N t : ℝ) + 1)) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hY (N t) t ⟨by linarith, by linarith⟩).congr_of_eventuallyEq ?_
  filter_upwards [hO] with s hs
  exact key _ _ s (hmem s) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- **Smoothness.** -/
theorem smooth {c : Fin 4 → ℝ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) {y : ℝ → E4}
    (hy : ∀ t, HasDerivAt y (V c t (y t)) t) : ContDiff ℝ ∞ y := by
  have hd : deriv y = fun t => V c t (y t) := funext fun t => (hy t).deriv
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hy t).continuousAt)
  | succ n ih =>
    have e : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [e, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hy t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [hd]
    have hyj : ∀ j, ContDiff ℝ n fun t => y t j := fun j => (contDiff_pi.1 ih) j
    have hcj : ∀ j, ContDiff ℝ n (c j) := fun j => contDiff_infty.1 (hc j) n
    refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · exact hyj 1
    · exact hyj 2
    · exact hyj 3
    · exact ((((hcj 0).mul (hyj 0)).add ((hcj 1).mul (hyj 1))).add ((hcj 2).mul (hyj 2))).add ((hcj 3).mul (hyj 3))

end CWFlow.Hairclip.F3Ex

/-- info: 'CWFlow.Hairclip.F3Ex.exists_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.exists_global
/-- info: 'CWFlow.Hairclip.F3Ex.unique_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.unique_global
/-- info: 'CWFlow.Hairclip.F3Ex.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.smooth
