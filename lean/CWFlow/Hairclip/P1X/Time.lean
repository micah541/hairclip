import CWFlow.Hairclip.P1X.Step

/-!
# P1X: time derivative of the norms of `θ - θ_c`

`TAKEOVER/P1X/DESIGN.md` §5.  `JF u`: a jointly continuous family of jets with the parity end conditions, for all times (functions given on
a time interval are extended by constants).  `mixed`: the time derivative of `u⁽ʲ⁾` from that of `u`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1X

/-- Jets in `x`, all jointly continuous in `(σ, x)`, odd and `2π`-periodic at the ends. -/
structure JF (u : ℕ → ℝ → ℝ → ℝ) : Prop where
  sj : ∀ σ, SJ fun j => u j σ
  pe : ∀ σ, PEnd fun j => u j σ
  jc : ∀ j, Continuous fun q : ℝ × ℝ => u j q.1 q.2

/-- The jets of `θ' = 1 + u'`. -/
def kj (u : ℕ → ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ := fun j σ x => (if j = 0 then 1 else 0) + u (j + 1) σ x

/-- The right side of the angle equation and its derivatives. -/
def Rj (u : ℕ → ℝ → ℝ → ℝ) (j : ℕ) (σ x : ℝ) : ℝ := -u (j + 4) σ x + Fj (fun j => kj u j σ) j x

variable {u c cs : ℕ → ℝ → ℝ → ℝ}

theorem kj_SJ (h : JF u) (σ : ℝ) : SJ fun j => kj u j σ := fun j x => by
  have := (h.sj σ (j + 1) x).const_add (if j = 0 then (1 : ℝ) else 0)
  exact this.congr_deriv (by simp [kj])
theorem kj_end (h : JF u) (σ : ℝ) : KEnd fun j => kj u j σ := fun i => by
  have := h.pe σ (i + 1)
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at this
  simpa [kj] using this
theorem kj_joint (h : JF u) (j : ℕ) : Continuous fun q : ℝ × ℝ => kj u j q.1 q.2 := continuous_const.add (h.jc (j + 1))

theorem prim_joint {f : ℝ → ℝ → ℝ} (hf : Continuous fun q : ℝ × ℝ => f q.1 q.2) :
    Continuous fun q : ℝ × ℝ => ∫ y in (0 : ℝ)..q.2, f q.1 y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : ℝ × ℝ) y => f q.1 y)
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
theorem int_joint {f : ℝ → ℝ → ℝ} (hf : Continuous fun q : ℝ × ℝ => f q.1 q.2) : Continuous fun σ => I0 (f σ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf 0 π

theorem Fj_joint {k : ℕ → ℝ → ℝ → ℝ} (hk : ∀ j, Continuous fun q : ℝ × ℝ => k j q.1 q.2) (j : ℕ) :
    Continuous fun q : ℝ × ℝ => Fj (fun j => k j q.1) j q.2 := by
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3; have h4 := hk 4; have h5 := hk 5; have h6 := hk 6
  have m : Continuous fun q : ℝ × ℝ => mm (fun j => k j q.1) :=
    ((int_joint (f := fun σ x => k 1 σ x ^ 2) (h1.pow 2)).comp continuous_fst).div_const π
  have s : Continuous fun q : ℝ × ℝ => Sx (fun j => k j q.1) q.2 :=
    (prim_joint (f := fun σ x => k 1 σ x ^ 2) (h1.pow 2)).sub (continuous_snd.mul m)
  match j with
  | 0 => simp only [Fj, Ff]; fun_prop
  | 1 => simp only [Fj]; fun_prop
  | 2 => simp only [Fj]; fun_prop
  | 3 => simp only [Fj]; fun_prop
  | 4 => simp only [Fj]; fun_prop
  | 5 => simp only [Fj]; fun_prop
  | _ + 6 => simp only [Fj]; fun_prop

theorem Rj_joint (h : JF u) (j : ℕ) : Continuous fun q : ℝ × ℝ => Rj u j q.1 q.2 :=
  (h.jc (j + 4)).neg.add (Fj_joint (kj_joint h) j)
theorem Rj_der (h : JF u) {j : ℕ} (hj : j < 5) (σ x : ℝ) : HasDerivAt (Rj u j σ) (Rj u (j + 1) σ x) x := by
  have := (h.sj σ (j + 4) x).neg.add (Fj_der (kj_SJ h σ) hj x)
  rw [show j + 4 + 1 = j + 1 + 4 by ring] at this
  exact this

/-- `∂_σ ∂_x U = ∂_x ∂_σ U` in the form needed. -/
theorem mixed {U V R R' : ℝ → ℝ → ℝ} {a b : ℝ} (hU : ∀ σ x, HasDerivAt (U σ) (V σ x) x) (hR : ∀ σ x, HasDerivAt (R σ) (R' σ x) x)
    (cR : Continuous fun q : ℝ × ℝ => R q.1 q.2) (cR' : Continuous fun q : ℝ × ℝ => R' q.1 q.2)
    (dU : ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => U s x) (R σ x) σ) {σ : ℝ} (hσ : σ ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun s => V s x) (R' σ x) σ := by
  have sl : ∀ y, Continuous fun s => R s y := fun y => cR.comp (continuous_id.prodMk continuous_const)
  have sl' : ∀ y, Continuous fun s => R' s y := fun y => cR'.comp (continuous_id.prodMk continuous_const)
  have key : ∀ s ∈ Ioo a b, V s x = V σ x + ∫ r in σ..s, R' r x := by
    intro s hs
    have h1 : ∀ y, U s y = U σ y + ∫ r in σ..s, R r y := fun y => by
      have hsub : uIcc σ s ⊆ Ioo a b := (convex_Ioo a b).ordConnected.uIcc_subset hσ hs
      have := integral_eq_sub_of_hasDerivAt (f := fun s => U s y) (f' := fun s => R s y) (fun r hr => dU r (hsub hr) y)
        ((sl y).intervalIntegrable σ s)
      linarith
    obtain ⟨C, hC⟩ := (isCompact_uIcc (a := σ) (b := s)).prod (isCompact_Icc (a := x - 1) (b := x + 1)) |>.exists_bound_of_continuousOn
      cR'.continuousOn
    have h2 : HasDerivAt (fun y => ∫ r in σ..s, R r y) (∫ r in σ..s, R' r x) x := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := σ) (b := s) (bound := fun _ => C)
        (F := fun y r => R r y) (F' := fun y r => R' r y) (x₀ := x)
        (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)) ?_ ((sl x).intervalIntegrable _ _)
        (sl' x).aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
      · exact Eventually.of_forall fun y => (sl y).aestronglyMeasurable
      · exact Eventually.of_forall fun r hr y hy => hC (r, y) ⟨uIoc_subset_uIcc hr, Ioo_subset_Icc_self hy⟩
      · exact Eventually.of_forall fun r _ y _ => hR r y
    have h3 : HasDerivAt (U s) (V σ x + ∫ r in σ..s, R' r x) x := by
      have := (hU σ x).add h2
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun y => h1 y)
    exact (hU s x).unique h3
  have h := (prim_der (sl' x) σ σ).const_add (V σ x)
  exact h.congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds hσ] with s hs using key s hs)

/-- If `∂_σ u = R u` then `∂_σ u⁽ʲ⁾ = (R u)⁽ʲ⁾`, `j ≤ 5`. -/
theorem time_jets (h : JF u) {a b : ℝ} (d : ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u 0 s x) (Rj u 0 σ x) σ) :
    ∀ j ≤ 5, ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u j s x) (Rj u j σ x) σ := by
  intro j
  induction j with
  | zero => intro _; exact d
  | succ j ih =>
    intro hj σ hσ x
    exact mixed (U := u j) (V := u (j + 1)) (R := Rj u j) (R' := Rj u (j + 1)) (fun σ x => h.sj σ j x) (fun σ x => Rj_der h (by omega) σ x)
      (Rj_joint h j) (Rj_joint h (j + 1)) (ih (by omega)) hσ x

/-- The residual `ρ = ∂_σ c - R c` of the centre and its derivatives. -/
def res (c cs : ℕ → ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ := fun j σ x => cs j σ x - Rj c j σ x

/-- The energy of the difference. -/
theorem energy_der (hu : JF u) (hc : JF c) (hcs : JF cs) {a b : ℝ} {j : ℕ} (hj : j ≤ 5)
    (du : ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u 0 s x) (Rj u 0 σ x) σ)
    (dc : ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => c j s x) (cs j σ x) σ) {σ : ℝ} (hσ : σ ∈ Ioo a b) :
    HasDerivAt (fun σ => I0 fun x => (u j σ x - c j σ x) ^ 2)
      (2 * I0 fun x => (u j σ x - c j σ x) * (-(u (j + 4) σ x - c (j + 4) σ x)
        + (Fj (fun j => kj u j σ) j x - Fj (fun j => kj c j σ) j x) - res c cs j σ x)) σ := by
  have cz : Continuous fun q : ℝ × ℝ => u j q.1 q.2 - c j q.1 q.2 := (hu.jc j).sub (hc.jc j)
  have cd : Continuous fun q : ℝ × ℝ => Rj u j q.1 q.2 - cs j q.1 q.2 := (Rj_joint hu j).sub (hcs.jc j)
  obtain ⟨a', ha', ha''⟩ := exists_between hσ.1
  obtain ⟨b', hb', hb''⟩ := exists_between hσ.2
  have hd : ∀ τ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => (u j s x - c j s x) ^ 2)
      (2 * (u j τ x - c j τ x) * (Rj u j τ x - cs j τ x)) τ := fun τ hτ x =>
    (((time_jets hu du j hj τ hτ x).sub (dc τ hτ x)).pow 2).congr_deriv (by simp)
  have hC : Continuous fun q : ℝ × ℝ => 2 * (u j q.1 q.2 - c j q.1 q.2) * (Rj u j q.1 q.2 - cs j q.1 q.2) := (continuous_const.mul cz).mul cd
  obtain ⟨C, hC'⟩ := (isCompact_Icc (a := a') (b := b')).prod (isCompact_uIcc (a := 0) (b := π)) |>.exists_bound_of_continuousOn
    hC.continuousOn
  have sl : ∀ {G : ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ => G q.1 q.2) → ∀ τ, Continuous (G τ) := fun hG τ =>
    hG.comp (continuous_const.prodMk continuous_id)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := π) (bound := fun _ => C)
    (F := fun τ x => (u j τ x - c j τ x) ^ 2) (F' := fun τ x => 2 * (u j τ x - c j τ x) * (Rj u j τ x - cs j τ x))
    (Ioo_mem_nhds ha'' hb') (Eventually.of_forall fun τ => (sl (G := fun τ x => (u j τ x - c j τ x) ^ 2) (cz.pow 2) τ).aestronglyMeasurable)
    ((sl (G := fun τ x => (u j τ x - c j τ x) ^ 2) (cz.pow 2) σ).intervalIntegrable _ _)
    (sl (G := fun τ x => 2 * (u j τ x - c j τ x) * (Rj u j τ x - cs j τ x)) hC σ).aestronglyMeasurable
    (Eventually.of_forall fun x hx τ hτ => hC' (τ, x) ⟨Ioo_subset_Icc_self hτ, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ τ hτ => hd τ ⟨ha'.trans hτ.1, hτ.2.trans hb''⟩ x)).2
  refine h.congr_deriv ?_
  unfold I0
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [res, Rj]; ring

/-- **The analytic part of `Piece`** for the difference of a solution and a centre. -/
theorem piece_of {ε : ℝ} {N : Nums} (hu : JF u) (hc : JF c) (hcs : JF cs)
    (du : ∀ σ ∈ Ioo N.a N.b, ∀ x, HasDerivAt (fun s => u 0 s x) (Rj u 0 σ x) σ)
    (dc : ∀ j, ∀ σ ∈ Ioo N.a N.b, ∀ x, HasDerivAt (fun s => c j s x) (cs j σ x) σ)
    (T : ∀ σ ∈ Icc N.a N.b, ∀ j < 5, ∀ x ∈ Icc 0 π, |kj c j σ x| ≤ N.T j)
    (r0 : ∀ σ ∈ Icc N.a N.b, nm (res c cs 0 σ) ≤ N.r0) (r3 : ∀ σ ∈ Icc N.a N.b, nm (res c cs 3 σ) ≤ N.r3)
    (rate : ∀ σ ∈ Ioo N.a N.b, ∃ (n : ℕ) (t : ℕ → ℝ) (P dP : Fin 4 → Fin 4 → ℝ → ℝ), Rate (fun j => kj c j σ) ε N.μ n t P dP) :
    Piece ε N (kj c) (fun j σ x => u j σ x - c j σ x) (res c cs) := by
  have e : ∀ σ, (tp (fun j => kj c j σ) fun j x => u j σ x - c j σ x) = fun j => kj u j σ := fun σ => by
    funext j x; simp only [tp, kj]; ring
  have sl : ∀ {G : ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ => G q.1 q.2) → ∀ τ, Continuous (G τ) := fun hG τ =>
    hG.comp (continuous_const.prodMk continuous_id)
  have cz : ∀ j, Continuous fun q : ℝ × ℝ => (u j q.1 q.2 - c j q.1 q.2) ^ 2 := fun j => ((hu.jc j).sub (hc.jc j)).pow 2
  have cr : ∀ j σ, Continuous (res c cs j σ) := fun j σ => sl ((hcs.jc j).sub (Rj_joint hc j)) σ
  refine ⟨fun σ _ => kj_SJ hc σ, fun σ _ => kj_end hc σ, fun σ _ j x => (hu.sj σ j x).sub (hc.sj σ j x), fun σ _ i => ?_,
    fun σ _ j hj x => ?_, fun σ _ => cr 0 σ, fun σ _ => cr 5 σ, fun σ _ => ?_, (int_joint (f := fun σ x => (u 0 σ x - c 0 σ x) ^ 2) (cz 0)).continuousOn,
    (int_joint (f := fun σ x => (u 5 σ x - c 5 σ x) ^ 2) (cz 5)).continuousOn, fun σ hσ => ?_, fun σ hσ => ?_, T, r0, r3, rate⟩
  · have h1 := hu.pe σ i
    have h2 := hc.pe σ i
    simp only at h1 h2 ⊢
    rw [h1.1, h1.2, h2.1, h2.2]; simp
  · exact (hcs.sj σ j x).sub (Rj_der hc (by have := hj.2; omega) σ x)
  · have h1 := hcs.pe σ 2
    have h2 := hc.pe σ 4
    have h3 := Fj4_end (kj_end hc σ)
    simp only [Nat.reduceMul] at h1 h2
    simp only [res, Rj, Nat.reduceAdd]
    rw [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]; simp
  · rw [e σ]; exact energy_der hu hc hcs (by norm_num) du (dc 0) hσ
  · rw [e σ]; exact energy_der hu hc hcs le_rfl du (dc 5) hσ

/-- info: 'CWFlow.Hairclip.P1X.piece_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece_of

end CWFlow.Hairclip.P1X
