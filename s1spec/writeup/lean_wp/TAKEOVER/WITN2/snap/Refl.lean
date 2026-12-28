import CWFlow.Hairclip.P2W2.Cells
import CWFlow.Hairclip.P2.FourPt
import CWFlow.Hairclip.P2A.BaseCert

/-!
# P2W2 4: the base beyond the reflection point

For `x > l` everything is evaluated at `2l - x`: `rf` (derivatives of the angle), `Qr` (`∫₀ˣ th₂²`), `Sr` (`∫₀ˣ ρ`), `r2` (`ρ″`).  Here the equality with the values
of the base at `x` is proved (for `ρ″` almost everywhere, because `th⁽⁶⁾` is a right derivative).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip P2K P2W P2A
open CWFlow.Hairclip.P2 hiding sg_cont

/-- `th m x` (`m ≥ 1`) from the values on `[0, l]`. -/
def rf (th : ℕ → ℝ → ℝ) (l : ℝ) (m : ℕ) (x : ℝ) : ℝ := if x ≤ l then th m x else (-1) ^ (m + 1) * th m (2 * l - x)
/-- `Q(x) = ∫₀ˣ th₂²`. -/
def Qr (th : ℕ → ℝ → ℝ) (l x : ℝ) : ℝ := if x ≤ l then Qf (kOf th) x else 2 * Qf (kOf th) l - Qf (kOf th) (2 * l - x)
/-- The defect of the reflection in the equation. -/
def DD (th : ℕ → ℝ → ℝ) (l lT c : ℝ) : ℝ := lT - c * l + Qf (kOf th) l
/-- `S(x) = ∫₀ˣ ρ`. -/
def Sr (th thT : ℕ → ℝ → ℝ) (l lT c the theT x : ℝ) : ℝ :=
  if x ≤ l then ∫ y in (0 : ℝ)..x, rhoOf th thT c y
  else (∫ y in (0 : ℝ)..(2 * l - x), rhoOf th thT c y) + 2 * (x - l) * theT - 2 * (the - th 0 (2 * l - x)) * DD th l lT c
/-- `ρ″`. -/
def r2 (th thT : ℕ → ℝ → ℝ) (l lT c x : ℝ) : ℝ :=
  if x ≤ l then rho2Of th thT c x else rho2Of th thT c (2 * l - x) + 2 * DD th l lT c * th 3 (2 * l - x)

/-- The base at one time, with the time derivative. -/
structure RB (th thT : ℕ → ℝ → ℝ) (l lT the theT : ℝ) : Prop where
  lpos : 0 < l
  jet : JetR 5 th
  jet6 : ∀ x, HasDerivWithinAt (th 5) (th 6 x) (Ioi x) x
  bdd6 : ∀ R, ∃ M, ∀ x, |x| ≤ R → |th 6 x| ≤ M
  meas6 : Measurable (th 6)
  refl : ∀ x, th 0 (2 * l - x) = 2 * the - th 0 x
  jetT : JetR 4 thT
  reflT : ∀ x, thT 0 (2 * l - x) + 2 * lT * th 1 (2 * l - x) = 2 * theT - thT 0 x

section
variable {th thT : ℕ → ℝ → ℝ} {l lT c the theT : ℝ}

theorem RB.odd (h : RB th thT l lT the theT) {m : ℕ} (hm : m ≤ 4) (x : ℝ) : th (m + 1) (2 * l - x) = (-1) ^ m * th (m + 1) x := refl_der h.jet h.refl m (by omega) x

theorem RB.rf_eq (h : RB th thT l lT the theT) {m : ℕ} (h1 : 1 ≤ m) (h5 : m ≤ 5) : rf th l m = th m := by
  funext x
  unfold rf
  split_ifs with hx
  · rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [h.odd (by omega) x, ← mul_assoc, ← pow_add, show n + 1 + 1 + n = 2 * (n + 1) by ring, pow_mul]; norm_num

theorem RB.the0 (h : RB th thT l lT the theT) : th 0 l = the := by have := h.refl l; rw [show 2 * l - l = l by ring] at this; linarith

/-- An integral beyond `l`. -/
theorem int_refl {f : ℝ → ℝ} (fc : Continuous f) (x : ℝ) : ∫ y in (0 : ℝ)..x, f y = (∫ y in (0 : ℝ)..l, f y) + ∫ y in (2 * l - x)..l, f (2 * l - y) := by
  rw [intervalIntegral.integral_comp_sub_left f (2 * l), show 2 * l - l = l by ring, show 2 * l - (2 * l - x) = x by ring]
  exact (integral_add_adjacent_intervals (fc.intervalIntegrable _ _) (fc.intervalIntegrable _ _)).symm

theorem RB.Q_ref (h : RB th thT l lT the theT) (x : ℝ) : Qf (kOf th) x = 2 * Qf (kOf th) l - Qf (kOf th) (2 * l - x) := by
  have c2 : Continuous fun y => th 2 y ^ 2 := (h.jet.cont (by norm_num)).pow 2
  show ∫ y in (0 : ℝ)..x, th 2 y ^ 2 = 2 * (∫ y in (0 : ℝ)..l, th 2 y ^ 2) - ∫ y in (0 : ℝ)..(2 * l - x), th 2 y ^ 2
  rw [int_refl (l := l) c2 x]
  have e : ∀ y, th 2 (2 * l - y) ^ 2 = th 2 y ^ 2 := fun y => by rw [h.odd (m := 1) (by norm_num) y]; ring
  simp only [e]
  have := integral_add_adjacent_intervals (c2.intervalIntegrable (μ := volume) 0 (2 * l - x)) (c2.intervalIntegrable (2 * l - x) l)
  linarith

theorem RB.Qr_eq (h : RB th thT l lT the theT) : Qr th l = Qf (kOf th) := by
  funext x; unfold Qr; split_ifs
  · rfl
  · exact (h.Q_ref x).symm

theorem RB.rho_cont (h : RB th thT l lT the theT) (c : ℝ) : Continuous (rhoOf th thT c) := by
  have a0 := h.jetT.cont (j := 0) (by norm_num)
  have a1 := h.jet.cont (j := 1) (by norm_num)
  have a2 := h.jet.cont (j := 2) (by norm_num)
  have a4 := h.jet.cont (j := 4) (by norm_num)
  have q : Continuous fun x => ∫ y in (0 : ℝ)..x, th 2 y ^ 2 := intervalIntegral.continuous_primitive (fun a b => (a2.pow 2).intervalIntegrable a b) 0
  have e : rhoOf th thT c = fun x => thT 0 x - (-th 4 x - c * x * th 1 x - th 1 x ^ 2 * th 2 x + th 1 x * Qf (kOf th) x) := rfl
  rw [e]
  exact a0.sub ((((a4.neg.sub ((continuous_const.mul continuous_id).mul a1)).sub ((a1.pow 2).mul a2))).add (a1.mul q))

/-- **`ρ` beyond `l`.** -/
theorem RB.rho_ref (h : RB th thT l lT the theT) (y : ℝ) : rhoOf th thT c (2 * l - y) = 2 * theT - rhoOf th thT c y - 2 * DD th l lT c * th 1 y := by
  have q : ∫ z in (0 : ℝ)..(2 * l - y), th 2 z ^ 2 = 2 * Qf (kOf th) l - ∫ z in (0 : ℝ)..y, th 2 z ^ 2 := by
    have := h.Q_ref (2 * l - y); rw [show 2 * l - (2 * l - y) = y by ring] at this; exact this
  have t := h.reflT y
  have a1 := h.odd (m := 0) (by norm_num) y
  have a2 := h.odd (m := 1) (by norm_num) y
  have a4 := h.odd (m := 3) (by norm_num) y
  norm_num at a1 a2 a4
  unfold rhoOf angRHS DD
  rw [a1] at t
  rw [q, a2, a4, a1]
  linear_combination t

theorem RB.Sr_eq (h : RB th thT l lT the theT) : Sr th thT l lT c the theT = fun x => ∫ y in (0 : ℝ)..x, rhoOf th thT c y := by
  funext x; unfold Sr; split_ifs with hx
  · rfl
  · have rc := h.rho_cont c
    have c1 := h.jet.cont (j := 1) (by norm_num)
    rw [int_refl (l := l) rc x]
    simp only [h.rho_ref]
    have i1 : ∫ y in (2 * l - x)..l, (2 * theT - rhoOf th thT c y - 2 * DD th l lT c * th 1 y)
        = 2 * theT * (x - l) - (∫ y in (2 * l - x)..l, rhoOf th thT c y) - 2 * DD th l lT c * (th 0 l - th 0 (2 * l - x)) := by
      have j1 := intervalIntegral.integral_sub (μ := volume) (a := 2 * l - x) (b := l) (f := fun y => 2 * theT - rhoOf th thT c y) (g := fun y => 2 * DD th l lT c * th 1 y)
        ((continuous_const.sub rc).intervalIntegrable _ _) ((c1.const_mul _).intervalIntegrable _ _)
      have j2 := intervalIntegral.integral_sub (μ := volume) (a := 2 * l - x) (b := l) (f := fun _ => 2 * theT) (g := rhoOf th thT c) (continuous_const.intervalIntegrable _ _) (rc.intervalIntegrable _ _)
      rw [j1, j2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt (fun y _ => h.jet.der 0 (by norm_num) y) (c1.intervalIntegrable _ _), smul_eq_mul]
      ring
    have := integral_add_adjacent_intervals (rc.intervalIntegrable (μ := volume) 0 (2 * l - x)) (rc.intervalIntegrable (2 * l - x) l)
    rw [i1, h.the0]; linarith

theorem RB.reflT2 (h : RB th thT l lT the theT) (x : ℝ) : thT 2 (2 * l - x) + 2 * lT * th 3 (2 * l - x) = -thT 2 x := by
  have cT : ∀ j < 4, ∀ x, HasDerivAt (fun y => thT j (2 * l - y)) (-thT (j + 1) (2 * l - x)) x := fun j hj x =>
    (HasDerivAt.comp x (h.jetT.der j hj (2 * l - x)) ((hasDerivAt_id x).const_sub (2 * l))).congr_deriv (by ring)
  have ct : ∀ j < 5, ∀ x, HasDerivAt (fun y => th j (2 * l - y)) (-th (j + 1) (2 * l - x)) x := fun j hj x =>
    (HasDerivAt.comp x (h.jet.der j hj (2 * l - x)) ((hasDerivAt_id x).const_sub (2 * l))).congr_deriv (by ring)
  have e1 : ∀ x, -thT 1 (2 * l - x) + 2 * lT * -th 2 (2 * l - x) = -thT 1 x := fun x => by
    have a := (cT 0 (by norm_num) x).add ((ct 1 (by norm_num) x).const_mul (2 * lT))
    have b := (h.jetT.der 0 (by norm_num) x).const_sub (2 * theT)
    exact a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun y => h.reflT y))
  have a := (cT 1 (by norm_num) x).neg.add ((ct 2 (by norm_num) x).neg.const_mul (2 * lT))
  have b := (h.jetT.der 1 (by norm_num) x).neg
  have := a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun y => e1 y))
  linarith

/-- The fifth derivative is differentiable almost everywhere. -/
theorem RB.diff5 (h : RB th thT l lT the theT) : ∀ᵐ x, DifferentiableAt ℝ (th 5) x := by
  have key : ∀ N : ℕ, ∀ᵐ x, x ∈ Icc (-(N : ℝ)) N → DifferentiableWithinAt ℝ (th 5) (Icc (-(N : ℝ)) N) x := fun N => by
    obtain ⟨M, hM⟩ := h.bdd6 N
    refine LipschitzOnWith.ae_differentiableWithinAt_of_mem_real (C := Real.toNNReal M) (LipschitzOnWith.of_dist_le_mul ?_)
    have main : ∀ x ∈ Icc (-(N : ℝ)) N, ∀ y ∈ Icc (-(N : ℝ)) N, x ≤ y → |th 5 y - th 5 x| ≤ M * (y - x) := fun x hx y hy hxy =>
      norm_image_sub_le_of_norm_deriv_right_le_segment (f' := th 6) h.jet.top.continuousOn (fun z _ => (h.jet6 z).Ici_of_Ioi)
        (fun z hz => hM z (abs_le.2 ⟨hx.1.trans hz.1, hz.2.le.trans hy.2⟩)) y ⟨hxy, le_rfl⟩
    have tn : M ≤ Real.toNNReal M := Real.le_coe_toNNReal M
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
      exact (main x hx y hy hxy).trans (mul_le_mul_of_nonneg_right tn (sub_nonneg.2 hxy))
    · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      exact (main y hy x hx hxy).trans (mul_le_mul_of_nonneg_right tn (sub_nonneg.2 hxy))
  filter_upwards [ae_all_iff.2 key] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  obtain ⟨a, b⟩ := abs_lt.1 hN
  exact (hx N ⟨a.le, b.le⟩).differentiableAt (Icc_mem_nhds a b)

theorem RB.th6 (h : RB th thT l lT the theT) : ∀ᵐ x, th 6 x = -th 6 (2 * l - x) := by
  filter_upwards [h.diff5] with x hx
  have d := hx.hasDerivAt
  have e1 : th 6 x = deriv (th 5) x := (uniqueDiffWithinAt_Ioi x).eq_deriv _ (h.jet6 x) d.hasDerivWithinAt
  have hd : HasDerivAt (th 5) (deriv (th 5) x) (2 * l - (2 * l - x)) := by rwa [show 2 * l - (2 * l - x) = x by ring]
  have d2 : HasDerivAt (th 5) (-deriv (th 5) x) (2 * l - x) := by
    have := (HasDerivAt.comp (2 * l - x) hd ((hasDerivAt_id (2 * l - x)).const_sub (2 * l))).congr_deriv (show _ = -deriv (th 5) x by ring)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    have := h.odd (m := 4) (by norm_num) y
    show th 5 y = th 5 (2 * l - y)
    rw [this]; ring
  have e2 := (uniqueDiffWithinAt_Ioi (2 * l - x)).eq_deriv _ (h.jet6 (2 * l - x)) d2.hasDerivWithinAt
  rw [e1, e2, neg_neg]

/-- **`ρ″` beyond `l`**, up to the sign, almost everywhere. -/
theorem RB.r2_eq (h : RB th thT l lT the theT) : ∀ᵐ x, r2 th thT l lT c x ^ 2 = rho2Of th thT c x ^ 2 := by
  filter_upwards [h.th6] with x hx
  unfold r2; split_ifs
  · rfl
  · have q : ∫ z in (0 : ℝ)..x, th 2 z ^ 2 = 2 * Qf (kOf th) l - ∫ z in (0 : ℝ)..(2 * l - x), th 2 z ^ 2 := h.Q_ref x
    have t := h.reflT2 x
    have a1 := h.odd (m := 0) (by norm_num) x
    have a2 := h.odd (m := 1) (by norm_num) x
    have a3 := h.odd (m := 2) (by norm_num) x
    have a4 := h.odd (m := 3) (by norm_num) x
    norm_num at a1 a2 a3 a4
    have e : rho2Of th thT c (2 * l - x) + 2 * DD th l lT c * th 3 (2 * l - x) = -rho2Of th thT c x := by
      unfold rho2Of angRHS2 Af DD
      rw [q, a1, a2, a3, a4, hx]
      rw [a3] at t
      linear_combination t
    rw [e, neg_sq]
end

/-- `ρ″` times a continuous function, squared, is integrable. -/
theorem RB.rho2_ii {th thT : ℕ → ℝ → ℝ} {l lT the theT : ℝ} (h : RB th thT l lT the theT) (c : ℝ) {g : ℝ → ℝ} (gc : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun x => g x * rho2Of th thT c x ^ 2) volume a b := by
  have t2 := h.jetT.cont (j := 2) (by norm_num)
  have a1 := h.jet.cont (j := 1) (by norm_num)
  have a2 := h.jet.cont (j := 2) (by norm_num)
  have a3 := h.jet.cont (j := 3) (by norm_num)
  have a4 := h.jet.cont (j := 4) (by norm_num)
  have q : Continuous fun x => ∫ y in (0 : ℝ)..x, th 2 y ^ 2 := intervalIntegral.continuous_primitive (fun a b => (a2.pow 2).intervalIntegrable a b) 0
  obtain ⟨M, hM⟩ := h.bdd6 (max |a| |b|)
  have i6 : IntervalIntegrable (th 6) volume a b := by
    refine (intervalIntegrable_const (c := M)).mono_fun h.meas6.aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_))
    have hx' := uIoc_subset_uIcc hx
    have : |x| ≤ max |a| |b| := by
      rcases mem_uIcc.1 hx' with ⟨p, q⟩ | ⟨p, q⟩
      · exact abs_le_max_abs_abs p q
      · rw [max_comm]; exact abs_le_max_abs_abs p q
    exact (hM x this).trans (le_abs_self M)
  have i66 : IntervalIntegrable (fun x => th 6 x ^ 2) volume a b := by
    refine (intervalIntegrable_const (c := M ^ 2)).mono_fun (h.meas6.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_))
    have hx' := uIoc_subset_uIcc hx
    have : |x| ≤ max |a| |b| := by
      rcases mem_uIcc.1 hx' with ⟨p, q⟩ | ⟨p, q⟩
      · exact abs_le_max_abs_abs p q
      · rw [max_comm]; exact abs_le_max_abs_abs p q
    show ‖th 6 x ^ 2‖ ≤ ‖M ^ 2‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (th 6 x)), abs_of_nonneg (sq_nonneg M), ← sq_abs (th 6 x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x this) 2
  -- `ρ″ = th₆ + G`, `G` continuous
  have hG : Continuous fun x => rho2Of th thT c x - th 6 x := by
    have e : (fun x => rho2Of th thT c x - th 6 x) = fun x => thT 2 x - (((∫ y in (0 : ℝ)..x, th 2 y ^ 2) - c * x) * th 3 x + 2 * (th 2 x ^ 2 - c) * th 2 x + 2 * th 2 x * th 3 x * th 1 x
        - (th 1 x ^ 2 * th 4 x + 6 * th 1 x * th 2 x * th 3 x + 2 * th 2 x ^ 3)) := funext fun x => by unfold rho2Of angRHS2 Af; ring
    rw [e]
    have q' : Continuous fun x => (∫ y in (0 : ℝ)..x, th 2 y ^ 2) - c * x := q.sub (continuous_const.mul continuous_id)
    exact t2.sub ((((q'.mul a3).add ((((a2.pow 2).sub continuous_const).const_mul 2).mul a2)).add (((a2.const_mul 2).mul a3).mul a1)).sub
      ((((a1.pow 2).mul a4).add (((a1.const_mul 6).mul a2).mul a3)).add ((a2.pow 3).const_mul 2)))
  have e : (fun x => g x * rho2Of th thT c x ^ 2) = fun x => g x * th 6 x ^ 2 + 2 * g x * (rho2Of th thT c x - th 6 x) * th 6 x + g x * (rho2Of th thT c x - th 6 x) ^ 2 := funext fun x => by ring
  rw [e]
  refine ((i66.continuousOn_mul gc.continuousOn).add (i6.continuousOn_mul (Continuous.continuousOn (f := fun x => 2 * g x * (rho2Of th thT c x - th 6 x)) (by fun_prop)))).add ?_
  exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### The base of `CertFor` -/

/-- The base of one slab at one time. -/
theorem rb_of {D : ℕ → SlabData} {i : ℕ} {τ : ℝ} (t0 : (D (i + 2)).tk 0 = 0) (hg : sOf i τ ∈ SlabData.good (D (i + 2))) :
    RB (bth D i τ) (bthT D i τ) (bl D i τ) (blT D i τ) (bthe D i τ) (btheT D i τ) := by
  have F := SlabData.fixed (SlabData.mesh_of t0 hg)
  have Fa := SlabData.thFam t0
  have JT := Fa.jetT hg
  refine { lpos := F.lpos, jet := F.jet, jet6 := F.jet6, bdd6 := F.bdd6, meas6 := F.meas6, refl := F.refl, jetT := ⟨fun j hj x => (JT.der j hj x).const_mul _, JT.top.const_mul _⟩, reflT := fun x => ?_ }
  have a := Fa.chain SlabData.good_open hg (j := 0) (by norm_num) (y := fun r => 2 * (D (i + 2)).l r - x) (((D (i + 2)).l_hasDeriv (sOf i τ)).const_mul 2 |>.sub_const x)
  have b := ((SlabData.the_hasDeriv t0 hg).const_mul 2).sub (Fa.ds _ hg 0 (by norm_num) x)
  have e := a.unique (b.congr_of_eventuallyEq (by
    filter_upwards [SlabData.good_open.mem_nhds hg] with r hr
    exact (SlabData.fixed (SlabData.mesh_of t0 hr)).refl x))
  unfold bthT blT btheT bth bl
  linear_combination (2 / dt0) * e

/-- info: 'CWFlow.Hairclip.P2W2.RB.Sr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RB.Sr_eq
/-- info: 'CWFlow.Hairclip.P2W2.RB.r2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RB.r2_eq
/-- info: 'CWFlow.Hairclip.P2W2.rb_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rb_of

end CWFlow.Hairclip.P2W2
