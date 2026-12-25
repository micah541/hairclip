import CWFlow.Hairclip.P2B.Family
import CWFlow.Hairclip.P2K.Base

/-!
# P2B: the base of one slab is a jointly regular family in `(s, x)`

`good D`: the (open) set of `s` at which all steps are positive.  There the knots, steps, nodal values and hence the monomial coefficients of
every element are `C¹` in `s`; elements are glued at moving knots (values agree to order 4) and reflected at `ℓ(s)`.
`thFam`: `(th, thT)` with `thT := ∂ₛ th` is a `Fam 4` on `good D`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

section
variable {U : Set ℝ}

theorem cd_der {f : ℝ → ℝ} (hU : IsOpen U) (h : ContDiffOn ℝ 1 f U) : (∀ s ∈ U, HasDerivAt f (deriv f s) s) ∧ ContinuousOn (deriv f) U :=
  ⟨fun s hs => ((h.differentiableOn (by norm_num)) s hs |>.differentiableAt (hU.mem_nhds hs)).hasDerivAt, h.continuousOn_deriv_of_isOpen hU le_rfl⟩

theorem ec_cd {a b : ℝ → ℕ → ℝ} {p q : ℝ → ℝ} (ha : ∀ m ≤ 4, ContDiffOn ℝ 1 (fun s => a s m) U) (hb : ∀ m ≤ 4, ContDiffOn ℝ 1 (fun s => b s m) U)
    (hp : ContDiffOn ℝ 1 p U) (hq : ContDiffOn ℝ 1 q U) : ∀ i < 12, ContDiffOn ℝ 1 (fun s => ec (a s) (b s) (p s) (q s) i) U := by
  have a0 := ha 0 (by norm_num); have a1 := ha 1 (by norm_num); have a2 := ha 2 (by norm_num); have a3 := ha 3 (by norm_num); have a4 := ha 4 le_rfl
  have b0 := hb 0 (by norm_num); have b1 := hb 1 (by norm_num); have b2 := hb 2 (by norm_num); have b3 := hb 3 (by norm_num); have b4 := hb 4 le_rfl
  intro i hi
  interval_cases i <;> simp only [ec] <;> fun_prop

/-- Monomial coefficients of element `e` in `x`. -/
def elA (x : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (p q : ℕ → ℝ) (e i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 12, ec (fun m => (x (e + 1) - x e) ^ m * v e m) (fun m => (x (e + 1) - x e) ^ m * v (e + 1) m) (p e) (q e) m
    * (m.choose i : ℝ) * (-x e) ^ (m - i) / (x (e + 1) - x e) ^ m

theorem jet_unique {f g : ℕ → ℝ → ℝ} (hf : ∀ j x, HasDerivAt (f j) (f (j + 1) x) x) (hg : ∀ j x, HasDerivAt (g j) (g (j + 1) x) x)
    (e : f 0 = g 0) : ∀ j, f j = g j
  | 0 => e
  | j + 1 => funext fun x => (hf j x).unique ((jet_unique hf hg e j) ▸ hg j x)

theorem el_poly (x : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (p q : ℕ → ℝ) (e : ℕ) : ∀ j, el x v p q e j = ej (elA x v p q e) j := by
  refine jet_unique (fun j y => (el_jet e (j + 1)).der j (by omega) y) (fun j y => ej_der _ j y) (funext fun y => ?_)
  unfold el elA ej
  simp only [pow_zero, div_one, Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.sub_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have key : (y - x e) ^ m = ∑ i ∈ Finset.range 12, y ^ i * (-x e) ^ (m - i) * (m.choose i : ℝ) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
    · rw [Finset.mem_range] at *; omega
    · rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hi; omega)]; simp
  rw [div_pow, key, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- One element with moving knots and data. -/
theorem el_fam {n : ℕ} (hU : IsOpen U) {X P Q : ℝ → ℕ → ℝ} {V : ℝ → ℕ → ℕ → ℝ} {e : ℕ} (h0 : ContDiffOn ℝ 1 (fun s => X s e) U)
    (h1 : ContDiffOn ℝ 1 (fun s => X s (e + 1)) U) (hh : ∀ s ∈ U, X s (e + 1) - X s e ≠ 0) (v0 : ∀ m ≤ 4, ContDiffOn ℝ 1 (fun s => V s e m) U)
    (v1 : ∀ m ≤ 4, ContDiffOn ℝ 1 (fun s => V s (e + 1) m) U) (hP : ContDiffOn ℝ 1 (fun s => P s e) U) (hQ : ContDiffOn ℝ 1 (fun s => Q s e) U) :
    ∃ fT, Fam n U (fun s => el (X s) (V s) (P s) (Q s) e) fT := by
  have hs := h1.sub h0
  have c : ∀ i, ContDiffOn ℝ 1 (fun s => elA (X s) (V s) (P s) (Q s) e i) U := fun i => by
    unfold elA
    refine ContDiffOn.sum fun m hm => ?_
    have k := ec_cd (a := fun s m => (X s (e + 1) - X s e) ^ m * V s e m) (b := fun s m => (X s (e + 1) - X s e) ^ m * V s (e + 1) m)
      (fun m hm => (hs.pow m).mul (v0 m hm)) (fun m hm => (hs.pow m).mul (v1 m hm)) hP hQ m (Finset.mem_range.1 hm)
    exact ((k.mul contDiffOn_const).mul (h0.neg.pow _)).div (hs.pow m) fun s hs => pow_ne_zero _ (hh s hs)
  exact ⟨_, (Fam.poly (A := fun i s => elA (X s) (V s) (P s) (Q s) e i) (fun i _ => (cd_der hU (c i)).1) fun i _ => (cd_der hU (c i)).2).congr hU
    fun s _ j _ => (el_poly _ _ _ _ e j).symm⟩

theorem sp_fam (hU : IsOpen U) {X P Q : ℝ → ℕ → ℝ} {V : ℝ → ℕ → ℕ → ℝ} : ∀ n : ℕ, (∀ s ∈ U, ∀ e ≤ n, X s e < X s (e + 1)) →
    (∀ e ≤ n + 1, ContDiffOn ℝ 1 (fun s => X s e) U) → (∀ e ≤ n + 1, ∀ m ≤ 4, ContDiffOn ℝ 1 (fun s => V s e m) U) →
    (∀ e ≤ n, ContDiffOn ℝ 1 (fun s => P s e) U) → (∀ e ≤ n, ContDiffOn ℝ 1 (fun s => Q s e) U) →
    ∃ fT, Fam 3 U (fun s => sp (X s) (V s) (P s) (Q s) n) fT
  | 0, hx, cx, cv, cp, cq => el_fam hU (cx 0 (by omega)) (cx 1 (by omega)) (fun s hs => (sub_pos.2 (hx s hs 0 le_rfl)).ne') (cv 0 (by omega))
      (cv 1 (by omega)) (cp 0 le_rfl) (cq 0 le_rfl)
  | n + 1, hx, cx, cv, cp, cq => by
      obtain ⟨fT, hf⟩ := sp_fam hU n (fun s hs e he => hx s hs e (by omega)) (fun e he => cx e (by omega)) (fun e he => cv e (by omega))
        (fun e he => cp e (by omega)) fun e he => cq e (by omega)
      obtain ⟨gT, hg⟩ := el_fam (n := 3) hU (cx (n + 1) (by omega)) (cx (n + 1 + 1) (by omega)) (fun s hs => (sub_pos.2 (hx s hs (n + 1) le_rfl)).ne')
        (cv (n + 1) (by omega)) (cv (n + 1 + 1) (by omega)) (cp (n + 1) le_rfl) (cq (n + 1) le_rfl)
      exact ⟨_, hf.glue hg hU (cd_der hU (cx (n + 1) (by omega))).1 fun s hs j hj => by
        rw [sp_end (fun e he => hx s hs e (by omega)) hj, el_left (hx s hs (n + 1) le_rfl) hj]⟩

theorem kB_fam (hU : IsOpen U) {X P Q : ℝ → ℕ → ℝ} {V : ℝ → ℕ → ℕ → ℝ} (n : ℕ) (hx : ∀ s ∈ U, ∀ e ≤ n, X s e < X s (e + 1))
    (cx : ∀ e ≤ n + 1, ContDiffOn ℝ 1 (fun s => X s e) U) (cv : ∀ e ≤ n + 1, ∀ m ≤ 4, ContDiffOn ℝ 1 (fun s => V s e m) U)
    (cp : ∀ e ≤ n, ContDiffOn ℝ 1 (fun s => P s e) U) (cq : ∀ e ≤ n, ContDiffOn ℝ 1 (fun s => Q s e) U)
    (h1 : ∀ s, V s (n + 1) 1 = 0) (h3 : ∀ s, V s (n + 1) 3 = 0) : ∃ fT, Fam 3 U (fun s => kB (X s) (V s) (P s) (Q s) n) fT := by
  obtain ⟨fT, hf⟩ := sp_fam hU n hx cx cv cp cq
  obtain ⟨dc, dcc⟩ := cd_der hU (cx (n + 1) le_rfl)
  have hg := (hf.congr hU (g := fun s => spL (X s) (V s) (P s) (Q s) n) fun s hs j hj => sp_eq_spL n (hx s hs) j hj).rf hU dc dcc
  refine ⟨_, hf.glue hg hU dc fun s hs j hj => ?_⟩
  have e : rf (X s (n + 1)) (spL (X s) (V s) (P s) (Q s) n) j (X s (n + 1)) = (-1) ^ j * V s (n + 1) j := by
    unfold rf; rw [show 2 * X s (n + 1) - X s (n + 1) = X s (n + 1) by ring, ← sp_eq_spL n (hx s hs) j hj, sp_end (hx s hs) hj]
  rw [e, sp_end (hx s hs) hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · ring
  · rw [h1]; ring
  · ring
  · rw [h3]; ring
  · ring

end

namespace SlabData

variable {D : SlabData}

/-- The values of `s` at which all steps are positive. -/
def good (D : SlabData) : Set ℝ := {s | ∀ e ≤ D.last, 0 < D.h s e}

theorem pol_cd (a : ℕ → ℝ) : ContDiff ℝ 1 (pol a) := by
  unfold pol; exact ContDiff.sum fun r _ => contDiff_const.mul (contDiff_id.pow r)

theorem x_cont (j : ℕ) : Continuous fun s => D.x s j := by
  have hl : Continuous D.l := (pol_cd D.lc).continuous
  unfold x
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul ((continuous_const.add (continuous_const.mul (hl.pow 3))).rpow_const fun s => Or.inr (by norm_num))
  · exact hl

theorem good_open : IsOpen (good D) := by
  have : good D = ⋂ e ∈ Finset.range (D.last + 1), {s | 0 < D.h s e} := by
    ext s; simp only [good, mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [this]
  exact isOpen_biInter_finset fun e _ => isOpen_lt continuous_const ((x_cont (e + 1)).sub (x_cont e))

theorem mesh_of (t0 : D.tk 0 = 0) {s : ℝ} (hs : s ∈ good D) : Mesh D s := ⟨t0, hs⟩

theorem x_cd (t0 : D.tk 0 = 0) (j : ℕ) (hj : j ≤ D.last + 1) : ContDiffOn ℝ 1 (fun s => D.x s j) (good D) := by
  have hl : ContDiffOn ℝ 1 D.l (good D) := (pol_cd D.lc).contDiffOn
  by_cases h1 : j ≤ 40
  · have : (fun s => D.x s j) = fun _ => D.tk j := funext fun s => by unfold x; rw [if_pos h1]
    rw [this]; exact contDiffOn_const
  · by_cases h2 : j ≤ 40 + D.nC
    · have e : (fun s => D.x s j) = fun s => 40 * (1 + D.C (j - 41) * D.l s ^ 3) ^ (1 / 3 : ℝ) :=
        funext fun s => by unfold x; rw [if_neg h1, if_pos h2]
      rw [e]
      refine contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne (contDiffOn_const.add (contDiffOn_const.mul (hl.pow 3))) fun s hs h0 => ?_)
      have p := x_pos (mesh_of t0 hs) (j - 1) (by unfold last; omega)
      rw [show j - 1 + 1 = j by omega] at p
      have := congrFun e s
      rw [this, h0, zero_rpow (by norm_num), mul_zero] at p
      exact lt_irrefl _ p
    · have : (fun s => D.x s j) = D.l := funext fun s => by unfold x; rw [if_neg h1, if_neg h2]
      rw [this]; exact hl

theorem h_cd (t0 : D.tk 0 = 0) {e : ℕ} (he : e ≤ D.last) : ContDiffOn ℝ 1 (fun s => D.h s e) (good D) :=
  (x_cd t0 (e + 1) (by omega)).sub (x_cd t0 e (by omega))

theorem H_cd (t0 : D.tk 0 = 0) {j : ℕ} (hj : j ≤ D.last + 1) : ContDiffOn ℝ 1 (fun s => D.H s j) (good D) ∧ ∀ s ∈ good D, 0 < D.H s j := by
  unfold H
  by_cases h0 : j = 0
  · simp only [if_pos h0]; exact ⟨h_cd t0 (Nat.zero_le _), fun s hs => hs 0 (Nat.zero_le _)⟩
  · by_cases h1 : j = D.last + 1
    · simp only [if_neg h0, if_pos h1]; exact ⟨h_cd t0 le_rfl, fun s hs => hs _ le_rfl⟩
    · simp only [if_neg h0, if_neg h1]
      have p : ∀ s ∈ good D, 0 < D.h s (j - 1) * D.h s j := fun s hs => mul_pos (hs _ (by omega)) (hs _ (by omega))
      exact ⟨((h_cd t0 (by omega)).mul (h_cd t0 (by omega))).sqrt fun s hs => (p s hs).ne', fun s hs => sqrt_pos.2 (p s hs)⟩

theorem v_cd (t0 : D.tk 0 = 0) {j : ℕ} (hj : j ≤ D.last + 1) (m : ℕ) : ContDiffOn ℝ 1 (fun s => D.v s j m) (good D) := by
  unfold v
  split_ifs
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact (pol_cd _).contDiffOn.div ((H_cd t0 hj).1.pow m) fun s hs => pow_ne_zero _ ((H_cd t0 hj).2 s hs).ne'

theorem kFam (t0 : D.tk 0 = 0) : ∃ kT, Fam 3 (good D) D.k kT :=
  kB_fam good_open D.last (fun _ hs => x_lt (mesh_of t0 hs)) (x_cd t0) (fun _ he m _ => v_cd t0 he m) (fun _ _ => (pol_cd _).contDiffOn)
    (fun _ _ => (pol_cd _).contDiffOn) (fun _ => v_zero (Or.inr rfl) (Or.inl rfl)) fun _ => v_zero (Or.inr rfl) (Or.inr rfl)

/-- **The time derivative of the angle** (and of its `x`-derivatives): no second formula. -/
def thT (D : SlabData) (s : ℝ) (j : ℕ) (x : ℝ) : ℝ := deriv (fun r => D.th r j x) s

theorem thFam (t0 : D.tk 0 = 0) : Fam 4 (good D) D.th D.thT := by
  obtain ⟨kT, hk⟩ := kFam t0
  exact ((hk.prim good_open).congr good_open fun s _ j _ => by cases j <;> rfl).deriv

theorem l_hasDeriv (s : ℝ) : HasDerivAt D.l (deriv D.l s) s := (((pol_cd D.lc).differentiable (by norm_num)) s).hasDerivAt

end SlabData

/-- info: 'CWFlow.Hairclip.P2K.SlabData.thFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SlabData.thFam

end CWFlow.Hairclip.P2K
