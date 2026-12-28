import CWFlow.Hairclip.Prelude

/-!
# P2: closing lemma on slabs with jumps (unit P2L1, KC6)

`PROOF.md` §6, with the corrections of `R_P2NEW/REVIEW.md` F-3, F-4.  Real numbers only.  Time is cut into slabs `[t i, t (i+1)]`,
`i < n`; an energy is one continuous function `Y i` per slab and may jump up by `J i` at `t (i+1)`.  Differential inequalities are
needed only while the bootstrap box holds at EARLIER times (`chain`, `close_box`, `closing`).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

/-- Grönwall on one slab with a dissipation term `β b` (`β` of any sign). -/
theorem gron_b {a β Φ t0 τ : ℝ} (ha : 0 < a) (h0 : t0 ≤ τ) {y y' b : ℝ → ℝ} (hc : ContinuousOn y (Icc t0 τ))
    (hb : ContinuousOn b (Icc t0 τ)) (hd : ∀ s ∈ Ioo t0 τ, HasDerivAt y (y' s) s)
    (hi : ∀ s ∈ Ioo t0 τ, y' s ≤ -a * y s - β * b s + Φ) :
    y τ + β * (∫ s in t0..τ, exp (-a * (τ - s)) * b s) - Φ / a ≤ exp (-a * (τ - t0)) * (y t0 - Φ / a) := by
  have hB : ContinuousOn (fun s => exp (a * s) * b s) (Icc t0 τ) := (by fun_prop : Continuous fun s => exp (a * s)).continuousOn.mul hb
  have hP : ContinuousOn (fun s => ∫ r in t0..s, exp (a * r) * b r) (Icc t0 τ) := by
    have := continuousOn_primitive_interval (μ := volume) (f := fun s => exp (a * s) * b s) (a := t0) (b := τ)
      (by rw [uIcc_of_le h0]; exact hB.integrableOn_Icc)
    rwa [uIcc_of_le h0] at this
  have hPd : ∀ s ∈ Ioo t0 τ, HasDerivAt (fun s => ∫ r in t0..s, exp (a * r) * b r) (exp (a * s) * b s) s := fun s hs => by
    refine integral_hasDerivAt_right ?_ ?_ (hB.continuousAt (Icc_mem_nhds hs.1 hs.2))
    · exact (hB.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    · exact (hB.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  have hE : ∀ s, HasDerivAt (fun s => exp (a * s)) (exp (a * s) * a) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul a).exp
  have hH : ∀ s ∈ Ioo t0 τ, HasDerivAt (fun s => exp (a * s) * (y s - Φ / a) + β * ∫ r in t0..s, exp (a * r) * b r)
      (exp (a * s) * a * (y s - Φ / a) + exp (a * s) * y' s + β * (exp (a * s) * b s)) s := fun s hs =>
    ((hE s).mul ((hd s hs).sub_const _)).add ((hPd s hs).const_mul β)
  have hanti : AntitoneOn (fun s => exp (a * s) * (y s - Φ / a) + β * ∫ r in t0..s, exp (a * r) * b r) (Icc t0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact ((by fun_prop : Continuous fun s => exp (a * s)).continuousOn.mul (hc.sub continuousOn_const)).add
        (continuousOn_const.mul hP)
    · rw [interior_Icc]; exact fun s hs => (hH s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hH s hs).deriv]
      have e : exp (a * s) * a * (y s - Φ / a) + exp (a * s) * y' s + β * (exp (a * s) * b s) =
          exp (a * s) * (y' s - (-a * y s - β * b s + Φ)) := by field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [hi s hs])
  have key := hanti (left_mem_Icc.2 h0) (right_mem_Icc.2 h0) h0
  simp only [integral_same, mul_zero, add_zero] at key
  have e1 : (∫ s in t0..τ, exp (-a * (τ - s)) * b s) = exp (-(a * τ)) * ∫ s in t0..τ, exp (a * s) * b s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show _ = _
    rw [← mul_assoc, ← exp_add]; ring_nf
  have e2 : exp (-(a * τ)) * exp (a * τ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have e3 : exp (-a * (τ - t0)) = exp (-(a * τ)) * exp (a * t0) := by rw [← exp_add]; ring_nf
  have := mul_le_mul_of_nonneg_left key (exp_pos (-(a * τ))).le
  rw [e1, e3]
  calc y τ + β * (exp (-(a * τ)) * ∫ s in t0..τ, exp (a * s) * b s) - Φ / a
      = exp (-(a * τ)) * (exp (a * τ) * (y τ - Φ / a) + β * ∫ r in t0..τ, exp (a * r) * b r) := by
        linear_combination (-(y τ - Φ / a)) * e2
    _ ≤ _ := this
    _ = _ := by ring

/-- The accumulated dissipation `∫_{t 0}^τ e^{-a(τ-s)} b(s) ds` over the slabs, `τ` in slab `i`. -/
def acc (a : ℝ) (t : ℕ → ℝ) (b : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, τ => ∫ s in t 0..τ, exp (-a * (τ - s)) * b 0 s
  | i + 1, τ => exp (-a * (τ - t (i + 1))) * acc a t b i (t (i + 1)) + ∫ s in t (i + 1)..τ, exp (-a * (τ - s)) * b (i + 1) s

/-- One energy on slabs: continuous on each closed slab, differentiable inside, jump at most `J i` upwards at `t (i+1)`. -/
structure SlabFun (n : ℕ) (t : ℕ → ℝ) (Y Y' : ℕ → ℝ → ℝ) (J : ℕ → ℝ) : Prop where
  cont : ∀ i < n, ContinuousOn (Y i) (Icc (t i) (t (i + 1)))
  der : ∀ i < n, ∀ s ∈ Ioo (t i) (t (i + 1)), HasDerivAt (Y i) (Y' i s) s
  jump : ∀ i, i + 1 < n → Y (i + 1) (t (i + 1)) ≤ Y i (t (i + 1)) + J i

variable {n : ℕ} {t : ℕ → ℝ}

theorem acc_nonneg {a : ℝ} (ht : ∀ i < n, t i ≤ t (i + 1)) {b : ℕ → ℝ → ℝ} (hb0 : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), 0 ≤ b i s) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), 0 ≤ acc a t b i τ := by
  have hint : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), 0 ≤ ∫ s in t i..τ, exp (-a * (τ - s)) * b i s := fun i hi τ hτ =>
    intervalIntegral.integral_nonneg hτ.1 fun s hs => mul_nonneg (exp_pos _).le (hb0 i hi s ⟨hs.1, hs.2.trans hτ.2⟩)
  intro i
  induction i with
  | zero => exact hint 0
  | succ i ih =>
    intro hi τ hτ
    have hi' : i < n := by omega
    exact add_nonneg (mul_nonneg (exp_pos _).le (ih hi' _ (right_mem_Icc.2 (ht i hi')))) (hint _ hi τ hτ)

/-- **Chain over slabs with jumps.** The inequality `Y' ≤ -aY - βb + Φ` is needed only at times before `τ`. -/
theorem chain {a β Φ : ℝ} (ha : 0 < a) (ht : ∀ i < n, t i ≤ t (i + 1)) {Y Y' b : ℕ → ℝ → ℝ} {J : ℕ → ℝ} (hY : SlabFun n t Y Y' J)
    (hb : ∀ i < n, ContinuousOn (b i) (Icc (t i) (t (i + 1)))) (hJ : ∀ i, 0 ≤ J i) (hΦ : 0 ≤ Φ) (hY0 : 0 ≤ Y 0 (t 0)) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)),
      (∀ j ≤ i, ∀ s ∈ Ioo (t j) (t (j + 1)), (j < i ∨ s < τ) → Y' j s ≤ -a * Y j s - β * b j s + Φ) →
      Y i τ + β * acc a t b i τ ≤ Y 0 (t 0) + (∑ j ∈ Finset.range i, J j) + Φ / a := by
  have hΦa : 0 ≤ Φ / a := div_nonneg hΦ ha.le
  -- one slab: from the value `E` at its start
  have step : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), (∀ s ∈ Ioo (t i) τ, Y' i s ≤ -a * Y i s - β * b i s + Φ) →
      ∀ A M : ℝ, 0 ≤ M → Y i (t i) + β * A ≤ M + Φ / a →
      Y i τ + β * (exp (-a * (τ - t i)) * A + ∫ s in t i..τ, exp (-a * (τ - s)) * b i s) ≤ M + Φ / a := by
    intro i hi τ hτ hineq A M hM hstart
    have hs : Icc (t i) τ ⊆ Icc (t i) (t (i + 1)) := Icc_subset_Icc_right hτ.2
    have h := gron_b ha hτ.1 ((hY.cont i hi).mono hs) ((hb i hi).mono hs)
      (fun s hs => hY.der i hi s ⟨hs.1, hs.2.trans_le hτ.2⟩) hineq
    have he1 : exp (-a * (τ - t i)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hτ.1])
    have he0 := (exp_pos (-a * (τ - t i))).le
    have h2 : exp (-a * (τ - t i)) * (Y i (t i) - Φ / a + β * A) ≤ exp (-a * (τ - t i)) * M :=
      mul_le_mul_of_nonneg_left (by linarith) he0
    have h3 : exp (-a * (τ - t i)) * M ≤ M := mul_le_of_le_one_left hM he1
    linarith
  intro i
  induction i with
  | zero =>
    intro hi τ hτ hin
    have h := step 0 hi τ hτ (fun s hs => hin 0 le_rfl s ⟨hs.1, hs.2.trans_le hτ.2⟩ (Or.inr hs.2)) 0 (Y 0 (t 0)) hY0 (by linarith)
    simpa [acc] using h
  | succ i ih =>
    intro hi τ hτ hin
    have hi' : i < n := by omega
    have h1 := ih hi' _ (right_mem_Icc.2 (ht i hi')) fun j hj s hs _ => hin j (by omega) s hs (Or.inl (by omega))
    have h2 := hY.jump i hi
    have hsum : 0 ≤ ∑ j ∈ Finset.range (i + 1), J j := Finset.sum_nonneg fun j _ => hJ j
    exact step (i + 1) hi τ hτ (fun s hs => hin _ le_rfl s ⟨hs.1, hs.2.trans_le hτ.2⟩ (Or.inr hs.2)) (acc a t b i (t (i + 1)))
      (Y 0 (t 0) + ∑ j ∈ Finset.range (i + 1), J j) (by linarith) (by rw [Finset.sum_range_succ]; linarith)

/-- **First touch on slabs with jumps.** Finitely many functions `q l`, continuous on each closed slab. If at every time the box on all
EARLIER times forces the strict box now (jumps included, since `τ = t i` is allowed), then the strict box holds everywhere. -/
theorem close_box {ι : Type*} [Finite ι] {q : ι → ℕ → ℝ → ℝ} {B : ι → ℝ}
    (hc : ∀ l, ∀ i < n, ContinuousOn (q l i) (Icc (t i) (t (i + 1))))
    (h : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)),
      (∀ j ≤ i, ∀ s ∈ Icc (t j) (t (j + 1)), (j < i ∨ s < τ) → ∀ l, q l j s ≤ B l) → ∀ l, q l i τ < B l) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), ∀ l, q l i τ < B l := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_contra hcon
    push Not at hcon
    obtain ⟨τ, hτ, l, hl⟩ := hcon
    set A : Set ℝ := ⋃ l, {s ∈ Icc (t i) (t (i + 1)) | B l ≤ q l i s} with hA
    have hcl : IsClosed A := isClosed_iUnion_of_finite fun l => by
      have := (hc l i hi).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := B l))
      exact this
    have hsub : A ⊆ Icc (t i) (t (i + 1)) := iUnion_subset fun l s hs => hs.1
    have hne : A.Nonempty := ⟨τ, mem_iUnion.2 ⟨l, hτ, hl⟩⟩
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc.of_isClosed_subset hcl hsub).exists_isLeast hne
    obtain ⟨l', hl'⟩ := mem_iUnion.1 hm
    refine absurd (h i hi m (hsub hm) (fun j hj s hs hor l => ?_) l') (not_lt.2 hl'.2)
    rcases lt_or_eq_of_le hj with h1 | h1
    · exact (ih j h1 (by omega) s hs l).le
    · subst h1
      have hsm : s < m := hor.resolve_left (lt_irrefl _)
      by_contra hc2
      exact absurd (hmin (mem_iUnion.2 ⟨l, hs, (not_le.1 hc2).le⟩)) (not_le.2 hsm)

/-- The bootstrap box at slab `i`, time `s`. -/
def Box {ι : Type*} (y z : ℕ → ℝ → ℝ) (q : ι → ℕ → ℝ → ℝ) (By Bz : ℝ) (B : ι → ℝ) (i : ℕ) (s : ℝ) : Prop :=
  y i s ≤ By ∧ z i s ≤ Bz ∧ ∀ l, q l i s ≤ B l

/-- **KC6, the triangular closing.** `y = N₀²`, `z = N_m²`, `b = B²`, side members `q l` (scale, position of the far tip, …).
Inside the box `y' ≤ -a y - β b + Φ`, `z' ≤ -a z + C (y + b) + Φm`; the side members are strictly inside whenever the box held before
and `y`, `z` are inside. `Jy`, `Jz` are the jumps. The two numerical inequalities are strict. -/
theorem closing {ι : Type*} [Finite ι] {a β Φ C Φm By Bz : ℝ} (ha : 0 < a) (hβ : 0 < β) (hC : 0 ≤ C) (hΦ : 0 ≤ Φ) (hΦm : 0 ≤ Φm)
    (ht : ∀ i < n, t i ≤ t (i + 1)) {y y' z z' b : ℕ → ℝ → ℝ} {Jy Jz : ℕ → ℝ} (hy : SlabFun n t y y' Jy) (hz : SlabFun n t z z' Jz)
    (hJy : ∀ i, 0 ≤ Jy i) (hJz : ∀ i, 0 ≤ Jz i) (hb : ∀ i < n, ContinuousOn (b i) (Icc (t i) (t (i + 1))))
    (hb0 : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), 0 ≤ b i s) (hy0 : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), 0 ≤ y i s)
    (hy00 : 0 ≤ y 0 (t 0)) (hz00 : 0 ≤ z 0 (t 0)) {q : ι → ℕ → ℝ → ℝ} {B : ι → ℝ}
    (hq : ∀ l, ∀ i < n, ContinuousOn (q l i) (Icc (t i) (t (i + 1))))
    (iy : ∀ i < n, ∀ s ∈ Ioo (t i) (t (i + 1)), Box y z q By Bz B i s → y' i s ≤ -a * y i s - β * b i s + Φ)
    (iz : ∀ i < n, ∀ s ∈ Ioo (t i) (t (i + 1)), Box y z q By Bz B i s → z' i s ≤ -a * z i s + C * (y i s + b i s) + Φm)
    (iq : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)),
      (∀ j ≤ i, ∀ s ∈ Icc (t j) (t (j + 1)), (j < i ∨ s < τ) → Box y z q By Bz B j s) → y i τ < By → z i τ < Bz → ∀ l, q l i τ < B l)
    {Y0 : ℝ} (hY0 : y 0 (t 0) + (∑ j ∈ Finset.range n, Jy j) + Φ / a ≤ Y0) (nY : Y0 < By)
    (nZ : z 0 (t 0) + (∑ j ∈ Finset.range n, Jz j) + C * (Y0 / β) + (C * Y0 + Φm) / a < Bz) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)),
      y i τ + β * acc a t b i τ ≤ Y0 ∧
      z i τ ≤ z 0 (t 0) + (∑ j ∈ Finset.range n, Jz j) + C * (Y0 / β) + (C * Y0 + Φm) / a ∧ ∀ l, q l i τ < B l := by
  have msum : ∀ (J : ℕ → ℝ), (∀ i, 0 ≤ J i) → ∀ i < n, ∑ j ∈ Finset.range i, J j ≤ ∑ j ∈ Finset.range n, J j := fun J hJ i hi =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi.le) fun j _ _ => hJ j
  have hY0' : 0 ≤ Y0 := by
    have h1 : 0 ≤ ∑ j ∈ Finset.range n, Jy j := Finset.sum_nonneg fun j _ => hJy j
    have h2 := div_nonneg hΦ ha.le
    linarith
  -- a priori bounds from the box at earlier times
  have ap : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)),
      (∀ j ≤ i, ∀ s ∈ Icc (t j) (t (j + 1)), (j < i ∨ s < τ) → Box y z q By Bz B j s) →
      y i τ + β * acc a t b i τ ≤ Y0 ∧
      z i τ ≤ z 0 (t 0) + (∑ j ∈ Finset.range n, Jz j) + C * (Y0 / β) + (C * Y0 + Φm) / a := by
    intro i hi τ hτ hbox
    have cy : ∀ i' < n, ∀ τ' ∈ Icc (t i') (t (i' + 1)), (i' < i ∨ i' = i ∧ τ' ≤ τ) → y i' τ' + β * acc a t b i' τ' ≤ Y0 := by
      intro i' hi' τ' hτ' hor
      have h1 := chain ha ht hy hb hJy hΦ hy00 i' hi' τ' hτ' fun j hj s hs hjs => by
        refine iy j (by omega) s hs (hbox j ?_ s (Ioo_subset_Icc_self hs) ?_)
        · rcases hor with h | h <;> omega
        · rcases hor with h | ⟨h, h'⟩
          · exact Or.inl (by omega)
          · rcases hjs with h2 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (h2.trans_le h')
      linarith [msum Jy hJy i' hi']
    have hyi := cy i hi τ hτ (Or.inr ⟨rfl, le_rfl⟩)
    refine ⟨hyi, ?_⟩
    have hacc := acc_nonneg (a := a) ht hb0 i hi τ hτ
    have h2 := chain (β := -C) (Φ := C * Y0 + Φm) (b := b) ha ht hz hb hJz (add_nonneg (mul_nonneg hC hY0') hΦm) hz00 i hi τ hτ
      fun j hj s hs hjs => by
        have h3 := iz j (by omega) s hs (hbox j hj s (Ioo_subset_Icc_self hs) hjs)
        have hs' := Ioo_subset_Icc_self hs
        have h4 := cy j (by omega) s hs' (by
          rcases hjs with h | h
          · exact Or.inl h
          · rcases lt_or_eq_of_le hj with h5 | h5
            · exact Or.inl h5
            · exact Or.inr ⟨h5, h.le⟩)
        have h5 := mul_nonneg hβ.le (acc_nonneg (a := a) ht hb0 j (by omega) s hs')
        have h6 : C * y j s ≤ C * Y0 := mul_le_mul_of_nonneg_left (by linarith) hC
        linarith
    have h7 : acc a t b i τ ≤ Y0 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hy0 i hi τ hτ]
    have h8 := mul_le_mul_of_nonneg_left h7 hC
    linarith [msum Jz hJz i hi]
  let Q : (Bool ⊕ ι) → ℕ → ℝ → ℝ := fun l => Sum.elim (fun e => if e then y else z) q l
  let BQ : (Bool ⊕ ι) → ℝ := fun l => Sum.elim (fun e => if e then By else Bz) B l
  have hQ := close_box (q := Q) (B := BQ) (n := n) (t := t)
    (by
      rintro (e | l) i hi
      · cases e
        · exact hz.cont i hi
        · exact hy.cont i hi
      · exact hq l i hi)
    (by
      intro i hi τ hτ hbox
      have hbox' : ∀ j ≤ i, ∀ s ∈ Icc (t j) (t (j + 1)), (j < i ∨ s < τ) → Box y z q By Bz B j s := fun j hj s hs hor =>
        ⟨hbox j hj s hs hor (Sum.inl true), hbox j hj s hs hor (Sum.inl false), fun l => hbox j hj s hs hor (Sum.inr l)⟩
      obtain ⟨h1, h2⟩ := ap i hi τ hτ hbox'
      have hacc := mul_nonneg hβ.le (acc_nonneg (a := a) ht hb0 i hi τ hτ)
      have hy' : y i τ < By := by linarith
      have hz' : z i τ < Bz := by linarith
      rintro (e | l)
      · cases e
        · exact hz'
        · exact hy'
      · exact iq i hi τ hτ hbox' hy' hz' l)
  intro i hi τ hτ
  obtain ⟨h1, h2⟩ := ap i hi τ hτ fun j hj s hs _ =>
    ⟨(hQ j (by omega) s hs (Sum.inl true)).le, (hQ j (by omega) s hs (Sum.inl false)).le,
      fun l => (hQ j (by omega) s hs (Sum.inr l)).le⟩
  exact ⟨h1, h2, fun l => hQ i hi τ hτ (Sum.inr l)⟩

/-- info: 'CWFlow.Hairclip.P2.closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closing

end CWFlow.Hairclip.P2
