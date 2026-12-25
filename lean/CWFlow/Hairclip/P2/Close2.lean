import CWFlow.Hairclip.P2.Close

/-!
# P2: closing with jumps that are bounded only while the box holds (unit P2L1)

Same argument as `P2.closing`; the jump of an energy at `t (i+1)` may use the box at the end of slab `i`
(the jump of `N₀²` is `≤ 2 A₀ d + d²`).  `Close.lean` is unchanged (P1X imports it).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

/-- One energy on slabs: continuous on each closed slab, differentiable inside, jump at most `J i` upwards at `t (i+1)`. -/
structure SlabFunJ (n : ℕ) (t : ℕ → ℝ) (Y Y' : ℕ → ℝ → ℝ) (J : ℕ → ℝ) (P : ℕ → Prop) : Prop where
  cont : ∀ i < n, ContinuousOn (Y i) (Icc (t i) (t (i + 1)))
  der : ∀ i < n, ∀ s ∈ Ioo (t i) (t (i + 1)), HasDerivAt (Y i) (Y' i s) s
  jump : ∀ i, i + 1 < n → P i → Y (i + 1) (t (i + 1)) ≤ Y i (t (i + 1)) + J i

variable {n : ℕ} {t : ℕ → ℝ}

/-- **Chain over slabs with jumps.** The inequality `Y' ≤ -aY - βb + Φ` is needed only at times before `τ`. -/
theorem chainJ {a β Φ : ℝ} (ha : 0 < a) (ht : ∀ i < n, t i ≤ t (i + 1)) {Y Y' b : ℕ → ℝ → ℝ} {J : ℕ → ℝ} {P : ℕ → Prop} (hY : SlabFunJ n t Y Y' J P)
    (hb : ∀ i < n, ContinuousOn (b i) (Icc (t i) (t (i + 1)))) (hJ : ∀ i, 0 ≤ J i) (hΦ : 0 ≤ Φ) (hY0 : 0 ≤ Y 0 (t 0)) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), (∀ j < i, P j) →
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
    intro hi τ hτ _ hin
    have h := step 0 hi τ hτ (fun s hs => hin 0 le_rfl s ⟨hs.1, hs.2.trans_le hτ.2⟩ (Or.inr hs.2)) 0 (Y 0 (t 0)) hY0 (by linarith)
    simpa [acc] using h
  | succ i ih =>
    intro hi τ hτ hP hin
    have hi' : i < n := by omega
    have h1 := ih hi' _ (right_mem_Icc.2 (ht i hi')) (fun j hj => hP j (by omega)) fun j hj s hs _ => hin j (by omega) s hs (Or.inl (by omega))
    have h2 := hY.jump i hi (hP i (by omega))
    have hsum : 0 ≤ ∑ j ∈ Finset.range (i + 1), J j := Finset.sum_nonneg fun j _ => hJ j
    exact step (i + 1) hi τ hτ (fun s hs => hin _ le_rfl s ⟨hs.1, hs.2.trans_le hτ.2⟩ (Or.inr hs.2)) (acc a t b i (t (i + 1)))
      (Y 0 (t 0) + ∑ j ∈ Finset.range (i + 1), J j) (by linarith) (by rw [Finset.sum_range_succ]; linarith)

/-- **KC6, the triangular closing.** `y = N₀²`, `z = N_m²`, `b = B²`, side members `q l` (scale, position of the far tip, …).
Inside the box `y' ≤ -a y - β b + Φ`, `z' ≤ -a z + C (y + b) + Φm`; the side members are strictly inside whenever the box held before
and `y`, `z` are inside. `Jy`, `Jz` are the jumps. The two numerical inequalities are strict. -/
theorem closingJ {ι : Type*} [Finite ι] {a β Φ C Φm By Bz : ℝ} (ha : 0 < a) (hβ : 0 < β) (hC : 0 ≤ C) (hΦ : 0 ≤ Φ) (hΦm : 0 ≤ Φm)
    (ht : ∀ i < n, t i ≤ t (i + 1)) {y y' z z' b : ℕ → ℝ → ℝ} {Jy Jz : ℕ → ℝ} {q : ι → ℕ → ℝ → ℝ} {B : ι → ℝ}
    (hy : SlabFunJ n t y y' Jy fun i => Box y z q By Bz B i (t (i + 1))) (hz : SlabFunJ n t z z' Jz fun i => Box y z q By Bz B i (t (i + 1)))
    (hJy : ∀ i, 0 ≤ Jy i) (hJz : ∀ i, 0 ≤ Jz i) (hb : ∀ i < n, ContinuousOn (b i) (Icc (t i) (t (i + 1))))
    (hb0 : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), 0 ≤ b i s) (hy0 : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), 0 ≤ y i s)
    (hy00 : 0 ≤ y 0 (t 0)) (hz00 : 0 ≤ z 0 (t 0))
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
      have h1 := chainJ ha ht hy hb hJy hΦ hy00 i' hi' τ' hτ' (fun j hj => hbox j (by omega) _ (right_mem_Icc.2 (ht j (by omega))) (Or.inl (by omega))) fun j hj s hs hjs => by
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
    have h2 := chainJ (β := -C) (Φ := C * Y0 + Φm) (b := b) ha ht hz hb hJz (add_nonneg (mul_nonneg hC hY0') hΦm) hz00 i hi τ hτ
      (fun j hj => hbox j hj.le _ (right_mem_Icc.2 (ht j (by omega))) (Or.inl hj))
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

/-- info: 'CWFlow.Hairclip.P2.closingJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closingJ

end CWFlow.Hairclip.P2
