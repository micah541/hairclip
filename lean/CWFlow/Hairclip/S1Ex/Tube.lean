import CWFlow.Hairclip.S1Ex.Poly
import CWFlow.Hairclip.S1Ex.Step

/-!
# S1Ex: from the Boolean certificate to a tube around a true solution

`IsW w T`: `w` solves the reversed clamped system `w′ = −G 100 (w)` on `[0, T]`. Piece `i` covers
`t ∈ [i/4, (i+1)/4]` with local variable `τ = 8t − (2i+1)`. `run_tube`: if the checker accepts the list of pieces, the
solution stays within the final error vector `endW Ws E` of the polynomials (the error vectors increase along the run).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- `w` solves the reversed clamped system on `[0, T]`. -/
def IsW (w : ℝ → E4) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt w (-(G 100 (w t))) (Icc 0 T) t

theorem StepR.mono {x : Pc} {f : Df} {E W : V4} (hD : DefR x f) (h : StepR f E W) : ∀ j, vR E j ≤ vR W j := by
  have hB := B_pos
  have w0 := h.pos 0; have w1 := h.pos 1; have w2 := h.pos 2; have w3 := h.pos 3
  have d0 := hD.dnn 0; have d1 := hD.dnn 1; have d2 := hD.dnn 2; have d3 := hD.dnn 3
  have k0 : 0 ≤ (f.kk : ℝ) / B := div_nonneg hD.kk0 hB.le
  have p0 : 0 ≤ (f.pp : ℝ) / B := div_nonneg hD.pp0 hB.le
  have q0 : 0 ≤ (f.qq : ℝ) / B := div_nonneg hD.qq0 hB.le
  have a0 : 0 ≤ 1 / 16 * (vR W 1 + dR f 0) := by positivity
  have a1 : 0 ≤ 1 / 16 * (vR W 2 / 4 + dR f 1) := by positivity
  have a2 : 0 ≤ 1 / 16 * (f.qq / B * vR W 0 + (f.kk / B + 1 / 2 ^ 10) * vR W 3 + dR f 2) := by positivity
  have a3 : 0 ≤ 1 / 16 * (f.pp / B * vR W 0 + (f.kk / B + 1 / 2 ^ 10) * vR W 2 + dR f 3) := by positivity
  exact forall4 (by linarith [h.h0]) (by linarith [h.h1]) (by linarith [h.h2]) (by linarith [h.h3])

theorem steps_mono {x : Pc} {f : Df} (hD : DefR x f) : ∀ (Ws : List V4) (E : V4), stepsOk f E Ws = true →
    ∀ j, vR E j ≤ vR (lastW E Ws) j
  | [], _, _, _ => le_rfl
  | W :: Ws, E, h, j => by
    simp only [stepsOk, Bool.and_eq_true] at h
    exact ((stepOk_sound h.1).mono hD j).trans (steps_mono hD Ws W h.2 j)

/-- The sub-steps inside one piece. -/
theorem steps_tube {x : Pc} {f : Df} (hD : DefR x f) {w : ℝ → E4} {T c : ℝ} (hw : IsW w T) :
    ∀ (Ws : List V4) (E : V4) (a : ℝ), stepsOk f E Ws = true → 0 ≤ a → a + Ws.length / 16 ≤ T →
      (∀ t ∈ Icc a (a + Ws.length / 16), |8 * t - c| ≤ 1) → (∀ j, |w a j - Pv x (8 * a - c) j| ≤ vR E j) →
      ∀ t ∈ Icc a (a + Ws.length / 16), ∀ j, |w t j - Pv x (8 * t - c) j| ≤ vR (lastW E Ws) j := by
  intro Ws
  induction Ws with
  | nil =>
    intro E a _ _ _ _ hE t ht j
    have : t = a := le_antisymm (by simpa using ht.2) ht.1
    rw [this]; exact hE j
  | cons W Ws ih =>
    intro E a h ha haT hc hE t ht j
    simp only [stepsOk, Bool.and_eq_true] at h
    have hS := stepOk_sound h.1
    have hlen : (((W :: Ws).length : ℕ) : ℝ) / 16 = 1 / 16 + (Ws.length : ℝ) / 16 := by
      push_cast [List.length_cons]; ring
    rw [hlen] at haT hc ht
    have hl0 : 0 ≤ (Ws.length : ℝ) / 16 := by positivity
    have hsub : Icc a (a + 1 / 16) ⊆ Icc 0 T := Icc_subset_Icc ha (by linarith)
    have hsubc : ∀ s ∈ Icc a (a + 1 / 16), |8 * s - c| ≤ 1 := fun s hs => hc s ⟨hs.1, by linarith [hs.2]⟩
    have st := step_lemma (w := w) (P := fun t => Pv x (8 * t - c)) (P' := fun t => Pd x (8 * t - c)) (a := a)
      (h := 1 / 16) (K := f.kk / B) (Pb := f.pp / B) (Q := f.qq / B) (R := 1 / 2 ^ 10) (E := vR E) (W := vR W)
      (d := dR f) (by norm_num) (fun s hs => (hw s (hsub hs)).mono hsub)
      (fun s _ => (hasDerivAt_Pv x c s).hasDerivWithinAt) (fun s hs => hD.defect _ (hsubc s hs))
      (fun s hs => hD.hk _ (hsubc s hs)) (fun s hs => hD.hp _ (hsubc s hs)) (fun s hs => hD.hq _ (hsubc s hs))
      (fun s hs => hD.h99 _ (hsubc s hs)) hS.pos (hS.leR 0) (fun j => (hS.leR j).trans (by norm_num)) hE
      hS.h0 hS.h1 hS.h2 hS.h3
    rcases le_total t (a + 1 / 16) with h1 | h1
    · exact (st t ⟨ht.1, h1⟩ j).le.trans (steps_mono hD Ws W h.2 j)
    · exact ih W (a + 1 / 16) h.2 (by linarith) (by linarith)
        (fun s hs => hc s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (fun j => (st (a + 1 / 16) ⟨by linarith, le_rfl⟩ j).le) t ⟨h1, by linarith [ht.2]⟩ j

theorem run_mono : ∀ (l : List Piece) (Ws : List (List V4)) (E : V4), defsOk l = true → run l Ws E = true →
    ∀ j, vR E j ≤ vR (endW Ws E) j
  | [], [], _, _, _, _ => le_rfl
  | [], _ :: _, _, _, h, _ => by simp [run] at h
  | _ :: _, [], _, _, h, _ => by simp [run] at h
  | x :: l, W :: Ws, E, hd, h, j => by
    simp only [run, Bool.and_eq_true] at h
    simp only [defsOk, Bool.and_eq_true] at hd
    exact (steps_mono (defOk_sound hd.1) W E h.1.2 j).trans (run_mono l Ws _ hd.2 h.2 j)

theorem joinOk_sound {x y : Pc} (h : joinOk x y = true) : Pv x 1 = Pv y (-1) := by
  simp only [joinOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  funext j
  refine forall4 (P := fun j => Pv x 1 j = Pv y (-1) j) ?_ ?_ ?_ ?_ j <;>
    simp only [Pv_0, Pv_1, Pv_2, Pv_3, evalR_one, evalR_neg_one, h0, h1, h2, h3]

/-- **The tube.** -/
theorem run_tube {w : ℝ → E4} {T : ℝ} (hw : IsW w T) : ∀ (l : List Piece) (Ws : List (List V4)) (E : V4) (i : ℕ),
    defsOk l = true → joins l = true → run l Ws E = true → ((i : ℝ) + l.length) / 4 ≤ T →
    (∀ x, l.head? = some x → ∀ j, |w (i / 4) j - Pv x.1 (-1) j| ≤ vR E j) →
    ∀ (n : ℕ) (x : Piece), l[n]? = some x → ∀ t ∈ Icc (((i : ℝ) + n) / 4) (((i : ℝ) + n + 1) / 4), ∀ j,
      |w t j - Pv x.1 (8 * t - (2 * ((i : ℝ) + n) + 1)) j| ≤ vR (endW Ws E) j := by
  intro l
  induction l with
  | nil => intro Ws E i _ _ _ _ _ n x hx; simp at hx
  | cons y l ih =>
    intro Ws E i hd hj hr hT hE n x hx t ht j
    cases Ws with
    | nil => simp [run] at hr
    | cons W Ws =>
      have hrl : run l Ws (lastW E W) = true := by
        simp only [run, Bool.and_eq_true] at hr; exact hr.2
      simp only [run, Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [defsOk, Bool.and_eq_true] at hd
      simp only [joins, Bool.and_eq_true] at hj
      have hD := defOk_sound hd.1
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hl : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
      have hlen : (((y :: l).length : ℕ) : ℝ) = l.length + 1 := by push_cast [List.length_cons]; ring
      rw [hlen] at hT
      have hW4 : ((W.length : ℕ) : ℝ) / 16 = 1 / 4 := by rw [hr.1.1]; norm_num
      have T1 := steps_tube hD (c := 2 * (i : ℝ) + 1) hw W E (i / 4) hr.1.2 (by positivity)
        (by rw [hW4]; linarith) (by
          rw [hW4]; intro s hs
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) (by
          intro j
          have e : 8 * ((i : ℝ) / 4) - (2 * i + 1) = -1 := by ring
          rw [e]; exact hE y rfl j)
      rw [hW4] at T1
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        simp only [Nat.cast_zero, add_zero] at ht ⊢
        exact (T1 t ⟨ht.1, by linarith [ht.2]⟩ j).trans (run_mono l Ws _ hd.2 hrl j)
      | succ n =>
        simp only [List.getElem?_cons_succ] at hx
        have hc : (((i + 1 : ℕ) : ℝ)) = i + 1 := by push_cast; ring
        have := ih Ws (lastW E W) (i + 1) hd.2 hj.2 hrl (by rw [hc]; linarith) (by
          intro z hz j
          have e1 := T1 ((i + 1) / 4) ⟨by linarith, by linarith⟩ j
          have e2 : 8 * (((i : ℝ) + 1) / 4) - (2 * i + 1) = 1 := by ring
          cases l with
          | nil => simp at hz
          | cons z' l =>
            simp only [List.head?_cons, Option.some.injEq] at hz
            subst hz
            rw [e2, joinOk_sound hj.1] at e1
            rw [hc]; exact e1) n x hx t (by
          rw [hc]; push_cast at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) j
        have e3 : 8 * t - (2 * (((i + 1 : ℕ) : ℝ) + n) + 1) = 8 * t - (2 * ((i : ℝ) + ((n + 1 : ℕ) : ℝ)) + 1) := by
          push_cast; ring
        rw [e3] at this
        exact this

/-! ### Putting chunks together -/

theorem defsOk_append : ∀ (l l' : List Piece), defsOk l = true → defsOk l' = true → defsOk (l ++ l') = true
  | [], _, _, h' => h'
  | x :: l, l', h, h' => by
    simp only [defsOk, Bool.and_eq_true] at h
    simp only [List.cons_append, defsOk, Bool.and_eq_true]
    exact ⟨h.1, defsOk_append l l' h.2 h'⟩

theorem run_append : ∀ (l l' : List Piece) (Ws Ws' : List (List V4)) (E : V4), run l Ws E = true →
    run l' Ws' (endW Ws E) = true → run (l ++ l') (Ws ++ Ws') E = true
  | [], _, [], _, _, _, h' => h'
  | [], _, _ :: _, _, _, h, _ => by simp [run] at h
  | _ :: _, _, [], _, _, h, _ => by simp [run] at h
  | x :: l, l', W :: Ws, Ws', E, h, h' => by
    simp only [run, Bool.and_eq_true] at h
    simp only [List.cons_append, run, Bool.and_eq_true]
    exact ⟨h.1, run_append l l' Ws Ws' _ h.2 h'⟩

theorem endW_append : ∀ (Ws Ws' : List (List V4)) (E : V4), endW (Ws ++ Ws') E = endW Ws' (endW Ws E)
  | [], _, _ => rfl
  | W :: Ws, Ws', E => by simp only [List.cons_append, endW]; exact endW_append Ws Ws' _

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.run_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.run_tube
