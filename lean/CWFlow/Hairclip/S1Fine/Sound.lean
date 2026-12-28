import CWFlow.Hairclip.S1Ex.Tube
import CWFlow.Hairclip.S1Fine.Check

/-!
# S1Fine: soundness of the refinement checker

`mixP x y δ τ = (1 − δ) x(τ) + δ y(τ)`. `runF_sound`: a solution `w` of the reversed system on `[0, T]` that starts near
`mixP` stays near it, piece by piece, for all times `t ≤ T` (`T` need not be a grid point).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Fine

open S1Ex

/-- The combination of two runs. -/
def mixP (x y : Pc) (δ τ : ℝ) : E4 := fun j => (1 - δ) * Pv x τ j + δ * Pv y τ j
/-- Its derivative in `t`, `τ = 8t − c`. -/
def mixD (x y : Pc) (δ τ : ℝ) : E4 := fun j => (1 - δ) * Pd x τ j + δ * Pd y τ j

theorem hasDerivAt_mixP (x y : Pc) (δ c t : ℝ) :
    HasDerivAt (fun t => mixP x y δ (8 * t - c)) (mixD x y δ (8 * t - c)) t := by
  rw [hasDerivAt_pi]
  intro j
  exact ((hasDerivAt_pi.1 (hasDerivAt_Pv x c t) j).const_mul (1 - δ)).add
    ((hasDerivAt_pi.1 (hasDerivAt_Pv y c t) j).const_mul δ)

theorem dl_sound (a c : Pol) {τ : ℝ} (hτ : |τ| ≤ 1) : |evalR c τ / B - evalR a τ / B| ≤ (dl a c : ℤ) / B := by
  have h := abs_evalR_le (padd c (smul (-1) a)) hτ
  rw [evalR_padd, evalR_smul] at h
  refine abs_div_le B_pos h ?_
  push_cast; ring

theorem dl_nonneg (a c : Pol) : (0 : ℝ) ≤ (dl a c : ℤ) := by exact_mod_cast l1_nonneg _

/-- A convex combination of two numbers bounded by `u`, `v` is bounded by `max u v`. -/
theorem mix_le {a c u v δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ha : |a| ≤ u) (hc : |c| ≤ v) :
    |(1 - δ) * a + δ * c| ≤ max u v := by
  have h2 : 0 ≤ 1 - δ := by linarith
  calc |(1 - δ) * a + δ * c| ≤ (1 - δ) * |a| + δ * |c| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h2, abs_of_nonneg h0]
    _ ≤ (1 - δ) * max u v + δ * max u v := by
        have := ha.trans (le_max_left u v); have := hc.trans (le_max_right u v)
        gcongr
    _ = max u v := by ring

/-- What the checker needs to know about one mixed piece. -/
structure MixR (x y : Pc) (f : Df) (δ : ℝ) : Prop where
  defect : ∀ τ, |τ| ≤ 1 → ∀ j, |mixD x y δ τ j + F (mixP x y δ τ) j| ≤ dR f j
  hk : ∀ τ, |τ| ≤ 1 → |mixP x y δ τ 0| ≤ f.kk / B
  hp : ∀ τ, |τ| ≤ 1 → |mixP x y δ τ 2| ≤ f.pp / B
  hq : ∀ τ, |τ| ≤ 1 → |mixP x y δ τ 3| ≤ f.qq / B
  h99 : ∀ τ, |τ| ≤ 1 → ∀ j, |mixP x y δ τ j| ≤ 99
  dnn : ∀ j, 0 ≤ dR f j
  kk0 : (0 : ℝ) ≤ f.kk
  pp0 : (0 : ℝ) ≤ f.pp
  qq0 : (0 : ℝ) ≤ f.qq

theorem max_div {a c d : ℝ} (hd : 0 < d) : max (a / d) (c / d) = max a c / d := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hd.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hd.le)]

theorem quad_le {δ v w u z : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hv : |v| ≤ u) (hw : |w| ≤ z) :
    |δ * (1 - δ) * (v * w)| ≤ u * z := by
  have h2 : 0 ≤ 1 - δ := by linarith
  have h3 : δ * (1 - δ) ≤ 1 := by nlinarith
  have hu : 0 ≤ u := (abs_nonneg _).trans hv
  rw [abs_mul, abs_of_nonneg (mul_nonneg h0 h2), abs_mul]
  calc δ * (1 - δ) * (|v| * |w|) ≤ 1 * (u * z) := by gcongr
    _ = _ := one_mul _

theorem mix_sound {x y : Piece} (hx : DefR x.1 x.2) (hy : DefR y.1 y.2) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    MixR x.1 y.1 (mixDf x y) δ := by
  have hB := B_pos
  have hB4 : (0 : ℝ) < 4 * B := by positivity
  have hB2 : (0 : ℝ) < B ^ 2 := by positivity
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ j => ?_, ?_, ?_, ?_, ?_⟩
  · have dx := hx.defect τ hτ
    have dy := hy.defect τ hτ
    have ek := dl_sound x.1.k y.1.k hτ
    have ep := dl_sound x.1.p y.1.p hτ
    have eq := dl_sound x.1.q y.1.q hτ
    refine forall4 ?_ ?_ ?_ ?_
    · have h := mix_le h0 h1 (dx 0) (dy 0)
      rw [dR_0, dR_0, max_div hB] at h
      rw [dR_0]; simp only [mixDf]; push_cast
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [mixD, mixP, F_0]; ring
    · have h := mix_le h0 h1 (dx 1) (dy 1)
      rw [dR_1, dR_1, max_div hB4] at h
      rw [dR_1]; simp only [mixDf]; push_cast
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [mixD, mixP, F_1]; ring
    · have h := mix_le h0 h1 (dx 2) (dy 2)
      rw [dR_2, dR_2, max_div hB2] at h
      have g := quad_le h0 h1 ek eq
      have e : mixD x.1 y.1 δ τ 2 + F (mixP x.1 y.1 δ τ) 2 =
          ((1 - δ) * (Pd x.1 τ 2 + F (Pv x.1 τ) 2) + δ * (Pd y.1 τ 2 + F (Pv y.1 τ) 2)) +
          δ * (1 - δ) * ((evalR y.1.k τ / B - evalR x.1.k τ / B) * (evalR y.1.q τ / B - evalR x.1.q τ / B)) := by
        simp only [mixD, mixP, F_2, Pv_0, Pv_3]; ring
      rw [e, dR_2]; simp only [mixDf, iadd, imul]; push_cast
      refine (abs_add_le _ _).trans ((add_le_add h g).trans_eq ?_)
      field_simp
    · have h := mix_le h0 h1 (dx 3) (dy 3)
      rw [dR_3, dR_3, max_div hB2] at h
      have g := quad_le h0 h1 ek ep
      have e : mixD x.1 y.1 δ τ 3 + F (mixP x.1 y.1 δ τ) 3 =
          ((1 - δ) * (Pd x.1 τ 3 + F (Pv x.1 τ) 3) + δ * (Pd y.1 τ 3 + F (Pv y.1 τ) 3)) +
          -(δ * (1 - δ) * ((evalR y.1.k τ / B - evalR x.1.k τ / B) * (evalR y.1.p τ / B - evalR x.1.p τ / B))) := by
        simp only [mixD, mixP, F_3, Pv_0, Pv_2]; ring
      rw [e, dR_3]; simp only [mixDf, iadd, imul]; push_cast
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add h g).trans_eq ?_
      field_simp
  · have h := mix_le h0 h1 (hx.hk τ hτ) (hy.hk τ hτ)
    rw [max_div hB] at h
    simp only [mixDf]; push_cast; exact h
  · have h := mix_le h0 h1 (hx.hp τ hτ) (hy.hp τ hτ)
    rw [max_div hB] at h
    simp only [mixDf]; push_cast; exact h
  · have h := mix_le h0 h1 (hx.hq τ hτ) (hy.hq τ hτ)
    rw [max_div hB] at h
    simp only [mixDf]; push_cast; exact h
  · have h := mix_le h0 h1 (hx.h99 τ hτ j) (hy.h99 τ hτ j)
    rwa [max_self] at h
  · have a0 := hx.dnn 0; have a1 := hx.dnn 1; have a2 := hx.dnn 2; have a3 := hx.dnn 3
    rw [dR_0] at a0; rw [dR_1] at a1; rw [dR_2] at a2; rw [dR_3] at a3
    have n0 : (0 : ℝ) ≤ x.2.dk := by by_contra h; exact absurd a0 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) hB))
    have n1 : (0 : ℝ) ≤ x.2.dm := by by_contra h; exact absurd a1 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) hB4))
    have n2 : (0 : ℝ) ≤ x.2.dp := by by_contra h; exact absurd a2 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) hB2))
    have n3 : (0 : ℝ) ≤ x.2.dq := by by_contra h; exact absurd a3 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 h) hB2))
    have k := dl_nonneg x.1.k y.1.k
    have p := dl_nonneg x.1.p y.1.p
    have q := dl_nonneg x.1.q y.1.q
    refine forall4 ?_ ?_ ?_ ?_
    · rw [dR_0]; simp only [mixDf]; push_cast; exact div_nonneg (le_max_of_le_left n0) hB.le
    · rw [dR_1]; simp only [mixDf]; push_cast; exact div_nonneg (le_max_of_le_left n1) hB4.le
    · rw [dR_2]; simp only [mixDf, iadd, imul]; push_cast
      exact div_nonneg (add_nonneg (le_max_of_le_left n2) (mul_nonneg k q)) hB2.le
    · rw [dR_3]; simp only [mixDf, iadd, imul]; push_cast
      exact div_nonneg (add_nonneg (le_max_of_le_left n3) (mul_nonneg k p)) hB2.le
  · simp only [mixDf]; push_cast; exact le_max_of_le_left hx.kk0
  · simp only [mixDf]; push_cast; exact le_max_of_le_left hx.pp0
  · simp only [mixDf]; push_cast; exact le_max_of_le_left hx.qq0

/-! ### The sub-steps -/

theorem sR_cast : ((sR : ℤ) : ℝ) = B / 2 ^ 60 := by simp only [sR, B]; norm_num

/-- What `stepF` means. -/
structure StepM (f : Df) (E W : V4) : Prop where
  h0 : vR E 0 + 1 / 16 * (vR W 1 + dR f 0) < vR W 0
  h1 : vR E 1 + 1 / 16 * (vR W 2 / 4 + dR f 1) < vR W 1
  h2 : vR E 2 + 1 / 16 * (f.qq / B * vR W 0 + (f.kk / B + 1 / 2 ^ 60) * vR W 3 + dR f 2) < vR W 2
  h3 : vR E 3 + 1 / 16 * (f.pp / B * vR W 0 + (f.kk / B + 1 / 2 ^ 60) * vR W 2 + dR f 3) < vR W 3
  pos : ∀ j, 0 < vR W j
  leR : ∀ j, vR W j ≤ 1 / 2 ^ 60

theorem stepF_sound {f : Df} {E W : V4} (h : stepF f E W = true) : StepM f E W := by
  simp only [stepF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, pa⟩, pb⟩, pc⟩, pd⟩, ra⟩, rb⟩, rc⟩, rd⟩ := h
  have hB := B_pos
  have h1' : (32 : ℝ) * E.a + 2 * W.b + 2 * f.dk < 32 * W.a := by exact_mod_cast h1
  have h2' : (128 : ℝ) * E.b + 2 * W.c + 2 * f.dm < 128 * W.b := by exact_mod_cast h2
  have h3' : (32 : ℝ) * B * E.c + 2 * (f.qq * W.a + (f.kk + B / 2 ^ 60) * W.d) + 2 * f.dp < 32 * B * W.c := by
    rw [← sR_cast, ← b_cast]; exact_mod_cast h3
  have h4' : (32 : ℝ) * B * E.d + 2 * (f.pp * W.a + (f.kk + B / 2 ^ 60) * W.c) + 2 * f.dq < 32 * B * W.d := by
    rw [← sR_cast, ← b_cast]; exact_mod_cast h4
  have pz : ∀ z : ℤ, 0 < z → (0 : ℝ) < z / B := fun z hz => div_pos (by exact_mod_cast hz) hB
  have rz : ∀ z : ℤ, z ≤ sR → (z : ℝ) / B ≤ 1 / 2 ^ 60 := fun z hz => by
    have : (z : ℝ) ≤ B / 2 ^ 60 := by rw [← sR_cast]; exact_mod_cast hz
    rw [div_le_iff₀ hB]; linarith
  refine ⟨?_, ?_, ?_, ?_, forall4 (pz _ pa) (pz _ pb) (pz _ pc) (pz _ pd),
    forall4 (rz _ ra) (rz _ rb) (rz _ rc) (rz _ rd)⟩
  · refine lt_of_sub_eq_div (by positivity : 0 < 32 * B) (sub_pos.2 h1') ?_
    simp only [vR_0, vR_1, dR_0]; field_simp; ring
  · refine lt_of_sub_eq_div (by positivity : 0 < 128 * B) (sub_pos.2 h2') ?_
    simp only [vR_2, vR_1, dR_1]; field_simp; ring
  · refine lt_of_sub_eq_div (by positivity : 0 < 32 * B ^ 2) (sub_pos.2 h3') ?_
    simp only [vR_0, vR_2, vR_3, dR_2]; field_simp; ring
  · refine lt_of_sub_eq_div (by positivity : 0 < 32 * B ^ 2) (sub_pos.2 h4') ?_
    simp only [vR_0, vR_2, vR_3, dR_3]; field_simp; ring

section
variable {x y : Pc} {f : Df} {δ : ℝ} (hM : MixR x y f δ)
include hM

/-- The increments of one sub-step are nonnegative. -/
theorem StepM.nn {E W : V4} (h : StepM f E W) : 0 ≤ vR W 1 + dR f 0 ∧ 0 ≤ vR W 2 / 4 + dR f 1 ∧
    0 ≤ f.qq / B * vR W 0 + (f.kk / B + 1 / 2 ^ 60) * vR W 3 + dR f 2 ∧
    0 ≤ f.pp / B * vR W 0 + (f.kk / B + 1 / 2 ^ 60) * vR W 2 + dR f 3 := by
  have hB := B_pos
  have w0 := h.pos 0; have w1 := h.pos 1; have w2 := h.pos 2; have w3 := h.pos 3
  have d0 := hM.dnn 0; have d1 := hM.dnn 1; have d2 := hM.dnn 2; have d3 := hM.dnn 3
  have k0 : 0 ≤ (f.kk : ℝ) / B := div_nonneg hM.kk0 hB.le
  have p0 : 0 ≤ (f.pp : ℝ) / B := div_nonneg hM.pp0 hB.le
  have q0 : 0 ≤ (f.qq : ℝ) / B := div_nonneg hM.qq0 hB.le
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem StepM.mono {E W : V4} (h : StepM f E W) : ∀ j, vR E j ≤ vR W j := by
  obtain ⟨a0, a1, a2, a3⟩ := h.nn hM
  exact forall4 (by linarith [h.h0]) (by linarith [h.h1]) (by linarith [h.h2]) (by linarith [h.h3])

theorem stepsF_mono : ∀ (Ws : List V4) (E : V4), stepsF f E Ws = true → ∀ j, vR E j ≤ vR (lastW E Ws) j
  | [], _, _, _ => le_rfl
  | W :: Ws, E, h, j => by
    simp only [stepsF, Bool.and_eq_true] at h
    exact ((stepF_sound h.1).mono hM j).trans (stepsF_mono Ws W h.2 j)

/-- One sub-step, up to any time `t ≤ a + 1/16`, `t ≤ T`. -/
theorem step_to {w : ℝ → E4} {T c a : ℝ} (hw : IsW w T) {E W : V4} (hS : StepM f E W) (ha : 0 ≤ a)
    (hc : ∀ t ∈ Icc a (a + 1 / 16), |8 * t - c| ≤ 1) (hE : ∀ j, |w a j - mixP x y δ (8 * a - c) j| ≤ vR E j)
    {t : ℝ} (ht : t ∈ Icc a (a + 1 / 16)) (hT : t ≤ T) : ∀ j, |w t j - mixP x y δ (8 * t - c) j| ≤ vR W j := by
  have hh : 0 ≤ t - a := by linarith [ht.1]
  have hh' : t - a ≤ 1 / 16 := by linarith [ht.2]
  have e : a + (t - a) = t := by ring
  have hsub : Icc a (a + (t - a)) ⊆ Icc 0 T := by rw [e]; exact Icc_subset_Icc ha hT
  have hsubc : ∀ s ∈ Icc a (a + (t - a)), |8 * s - c| ≤ 1 := fun s hs => by
    rw [e] at hs; exact hc s ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨a0, a1, a2, a3⟩ := hS.nn hM
  have sc : ∀ {z u v : ℝ}, 0 ≤ z → u + 1 / 16 * z < v → u + (t - a) * z < v := fun hz h => by
    have := mul_le_mul_of_nonneg_right hh' hz; linarith
  have st := step_lemma (w := w) (P := fun t => mixP x y δ (8 * t - c)) (P' := fun t => mixD x y δ (8 * t - c)) (a := a)
    (h := t - a) (K := f.kk / B) (Pb := f.pp / B) (Q := f.qq / B) (R := 1 / 2 ^ 60) (E := vR E) (W := vR W)
    (d := dR f) hh (fun s hs => (hw s (hsub hs)).mono hsub)
    (fun s _ => (hasDerivAt_mixP x y δ c s).hasDerivWithinAt) (fun s hs => hM.defect _ (hsubc s hs))
    (fun s hs => hM.hk _ (hsubc s hs)) (fun s hs => hM.hp _ (hsubc s hs)) (fun s hs => hM.hq _ (hsubc s hs))
    (fun s hs => hM.h99 _ (hsubc s hs)) hS.pos (hS.leR 0) (fun j => (hS.leR j).trans (by norm_num)) hE
    (sc a0 hS.h0) (sc a1 hS.h1) (sc a2 hS.h2) (sc a3 hS.h3)
  exact fun j => (st t (by rw [e]; exact ⟨ht.1, le_rfl⟩) j).le

/-- The sub-steps of one piece. -/
theorem stepsF_tube {w : ℝ → E4} {T c : ℝ} (hw : IsW w T) :
    ∀ (Ws : List V4) (E : V4) (a : ℝ), stepsF f E Ws = true → 0 ≤ a →
      (∀ t ∈ Icc a (a + Ws.length / 16), |8 * t - c| ≤ 1) → (∀ j, |w a j - mixP x y δ (8 * a - c) j| ≤ vR E j) →
      ∀ t ∈ Icc a (a + Ws.length / 16), t ≤ T → ∀ j, |w t j - mixP x y δ (8 * t - c) j| ≤ vR (lastW E Ws) j := by
  intro Ws
  induction Ws with
  | nil =>
    intro E a _ _ _ hE t ht _ j
    have : t = a := le_antisymm (by simpa using ht.2) ht.1
    rw [this]; exact hE j
  | cons W Ws ih =>
    intro E a h ha hc hE t ht hT j
    simp only [stepsF, Bool.and_eq_true] at h
    have hS := stepF_sound h.1
    have hlen : (((W :: Ws).length : ℕ) : ℝ) / 16 = 1 / 16 + (Ws.length : ℝ) / 16 := by
      push_cast [List.length_cons]; ring
    rw [hlen] at hc ht
    have hl0 : 0 ≤ (Ws.length : ℝ) / 16 := by positivity
    have hc1 : ∀ s ∈ Icc a (a + 1 / 16), |8 * s - c| ≤ 1 := fun s hs => hc s ⟨hs.1, by linarith [hs.2]⟩
    rcases le_total t (a + 1 / 16) with h1 | h1
    · exact (step_to hM hw hS ha hc1 hE ⟨ht.1, h1⟩ hT j).trans (stepsF_mono hM Ws W h.2 j)
    · exact ih W (a + 1 / 16) h.2 (by linarith) (fun s hs => hc s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (step_to hM hw hS ha hc1 hE ⟨by linarith, le_rfl⟩ (h1.trans hT)) t ⟨h1, by linarith [ht.2]⟩ hT j

end

/-- The final error of a piece does not depend on the start vector. -/
theorem lastW_eq {W : List V4} (h : W.length = 4) (E E' : V4) : lastW E W = lastW E' W := by
  cases W with
  | nil => simp at h
  | cons a l => rfl

theorem mix_join {x x' y y' : Pc} (hx : joinOk x x' = true) (hy : joinOk y y' = true) (δ : ℝ) :
    mixP x y δ 1 = mixP x' y' δ (-1) := by
  funext j; simp only [mixP, joinOk_sound hx, joinOk_sound hy]

/-- **The refined tube**, piece by piece. -/
theorem runF_sound {w : ℝ → E4} {T δ : ℝ} (hw : IsW w T) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    ∀ (l l' : List Piece) (Ws : List (List V4)) (E : V4) (i : ℕ),
    defsOk l = true → defsOk l' = true → joins l = true → joins l' = true → runF l l' Ws E = true →
    ((i : ℝ) / 4 ≤ T → ∀ x y, l.head? = some x → l'.head? = some y →
      ∀ j, |w (i / 4) j - mixP x.1 y.1 δ (-1) j| ≤ vR E j) →
    ∀ (n : ℕ) (x y : Piece) (W : List V4), l[n]? = some x → l'[n]? = some y → Ws[n]? = some W →
      ∀ t ∈ Icc (((i : ℝ) + n) / 4) (((i : ℝ) + n + 1) / 4), t ≤ T → ∀ j,
      |w t j - mixP x.1 y.1 δ (8 * t - (2 * ((i : ℝ) + n) + 1)) j| ≤ vR (lastW ⟨0, 0, 0, 0⟩ W) j := by
  intro l
  induction l with
  | nil => intro l' Ws E i _ _ _ _ _ _ n x y W hx; simp at hx
  | cons a l ih =>
    intro l' Ws E i hd hd' hj hj' hr hE n x y W hx hy hWn t ht hT j
    cases l' with
    | nil => simp [runF] at hr
    | cons a' l' =>
    cases Ws with
    | nil => simp [runF] at hr
    | cons V Ws =>
      simp only [runF, Bool.and_eq_true, decide_eq_true_eq] at hr
      simp only [defsOk, Bool.and_eq_true] at hd hd'
      simp only [joins, Bool.and_eq_true] at hj hj'
      have hM := mix_sound (defOk_sound hd.1) (defOk_sound hd'.1) d0 d1
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hV4 : ((V.length : ℕ) : ℝ) / 16 = 1 / 4 := by rw [hr.1.1]; norm_num
      have hiT : (i : ℝ) / 4 ≤ T := by linarith [ht.1]
      have T1 := stepsF_tube hM (c := 2 * (i : ℝ) + 1) hw V E (i / 4) hr.1.2 (by positivity) (by
          rw [hV4]; intro s hs
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) (by
          intro j
          have e : 8 * ((i : ℝ) / 4) - (2 * i + 1) = -1 := by ring
          rw [e]; exact hE hiT a a' rfl rfl j)
      rw [hV4] at T1
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy hWn
        subst hx; subst hy; subst hWn
        simp only [Nat.cast_zero, add_zero] at ht ⊢
        have := T1 t ⟨ht.1, by linarith [ht.2]⟩ hT j
        rwa [lastW_eq hr.1.1 E ⟨0, 0, 0, 0⟩] at this
      | succ n =>
        simp only [List.getElem?_cons_succ] at hx hy hWn
        have hc : (((i + 1 : ℕ) : ℝ)) = i + 1 := by push_cast; ring
        have := ih l' Ws (lastW E V) (i + 1) hd.2 hd'.2 hj.2 hj'.2 hr.2 (by
          rw [hc]
          intro h1T z z' hz hz' j
          have e1 := T1 ((i + 1) / 4) ⟨by linarith, by linarith⟩ h1T j
          have e2 : 8 * (((i : ℝ) + 1) / 4) - (2 * i + 1) = 1 := by ring
          cases l with
          | nil => simp at hz
          | cons u l =>
          cases l' with
          | nil => simp at hz'
          | cons u' l' =>
            simp only [List.head?_cons, Option.some.injEq] at hz hz'
            subst hz; subst hz'
            rw [e2, mix_join hj.1 hj'.1 δ] at e1
            exact e1) n x y W hx hy hWn t (by
          rw [hc]; push_cast at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hT j
        have e3 : 8 * t - (2 * (((i + 1 : ℕ) : ℝ) + n) + 1) = 8 * t - (2 * ((i : ℝ) + ((n + 1 : ℕ) : ℝ)) + 1) := by
          push_cast; ring
        rw [e3] at this
        exact this

/-- What `radOk` means. -/
theorem radOk_sound {DD : ℤ} : ∀ (l l' : List Piece) (Ws : List (List V4)) (Qs : List V4), radOk DD l l' Ws Qs = true →
    ∀ (n : ℕ) (x y : Piece) (Q : V4), l[n]? = some x → l'[n]? = some y → Qs[n]? = some Q →
      ∃ W, Ws[n]? = some W ∧ radOk1 DD x y (lastW ⟨0, 0, 0, 0⟩ W) Q = true := by
  intro l
  induction l with
  | nil => intro l' Ws Qs _ n x y Q hx; simp at hx
  | cons a l ih =>
    intro l' Ws Qs h n x y Q hx hy hQ
    cases l' with
    | nil => simp at hy
    | cons a' l' =>
    cases Qs with
    | nil => simp at hQ
    | cons q Qs =>
    cases Ws with
    | nil => simp [radOk] at h
    | cons V Ws =>
      simp only [radOk, Bool.and_eq_true] at h
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy hQ
        subst hx; subst hy; subst hQ
        exact ⟨V, rfl, h.1⟩
      | succ n =>
        simp only [List.getElem?_cons_succ] at hx hy hQ
        obtain ⟨W, hW, hr⟩ := ih l' Ws Qs h.2 n x y Q hx hy hQ
        exact ⟨W, by simpa using hW, hr⟩

/-- From `δ` to the mean of the two runs. -/
theorem rad_sound {DD : ℤ} {x y : Piece} {W Q : V4} (h : radOk1 DD x y W Q = true) {δ : ℝ}
    (hδ : |δ - 1 / 2| ≤ DD / 2 ^ 40) {τ : ℝ} (hτ : |τ| ≤ 1) {u : E4} (hu : ∀ j, |u j - mixP x.1 y.1 δ τ j| ≤ vR W j) :
    ∀ j, |u j - mixP x.1 y.1 (1 / 2) τ j| ≤ vR Q j := by
  have hB := B_pos
  simp only [radOk1, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have key : ∀ (j : Fin 4) (a c : Pol) (w q : ℤ), Pv x.1 τ j = evalR a τ / B → Pv y.1 τ j = evalR c τ / B →
      vR W j = w / B → vR Q j = q / B → 2 ^ 40 * w + DD * dl a c ≤ 2 ^ 40 * q →
      |u j - mixP x.1 y.1 (1 / 2) τ j| ≤ vR Q j := by
    intro j a c w q ea ec ew eq h
    have h' : (2 : ℝ) ^ 40 * w + DD * (dl a c : ℤ) ≤ 2 ^ 40 * q := by exact_mod_cast h
    have e : u j - mixP x.1 y.1 (1 / 2) τ j =
        (u j - mixP x.1 y.1 δ τ j) + (δ - 1 / 2) * (evalR c τ / B - evalR a τ / B) := by
      simp only [mixP, ea, ec]; ring
    rw [e]
    have g1 := hu j
    have g2 := mul_le_mul hδ (dl_sound a c hτ) (abs_nonneg _) ((abs_nonneg _).trans hδ)
    rw [← abs_mul] at g2
    refine (abs_add_le _ _).trans ((add_le_add g1 g2).trans ?_)
    rw [ew, eq, div_mul_div_comm, div_add_div _ _ hB.ne' (by positivity), div_le_div_iff₀ (by positivity) hB]
    have := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ B * B)
    linarith
  exact forall4 (key 0 _ _ _ _ rfl rfl rfl rfl h0) (key 1 _ _ _ _ rfl rfl rfl rfl h1)
    (key 2 _ _ _ _ rfl rfl rfl rfl h2) (key 3 _ _ _ _ rfl rfl rfl rfl h3)

end CWFlow.Hairclip.S1Fine

/-- info: 'CWFlow.Hairclip.S1Fine.runF_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Fine.runF_sound
