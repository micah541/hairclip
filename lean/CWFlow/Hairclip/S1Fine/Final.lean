import CWFlow.Hairclip.S1Ex.S1
import CWFlow.Hairclip.S1Fine.Sound
import CWFlow.Hairclip.S1Fine.Cert2

/-!
# S1Fine: the refined enclosure of the shrinker

`fine_of_facts : S1Facts TailSet S → Fine S`, and `S1_fine : Fine S1`. No new existence statement and no new
polynomials: the solution of `S1Facts` is compared with `(1 − δ) P⁻ + δ P⁺`, `ε = S1Ex.em + δ (ep − S1Ex.em)`, and the two tip
equations `m = q = 0` determine `δ` and the tip.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Fine

open S1Ex
open S1Ex.Tail (TailSet Tube mu mu_cube le_mu tube_of_mem abs_le_eb)

/-- **The refined enclosure.** Radii about `4·10⁻¹⁹` relative on `[σ_tip, Sx]`; in the tail `ε` is known to a relative
error of about `10⁻¹⁹` and `TailSet` gives the profile. -/
structure Fine (S : Shrinker) : Prop where
  sig : |S.sigmaTip - (Sx - (229 + (T0 : ℝ) / 2 ^ 80) / 8)| ≤ (DT : ℝ) / 2 ^ 103
  tube : ∀ (n : ℕ) (x y : Piece) (Q : V4), PM[n]? = some x → PP[n]? = some y → Rad[n]? = some Q →
    ∀ σ, S.sigmaTip ≤ σ → σ ∈ Icc (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4) → ∀ j,
    |prof S σ j - (Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j + Pv y.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j) / 2| ≤ vR Q j
  tail : ∃ ε : ℝ, |ε - (S1Ex.em + ep) / 2| ≤ (DD : ℝ) / 2 ^ 40 * (ep - S1Ex.em) ∧ ∀ σ, Sx ≤ σ → (ε, σ, prof S σ) ∈ TailSet

/-! ### Start -/

theorem mu_Sx : mu Sx = 15 / 8 := by
  have hS : (0 : ℝ) ≤ Sx := by norm_num [Sx]
  refine le_antisymm ?_ (le_mu le_rfl)
  by_contra hc
  have h1 := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (show (3 : ℕ) ≠ 0 by norm_num)
  have h3 := mu_cube hS
  have h4 : (4 : ℝ) * (15 / 8) ^ 3 = Sx := by norm_num [Sx]
  linarith

theorem mix_start {u y sm sp δ e r : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (h : |u - (S1Ex.em + δ * (ep - S1Ex.em)) * y| ≤ e)
    (hm : |S1Ex.em * y - sm| ≤ r - e) (hp : |ep * y - sp| ≤ r - e) : |u - ((1 - δ) * sm + δ * sp)| ≤ r := by
  have h2 := mix_le d0 d1 hm hp
  rw [max_self] at h2
  have e1 : u - ((1 - δ) * sm + δ * sp) =
      (u - (S1Ex.em + δ * (ep - S1Ex.em)) * y) + ((1 - δ) * (S1Ex.em * y - sm) + δ * (ep * y - sp)) := by ring
  rw [e1]
  exact (abs_add_le _ _).trans (by linarith)

theorem start_fine {u : E4} {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (h : Tube (S1Ex.em + δ * (ep - S1Ex.em)) (15 / 8) u) :
    ∀ j, |u j - mixP Data.pM0.1 Data.pP0.1 δ (-1) j| ≤ vR E0 j := by
  have hle := em_le_ep
  have hε : S1Ex.em + δ * (ep - S1Ex.em) ∈ Icc S1Ex.em ep := by constructor <;> nlinarith
  obtain ⟨h3, h4⟩ := h.start (abs_le_eb hε)
  simp only [mixP]
  rw [Pv_neg_one start_PM, Pv_neg_one start_PP]
  refine forall4 ?_ ?_ ?_ ?_
  · refine mix_start d0 d1 (h3 0) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      norm_num [S1Ex.em, ep, Yq, eS, vR, E0, B, at2, at3, at2']
  · refine mix_start d0 d1 (h3 1) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      norm_num [S1Ex.em, ep, Yq, eS, vR, E0, B, at2, at3, at2']
  · refine mix_start d0 d1 (h3 2) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      norm_num [S1Ex.em, ep, Yq, eS, vR, E0, B, at2, at3, at2']
  · refine (le_of_eq ?_).trans (h4.trans ?_)
    · have e : (![22126028544789622857308109678 / B, -41761735142444880856159106466 / B,
          313235530018710682013190755039 / B, 37632507522520426551341524585094110041341952000 / B] : Fin 4 → ℝ) 3 = Sx := by
        rw [at3]; norm_num [Sx, B]
      congr 1
      simp only [at3]
      norm_num [Sx, B]; ring
    · norm_num [eS, vR, E0, B, at2, at3, at2']

/-! ### Reversed time -/

theorem isW_rev {S : Shrinker} (h : S1Facts TailSet S) :
    IsW (fun t => prof S (Sx - t)) (Sx - S.sigmaTip) := by
  intro t ht
  have h1 : S.sigmaTip ≤ Sx - t := by linarith [ht.2]
  have hsig := abs_le.1 h.sig
  have hT : t ∈ Icc 0 TT := ⟨ht.1, by rw [TT]; norm_num [Sx] at ht ⊢; linarith [ht.2, hsig.1]⟩
  obtain ⟨n, x, hx, hn⟩ := exists_piece length_PM hT
  have hb : ∀ j, |prof S (Sx - t) j| ≤ 100 := by
    intro j
    have t1 := h.tube n x hx (Sx - t) h1 ⟨by linarith [hn.2], by linarith [hn.1]⟩ j
    have e0 : Sx - (Sx - t) = t := by ring
    rw [e0] at t1
    have t2 := (defR_of_getElem? defs_PM hx).h99 _ (tau_le hn) j
    have t3 := Ew4_le j
    have e : prof S (Sx - t) j = Pv x.1 (8 * t - (2 * (n : ℝ) + 1)) j +
        (prof S (Sx - t) j - Pv x.1 (8 * t - (2 * (n : ℝ) + 1)) j) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  have hd : HasDerivWithinAt (fun t : ℝ => Sx - t) (-1) (Icc 0 (Sx - S.sigmaTip)) t := by
    simpa using ((hasDerivAt_id t).const_sub Sx).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => Sx - t) (Icc 0 (Sx - S.sigmaTip)) (Ici S.sigmaTip) := fun r hr => by
    show S.sigmaTip ≤ Sx - r
    linarith [hr.2]
  have := HasDerivWithinAt.scomp t (h.ode (Sx - t) h1) hd hm
  rw [neg_one_smul] at this
  rw [G_eq hb]
  exact this

/-! ### The tip equations -/

/-- Linearisation of one polynomial near `τ₀`. -/
theorem lin_pol {P : Pol} {a w d c M : ℤ} (hd : (0 : ℝ) < d) (h : compB (padd (der 1 P) [-c]) a w d M = true) {τ : ℝ}
    (hτ : |τ - a / d| ≤ w / d) : |evalR P τ - evalR P (a / d) - c * (τ - a / d)| ≤ M * |τ - a / d| := by
  have hw : (0 : ℝ) ≤ w / d := (abs_nonneg _).trans hτ
  have key : ∀ s ∈ Icc ((a : ℝ) / d - w / d) (a / d + w / d), |evalD P s - c| ≤ M := by
    intro s hs
    rcases hw.eq_or_lt with h0 | h0
    · have e : s = ((a : ℝ) + 0 * w) / d := by
        rw [← h0] at hs; rw [zero_mul, add_zero]; exact le_antisymm (by simpa using hs.2) (by simpa using hs.1)
      have := compB_sound h (s := 0) (by simp)
      rw [← e, evalR_padd, evalR_der] at this
      simpa [sub_eq_add_neg] using this
    · have hw' : (0 : ℝ) < w := by
        by_contra hc; exact absurd h0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hd.le))
      have e : s = ((a : ℝ) + ((s - a / d) / (w / d)) * w) / d := by field_simp; ring
      have hs' : |(s - a / d) / (w / d)| ≤ 1 := by
        rw [abs_div, abs_of_pos h0, div_le_one h0, abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have := compB_sound h hs'
      rw [← e, evalR_padd, evalR_der] at this
      simpa [sub_eq_add_neg] using this
  have hc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => evalR P s - c * s)
    (f' := fun s => evalD P s - c) (s := Icc ((a : ℝ) / d - w / d) (a / d + w / d)) (C := M)
    (x := (a : ℝ) / d) (y := τ)
    (fun s _ => by
      have h1 : HasDerivAt (fun s : ℝ => (c : ℝ) * s) c s := by simpa using (hasDerivAt_id s).const_mul (c : ℝ)
      exact ((hasDerivAt_evalR P s).sub h1).hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact key s hs) (convex_Icc _ _)
    ⟨by linarith, by linarith⟩ (by have := abs_le.1 hτ; constructor <;> linarith [this.1, this.2])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hc
  refine le_of_eq_of_le (congrArg abs ?_) hc
  ring

/-- The value of the mix near `τ₀`, in units of `B`. -/
theorem mix_val {a c : Pol} {t w d s v k M : ℤ} (hd : (0 : ℝ) < d) (hs : evB (sum1 a c) t d s (s + 1) = true)
    (hv : evB (dif1 a c) t d v (v + 1) = true) (ha : compB (padd (der 1 a) [-k]) t w d M = true)
    (hc : compB (padd (der 1 c) [-k]) t w d M = true) {δ τ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (hτ : |τ - t / d| ≤ w / d) :
    |((1 - δ) * evalR a τ + δ * evalR c τ) - ((s : ℝ) / 2 + (δ - 1 / 2) * v + k * (τ - t / d))| ≤
      1 + M * |τ - t / d| := by
  have h1 := mix_le d0 d1 (lin_pol hd ha hτ) (lin_pol hd hc hτ)
  rw [max_self] at h1
  obtain ⟨s1, s2⟩ := evB_sound hs
  obtain ⟨v1, v2⟩ := evB_sound hv
  rw [sum1, evalR_padd] at s1 s2
  rw [dif1, evalR_padd, evalR_smul] at v1 v2
  push_cast at s1 s2 v1 v2
  set A := evalR a (t / d) with hA
  set C := evalR c (t / d) with hC
  have g1 : |(A + C - s) / 2 + (δ - 1 / 2) * (C - A - v)| ≤ 1 := by
    have b1 : |(A + C - s) / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have b2 : |(δ - 1 / 2) * (C - A - v)| ≤ 1 / 2 * 1 := by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num) <;> rw [abs_le] <;> constructor <;> linarith
    exact (abs_add_le _ _).trans (by linarith)
  have e : ((1 - δ) * evalR a τ + δ * evalR c τ) - ((s : ℝ) / 2 + (δ - 1 / 2) * v + k * (τ - t / d)) =
      ((A + C - s) / 2 + (δ - 1 / 2) * (C - A - v)) +
      ((1 - δ) * (evalR a τ - A - k * (τ - t / d)) + δ * (evalR c τ - C - k * (τ - t / d))) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add g1 h1)

/-- Cramer's rule with bounds. -/
theorem elim2 {x y a₁ c₁ a₂ c₂ e₁ e₂ X Y : ℝ} (h1 : |a₁ * x + c₁ * y| ≤ e₁) (h2 : |a₂ * x + c₂ * y| ≤ e₂)
    (a1 : 0 ≤ a₁) (a2 : 0 ≤ a₂) (c1 : 0 ≤ c₁) (c2 : 0 ≤ c₂) (hd : 0 < a₂ * c₁ - a₁ * c₂)
    (hX : e₁ * c₂ + e₂ * c₁ ≤ X * (a₂ * c₁ - a₁ * c₂)) (hY : e₂ * a₁ + e₁ * a₂ ≤ Y * (a₂ * c₁ - a₁ * c₂)) :
    |x| ≤ X ∧ |y| ≤ Y := by
  constructor
  · refine le_of_mul_le_mul_right ?_ hd
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
    have e : x * (a₂ * c₁ - a₁ * c₂) = (a₂ * x + c₂ * y) * c₁ - (a₁ * x + c₁ * y) * c₂ := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg c1, abs_of_nonneg c2]
    have := mul_le_mul_of_nonneg_right h1 c2
    have := mul_le_mul_of_nonneg_right h2 c1
    linarith
  · refine le_of_mul_le_mul_right ?_ hd
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
    have e : y * (a₂ * c₁ - a₁ * c₂) = (a₁ * x + c₁ * y) * a₂ - (a₂ * x + c₂ * y) * a₁ := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a1, abs_of_nonneg a2]
    have := mul_le_mul_of_nonneg_right h1 a2
    have := mul_le_mul_of_nonneg_right h2 a1
    linarith

theorem d80 : (0 : ℝ) < ((2 ^ 80 : ℤ) : ℝ) := by norm_num

/-- A small value of the mix gives a linear relation. -/
theorem tip_rel {s v k w : ℤ} {z δ y : ℝ} (hz : |z / B| ≤ (w : ℝ) / B) {r : ℝ}
    (h : |z - ((s : ℝ) / 2 + (δ - 1 / 2) * v + k * y)| ≤ r) : |(v : ℝ) * (δ - 1 / 2) + k * y| ≤ w + r + |(s : ℝ) / 2| := by
  have hB := B_pos
  have hz' : |z| ≤ w := by
    rw [abs_div, abs_of_pos hB] at hz
    exact (div_le_div_iff_of_pos_right hB).1 hz
  have e : (v : ℝ) * (δ - 1 / 2) + k * y = z - (z - ((s : ℝ) / 2 + (δ - 1 / 2) * v + k * y)) - (s : ℝ) / 2 := by ring
  rw [e]
  exact (abs_sub _ _).trans (by linarith [abs_sub z (z - ((s : ℝ) / 2 + (δ - 1 / 2) * v + k * y))])

/-! ### The theorem -/

theorem fine_of_facts {S : Shrinker} (h : S1Facts TailSet S) : Fine S := by
  have hB := B_pos
  have hsig := abs_le.1 h.sig
  have hSx : Sx = 3375 / 128 := rfl
  have hsS : S.sigmaTip ≤ Sx := by rw [hSx]; linarith [hsig.2]
  obtain ⟨ε, hε, hmem⟩ := h.mem
  have hlt : S1Ex.em < ep := by norm_num [S1Ex.em, ep]
  have hp : 0 < ep - S1Ex.em := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (ε - S1Ex.em) / (ep - S1Ex.em) := ⟨_, rfl⟩
  have hεδ : ε = S1Ex.em + δ * (ep - S1Ex.em) := by rw [hδ, div_mul_cancel₀ _ hp.ne']; ring
  have d0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (by linarith [hε.1]) hp.le
  have d1 : δ ≤ 1 := by rw [hδ, div_le_one hp]; linarith [hε.2]
  have hw := isW_rev h
  -- the run
  have hrun := runF_sound hw d0 d1 PM PP Wf E0 0 defs_PM defs_PP joins_PM joins_PP run_ok (by
    intro _ x y hx hy j
    rw [head_PM, Option.some.injEq] at hx
    rw [head_PP, Option.some.injEq] at hy
    subst hx; subst hy
    have h0 := (tube_of_mem le_rfl).1 (hmem Sx le_rfl)
    rw [mu_Sx, hεδ] at h0
    have := start_fine d0 d1 h0 j
    simpa using this)
  have hrun' : ∀ (n : ℕ) (x y : Piece) (W : List V4), PM[n]? = some x → PP[n]? = some y → Wf[n]? = some W →
      ∀ σ, S.sigmaTip ≤ σ → σ ∈ Icc (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4) → ∀ j,
      |prof S σ j - mixP x.1 y.1 δ (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j| ≤ vR (lastW ⟨0, 0, 0, 0⟩ W) j := by
    intro n x y W hx hy hWn σ hσ hn j
    have := hrun n x y W hx hy hWn (Sx - σ)
      ⟨by push_cast; linarith [hn.2], by push_cast; linarith [hn.1]⟩ (by linarith) j
    have e : Sx - (Sx - σ) = σ := by ring
    simpa [e] using this
  -- the tip
  obtain ⟨W, hW1, hW2⟩ := last_Wf
  have tip := hrun' 114 _ _ W last_PM last_PP hW1 S.sigmaTip le_rfl
    ⟨by rw [hSx]; push_cast; linarith [hsig.1], by rw [hSx]; push_cast; linarith [hsig.2]⟩
  rw [hW2] at tip
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 8 * (Sx - S.sigmaTip) - (2 * ((114 : ℕ) : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hτ] at tip
  have hτ' : τ = 8 * (Sx - S.sigmaTip) - 229 := by rw [hτ]; push_cast; ring
  have hy : |τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)| ≤ ((2 ^ 44 : ℤ) : ℝ) / ((2 ^ 80 : ℤ) : ℝ) := by
    rw [hτ', hSx, abs_le]
    have a1 := hsig.1; have a2 := hsig.2
    constructor <;> norm_num [T0] <;> linarith
  have z1 : prof S S.sigmaTip 1 = 0 := by
    show S.m (S.sigmaTip - S.sigmaTip) = 0
    rw [sub_self]; exact h.m0
  have z3 : prof S S.sigmaTip 3 = 0 := by
    show S.q (S.sigmaTip - S.sigmaTip) = 0
    rw [sub_self]; exact h.q0
  have t1 := tip 1
  have t3 := tip 3
  rw [z1, zero_sub, abs_neg, vR_1] at t1
  rw [z3, zero_sub, abs_neg, vR_3] at t3
  have e1 : mixP Data.pM114.1 Data.pP114.1 δ τ 1 =
      ((1 - δ) * evalR Data.pM114.1.m τ + δ * evalR Data.pP114.1.m τ) / B := by
    simp only [mixP, Pv_1]; ring
  have e3 : mixP Data.pM114.1 Data.pP114.1 δ τ 3 =
      ((1 - δ) * evalR Data.pM114.1.q τ + δ * evalR Data.pP114.1.q τ) / B := by
    simp only [mixP, Pv_3]; ring
  rw [e1] at t1
  rw [e3] at t3
  have r1 := tip_rel t1 (mix_val d80 sm_ok vm_ok dmM dmP d0 d1 hy)
  have r3 := tip_rel t3 (mix_val d80 sq_ok vq_ok dqM dqP d0 d1 hy)
  have M1 : (0 : ℝ) ≤ Mm := by norm_num [Mm]
  have M3 : (0 : ℝ) ≤ Mq := by norm_num [Mq]
  have g1 := r1.trans (add_le_add_left (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hy M1) 1) (Wl.b : ℝ)) |(sm : ℝ) / 2|)
  have g3 := r3.trans (add_le_add_left (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hy M3) 1) (Wl.d : ℝ)) |(sq : ℝ) / 2|)
  obtain ⟨X, Y⟩ := elim2 (X := (DD : ℝ) / 2 ^ 40) (Y := (DT : ℝ) / 2 ^ 100) g1 g3 (by norm_num [vm]) (by norm_num [vq])
    (by norm_num [cm]) (by norm_num [cq]) (by norm_num [vm, vq, cm, cq])
    (by norm_num [vm, vq, cm, cq, sm, sq, Mm, Mq, Wl, DD, abs_of_neg])
    (by norm_num [vm, vq, cm, cq, sm, sq, Mm, Mq, Wl, DT, abs_of_neg])
  refine ⟨?_, ?_, ε, ?_, hmem⟩
  · have e : S.sigmaTip - (Sx - (229 + (T0 : ℝ) / 2 ^ 80) / 8) = -(τ - (T0 : ℝ) / ((2 ^ 80 : ℤ) : ℝ)) / 8 := by
      rw [hτ']; push_cast; ring
    rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num)]
    refine Y.trans (le_of_eq ?_)
    ring
  · intro n x y Q hx hy' hQ σ hσ hn j
    obtain ⟨W', hW', hr⟩ := radOk_sound PM PP Wf Rad rad_ok n x y Q hx hy' hQ
    have hτ1 : |8 * (Sx - σ) - (2 * (n : ℝ) + 1)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hn.1, hn.2]
    have := rad_sound hr X hτ1 (hrun' n x y W' hx hy' hW' σ hσ hn) j
    have e : (Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j + Pv y.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j) / 2 =
        mixP x.1 y.1 (1 / 2) (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j := by simp only [mixP]; ring
    rw [e]; exact this
  · have e : ε - (S1Ex.em + ep) / 2 = (δ - 1 / 2) * (ep - S1Ex.em) := by rw [hεδ]; ring
    rw [e, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right X hp.le

/-- The refined enclosure of `S1`. -/
theorem S1_fine : Fine S1 := fine_of_facts S1_facts

end CWFlow.Hairclip.S1Fine

/-- info: 'CWFlow.Hairclip.S1Fine.S1_fine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Fine.S1_fine
