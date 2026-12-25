import CWFlow.Hairclip.P1X.Level5
import CWFlow.Hairclip.P2.Close

/-!
# P1X: one time piece

`TAKEOVER/P1X/DESIGN.md` §5.  On a time piece `[a, b]` with one centre, bounds `A₀, Q₀` of `‖z‖, ‖z⁽⁵⁾‖` at `a` give bounds `A₁, Q₁`
on the piece.  First touch: `Hairclip.P2.close_box`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1X

/-- A barrier: `f` starts below `B` and can only touch it with smaller derivative. No derivative is asked at the ends. -/
theorem fence {f f' B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (cf : ContinuousOn f (Icc a b)) (cB : ContinuousOn B (Icc a b))
    (df : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (dB : ∀ s ∈ Ioo a b, HasDerivAt B (B' s) s) (h0 : f a < B a)
    (h : ∀ s ∈ Ioo a b, f s = B s → f' s < B' s) : f b ≤ B b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact h0.le
  -- `f < B` near `a`
  have hne : ∀ᶠ s in 𝓝[Icc a b] a, f s < B s :=
    (cf a (left_mem_Icc.2 hab.le)).eventually_lt (cB a (left_mem_Icc.2 hab.le)) h0
  obtain ⟨δ, δ0, hu2⟩ := Metric.mem_nhdsWithin_iff.1 hne
  set a' := min (a + δ / 2) ((a + b) / 2) with ha'
  have h1 : a < a' := lt_min (by linarith) (by linarith)
  have h2 : a' < b := (min_le_right _ _).trans_lt (by linarith)
  have ha : f a' ≤ B a' := by
    have h3 : a' ≤ a + δ / 2 := min_le_left _ _
    have : a' ∈ {s | f s < B s} := hu2 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith, h1.le, h2.le⟩
    exact this.le
  have key : ∀ b' ∈ Ioo a' b, f b' ≤ B b' := by
    intro b' hb'
    have hs : Icc a' b' ⊆ Ioo a b := fun s hs => ⟨h1.trans_le hs.1, hs.2.trans_lt hb'.2⟩
    exact image_le_of_deriv_right_lt_deriv_boundary' (a := a') (b := b') (f := f) (f' := f') (B := B) (B' := B')
      (cf.mono (hs.trans Ioo_subset_Icc_self)) (fun s hs' => (df s (hs (Ico_subset_Icc_self hs'))).hasDerivWithinAt) ha
      (cB.mono (hs.trans Ioo_subset_Icc_self)) (fun s hs' => (dB s (hs (Ico_subset_Icc_self hs'))).hasDerivWithinAt)
      (fun s hs' e => h s (hs (Ico_subset_Icc_self hs')) e) (right_mem_Icc.2 hb'.1.le)
  -- limit at `b`
  have hb := right_mem_Icc.2 hab.le
  have m1 : Tendsto f (𝓝[Ioo a' b] b) (𝓝 (f b)) := (cf b hb).mono fun s hs => ⟨h1.le.trans hs.1.le, hs.2.le⟩
  have m2 : Tendsto B (𝓝[Ioo a' b] b) (𝓝 (B b)) := (cB b hb).mono fun s hs => ⟨h1.le.trans hs.1.le, hs.2.le⟩
  haveI : (𝓝[Ioo a' b] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo h2.ne]; exact right_mem_Icc.2 h2.le
  exact le_of_tendsto_of_tendsto m1 m2 (eventually_nhdsWithin_of_forall key)

/-- Sup bounds of `z, …, z⁽⁴⁾` from `‖z‖ ≤ A` and `‖z⁽⁵⁾‖ ≤ Λ⁵ A`. -/
theorem sup_of_norms {z : ℕ → ℝ → ℝ} (hz : SJ z) (hzE : PEnd z) {A Λ : ℝ} (hΛ : 0 < Λ) (h0 : nm (z 0) ≤ A) (h5 : nm (z 5) ≤ Λ ^ 5 * A)
    {s : ℕ → ℝ} (hs0 : ∀ j, 0 ≤ s j) (hs : ∀ j < 5, 2 * Λ ^ (2 * j + 1) * A ^ 2 ≤ s j ^ 2) :
    ∀ j < 5, ∀ x ∈ Icc 0 π, |z j x| ≤ s j := by
  intro j hj x hx
  have hA : 0 ≤ A := (nm_nonneg _).trans h0
  have i := interp hz hzE hΛ h0 h5
  have h := sup_sq hz hzE j hx
  refine abs_le_of_sq_le_sq (h.trans (le_trans ?_ (hs j hj))) (hs0 j)
  calc 2 * nm (z j) * nm (z (j + 1)) ≤ 2 * (Λ ^ j * A) * (Λ ^ (j + 1) * A) := by
        have := i j hj.le; have := i (j + 1) hj
        have := nm_nonneg (z j); have := nm_nonneg (z (j + 1)); gcongr
    _ = _ := by ring

/-- The numbers of one time piece: rate `μ`, residual norms `r₀, r₃`, sup bounds `T j ≥ |k j|` of the centre, box `s`, scales `L, Λ`,
start bounds `A₀, Q₀`, end bounds `A₁, Q₁`. -/
structure Nums where
  (a b μ r0 r3 L Λ A0 A1 Q0 Q1 : ℝ)
  (T s : ℕ → ℝ)

/-- The scalar inequalities between the numbers (`ε` is common). -/
structure Arith (ε : ℝ) (N : Nums) : Prop where
  ab : N.a ≤ N.b
  ε0 : 0 < ε
  μ0 : 0 ≤ N.μ
  r00 : 0 ≤ N.r0
  L0 : 0 < N.L
  Λ0 : 0 < N.Λ
  A00 : 0 ≤ N.A0
  Q00 : 0 < N.Q1
  s0 : ∀ j, 0 ≤ N.s j
  small : π * (N.T 0 * N.s 0) + N.s 0 ^ 2 / 2 ≤ ε / 2
  growth : exp ((N.μ + ((N.T 0 + N.s 1) * N.s 1 + 2 * N.T 1 * N.s 0) ^ 2 / (2 * ε)) * (N.b - N.a)) * (N.A0 + N.r0 * (N.b - N.a)) < N.A1
  box : ∀ j < 5, 2 * N.Λ ^ (2 * j + 1) * N.A1 ^ 2 ≤ N.s j ^ 2
  QΛ : N.Q1 ≤ N.Λ ^ 5 * N.A1
  Q01 : N.Q0 < N.Q1
  QL : N.L ^ 5 * N.A1 < N.Q1
  Qr : 2 * N.r3 < N.L ^ 2 * N.Q1
  int : ∑ j ∈ Finset.Icc 1 5, cc N.T (fun j => N.T j + N.s (j + 1)) j * N.L ^ j ≤ N.L ^ 7 / 4

/-- What is known of the centre and of the error on one time piece; `r j` are the derivatives of the residual. -/
structure Piece (ε : ℝ) (N : Nums) (k z r : ℕ → ℝ → ℝ → ℝ) : Prop where
  kJ : ∀ σ ∈ Icc N.a N.b, SJ fun j => k j σ
  kE : ∀ σ ∈ Icc N.a N.b, KEnd fun j => k j σ
  zJ : ∀ σ ∈ Icc N.a N.b, SJ fun j => z j σ
  zE : ∀ σ ∈ Icc N.a N.b, PEnd fun j => z j σ
  rd : ∀ σ ∈ Icc N.a N.b, ∀ j ∈ Icc 3 4, ∀ x, HasDerivAt (r j σ) (r (j + 1) σ x) x
  rc0 : ∀ σ ∈ Icc N.a N.b, Continuous (r 0 σ)
  rc5 : ∀ σ ∈ Icc N.a N.b, Continuous (r 5 σ)
  rE : ∀ σ ∈ Icc N.a N.b, r 4 σ 0 = 0 ∧ r 4 σ π = 0
  c0 : ContinuousOn (fun σ => I0 fun x => z 0 σ x ^ 2) (Icc N.a N.b)
  c5 : ContinuousOn (fun σ => I0 fun x => z 5 σ x ^ 2) (Icc N.a N.b)
  d0 : ∀ σ ∈ Ioo N.a N.b, HasDerivAt (fun σ => I0 fun x => z 0 σ x ^ 2)
    (2 * I0 fun x => z 0 σ x * (-z 4 σ x + (Fj (tp (fun j => k j σ) fun j => z j σ) 0 x - Fj (fun j => k j σ) 0 x) - r 0 σ x)) σ
  d5 : ∀ σ ∈ Ioo N.a N.b, HasDerivAt (fun σ => I0 fun x => z 5 σ x ^ 2)
    (2 * I0 fun x => z 5 σ x * (-z 9 σ x + (Fj (tp (fun j => k j σ) fun j => z j σ) 5 x - Fj (fun j => k j σ) 5 x) - r 5 σ x)) σ
  T : ∀ σ ∈ Icc N.a N.b, ∀ j < 5, ∀ x ∈ Icc 0 π, |k j σ x| ≤ N.T j
  r0 : ∀ σ ∈ Icc N.a N.b, nm (r 0 σ) ≤ N.r0
  r3 : ∀ σ ∈ Icc N.a N.b, nm (r 3 σ) ≤ N.r3
  rate : ∀ σ ∈ Ioo N.a N.b, ∃ (n : ℕ) (t : ℕ → ℝ) (P dP : Fin 4 → Fin 4 → ℝ → ℝ), Rate (fun j => k j σ) ε N.μ n t P dP

/-- Level 0 at one time, with the residual. -/
theorem rate0 {k z : ℕ → ℝ → ℝ} {r : ℝ → ℝ} {ε μ K W s0 s1 r0 : ℝ} {n : ℕ} {t : ℕ → ℝ} {P dP : Fin 4 → Fin 4 → ℝ → ℝ} (hk : SJ k) (hz : SJ z)
    (hkE : KEnd k) (hzE : PEnd z) (cr : Continuous r) (hε : 0 < ε) (hR : Rate k ε μ n t P dP) (hK : ∀ x ∈ Icc 0 π, |k 0 x| ≤ K)
    (hW : ∀ x ∈ Icc 0 π, |k 1 x| ≤ W) (h0 : ∀ x ∈ Icc 0 π, |z 0 x| ≤ s0) (h1 : ∀ x ∈ Icc 0 π, |z 1 x| ≤ s1)
    (hs : π * (K * s0) + s0 ^ 2 / 2 ≤ ε / 2) (hr : nm r ≤ r0) :
    (I0 fun x => z 0 x * (-z 4 x + (Fj (tp k z) 0 x - Fj k 0 x) - r x)) ≤
      (μ + ((K + s1) * s1 + 2 * W * s0) ^ 2 / (2 * ε)) * nm (z 0) ^ 2 + nm (z 0) * r0 := by
  have L := level0 hk hz hkE hzE hε hR hK hW h0 h1 hs
  have cF := (Fj_cont (tp_SJ hk hz) 0).sub (Fj_cont hk 0)
  have cz := hz.cont 0
  have c1 : Continuous fun x => z 0 x * (-z 4 x + (Ff (tp k z) x - Ff k x)) := cz.mul ((hz.cont 4).neg.add cF)
  have c2 : Continuous fun x => z 0 x * r x := cz.mul cr
  have sp : (I0 fun x => z 0 x * (-z 4 x + (Fj (tp k z) 0 x - Fj k 0 x) - r x)) =
      (I0 fun x => z 0 x * (-z 4 x + (Ff (tp k z) x - Ff k x))) - I0 fun x => z 0 x * r x := by
    rw [← I0_sub c1 c2]
    exact I0_congr fun x => by simp only [Fj]; ring
  have hcs := cs cz cr
  have hrs := mul_le_mul_of_nonneg_left hr (nm_nonneg (z 0))
  rw [sp]
  linarith [neg_abs_le (I0 fun x => z 0 x * r x)]

/-- **One time piece.** -/
theorem piece {ε : ℝ} {N : Nums} {k z r : ℕ → ℝ → ℝ → ℝ} (hN : Arith ε N) (hp : Piece ε N k z r)
    (h0 : nm (z 0 N.a) ≤ N.A0) (h5 : nm (z 5 N.a) ≤ N.Q0) :
    ∀ σ ∈ Icc N.a N.b, nm (z 0 σ) < N.A1 ∧ nm (z 5 σ) < N.Q1 := by
  have T00 : 0 ≤ N.T 0 := (abs_nonneg _).trans (hp.T N.a (left_mem_Icc.2 hN.ab) 0 (by norm_num) 0 ⟨le_rfl, pi_pos.le⟩)
  have T10 : 0 ≤ N.T 1 := (abs_nonneg _).trans (hp.T N.a (left_mem_Icc.2 hN.ab) 1 (by norm_num) 0 ⟨le_rfl, pi_pos.le⟩)
  set m := N.μ + ((N.T 0 + N.s 1) * N.s 1 + 2 * N.T 1 * N.s 0) ^ 2 / (2 * ε) with hm
  have m0 : 0 ≤ m := add_nonneg hN.μ0 (div_nonneg (sq_nonneg _) (by linarith [hN.ε0]))
  have hh : 0 ≤ N.b - N.a := sub_nonneg.2 hN.ab
  -- a little room
  obtain ⟨η, η0, hη⟩ : ∃ η > 0, exp (m * (N.b - N.a)) * ((N.A0 + η) + (N.r0 + η) * (N.b - N.a)) < N.A1 := by
    have c : ContinuousAt (fun η : ℝ => exp (m * (N.b - N.a)) * ((N.A0 + η) + (N.r0 + η) * (N.b - N.a))) 0 := by fun_prop
    have h := c.eventually_lt (continuousAt_const (y := N.A1)) (by simpa using hN.growth)
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨δ / 2, by linarith, hδ (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)⟩
  have A10 : 0 < N.A1 := lt_of_le_of_lt (mul_nonneg (exp_pos _).le (by have := hN.A00; have := hN.r00; positivity)) hη
  set B : ℝ → ℝ := fun σ => exp (m * (σ - N.a)) * ((N.A0 + η) + (N.r0 + η) * (σ - N.a)) with hB
  have B1 : ∀ σ ∈ Icc N.a N.b, 0 < B σ ∧ B σ < N.A1 := by
    intro σ hσ
    have h1 : 0 ≤ σ - N.a := sub_nonneg.2 hσ.1
    have a0 := hN.A00; have r0' := hN.r00
    refine ⟨by positivity, lt_of_le_of_lt ?_ hη⟩
    have h2 : σ - N.a ≤ N.b - N.a := by linarith [hσ.2]
    simp only [hB]
    gcongr
  have dB : ∀ σ, HasDerivAt B (m * B σ + exp (m * (σ - N.a)) * (N.r0 + η)) σ := by
    intro σ
    have e1 : HasDerivAt (fun σ => exp (m * (σ - N.a))) (exp (m * (σ - N.a)) * (m * 1)) σ :=
      (((hasDerivAt_id σ).sub_const N.a).const_mul m).exp
    have e2 : HasDerivAt (fun σ => (N.A0 + η) + (N.r0 + η) * (σ - N.a)) ((N.r0 + η) * 1) σ :=
      (((hasDerivAt_id σ).sub_const N.a).const_mul (N.r0 + η)).const_add (N.A0 + η)
    exact (e1.mul e2).congr_deriv (by simp only [hB]; ring)
  have cB : Continuous B := continuous_iff_continuousAt.2 fun σ => (dB σ).continuousAt
  -- a level below `Q₁`
  obtain ⟨c, c1, c2, c3, c4⟩ : ∃ c < N.Q1, N.Q0 < c ∧ N.L ^ 5 * N.A1 < c ∧ 2 * N.r3 ≤ N.L ^ 2 * c := by
    have hL2 : 0 < N.L ^ 2 := pow_pos hN.L0 2
    have h3 : 2 * N.r3 / N.L ^ 2 < N.Q1 := by rw [div_lt_iff₀ hL2]; linarith [hN.Qr]
    obtain ⟨c, h, h'⟩ := exists_between (max_lt hN.Q01 (max_lt hN.QL h3))
    refine ⟨c, h', (le_max_left _ _).trans_lt h, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h, ?_⟩
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h
    rw [div_lt_iff₀ hL2] at this; linarith
  have c0 : 0 < c := lt_of_le_of_lt (mul_nonneg (pow_pos hN.L0 5).le A10.le) c3
  -- first touch for the two energies
  let q : Bool → ℕ → ℝ → ℝ := fun e _ σ => if e then I0 fun x => z 0 σ x ^ 2 else I0 fun x => z 5 σ x ^ 2
  let U : Bool → ℝ := fun e => if e then N.A1 ^ 2 else N.Q1 ^ 2
  have key := P2.close_box (n := 1) (t := fun i => if i = 0 then N.a else N.b) (q := q) (B := U)
    (by
      intro l i hi
      obtain rfl : i = 0 := by omega
      cases l
      · exact hp.c5
      · exact hp.c0)
    (by
      intro i hi τ hτ hbox
      obtain rfl : i = 0 := by omega
      simp only [if_true, zero_add, one_ne_zero, if_false] at hτ hbox
      have hb : ∀ s ∈ Icc N.a N.b, s < τ → nm (z 0 s) ≤ N.A1 ∧ nm (z 5 s) ≤ N.Q1 := fun s hs hsτ => by
        have h := hbox 0 le_rfl s hs (Or.inr hsτ)
        exact ⟨nm_le A10.le (by simpa [q, U] using h true), nm_le hN.Q00.le (by simpa [q, U] using h false)⟩
      have hsub : ∀ s ∈ Ioo N.a τ, s ∈ Ioo N.a N.b := fun s hs => ⟨hs.1, hs.2.trans_le hτ.2⟩
      have hsup : ∀ s ∈ Ioo N.a τ, ∀ j < 5, ∀ x ∈ Icc 0 π, |z j s x| ≤ N.s j := fun s hs => by
        have hs' := Ioo_subset_Icc_self (hsub s hs)
        obtain ⟨u, v⟩ := hb s hs' hs.2
        exact sup_of_norms (hp.zJ s hs') (hp.zE s hs') hN.Λ0 u (v.trans hN.QΛ) hN.s0 hN.box
      have hIcc : Icc N.a τ ⊆ Icc N.a N.b := Icc_subset_Icc_right hτ.2
      -- level 0
      have F0 : (I0 fun x => z 0 τ x ^ 2) ≤ B τ ^ 2 := by
        refine fence (a := N.a) (b := τ) (B := fun σ => B σ ^ 2) hτ.1 (hp.c0.mono hIcc) (cB.pow 2).continuousOn
          (fun s hs => hp.d0 s (hsub s hs)) (fun s _ => (dB s).pow 2) ?_ ?_
        · rw [← nm_sq]
          have : B N.a = N.A0 + η := by simp [hB]
          rw [this]
          exact pow_lt_pow_left₀ (by linarith) (nm_nonneg _) two_ne_zero
        · intro s hs e
          have hs' := hsub s hs
          have hsI := Ioo_subset_Icc_self hs'
          have Bs := (B1 s hsI).1
          obtain ⟨n, t, P, dP, hR⟩ := hp.rate s hs'
          have hk := hp.kJ s hsI
          have hz := hp.zJ s hsI
          have h1 := rate0 hk hz (hp.kE s hsI) (hp.zE s hsI) (hp.rc0 s hsI) hN.ε0 hR (hp.T s hsI 0 (by norm_num)) (hp.T s hsI 1 (by norm_num))
            (hsup s hs 0 (by norm_num)) (hsup s hs 1 (by norm_num)) hN.small (hp.r0 s hsI)
          have en : nm (z 0 s) = B s := by
            have := nm_sq (z 0 s); rw [e] at this
            exact (pow_left_inj₀ (nm_nonneg _) Bs.le two_ne_zero).1 this
          have h2 : 1 ≤ exp (m * (s - N.a)) := one_le_exp (mul_nonneg m0 (by linarith [hs.1]))
          have h3 : N.r0 < exp (m * (s - N.a)) * (N.r0 + η) := by nlinarith [hN.r00]
          have h4 := mul_lt_mul_of_pos_left h3 Bs
          rw [en, ← hm] at h1
          have h6 : ((2 : ℕ) : ℝ) * B s ^ (2 - 1) * (m * B s + exp (m * (s - N.a)) * (N.r0 + η)) =
              2 * (m * B s ^ 2 + B s * (exp (m * (s - N.a)) * (N.r0 + η))) := by norm_num; ring
          rw [h6]
          linarith
      -- level 5
      have F5 : (I0 fun x => z 5 τ x ^ 2) ≤ c ^ 2 := by
        refine fence (a := N.a) (b := τ) (B := fun _ => c ^ 2) (B' := fun _ => 0) hτ.1 (hp.c5.mono hIcc) continuousOn_const
          (fun s hs => hp.d5 s (hsub s hs)) (fun s _ => hasDerivAt_const _ _) ?_ ?_
        · rw [← nm_sq]; exact pow_lt_pow_left₀ (h5.trans_lt c2) (nm_nonneg _) two_ne_zero
        · intro s hs e
          have hsI := Ioo_subset_Icc_self (hsub s hs)
          have hk := hp.kJ s hsI
          have hz := hp.zJ s hsI
          have hrE := hp.rE s hsI
          have en : nm (z 5 s) = c := by
            have := nm_sq (z 5 s); rw [e] at this
            exact (pow_left_inj₀ (nm_nonneg _) c0.le two_ne_zero).1 this
          have hV : ∀ j < 4, ∀ x ∈ Icc 0 π, |tp (fun j => k j s) (fun j => z j s) j x| ≤ N.T j + N.s (j + 1) := by
            intro j hj x hx
            exact (abs_add_le _ _).trans (add_le_add (hp.T s hsI j (by omega) x hx) (hsup s hs (j + 1) (by omega) x hx))
          have h := level5 hk hz (hp.kE s hsI) (hp.zE s hsI) (hp.rd s hsI) (hp.rc5 s hsI) hrE.1 hrE.2 (hp.T s hsI) hV hN.L0 hN.int
            (hb s hsI hs.2).1 c0 c3 (hp.r3 s hsI) c4 en.ge
          linarith
      intro l
      cases l
      · exact F5.trans_lt (pow_lt_pow_left₀ c1 c0.le two_ne_zero)
      · have hBτ := B1 τ hτ
        exact F0.trans_lt (pow_lt_pow_left₀ hBτ.2 hBτ.1.le two_ne_zero))
  intro σ hσ
  have h := key 0 (by norm_num) σ (by simpa using hσ)
  have h1 := h true
  have h2 := h false
  simp only [q, U, if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [← nm_sq] at h1 h2
  exact ⟨lt_of_pow_lt_pow_left₀ 2 A10.le h1, lt_of_pow_lt_pow_left₀ 2 hN.Q00.le h2⟩

/-- info: 'CWFlow.Hairclip.P1X.piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms piece

end CWFlow.Hairclip.P1X
