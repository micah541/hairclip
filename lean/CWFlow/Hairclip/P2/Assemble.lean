import CWFlow.Hairclip.P2.BootAt
import CWFlow.Hairclip.P2.Close2
import CWFlow.Hairclip.P2.Joint

/-!
# P2: the first-touch assembly of levels 0 and 4 over all slabs (unit P2L1)

`p2_bounds`: base (`BaseSlab` on every slab, lengths equal up to `ε` at the joints), certificates (`SlabCert`, `JointCert`), flow with feedback
(`FlowSlab`), initial values ⟹ on all slabs `N₀² ≤ Y₀`, `N₄² ≤ Z₀`, `|ℓ - ℓ̃| < W/2 ℓ̃`.
`slab_drift`: used for `ln (λ/λ̃)`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- **Certificate of one slab** `[a, b]`. The numbers `C, D, J` may depend on the slab; the box `A₀, A₄, W` and `α, β, Φ, Cc, Φ₄, K′` may not. -/
structure SlabCert (C : C0) (D : C4) (J : Maj) (A0 A4 W de α β Φ Cc Φ4 K' : ℝ) (r ph ph1 : ℝ → ℝ) (a b : ℝ) (th thT : ℝ → ℕ → ℝ → ℝ)
    (l lT c : ℝ → ℝ) : Prop where
  hC : C.Pos
  f0 : 0 ≤ C.f
  hD : D.Pos
  hJ : J.OK
  eK : C.K' = K'
  eA0 : J.A0 = A0
  eA4 : J.A4 = A4
  eW : J.W = W
  ede : J.de = de
  ar0 : ∃ y0 y1 q1, Arith0 C α β Φ y0 y1 q1
  full : FullNum C D.kF D.δF
  ar4 : Arith4 D (K' * C.gk) α Cc Φ4
  time : ∀ τ ∈ Icc a b, ∃ (ks U : ℕ → ℝ → ℝ) (t p : ℝ), SupCert J r ph (th τ) (l τ) ks U ∧
    Cert0 C J r ph ph1 (th τ) (thT τ) (l τ) (lT τ) (c τ) t p ks U ∧ Cert4 C D J r ph ph1 (th τ) (thT τ) (l τ) (lT τ) (c τ) U

variable {n : ℕ} {t : ℕ → ℝ}

/-- **Theorem (levels 0 and 4 on all slabs).** -/
theorem p2_bounds {A0 A4 W de α β Φ Cc Φ4 K' E Y0 : ℝ} (hα : 0 < α) (hβ : 0 < β) (hCc : 0 ≤ Cc) (hΦ : 0 ≤ Φ) (hΦ4 : 0 ≤ Φ4) (K0 : 0 ≤ K')
    (ht : ∀ i < n, t i ≤ t (i + 1)) {r ph ph1 : ℝ → ℝ} (hW : WgtOK r ph ph1) {X : ℕ → ℝ} {th thT : ℕ → ℝ → ℕ → ℝ → ℝ}
    {l lT c lam lamT the theT : ℕ → ℝ → ℝ} (hB : ∀ i < n, BaseSlab (t i) (t (i + 1)) (X i) (th i) (thT i) (l i) (lT i) (c i) (lam i) (lamT i) (the i) (theT i))
    {C : ℕ → C0} {D : ℕ → C4} {J : ℕ → Maj}
    (hS : ∀ i < n, SlabCert (C i) (D i) (J i) A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 (t i) (t (i + 1)) (th i) (thT i) (l i) (lT i) (c i))
    {ε d0 d4 K0j K4j Kej : ℕ → ℝ} {D0 D4 : ℕ → ℝ} (hd0 : ∀ i, 0 ≤ D0 i) (hd4 : ∀ i, 0 ≤ D4 i)
    (hJ : ∀ i, i + 1 < n → JointCert r (th i (t (i + 1))) (th (i + 1) (t (i + 1))) (l i (t (i + 1))) (l (i + 1) (t (i + 1))) W (ε i) A0 A4 E (d0 i) (d4 i)
      (K0j i) (K4j i) (Kej i) (D0 i) (D4 i))
    (hX1 : ∀ i, i + 1 < n → 19 / 10 * max (l i (t (i + 1))) (l (i + 1) (t (i + 1))) ≤ X i ∧ 19 / 10 * max (l i (t (i + 1))) (l (i + 1) (t (i + 1))) ≤ X (i + 1))
    {θ : ℝ → ℕ → ℝ → ℝ} {θT : ℕ → ℝ → ℕ → ℝ → ℝ} {cf : ℕ → ℝ → ℝ} {lf : ℝ → ℝ} (hF : ∀ i < n, FlowSlab (t i) (t (i + 1)) θ (θT i) (cf i) lf E)
    (hc : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), cf i τ = c i τ + K' * gOf r (l i τ) (kOf (th i τ)) (uOf (θ τ) (th i τ)))
    (hE : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), |E - the i τ| ≤ de)
    (hl0 : |lf (t 0) - l 0 (t 0)| ≤ W * l 0 (t 0)) (A0p : 0 < A0) (A4p : 0 < A4)
    (hY0 : EN r 0 (l 0 (t 0)) (uOf (θ (t 0)) (th 0 (t 0))) + (∑ j ∈ Finset.range n, (2 * A0 * D0 j + D0 j ^ 2)) + 2 * Φ / α ≤ Y0) (nY : Y0 < A0 ^ 2)
    (nZ : E4 r (l 0 (t 0)) (uOf (θ (t 0)) (th 0 (t 0))) + (∑ j ∈ Finset.range n, (2 * A4 * D4 j + D4 j ^ 2)) + Cc * (Y0 / β)
      + (Cc * Y0 + 2 * Φ4) / α < A4 ^ 2) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)),
      EN r 0 (l i τ) (uOf (θ τ) (th i τ)) ≤ Y0 ∧
      E4 r (l i τ) (uOf (θ τ) (th i τ)) ≤ E4 r (l 0 (t 0)) (uOf (θ (t 0)) (th 0 (t 0))) + (∑ j ∈ Finset.range n, (2 * A4 * D4 j + D4 j ^ 2))
        + Cc * (Y0 / β) + (Cc * Y0 + 2 * Φ4) / α ∧ |lf τ - l i τ| < W / 2 * l i τ ∧
      (∀ x ∈ Icc 0 (19 / 10 * l i τ), |uOf (θ τ) (th i τ) 1 x| ≤ (C i).m) ∧ Mid r (l i τ) (uOf (θ τ) (th i τ)) (J i).A1 (J i).A2 (J i).A3 := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; exact fun i hi => absurd hi (Nat.not_lt_zero i)
  have wcX : ∀ X, ContinuousOn (wA r) (Icc 0 X) := fun X => (hW.log X).wgt.cont
  choose! c0 cb Y' hY' using fun i (hi : i < n) => slab_level0 hW (hB i hi) (hF i hi) (hc i hi)
  choose! c4 Z' hZ' using fun i (hi : i < n) => slab_level4 hW (hB i hi) (hF i hi) (hc i hi)
  set y : ℕ → ℝ → ℝ := fun i τ => EN r 0 (l i τ) (uOf (θ τ) (th i τ)) with hy
  set z : ℕ → ℝ → ℝ := fun i τ => E4 r (l i τ) (uOf (θ τ) (th i τ)) with hz
  set q : Unit → ℕ → ℝ → ℝ := fun _ i τ => |lf τ - l i τ| / l i τ with hq
  have lp : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), 0 < l i τ := fun i hi => (hB i hi).lpos
  -- the box gives everything at that time
  have key : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), y i τ ≤ A0 ^ 2 → z i τ ≤ A4 ^ 2 → |lf τ - l i τ| ≤ W * l i τ →
      ∃ (ks U : ℕ → ℝ → ℝ) (tt p : ℝ), (∀ a x, 0 ≤ U a x) ∧ Cert0 (C i) (J i) r ph ph1 (th i τ) (thT i τ) (l i τ) (lT i τ) (c i τ) tt p ks U ∧
        Cert4 (C i) (D i) (J i) r ph ph1 (th i τ) (thT i τ) (l i τ) (lT i τ) (c i τ) U ∧
        (∀ x ∈ Icc 0 (19 / 10 * l i τ), |uOf (θ τ) (th i τ) 1 x| ≤ U 1 x ∧ |uOf (θ τ) (th i τ) 2 x| ≤ U 2 x ∧
          cz (l i τ) x ^ 4 * |uOf (θ τ) (th i τ) 3 x| ≤ U 3 x) ∧ Far0 (θ τ) (l i τ) (lf τ) (J i).κm ks ∧ |lf τ - l i τ| < W / 2 * l i τ ∧
        Mid r (l i τ) (uOf (θ τ) (th i τ)) (J i).A1 (J i).A2 (J i).A3 := by
    intro i hi τ hτ h0 h4 hw
    have S := hS i hi
    have B := hB i hi
    have F := hF i hi
    obtain ⟨ks, U, tt, p, s1, s2, s3⟩ := S.time τ hτ
    obtain ⟨b1, b2, b3, b4⟩ := boot S.hJ hW (lp i hi τ hτ) (B.lX τ hτ) (B.Xl τ hτ) s1 (F.jet τ hτ) (B.jet τ hτ) (F.refl τ hτ) (B.refl τ hτ) (F.par0 τ hτ)
      (F.par2 τ hτ) (B.par0 τ hτ) (B.par2 τ hτ) (by rw [S.eA0]; exact h0) (by rw [S.eA4]; exact h4) (by rw [S.eW]; exact hw) (by rw [S.ede]; exact hE i hi τ hτ)
    rw [S.eW] at b3
    exact ⟨ks, U, tt, p, s1.U0, s2, s3, b1, b2, b3, b4⟩
  have W0 : ∀ i < n, 0 < W := fun i hi => by have := (hS i hi).hJ.W0; rwa [(hS i hi).eW] at this
  have qiff : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), q () i τ ≤ W / 2 → |lf τ - l i τ| ≤ W * l i τ := fun i hi τ hτ h => by
    have h1 := (div_le_iff₀ (lp i hi τ hτ)).1 h
    have h2 := mul_pos (W0 i hi) (lp i hi τ hτ)
    linarith
  have qc : ∀ u : Unit, ∀ i < n, ContinuousOn (q u i) (Icc (t i) (t (i + 1))) := fun _ i hi =>
    ((((hF i hi).lc).sub (hB i hi).lc).abs).div (hB i hi).lc fun τ hτ => (lp i hi τ hτ).ne'
  have W1 : ∀ i < n, W ≤ 1 / 100 := fun i hi => by have := (hS i hi).hJ.W1; rwa [(hS i hi).eW] at this
  have jj : ∀ i, i + 1 < n → y i (t (i + 1)) ≤ A0 ^ 2 → z i (t (i + 1)) ≤ A4 ^ 2 → q () i (t (i + 1)) ≤ W / 2 →
      y (i + 1) (t (i + 1)) ≤ y i (t (i + 1)) + (2 * A0 * D0 i + D0 i ^ 2) ∧ z (i + 1) (t (i + 1)) ≤ z i (t (i + 1)) + (2 * A4 * D4 i + D4 i ^ 2) := by
    intro i hi b1 b2 b3
    have hi' : i < n := by omega
    have m1 := right_mem_Icc.2 (ht i hi')
    have m2 := left_mem_Icc.2 (ht (i + 1) hi)
    exact jumps hW (lp i hi' _ m1) (lp (i + 1) hi _ m2) (hX1 i hi).1 (hX1 i hi).2 ((hF i hi').jet _ m1) ((hB i hi').jet _ m1) ((hB (i + 1) hi).jet _ m2)
      ((hF i hi').refl _ m1) (W1 i hi') ((div_le_iff₀ (lp i hi' _ m1)).1 b3) (hJ i hi) A0p.le A4p.le b1 b2 (hd0 i) (hd4 i)
  have fin := closingJ (ι := Unit) (n := n) (t := t) (a := α) (β := β) (Φ := 2 * Φ) (C := Cc) (Φm := 2 * Φ4) (By := A0 ^ 2) (Bz := A4 ^ 2) hα hβ hCc
    (by positivity) (by positivity) ht (y := y) (y' := Y') (z := z) (z' := Z') (b := fun i τ => EN r 2 (l i τ) (uOf (θ τ) (th i τ)))
    (Jy := fun j => 2 * A0 * D0 j + D0 j ^ 2) (Jz := fun j => 2 * A4 * D4 j + D4 j ^ 2) (q := q) (B := fun _ => W / 2)
    ⟨c0, fun i hi s hs => (hY' i hi s hs).1, fun i hi hbox => (jj i hi hbox.1 hbox.2.1 (hbox.2.2 ())).1⟩
    ⟨c4, fun i hi s hs => (hZ' i hi s hs).1, fun i hi hbox => (jj i hi hbox.1 hbox.2.1 (hbox.2.2 ())).2⟩
    (fun j => by have := hd0 j; positivity) (fun j => by have := hd4 j; positivity) cb (fun i _ s _ => sq_nonneg _) (fun i _ s _ => sq_nonneg _)
    (sq_nonneg _) (by
      have := lp 0 hn _ (left_mem_Icc.2 (ht 0 hn))
      exact intervalIntegral.integral_nonneg (by positivity) fun x _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (sg_pos x).le _) (pow_nonneg (cz_nonneg _ x) _))) (sq_nonneg _)) qc
    (fun i hi s hs hbox => by
      have hs' := Ioo_subset_Icc_self hs
      have S := hS i hi
      have B := hB i hi
      have F := hF i hi
      obtain ⟨ks, U, tt, p, U0, s2, s3, b1, b2, -, -⟩ := key i hi s hs' hbox.1 hbox.2.1 (qiff i hi s hs' (hbox.2.2 ()))
      obtain ⟨tR, M, dM, h0⟩ := at0_of (E := E) (Eb := the i s) S.f0 s2 (lp i hi s hs') (B.lX s hs') hW (F.jet s hs') (B.jet s hs') (F.par0 s hs') (B.par0 s hs')
        (B.par2 s hs') U0 S.hJ.A0 b1 b2 (by rw [S.ede]; exact hE i hi s hs') (by rw [S.eA0]; exact hbox.1)
      obtain ⟨y0, y1, q1, ar⟩ := S.ar0
      exact (hY' i hi s hs).2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.hC S.eK ar h0)
    (fun i hi s hs hbox => by
      have hs' := Ioo_subset_Icc_self hs
      have S := hS i hi
      have B := hB i hi
      have F := hF i hi
      obtain ⟨ks, U, tt, p, U0, s2, s3, b1, b2, -, -⟩ := key i hi s hs' hbox.1 hbox.2.1 (qiff i hi s hs' (hbox.2.2 ()))
      have hA0 : EN r 0 (l i s) (uOf (θ s) (th i s)) ≤ (J i).A0 ^ 2 := by rw [S.eA0]; exact hbox.1
      obtain ⟨tR, M, dM, h0⟩ := at0_of (E := E) (Eb := the i s) S.f0 s2 (lp i hi s hs') (B.lX s hs') hW (F.jet s hs') (B.jet s hs') (F.par0 s hs') (B.par0 s hs')
        (B.par2 s hs') U0 S.hJ.A0 b1 b2 (by rw [S.ede]; exact hE i hi s hs') hA0
      have h4 := at4_of (θ := θ s) S.hC s2 s3 (lp i hi s hs') (B.lX s hs') hW (F.jet s hs') (B.jet s hs') U0 S.hJ.A0 b1 hA0
        (cf := cf i s) (by rw [S.eK]; exact hc i hi s hs')
      exact (hZ' i hi s hs).2 _ _ _ _ _ _ _ _ _ _ _ _ S.hC S.hD K0 S.full S.ar4 h0 h4)
    (fun i hi τ hτ hbox hy1 hz1 _ => by
      have hw : |lf τ - l i τ| ≤ W * l i τ := by
        rcases hτ.1.eq_or_lt with h | h
        · rcases i with _ | i
          · rw [← h]; exact hl0
          · have hi' : i < n := by omega
            have m1 := right_mem_Icc.2 (ht i hi')
            have a1 := (div_le_iff₀ (lp i hi' _ m1)).1 ((hbox i (by omega) _ m1 (Or.inl (by omega))).2.2 ())
            have a2 := (hJ i hi).l
            have a3 := mul_le_mul_of_nonneg_right (hJ i hi).e1 (lp i hi' _ m1).le
            have a4 := abs_le.1 a1
            have a5 := abs_le.1 (a2.trans a3)
            have a6 := mul_le_mul_of_nonneg_right (W1 i hi') (lp i hi' _ m1).le
            have a7 : W * ((99 / 100) * l i (t (i + 1))) ≤ W * l (i + 1) (t (i + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith [a5.1, lp i hi' _ m1]) (W0 i hi').le
            have a8 := mul_pos (W0 i hi') (lp i hi' _ m1)
            rw [← h]; exact abs_le.2 ⟨by linarith [a5.2], by linarith [a5.1]⟩
        · refine qiff i hi τ hτ ?_
          have ctq : ContinuousWithinAt (q () i) (Ioo (t i) τ) τ := (qc () i hi τ hτ).mono fun s hs => ⟨hs.1.le, hs.2.le.trans hτ.2⟩
          have ne : (𝓝[Ioo (t i) τ] τ).NeBot := right_nhdsWithin_Ioo_neBot h
          refine le_of_tendsto ctq ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hbox i le_rfl s ⟨hs.1.le, hs.2.le.trans hτ.2⟩ (Or.inr hs.2)).2.2 ()
      obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := key i hi τ hτ hy1.le hz1.le hw
      exact (div_lt_iff₀ (lp i hi τ hτ)).2 h)
    hY0 nY nZ
  intro i hi τ hτ
  obtain ⟨f1, f2, f3⟩ := fin i hi τ hτ
  have hacc := acc_nonneg (a := α) ht (b := fun i τ => EN r 2 (l i τ) (uOf (θ τ) (th i τ))) (fun i _ s _ => sq_nonneg _) i hi τ hτ
  have hm := mul_nonneg hβ.le hacc
  have g1 : EN r 0 (l i τ) (uOf (θ τ) (th i τ)) ≤ Y0 := by
    change EN r 0 (l i τ) (uOf (θ τ) (th i τ)) + _ ≤ Y0 at f1
    linarith
  obtain ⟨ks, U, tt, p, -, s2, -, b1, -, -, b4⟩ := key i hi τ hτ (g1.trans nY.le) (f2.trans nZ.le) (qiff i hi τ hτ (f3 ()).le)
  exact ⟨g1, f2, (div_lt_iff₀ (lp i hi τ hτ)).1 (f3 ()), fun x hx => (b1 x hx).1.trans (s2.m x hx), b4⟩

/-- **Drift over slabs**: derivative bounded by `M`, jumps bounded by `δ`. -/
theorem slab_drift {M δ : ℝ} (ht : ∀ i < n, t i ≤ t (i + 1)) {g g' : ℕ → ℝ → ℝ} (gc : ∀ i < n, ContinuousOn (g i) (Icc (t i) (t (i + 1))))
    (gd : ∀ i < n, ∀ τ ∈ Ioo (t i) (t (i + 1)), HasDerivAt (g i) (g' i τ) τ) (gM : ∀ i < n, ∀ τ ∈ Ioo (t i) (t (i + 1)), |g' i τ| ≤ M)
    (gj : ∀ i, i + 1 < n → |g (i + 1) (t (i + 1)) - g i (t (i + 1))| ≤ δ) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), |g i τ - g 0 (t 0)| ≤ M * (τ - t 0) + i * δ := by
  have one : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), |g i τ - g i (t i)| ≤ M * (τ - t i) := fun i hi τ hτ => by
    rcases hτ.1.eq_or_lt with h | h
    · rw [← h]; simp
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (g i) (g' i) h ((gc i hi).mono (Icc_subset_Icc_right hτ.2))
        fun x hx => gd i hi x ⟨hx.1, hx.2.trans_le hτ.2⟩
      have hp : 0 < τ - t i := sub_pos.2 h
      rw [eq_div_iff hp.ne'] at e
      rw [← e, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right (gM i hi ξ ⟨hξ.1, hξ.2.trans_le hτ.2⟩) hp.le
  intro i
  induction i with
  | zero => intro hi τ hτ; have := one 0 hi τ hτ; simpa using this
  | succ i ih =>
    intro hi τ hτ
    have hi' : i < n := by omega
    have h1 := ih hi' _ (right_mem_Icc.2 (ht i hi'))
    have h2 := gj i hi
    have h3 := one (i + 1) hi τ hτ
    have e : g (i + 1) τ - g 0 (t 0) = (g (i + 1) τ - g (i + 1) (t (i + 1))) + ((g (i + 1) (t (i + 1)) - g i (t (i + 1))) + (g i (t (i + 1)) - g 0 (t 0))) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    push_cast
    linarith

/-- info: 'CWFlow.Hairclip.P2.p2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p2_bounds

/-- info: 'CWFlow.Hairclip.P2.slab_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_drift

end CWFlow.Hairclip.P2
