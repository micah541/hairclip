import CWFlow.Hairclip.P2W2.CertM

/-!
# P2W3 2: cylinders and pointwise bounds (C6 cyl, C6 norms) on cells

`UCert`: the table `U` of the pointwise bounds, one window and one comparison per cell, the weight at cell ends.  `CylCell`: one hull of the angle jets of the base on
`[a - G, b + G]`, the table values and the weight on the cells of that range, comparisons of numbers.  Proved: `NormNumF.jet`, `NormNumF.L2`, `HullCert`, `CylCert`.
Program: `TAKEOVER/WITN3/scripts/c6cylb.py`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2W3

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T
open CWFlow.Hairclip.P2 hiding sg_cont

/-! ### Cells -/

/-- The cell of a point, closed form. -/
theorem cell_ofc {x : ℕ → ℝ} {p q : ℕ} {y : ℝ} (hpq : p < q) (h1 : x p ≤ y) (h2 : y ≤ x q) : ∃ j, p ≤ j ∧ j < q ∧ y ∈ Icc (x j) (x (j + 1)) := by
  induction q, hpq using Nat.le_induction with
  | base => exact ⟨p, le_rfl, by omega, h1, h2⟩
  | succ q hq ih =>
    rcases le_total y (x q) with h | h
    · obtain ⟨j, a, b, c⟩ := ih h
      exact ⟨j, a, by omega, c⟩
    · exact ⟨q, by omega, by omega, h, h2⟩

/-- On `[t 0, t (n+1)]` a step function takes the value of the last cell that starts at or before the point. -/
theorem stp_cell (t : ℕ → ℝ) (n : ℕ) {x : ℝ} (h0 : t 0 ≤ x) (h1 : x ≤ t (n + 1)) :
    ∃ i ≤ n, x ∈ Icc (t i) (t (i + 1)) ∧ (∀ v, stp t v n x = v i) ∧ ∀ k ≤ n, t k ≤ x → k ≤ i := by
  induction n with
  | zero => exact ⟨0, le_rfl, ⟨h0, h1⟩, fun v => rfl, fun k hk _ => hk⟩
  | succ n ih =>
    by_cases h : t (n + 1) ≤ x
    · exact ⟨n + 1, le_rfl, ⟨h, h1⟩, fun v => by simp only [stp, pw, if_pos h], fun k hk _ => hk⟩
    · obtain ⟨i, hi, hx, e, hk⟩ := ih (not_le.1 h).le
      refine ⟨i, by omega, hx, fun v => by rw [← e v]; simp only [stp, pw, if_neg h], fun k h1 h2 => hk k ?_ h2⟩
      rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · omega
      · exact absurd h2 h

theorem knots_mono {t : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, t i ≤ t (i + 1)) : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j _ ih => exact fun hj => (ih (by omega)).trans (h j (by omega))

theorem Wg_cell {a : ℕ} {p q y : ℝ} (hp : 0 ≤ p) (h : y ∈ Icc p q) : wA rW q * sg p ^ a ≤ Wg rW a y :=
  mul_le_mul (wa_le (hp.trans h.1) h.2) (pow_le_pow_left₀ (sg_pos _).le (sg_le hp h.1) a) (pow_nonneg (sg_pos _).le _) (wa_pos _).le

/-- Four step functions on common knots. -/
def uTab (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) : Tab4 := ⟨fun j => ⟨t, v j, n⟩⟩
theorem uTab_f (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) {j : ℕ} (hj : j < 4) : (uTab t v n).f j = stp t (v j) n := by
  simp only [Tab4.f, dif_pos hj, uTab, Tab.f]

/-- **The table `U` (C6 norms).** Cells `[t k, t (k+1)]`, `k ≤ n`. -/
structure UCert (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) : Prop where
  t0 : t 0 = 0
  tn : t (n + 1) = 377000
  mono : ∀ k < n + 1, t k ≤ t (k + 1)
  win : ∀ j ≤ 3, ∀ k ≤ n, ∃ (p q m m' : ℝ) (i0 i1 : ℕ), p < q ∧ t i0 ≤ p ∧ p ≤ t k ∧ t (k + 1) ≤ q ∧ q ≤ t i1 ∧ i0 < i1 ∧ i1 ≤ n + 1 ∧ 0 < m ∧ 0 < m' ∧
    (∀ i, i0 ≤ i → i < i1 → m ^ 2 ≤ wA rW (t (i + 1)) * sg (t i) ^ j ∧ m' ^ 2 ≤ wA rW (t (i + 1)) * sg (t i) ^ (j + 1)) ∧ 0 ≤ v j k ∧
    (nF j / m) ^ 2 / (q - p) + 2 * (nF j / m) * (nF (j + 1) / m') ≤ v j k ^ 2

section
variable {D : ℕ → SlabData} {t : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {n : ℕ}

theorem UCert.nn (h : UCert t v n) {i : ℕ} (hi : i ≤ n + 1) : 0 ≤ t i := h.t0 ▸ knots_mono h.mono 0 i (Nat.zero_le _) hi

theorem UCert.jet (h : UCert t v n) (dg : ℝ → ℝ) : ∀ j ≤ 3, ∀ x ∈ Icc 0 (bFin D (uTab t v n).f dg).XB, ∃ p q m m' : ℝ, p < q ∧ x ∈ Icc p q ∧
    Icc p q ⊆ Icc 0 (bFin D (uTab t v n).f dg).XB ∧ 0 < m ∧ 0 < m' ∧ (∀ y ∈ Icc p q, m ^ 2 ≤ Wg rW j y ∧ m' ^ 2 ≤ Wg rW (j + 1) y) ∧ 0 ≤ (bFin D (uTab t v n).f dg).U j x ∧
    (nF j / m) ^ 2 / (q - p) + 2 * (nF j / m) * (nF (j + 1) / m') ≤ (bFin D (uTab t v n).f dg).U j x ^ 2 := by
  intro j hj x hx
  change x ∈ Icc 0 377000 at hx
  obtain ⟨k, hk, hxk, e, -⟩ := stp_cell t n (h.t0.trans_le hx.1) (hx.2.trans h.tn.ge)
  obtain ⟨p, q, m, m', i0, i1, h1, h2, h3, h4, h5, h6, h7, m0, m1, hw, v0, hv⟩ := h.win j hj k hk
  have hU : (bFin D (uTab t v n).f dg).U j x = v j k := by change (uTab t v n).f j x = _; rw [uTab_f _ _ _ (by omega), e]
  refine ⟨p, q, m, m', h1, ⟨h3.trans hxk.1, hxk.2.trans h4⟩, fun y hy => ⟨(h.nn (by omega)).trans (h2.trans hy.1), ?_⟩, m0, m1, fun y hy => ?_, hU ▸ v0, hU ▸ hv⟩
  · exact hy.2.trans (h5.trans ((knots_mono h.mono i1 (n + 1) h7 le_rfl).trans h.tn.le))
  · obtain ⟨i, a, b, c⟩ := cell_ofc h6 (h2.trans hy.1) (hy.2.trans h5)
    have := hw i a b
    exact ⟨this.1.trans (Wg_cell (h.nn (by omega)) c), this.2.trans (Wg_cell (h.nn (by omega)) c)⟩
end

/-! ### Cylinders -/

/-- **One family of cylinders on cells.** `kb j`: hull of `|θ^{(j+1)}|` of the base on `[a - G, b + G]`. -/
structure CylCell (E : SlabData) (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) (q1 R Lrel : ℝ) (c : CylData) : Prop where
  G0 : 0 ≤ c.G
  ab : c.a ≤ c.b
  ex : ∃ (kb : ℕ → ℝ) (m s : ℝ) (i0 i1 : ℕ), 0 ≤ c.a - c.G ∧ c.b + c.G ≤ 377000 ∧ t i0 ≤ c.a - c.G ∧ c.b + c.G < t i1 ∧ i0 < i1 ∧ i1 ≤ n + 1 ∧
    (∀ x ∈ Icc (c.a - c.G) (c.b + c.G), ∀ j < 4, |E.th 1 (j + 1) x| ≤ kb j) ∧
    (∀ i, i0 ≤ i → i < i1 → kb 0 + v 1 i ≤ c.k0 ∧ kb 1 + v 2 i ≤ c.k1 ∧ kb 2 + v 3 i ≤ c.k2 ∧ m ^ 2 ≤ wA rW (t (i + 1)) * sg (t i) ^ 4) ∧
    0 < m ∧ 0 ≤ s ∧ kb 3 ^ 2 * (2 * c.G) ≤ s ^ 2 ∧ (s + nF 4 / m) ^ 2 ≤ c.e3
  L0 : 0 < Lrel ∧ R < q1
  sp : c.r0 * (Lrel * (q1 + R)) ≤ 1 ∧ 1 ≤ c.r1 * (Lrel * (q1 - R)) ∧ 0 ≤ c.r0

theorem mem_ball {q q₀ : Fin 3 → ℝ} {R : ℝ} (h : q ∈ Metric.closedBall q₀ R) (i : Fin 3) : |q i - q₀ i| ≤ R := by
  have := (dist_le_pi_dist q q₀ i).trans h
  rwa [Real.dist_eq] at this

section
variable {D : ℕ → SlabData} {t : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {n : ℕ} {q₀ : Fin 3 → ℝ} {R Lrel : ℝ} {c : CylData}

theorem CylCell.hull (h : CylCell (D 180) t v n (q₀ 1) R Lrel c) (hU : UCert t v n) (dg : ℝ → ℝ) : HullCert (bFin D (uTab t v n).f dg) q₀ R Lrel c := by
  obtain ⟨kb, m, s, i0, i1, r0, r1, t0, t1, h01, h1n, hb, hc, -⟩ := h.ex
  have h01' : t 0 ≤ c.a - c.G := hU.t0.trans_le r0
  refine ⟨⟨r0, r1⟩, fun x hx a ha => ?_, fun q hq => ?_⟩
  · obtain ⟨i, hi, hxi, e, hmax⟩ := stp_cell t n (h01'.trans hx.1) (hx.2.trans (r1.trans hU.tn.ge))
    have l1 : i0 ≤ i := hmax i0 (by omega) (t0.trans hx.1)
    have l2 : i < i1 := by
      by_contra hn
      have := knots_mono hU.mono i1 i (not_lt.1 hn) (by omega)
      linarith [hxi.1, hx.2]
    have hj : ∀ j < 3, |a (j + 1)| ≤ kb j + v (j + 1) i := fun j hj => by
      have h1 := ha (j + 1) (by omega)
      have h2 := hb x hx j (by omega)
      have e1 : (bFin D (uTab t v n).f dg).U (j + 1) x = v (j + 1) i := by change (uTab t v n).f (j + 1) x = _; rw [uTab_f _ _ _ (by omega), e]
      have e2 : (bFin D (uTab t v n).f dg).ft (j + 1) x = (D 180).th 1 (j + 1) x := by simp [bFin, baseOf]
      rw [e1, e2] at h1
      have := abs_add_le (a (j + 1) - (D 180).th 1 (j + 1) x) ((D 180).th 1 (j + 1) x)
      rw [sub_add_cancel] at this
      linarith
    obtain ⟨c0, c1, c2, -⟩ := hc i l1 l2
    exact ⟨(hj 0 (by norm_num)).trans c0, (hj 1 (by norm_num)).trans c1, (hj 2 (by norm_num)).trans c2⟩
  · have a := abs_le.1 (mem_ball hq 1)
    obtain ⟨l0, l1⟩ := h.L0
    have p1 : 0 < Lrel * q 1 := mul_pos l0 (by linarith)
    refine ⟨(le_div_iff₀ p1).2 (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) l0.le) h.sp.2.2) h.sp.1), (div_le_iff₀ p1).2 (h.sp.2.1.trans ?_)⟩
    have r1p : 0 ≤ c.r1 := by
      by_contra hn
      have : c.r1 * (Lrel * (q₀ 1 - R)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hn).le (mul_nonneg l0.le (by linarith))
      linarith [h.sp.2.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) l0.le) r1p

theorem CylCell.L2 (h : CylCell (D 180) t v n (q₀ 1) R Lrel c) (hU : UCert t v n) (hD : SlabData.Fixed (D 180) 1) (dg : ℝ → ℝ) :
    0 ≤ c.G ∧ ∀ xc ∈ Icc c.a c.b, Icc (xc - c.G) (xc + c.G) ⊆ Icc 0 (bFin D (uTab t v n).f dg).XB ∧ ∃ m s : ℝ, 0 < m ∧ 0 ≤ s ∧
      (∀ y ∈ Icc (xc - c.G) (xc + c.G), m ^ 2 ≤ Wg rW 4 y) ∧ ∫ x in (xc - c.G)..(xc + c.G), (bFin D (uTab t v n).f dg).ft 4 x ^ 2 ≤ s ^ 2 ∧ (s + nF 4 / m) ^ 2 ≤ c.e3 := by
  obtain ⟨kb, m, s, i0, i1, r0, r1, t0, t1, h01, h1n, hb, hc, m0, s0, hs, he⟩ := h.ex
  refine ⟨h.G0, fun xc hxc => ?_⟩
  have sub : Icc (xc - c.G) (xc + c.G) ⊆ Icc (c.a - c.G) (c.b + c.G) := Icc_subset_Icc (by linarith [hxc.1]) (by linarith [hxc.2])
  have G0 := h.G0
  refine ⟨sub.trans (Icc_subset_Icc r0 r1), m, s, m0, s0, fun y hy => ?_, le_trans ?_ hs, he⟩
  · obtain ⟨i, a, b, hi⟩ := cell_ofc h01 (t0.trans (sub hy).1) ((sub hy).2.trans t1.le)
    exact (hc i a b).2.2.2.trans (Wg_cell (hU.nn (by omega)) hi)
  · have e : ∀ x, (bFin D (uTab t v n).f dg).ft 4 x = (D 180).th 1 4 x := fun x => by simp [bFin, baseOf]
    simp only [e]
    have := cell_sup (g := fun x => (D 180).th 1 4 x ^ 2) (a := xc - c.G) (b := xc + c.G) (V := kb 3 ^ 2) (by linarith)
      (((hD.jet.cont (by norm_num)).pow 2).intervalIntegrable _ _) fun y hy => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y (sub (Ioo_subset_Icc_self hy)) 3 (by norm_num)) 2
    refine this.trans (le_of_eq (by ring))
end

/-! ### End points on the ray -/

/-- Position along the ray in the frame `q`: linear in `g`. -/
theorem rayY_lin (S : Shrinker) {q q₀ : Fin 3 → ℝ} {R d : ℝ} {g g0 : ℂ} (hq : q ∈ Metric.closedBall q₀ R) (h1 : 0 < q 1) (hg : ‖g - g0‖ ≤ d) :
    |S.rayY (zF q g) * q 1 - (conj S.rayDir * (g0 - ((q₀ 0 : ℝ) : ℂ))).re| ≤ d + R := by
  have e : S.rayY (zF q g) * q 1 = (conj S.rayDir * (g - ((q 0 : ℝ) : ℂ))).re := by
    unfold Shrinker.rayY zF
    rw [← mul_div_assoc, Complex.div_ofReal_re, div_mul_cancel₀ _ h1.ne']
  rw [e, ← Complex.sub_re, ← mul_sub, show g - ((q 0 : ℝ) : ℂ) - (g0 - ((q₀ 0 : ℝ) : ℂ)) = (g - g0) - ((q 0 - q₀ 0 : ℝ) : ℂ) by push_cast; ring]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj, S.norm_rayDir, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add hg ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]; exact mem_ball hq 0

/-- Position of the base point along the ray (frame centre, times `L`). -/
def yB (S : Shrinker) (b : Base) (q₀ : Fin 3 → ℝ) (x : ℝ) : ℝ := (conj S.rayDir * (b.gt x - ((q₀ 0 : ℝ) : ℂ))).re

theorem rayY_le (S : Shrinker) {b : Base} {q₀ : Fin 3 → ℝ} {R x Y : ℝ} (hR : R < q₀ 1) (Y0 : 0 ≤ Y) (h : yB S b q₀ x + b.dg x + R ≤ Y * (q₀ 1 - R)) :
    ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt x‖ ≤ b.dg x → S.rayY (zF q g) ≤ Y := by
  intro q hq g hg
  have a := abs_le.1 (mem_ball hq 1)
  have p : 0 < q 1 := by linarith
  have := (abs_le.1 (rayY_lin S hq p hg)).2
  have h2 : Y * (q₀ 1 - R) ≤ Y * q 1 := mul_le_mul_of_nonneg_left (by linarith) Y0
  unfold yB at h
  exact le_of_mul_le_mul_right (by linarith) p

theorem rayY_ge (S : Shrinker) {b : Base} {q₀ : Fin 3 → ℝ} {R x Y : ℝ} (hR : R < q₀ 1) (Y0 : 0 ≤ Y) (h : Y * (q₀ 1 + R) ≤ yB S b q₀ x - b.dg x - R) :
    ∀ q ∈ Metric.closedBall q₀ R, ∀ g : ℂ, ‖g - b.gt x‖ ≤ b.dg x → Y ≤ S.rayY (zF q g) := by
  intro q hq g hg
  have a := abs_le.1 (mem_ball hq 1)
  have p : 0 < q 1 := by linarith
  have := (abs_le.1 (rayY_lin S hq p hg)).1
  have h2 : Y * q 1 ≤ Y * (q₀ 1 + R) := mul_le_mul_of_nonneg_left (by linarith) Y0
  unfold yB at h
  exact le_of_mul_le_mul_right (by linarith) p

/-- **C6 cylinders, on cells.** -/
structure CylD (S : Shrinker) (D : ℕ → SlabData) (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) (q₀ : Fin 3 → ℝ) (R X0 X1 : ℝ) (cK cC cF : CylData) : Prop where
  U : UCert t v n
  hK : CylCell (D 180) t v n (q₀ 1) R 50 cK
  hC : CylCell (D 180) t v n (q₀ 1) R coneFam.Lrel cC
  hF : CylCell (D 180) t v n (q₀ 1) R farFam.Lrel cF
  nK : CylNum 3 cK.k0 cK.k1 cK.k2 cK.e3 cK.G cK.r0 cK.r1 cK.Q cK.κ0 cK.κ1 cK.κ2
  nK4 : cylB cK.k0 cK.G cK.Q cK.κ0 cK.κ1 cK.κ2 4 ≤ 6 / 100
  nC : FamNum coneFam cC.k0 cC.k1 cC.k2 cC.e3 cC.G cC.r0 cC.r1 cC.Q cC.κ0 cC.κ1 cC.κ2
  nFar : FamNum farFam cF.k0 cF.k1 cF.k2 cF.e3 cF.G cF.r0 cF.r1 cF.Q cF.κ0 cF.κ1 cF.κ2
  inX : cK.a ∈ Icc X0 X1 ∧ cC.a ∈ Icc X0 X1 ∧ cF.a ∈ Icc X0 X1
  top : X1 ≤ cK.b ∧ X1 ≤ cC.b
  yK : yB S (bFin D (uTab t v n).f dgF) q₀ cK.a + dgF cK.a + R ≤ 200 * (q₀ 1 - R)
  yC : yB S (bFin D (uTab t v n).f dgF) q₀ cC.a + dgF cC.a + R ≤ coneR0 * (q₀ 1 - R)
  yF : yB S (bFin D (uTab t v n).f dgF) q₀ cF.a + dgF cF.a + R ≤ farR0 * (q₀ 1 - R)

section
variable {S : Shrinker} {D : ℕ → SlabData} {t : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {n : ℕ} {q₀ : Fin 3 → ℝ} {R X0 X1 : ℝ} {cK cC cF : CylData}

theorem CylD.cyl (h : CylD S D t v n q₀ R X0 X1 cK cC cF) : P2T.CylCert S (bFin D (uTab t v n).f dgF) q₀ R X0 X1 cK cC cF where
  hK := h.hK.hull h.U dgF
  hC := h.hC.hull h.U dgF
  hF := h.hF.hull h.U dgF
  nK := h.nK
  nK4 := h.nK4
  nC := h.nC
  nF := h.nFar
  inX := h.inX
  top := h.top
  yK := rayY_le S h.hK.L0.2 (by norm_num) h.yK
  yC := rayY_le S h.hK.L0.2 (by norm_num [coneR0]) h.yC
  yF := rayY_le S h.hK.L0.2 (by norm_num [farR0]) h.yF

theorem CylD.norm (h : CylD S D t v n q₀ R X0 X1 cK cC cF) (hD : SlabData.Fixed (D 180) 1) : NormNumF (bFin D (uTab t v n).f dgF) (Wg rW) nF cK cC cF where
  XB_nn := by change (0 : ℝ) ≤ 377000; norm_num
  n_nn := fun a ha => by interval_cases a <;> norm_num [nF]
  jet := h.U.jet dgF
  L2 := fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact h.hK.L2 h.U hD dgF
    · exact h.hC.L2 h.U hD dgF
    · exact h.hF.L2 h.U hD dgF
end

/-- info: 'CWFlow.Hairclip.P2W3.CylD.cyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CylD.cyl
/-- info: 'CWFlow.Hairclip.P2W3.CylD.norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CylD.norm

end CWFlow.Hairclip.P2W3
