import CWFlow.Hairclip.P2K.Glue

/-!
# P2K: `CoerCert` implies the coercivity of the level-0 energy

`coer_P2`: for every slab `2, …, 180`, every time `s` in it and every `v` with `v(0) = 0`, `v(X) = v′(X) = 0`, `v″` continuous,
`F_w(v) + (1/20)∫ w v″² + (3/50)∫ w v² ≤ 8 g_w(v)²` (statement C2 of `TAKEOVER/P2NEW/FORMS_v3.md`), in the notation of `P2/Energy.lean`,
`P2/Coer.lean`.  `coer_zeta` applies it to `v = ζ u`.
-/

open Set Matrix Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.ThetaL (RTab eIx eIx_comm)
open CWFlow.Hairclip.P2 (Jet)

/-- The reserve `θ₀`: `1/20` on `[0, 35)`, `1/2` beyond. -/
def thW (x : ℝ) : ℝ := if x < 35 then 1 / 20 else 1 / 2

theorem thW_int (X : ℝ) : IntegrableOn thW (Icc 0 X) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  unfold thW
  constructor <;> split_ifs <;> norm_num

theorem logWgt (X : ℝ) : P2.LogWgt X rW phW ph1W :=
  ⟨fun x _ => rW_der x, phW_cont.continuousOn, fun x _ => phW_rd x, ph1W_int X⟩

/-- `sᵀ N s` for the sparse `M` of the outer zone. -/
theorem outer_quad {r ph ph1 : ℝ → ℝ} {k : ℕ → ℝ → ℝ} {c r0 x b1 b2 m g dm dg : ℝ} {th : ℝ → ℝ} {M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M x = !![0, b1, 0, 0; b1, b2, 0, 0; 0, 0, m, 0; 0, 0, 0, g]) (hdM : dM x = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, dm, 0; 0, 0, 0, dg])
    (hth : (1 - th x)⁻¹ = 2) (s : Fin 4 → ℝ) :
    s ⬝ᵥ (P2.Nm r ph ph1 k c r0 th M dM x) *ᵥ s =
      (P2.alA ph k c r0 x - 2 * (b1 + (ph x ^ 2 + ph1 x + k 0 x ^ 2) / 2) ^ 2) * s 0 ^ 2
        + 2 * (b1 * ph x - 2 * (b1 + (ph x ^ 2 + ph1 x + k 0 x ^ 2) / 2) * (b2 + ph x)) * s 0 * s 1
        + (b2 * ph x + 2 * b1 - 2 * (b2 + ph x) ^ 2) * s 1 ^ 2
        + 2 * (-k 0 x + k 3 x * m) * s 0 * s 2 + (dm + ph x * m) * s 2 ^ 2
        + 2 * (r x * (x * k 0 x) * g) * s 0 * s 3 + dg * s 3 ^ 2 := by
  simp only [P2.Nm, P2.Am, P2.Q0m, P2.sgA, hM, hdM, hth]
  simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply,
    transpose_apply, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, empty_val', cons_val_fin_one]
  ring

section

variable {k : ℕ → ℝ → ℝ} {c X β : ℝ} {T : RTab}

theorem Mf_out (T : RTab) (β X : ℝ) {x : ℝ} (hx : 35 ≤ x) :
    Mf T β X x = !![0, bb1, 0, 0; bb1, bb2, 0, 0; 0, 0, -(10 * x / 35), 0; 0, 0, 0, (oD (alOf T β X) β X x)⁻¹] := by
  funext i j
  simp only [Mf, mf, if_neg (not_lt.2 hx)]
  fin_cases i <;> fin_cases j <;> simp [oE, eIx]

theorem dMf_out (T : RTab) (β X : ℝ) {x : ℝ} (hx : 35 ≤ x) :
    dMf T β X x = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -(10 / 35), 0; 0, 0, 0, (alOf T β X * √35 + β * x) / (2 * x * √x) / oD (alOf T β X) β X x ^ 2] := by
  funext i j
  simp only [dMf, mf1, if_neg (not_lt.2 hx)]
  fin_cases i <;> fin_cases j <;> simp [oE1, eIx]

theorem psd_out (h : OutCert k c X T β) (hb : 0 < β) {x : ℝ} (hx : 35 ≤ x) (hX : x ≤ X) (s : Fin 4 → ℝ) :
    0 ≤ s ⬝ᵥ (P2.Nm rW phW ph1W k c (3 / 50) thW (Mf T β X) (dMf T β X) x) *ᵥ s := by
  have x0 : 0 < x := by linarith
  have hD := oD_pos h.al hb hX
  set al := alOf T β X with hal
  set d := oD al β X x with hd
  have d0 : 0 < d := by linarith
  have sx : 0 < √x := sqrt_pos.2 x0
  have N0 : 0 < al * √35 + β * x := add_pos_of_nonneg_of_pos (mul_nonneg h.al (sqrt_nonneg _)) (mul_pos hb x0)
  obtain ⟨z, hz⟩ : ∃ z, z = x⁻¹ := ⟨_, rfl⟩
  have zx : z * x = 1 := by rw [hz]; exact inv_mul_cancel₀ x0.ne'
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z1 : z ≤ 1 / 35 := by rw [hz, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hx
  have p0 : phW x = -(5 / 2 * z) := by rw [phW_ge (by linarith), hz]; ring
  have p1 : ph1W x = 5 / 2 * z ^ 2 := by unfold ph1W; rw [if_neg (by linarith), hz, inv_pow]; ring
  have b1 : |bb1 - 3 / 50| ≤ 1 / 10 ^ 9 := by unfold bb1; rw [abs_le]; constructor <;> norm_num
  have b2 : |bb2 + 1 / 20| ≤ 1 / 10 ^ 9 := by unfold bb2; rw [abs_le]; constructor <;> norm_num
  obtain ⟨u1, u2⟩ := abs_le.1 b1
  obtain ⟨u3, u4⟩ := abs_le.1 b2
  norm_num at u1 u2 u3 u4
  have hQ := h.Q x hx hX
  obtain ⟨S0, S1⟩ := budS z0 z1 (h.k0 x hx hX) rfl
  have eS : (phW x ^ 2 + ph1W x + k 0 x ^ 2) / 2 = (35 / 4 * z ^ 2 + k 0 x ^ 2) / 2 := by rw [p0, p1]; ring
  have eT : (1 - thW x)⁻¹ = 2 := by unfold thW; rw [if_neg (not_lt.2 hx)]; norm_num
  rw [outer_quad (Mf_out T β X hx) (dMf_out T β X hx) eT, eS]
  have D1 := budD z0 z1 (b1 := bb1) (b2 := bb2) (by linarith) (by linarith) (by linarith)
  obtain ⟨B0, B1⟩ := budB z0 z1 (b1 := bb1) (b2 := bb2) (by linarith) (by linarith) (by linarith) (by linarith) S0 S1
  have A1 := budA (k1 := k 1 x) z0 z1 h.hc hQ (h.k02 x hx hX) (b1 := bb1) (by linarith) (by linarith) S0 S1
  have E1 := budE (h.k0 x hx hX) (h.k3 x hx hX)
  refine quad4 (β := 142 / 100000) (ε := 755 / 100000) (γ := 855475 / 10000000) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [p0]; refine lt_of_lt_of_le (by norm_num) (D1.trans_eq (by ring))
  · rw [p0, show -(5 / 2 * z) * -(10 * x / 35) = 5 / 7 * (z * x) by ring, zx]; norm_num
  · positivity
  · rw [p0]
    calc _ = (bb1 * (-(5 / 2 * z)) - 2 * (bb1 + (35 / 4 * z ^ 2 + k 0 x ^ 2) / 2) * (bb2 - 5 / 2 * z)) ^ 2 := by ring
      _ ≤ (1154 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ B0 B1 2
      _ ≤ 142 / 100000 * (9407 / 100000) := by norm_num
      _ ≤ 142 / 100000 * (bb2 * (-(5 / 2 * z)) + 2 * bb1 - 2 * (bb2 - 5 / 2 * z) ^ 2) := mul_le_mul_of_nonneg_left D1 (by norm_num)
      _ = _ := by ring
  · rw [p0, show -(5 / 2 * z) * -(10 * x / 35) = 5 / 7 * (z * x) by ring, zx]
    calc _ = (-k 0 x - 2 / 7 * (x * k 3 x)) ^ 2 := by ring
      _ ≤ _ := E1
      _ = _ := by norm_num
  · have hw := w_outer_le (x := x) (by linarith)
    have hg := h.g x hx hX
    have k2 : 0 ≤ x * k 0 x ^ 2 := by positivity
    have key : rW x ^ 2 * x ^ 2 * √x * (x * k 0 x ^ 2) ≤ 855475 / 20000000 * (al * √35 + β * x) := by
      refine (mul_le_mul_of_nonneg_right hw k2).trans ?_
      linarith
    have e1 : (rW x * (x * k 0 x) * d⁻¹) ^ 2 = rW x ^ 2 * x ^ 2 * √x * (x * k 0 x ^ 2) / (x * √x * d ^ 2) := by field_simp
    have e2 : 855475 / 10000000 * ((al * √35 + β * x) / (2 * x * √x) / d ^ 2) = 855475 / 20000000 * (al * √35 + β * x) / (x * √x * d ^ 2) := by
      field_simp; norm_num
    rw [e1, e2]
    exact div_le_div_of_nonneg_right key (by positivity)
  · refine A1.trans_eq ?_
    unfold P2.alA
    rw [p0]
    linear_combination (5 / 4 * c) * (-zx)

theorem psd_in (h : CellCert k c T) {x : ℝ} (h0 : 0 ≤ x) (hx : x < 35) (s : Fin 4 → ℝ) :
    0 ≤ s ⬝ᵥ (P2.Nm rW phW ph1W k c (3 / 50) thW (Mf T β X) (dMf T β X) x) *ᵥ s := by
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊2 * x⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ) ≤ 2 * x := by rw [hn]; exact Nat.floor_le (by linarith)
  have h2 : 2 * x < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have h3 : n < 70 := by have : (n : ℝ) < 70 := by linarith
                         exact_mod_cast this
  have e1 : Mf T β X x = W4 T n x := by funext i j; simp only [Mf, mf, if_pos hx, W4, ← hn]
  have e2 : dMf T β X x = dW4 T n x := by funext i j; simp only [dMf, mf1, if_pos hx, dW4, ← hn]
  have := h n h3 x (by linarith) (by linarith) s
  simp only [P2.Nm, P2.sgA, e1, e2, thW, if_pos hx] at this ⊢
  exact this

/-- **The Riccati certificate from the finite premise.** -/
theorem ricCert (hT : TabOK T) (hb : 0 < β) (h1 : CellCert k c T) (h2 : OutCert k c X T β) :
    P2.RicCert X rW phW ph1W k c (3 / 50) 8 thW (Mf T β X) (dMf T β X) where
  cont i j := mf_cont hT h2.hX h2.al hb (eIx_lt i j)
  der i j x hx := mf_der h2.al hb _ hx
  sym x _ i j := by simp only [Mf, eIx_comm]
  th_lt x _ := by unfold thW; split_ifs <;> norm_num
  th_int := thW_int X
  psd x hx s := by
    rcases lt_or_ge x 35 with h | h
    · exact psd_in h1 hx.1.le h s
    · exact psd_out h2 hb h hx.2.le s
  tip := by
    have e : Mf T β X 0 1 1 = T.Y 0 2 := by
      have : ⌊2 * (0 : ℝ)⌋₊ = 0 := by simp
      simp only [Mf, mf, if_pos (show (0 : ℝ) < 35 by norm_num), this]
      exact T.w_zero _
    rw [e]; exact hT.tip
  far p q := by
    rw [Mf_out T β X h2.hX.le]
    have hD := oD_pos (X := X) h2.al hb le_rfl
    have h8 : (oD (alOf T β X) β X X)⁻¹ ≤ 8 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hX := h2.hX
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, empty_val', cons_val_fin_one]
    have a := mul_le_mul_of_nonneg_right h8 (sq_nonneg q)
    have b := mul_nonneg (show 0 ≤ 10 * X / 35 by linarith) (sq_nonneg p)
    linarith

end

/-- **Coercivity of the level-0 energy, slabs `2`–`180`.** -/
theorem coer_P2_th {k : ℕ → ℝ → ℕ → ℝ → ℝ} {c X : ℕ → ℝ → ℝ} (hC : CoerCert k c X) {i : ℕ} (h2 : 2 ≤ i) (h180 : i ≤ 180)
    {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) (hk : Jet 3 (X i s) (k i s)) {v : ℕ → ℝ → ℝ} (hv : Jet 2 (X i s) v)
    (v00 : v 0 0 = 0) (vX : v 0 (X i s) = 0) (v1X : v 1 (X i s) = 0) :
    (∫ x in (0 : ℝ)..X i s, P2.Fint (P2.wA rW) (P2.wA1 rW phW) (P2.wA2 rW phW ph1W) (k i s) (c i s) v (P2.Vf (k i s) v) x)
      + (∫ x in (0 : ℝ)..X i s, thW x * (P2.wA rW x * v 2 x ^ 2)) + 3 / 50 * (∫ x in (0 : ℝ)..X i s, P2.wA rW x * v 0 x ^ 2)
      ≤ 8 * P2.gf (P2.wA rW) (k i s) v (X i s) ^ 2 := by
  obtain ⟨p, hp, hi, ha, hb⟩ := pieces_cover h2 h180 hs hs'
  obtain ⟨c1, c2⟩ := hC p hp s ha hb
  obtain ⟨o1, o2⟩ := piece_ok hp
  rw [hi] at c1 c2
  exact P2.coer_of_tables (by linarith [c2.hX]) (logWgt _) hk (ricCert o1 o2 c1 c2) hv v00 vX v1X

/-- **Statement C2 of `FORMS_v3.md`**: constant reserve `1/20`, rate `3/50`, feedback `8`. -/
theorem coer_P2 {k : ℕ → ℝ → ℕ → ℝ → ℝ} {c X : ℕ → ℝ → ℝ} (hC : CoerCert k c X) {i : ℕ} (h2 : 2 ≤ i) (h180 : i ≤ 180)
    {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) (hk : Jet 3 (X i s) (k i s)) {v : ℕ → ℝ → ℝ} (hv : Jet 2 (X i s) v)
    (v00 : v 0 0 = 0) (vX : v 0 (X i s) = 0) (v1X : v 1 (X i s) = 0) :
    (∫ x in (0 : ℝ)..X i s, P2.Fint (P2.wA rW) (P2.wA1 rW phW) (P2.wA2 rW phW ph1W) (k i s) (c i s) v (P2.Vf (k i s) v) x)
      + 1 / 20 * (∫ x in (0 : ℝ)..X i s, P2.wA rW x * v 2 x ^ 2) + 3 / 50 * (∫ x in (0 : ℝ)..X i s, P2.wA rW x * v 0 x ^ 2)
      ≤ 8 * P2.gf (P2.wA rW) (k i s) v (X i s) ^ 2 := by
  have h := coer_P2_th hC h2 h180 hs hs' hk hv v00 vX v1X
  obtain ⟨p, hp, hi, ha, hb⟩ := pieces_cover h2 h180 hs hs'
  have hX : 0 ≤ X i s := by have := (hC p hp s ha hb).2.hX; rw [hi] at this; linarith
  have wc : ContinuousOn (fun x => P2.wA rW x * v 2 x ^ 2) (Icc 0 (X i s)) := ((logWgt _).rc.pow 2).mul ((hv.cont le_rfl).pow 2)
  have : 1 / 20 * (∫ x in (0 : ℝ)..X i s, P2.wA rW x * v 2 x ^ 2) ≤ ∫ x in (0 : ℝ)..X i s, thW x * (P2.wA rW x * v 2 x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hX ((wc.intervalIntegrable_of_Icc hX).const_mul _) ?_ fun x _ => ?_
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hX).2 ((thW_int _).mul_continuousOn wc isCompact_Icc)
    · refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      unfold thW; split_ifs <;> norm_num
  linarith

/-- The same for `v = ζ u`: `ζ` twice continuously differentiable with `ζ(X) = ζ′(X) = 0`, `u(0) = 0`. -/
theorem coer_zeta {k : ℕ → ℝ → ℕ → ℝ → ℝ} {c X : ℕ → ℝ → ℝ} (hC : CoerCert k c X) {i : ℕ} (h2 : 2 ≤ i) (h180 : i ≤ 180)
    {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) (hk : Jet 3 (X i s) (k i s)) {z z1 z2 : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hz : ∀ x ∈ Icc 0 (X i s), HasDerivAt z (z1 x) x) (hz1 : ∀ x ∈ Icc 0 (X i s), HasDerivAt z1 (z2 x) x)
    (hz2 : ContinuousOn z2 (Icc 0 (X i s))) (zX : z (X i s) = 0) (z1X : z1 (X i s) = 0) (hu : Jet 2 (X i s) u) (u0 : u 0 0 = 0) :
    (∫ x in (0 : ℝ)..X i s, P2.Fint (P2.wA rW) (P2.wA1 rW phW) (P2.wA2 rW phW ph1W) (k i s) (c i s) (P2.zjet z z1 z2 u)
        (P2.Vf (k i s) (P2.zjet z z1 z2 u)) x)
      + 1 / 20 * (∫ x in (0 : ℝ)..X i s, P2.wA rW x * P2.zjet z z1 z2 u 2 x ^ 2)
      + 3 / 50 * (∫ x in (0 : ℝ)..X i s, P2.wA rW x * P2.zjet z z1 z2 u 0 x ^ 2)
      ≤ 8 * P2.gf (P2.wA rW) (k i s) (P2.zjet z z1 z2 u) (X i s) ^ 2 :=
  coer_P2 hC h2 h180 hs hs' hk (P2.zjet_jet hz hz1 hz2 hu) (by simp [P2.zjet, u0]) (by simp [P2.zjet, zX]) (by simp [P2.zjet, zX, z1X])

/-- info: 'CWFlow.Hairclip.P2K.coer_P2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coer_P2

/-- info: 'CWFlow.Hairclip.P2K.coer_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coer_zeta

end CWFlow.Hairclip.P2K
