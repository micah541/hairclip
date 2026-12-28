import CWFlow.Hairclip.P2W2.TimeM

/-!
# P2W2 6: `TimeM → Cert0F, Cert4F`

Sums over cells become the integrals of `Cert0F`, `Cert4F`; the values beyond `l` become the values of the base; the damping and the sign clauses follow from the
clauses of the base alone and two rational inequalities of the row.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit P2K P2W P2A
open CWFlow.Hairclip.P2 hiding sg_cont

section
variable {r : Row} {G : Grid} {th thT : ℕ → ℝ → ℝ} {l lT c the theT : ℝ}

theorem cz_c (l : ℝ) : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
theorem tF_c (l : ℝ) : Continuous (tF l) := by have := cz_c l; have := P2.sg_cont; unfold tF; fun_prop

/-- Everything continuous in `(y, U 2 y)` is integrable on a cell. -/
theorem TimeM.ii (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.N) :
    IntervalIntegrable (fun y => φ (y, UE r.J rW th l 2 y)) volume (G.x i) (G.x j) := by
  have lp := h.lpos hr
  refine (UE_ii lp wW_pos rW_cont (fun j hj => hR.jet.cont hj) hφ).mono_set ?_
  rw [uIcc_of_le (h.x_le j hij hj), uIcc_of_le (by positivity)]
  exact Icc_subset_Icc (h.x_nn i (hij.trans hj)) (by rw [← h.xN]; exact h.x_le _ hj le_rfl)

theorem UE_nn (J : Maj) (r : ℝ → ℝ) (a : ℕ) (y : ℝ) : 0 ≤ UE J r th l a y := (Uc_nonneg a y).trans (Uc_le_UE a y)

/-- `∫₀ʸ U₂²` on the cell `j`. -/
theorem TimeM.S2_le (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {j : ℕ} (hj : j < G.N) {y : ℝ} (hy : y ∈ Icc (G.x j) (G.x (j + 1))) :
    ∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2 ≤ G.S2 j := by
  have i := h.ii hr hR (φ := fun q => q.2 ^ 2) (by fun_prop) (Nat.zero_le (j + 1)) hj
  have a : ∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2 ≤ ∫ s in (0 : ℝ)..G.x (j + 1), UE r.J rW th l 2 s ^ 2 := by
    rw [h.x0] at i
    exact intervalIntegral.integral_mono_interval le_rfl ((h.x_nn j hj.le).trans hy.1) hy.2 (Eventually.of_forall fun s => sq_nonneg _) i
  refine a.trans ?_
  have b : CellInt G.x 0 (j + 1) (fun s => UE r.J rW th l 2 s ^ 2) (G.S2 j) := by
    refine ⟨fun i => G.u 2 i ^ 2 * G.h i, fun k _ hk => ?_, le_rfl⟩
    exact cell_sup (h.mono k (by omega)) (h.ii hr hR (φ := fun q => q.2 ^ 2) (by fun_prop) (Nat.le_succ k) (by omega)) fun s hs =>
      pow_le_pow_left₀ (UE_nn _ _ _ _) (h.UE_Ioo hr hR (by norm_num) (by norm_num) (by omega) hs) 2
  have := b.le (Nat.zero_le _) fun k _ hk => h.ii hr hR (φ := fun q => q.2 ^ 2) (by fun_prop) (Nat.le_succ k) (by omega)
  rwa [h.x0] at this

/-- `P2W.Zone0F`. -/
theorem TimeM.zone (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (H : WtCert) (hR : RB th thT l lT the theT) :
    Zone0F r.C (19 / 10 * l) (51 / 50 * l) l rW phW ph1W (cz l) (cz1 l) (cz2 l) (kOf th) (hhOf (wA rW l) r.J.κm (ksE r.J.W th l)) := by
  have l4 := h.l444 hr
  have lp : 0 < l := by linarith
  have L0 : (444 : ℝ) ≤ r.l0 := by exact_mod_cast hr.1.1
  have R1 := hR.rf_eq (m := 1) le_rfl (by norm_num)
  have R2 := hR.rf_eq (m := 2) (by norm_num) (by norm_num)
  have R4 := hR.rf_eq (m := 4) (by norm_num) (by norm_num)
  have c1 := hR.jet.cont (j := 1) (by norm_num)
  have c4 := hR.jet.cont (j := 4) (by norm_num)
  have wc := wa_cont
  have wi : Continuous fun y => (wA rW y)⁻¹ := wc.inv₀ fun y => (wa_pos y).ne'
  have zc := cz_c l
  have w2 : Continuous fun y => wA rW (2 * l - y) := wc.comp (by fun_prop)
  have hs := hr.1
  have hz := hr.2.1
  have P := hr.pos
  have kw0 : (0 : ℝ) ≤ r.kw := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.1
  have dd : ∀ x, |cz1 l x| ≤ r.d1 := fun x => d1_le (l0 := (r.l0 : ℝ)) (by linarith) h.l0 (by have := cst hz.2.2.2; push_cast [qad] at this; exact this)
  have pt : ∀ {x : ℝ}, x ∈ Icc 0 (19 / 10 * l) → ∃ j < G.N, x ∈ Icc (G.x j) (G.x (j + 1)) := fun hx => by
    obtain ⟨j, a, b, -⟩ := h.cell hr hR hx; exact ⟨j, a, b⟩
  have ptz : ∀ {x : ℝ}, x ∈ Icc (51 / 50 * l) (19 / 10 * l) → ∃ j, G.n1 ≤ j ∧ j < G.N ∧ x ∈ Icc (G.x j) (G.x (j + 1)) := fun {x} hx => by
    rcases hx.2.lt_or_eq with h2 | h2
    · obtain ⟨j, a, b, d⟩ := cell_of (x := G.x) (p := G.n1) (q := G.N) (y := x) (by rw [h.xn]; exact hx.1) (by rw [h.xN]; exact h2) h.nN
      exact ⟨j, a, b, d.1, d.2.le⟩
    · have ne : G.n1 ≠ G.N := fun e => by have := h.xn; rw [e, h.xN] at this; linarith
      have lt := lt_of_le_of_ne h.nN ne
      have e : G.N - 1 + 1 = G.N := by omega
      refine ⟨G.N - 1, by omega, by omega, ?_, ?_⟩
      · rw [h2, ← h.xN]; exact h.x_le _ (by omega) le_rfl
      · rw [e, h.xN, h2]
  have hhc : ∀ m ≤ 2, Continuous (hhOf (wA rW l) r.J.κm (ksE r.J.W th l) m) := fun m hm => hh_cont (ksE_cont (hR.jet.cont (by omega)))
  have HH : ∀ m ≤ 2, ∀ B : ℝ, ∑ j ∈ Finset.Ico G.n1 G.N, wA rW (G.x j) * G.hc r l m j ^ 2 * G.h j ≤ B →
      ∫ x in (51 / 50 * l)..(19 / 10 * l), wA rW x * hhOf (wA rW l) r.J.κm (ksE r.J.W th l) m x ^ 2 ≤ B := fun m hm B hB => by
    have gc : Continuous fun x => wA rW x * hhOf (wA rW l) r.J.κm (ksE r.J.W th l) m x ^ 2 := wc.mul ((hhc m hm).pow 2)
    have : CellInt G.x G.n1 G.N (fun x => wA rW x * hhOf (wA rW l) r.J.κm (ksE r.J.W th l) m x ^ 2) B :=
      ⟨_, fun j h1 h2 => cell_sup (h.mono j h2) (gc.intervalIntegrable _ _) fun y hy => by
        obtain ⟨p0, p1⟩ := h.hh hr hR hm h1 h2 ⟨hy.1.le, hy.2.le⟩
        exact mul_le_mul (wa_le (h.x_nn j h2.le) hy.1.le) (pow_le_pow_left₀ p0 p1 2) (sq_nonneg _) (wa_pos _).le, hB⟩
    have := this.le h.nN fun _ _ _ => gc.intervalIntegrable _ _
    rwa [h.xn, h.xN] at this
  have K1 := h.kz; have K2 := h.K3; have K3 := h.K3z; have K4 := h.gk; have K5 := h.kwn; have K6 := h.e1
  obtain ⟨v, v1, v2⟩ := h.e2
  simp only [R1, R4] at K1 K2 K3 K4 K5 K6 v1
  refine
    { com := H.com L0 h.l0 (by have := cst hz.1; push_cast [qa1] at this; exact this) (by have := cst hz.2.1; push_cast [qa3] at this; exact this)
        (by have := cst hz.2.2.1; push_cast [qa4] at this; exact this) fun x hx => ?_
      kz := by have := K1.wl2 h.nN P.kz (by fun_prop); rwa [h.xn, h.xN] at this
      K3 := by have := K2.wl2 (Nat.zero_le _) P.K3 (wi.mul (c4.pow 2)); rwa [h.x0, h.xn] at this
      K3z := by have := K3.wl2 h.nN P.K3z (wi.mul (c4.pow 2)); rwa [h.xn, h.xN] at this
      H0 := HH 0 (by norm_num) _ h.H0
      H1 := HH 1 (by norm_num) _ h.H1
      H2 := HH 2 (by norm_num) _ h.H2
      e1 := by
        have := K6.le h.nN fun _ _ _ => Continuous.intervalIntegrable (Continuous.div (by fun_prop) w2 fun y => (wa_pos _).ne') _ _
        rwa [h.xn, h.xN] at this
      e2 := ?_
      gk := by have := K4.wl2 (Nat.zero_le _) P.gk (by fun_prop); rwa [h.x0, h.xN] at this
      Cx := fun x hx => H.cx l4 hx |>.trans (le_of_eq rfl)
      kw := by have := K5.wl2 (Nat.zero_le _) kw0 (by fun_prop); rwa [h.x0, h.xN] at this
      km := fun x hx => by
        obtain ⟨j, a, b⟩ := pt hx
        have := h.km j a x b; rw [R1] at this; exact this
      q := fun x hx => (q_le hx.1 (dd x)).trans (le_of_eq (by simp only [Row.C, Row.q]; push_cast; ring))
      d1 := fun x _ => dd x
      κ := fun x hx => kap_le hx.1 }
  · obtain ⟨j, a, b, d⟩ := ptz hx
    have := h.Ak j a b x d; rw [R1, R2] at this; exact this
  · have gc : Continuous fun x => |wA rW x * cz l x * (1 - cz l x) * (x * th 1 x)| := by fun_prop
    have fc := gc.mul (hhc 0 (by norm_num))
    have : CellInt G.x G.n1 G.N (fun x => |wA rW x * cz l x * (1 - cz l x) * (x * th 1 x)| * hhOf (wA rW l) r.J.κm (ksE r.J.W th l) 0 x) r.e2 := by
      refine ⟨fun j => G.hc r l 0 j * v j, fun j h1 h2 => ?_, v2⟩
      rcases (h.mono j h2).lt_or_eq with lt | eq
      · have m0 := h.hh hr hR (m := 0) (by norm_num) h1 h2 ⟨le_rfl, lt.le⟩
        exact cell_mul (h.mono j h2) (fc.intervalIntegrable _ _) (gc.intervalIntegrable _ _) (m0.1.trans m0.2) (G := hhOf (wA rW l) r.J.κm (ksE r.J.W th l) 0)
          (fun y _ => le_of_eq (mul_comm _ _)) (fun y hy => (h.hh hr hR (by norm_num) h1 h2 ⟨hy.1.le, hy.2.le⟩).2) (fun y => abs_nonneg _) (v1 j h1 h2)
      · have m0 := h.hh hr hR (m := 0) (by norm_num) h1 h2 ⟨le_rfl, eq.le⟩
        have a0 := v1 j h1 h2
        rw [← eq, intervalIntegral.integral_same] at a0
        rw [← eq, intervalIntegral.integral_same]
        exact mul_nonneg (m0.1.trans m0.2) a0
    have := this.le h.nN fun _ _ _ => fc.intervalIntegrable _ _
    rwa [h.xn, h.xN] at this

theorem TimeM.Hsum (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (hR : RB th thT l lT the theT) {x : ℝ} (hx : x ∈ Icc (51 / 50 * l) (19 / 10 * l)) :
    Qf (kOf th) x + x * (lT - c * l + Qf (kOf th) l) / l - x * Qf (kOf th) l / l ≤ -(1 / 100) := by
  have lp := h.lpos hr
  have b := h.br (2 * l - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hR.Q_ref x]
  refine le_trans (le_of_eq ?_) b
  unfold DD; field_simp; ring

/-- `P2W.Cert0F`. -/
theorem TimeM.cert0 (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (H : WtCert) (hR : RB th thT l lT the theT) :
    Cert0F r.C r.J th thT l lT c (1 / 100) (1 / r.t) := by
  have l4 := h.l444 hr
  have lp : 0 < l := by linarith
  have L0 : (444 : ℝ) ≤ r.l0 := by exact_mod_cast hr.1.1
  have hs := hr.1
  have t0 : (0 : ℝ) < r.t := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have s10 : (0 : ℝ) ≤ r.s1 := Rat.cast_nonneg.2 (Row.s1_nn hr)
  have s20 : (0 : ℝ) ≤ r.s2 := Rat.cast_nonneg.2 (Row.s2_nn hr)
  have f0 : (0 : ℝ) ≤ r.f := by exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have R1 := hR.rf_eq (m := 1) le_rfl (by norm_num)
  have R2 := hR.rf_eq (m := 2) (by norm_num) (by norm_num)
  have c1 := hR.jet.cont (j := 1) (by norm_num)
  have c2 := hR.jet.cont (j := 2) (by norm_num)
  have wc := wa_cont
  have pc := phW_cont
  have Sc : Continuous fun x => ∫ y in (0 : ℝ)..x, rhoOf th thT c y := intervalIntegral.continuous_primitive (fun a b => (hR.rho_cont c).intervalIntegrable a b) 0
  have E := hR.Sr_eq (c := c)
  have S1 := h.s1; have S2 := h.s2
  simp only [E] at S1 S2
  obtain ⟨v, v1, -, v2⟩ := h.rm
  obtain ⟨w, w1, w2⟩ := h.f
  simp only [R1, R2] at v1 w1
  have wl : wA rW l ≤ 8 / 10 ^ 8 := by
    refine le_sq' ?_ (by norm_num)
    refine le_of_mul_le_mul_right ?_ (pow_pos lp 5)
    rw [EW_eq (by linarith)]
    refine EW_hi.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l4 5) (by norm_num)))
  refine
    { zone := h.zone hr H hR
      lam := { t0 := by norm_num, p0 := by positivity, L0 := ?_, L1 := ?_, δ := ?_ }
      s1 := by have := S1.wl2 (Nat.zero_le _) s10 (wc.mul (Sc.pow 2)); rwa [h.x0, h.xN] at this
      s2 := by have := S2.wl2 (Nat.zero_le _) s20 (wc.mul ((pc.mul Sc).pow 2)); rwa [h.x0, h.xN] at this
      hD := fun x hx => by linarith [h.Hsum hr hR hx]
      Nb := le_rfl
      m := fun x hx => by
        obtain ⟨j, a, -, b⟩ := h.cell hr hR hx
        exact (b 1 le_rfl (by norm_num)).trans (h.m j a)
      rm := ?_
      f := ?_ }
  · show (1 + 1 / 100) * (2 / l + 1 / (1 / (r.t : ℝ))) ≤ ((r.L0 : ℚ) : ℝ)
    rw [one_div_one_div]; unfold Row.L0; push_cast
    have : 2 / l ≤ 2 / (r.l0 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by linarith) h.l0
    linarith
  · show (1 + 1 / 100) * (1 / (r.t : ℝ)) ≤ ((r.L1 : ℚ) : ℝ)
    unfold Row.L1; push_cast; exact le_of_eq (by ring)
  · show (1 + 1 / (1 / 100)) * (wA rW l * (1000 * (qde : ℝ)) ^ 2) ≤ ((qdl : ℚ) : ℝ)
    unfold qdl; push_cast
    have := mul_le_mul_of_nonneg_right wl (sq_nonneg (1000 * (qde : ℝ)))
    norm_num at this ⊢; linarith
  · have ii := fun {i j : ℕ} (a : i ≤ j) (b : j ≤ G.N) => h.ii hr hR (φ := fun q => 2 * |th 2 q.1| * q.2 + q.2 ^ 2) (by fun_prop) a b
    have : CellInt G.x 0 G.N (fun y => 2 * |th 2 y| * UE r.J rW th l 2 y + UE r.J rW th l 2 y ^ 2) r.rm :=
      ⟨fun j => v j * G.h j, fun j _ hj => cell_sup (h.mono j hj) (ii (Nat.le_succ j) hj) fun y hy => by
        refine le_trans ?_ (v1 j hj y ⟨hy.1.le, hy.2.le⟩)
        have u := h.UE_Ioo hr hR (a := 2) (by norm_num) (by norm_num) hj hy
        have u0 := UE_nn (th := th) (l := l) r.J rW 2 y
        gcongr, v2⟩
    have := this.le (Nat.zero_le _) fun j _ hj => ii (Nat.le_succ j) hj
    rwa [h.x0, h.xN] at this
  · refine wl2_le_of_sq_le f0 ?_
    have u2 := h.ii hr hR (φ := fun q => q.2 ^ 2) (by fun_prop) (Nat.zero_le G.N) le_rfl
    have x0N : G.x 0 ≤ G.x G.N := h.x_le _ (Nat.zero_le _) le_rfl
    have pc : ContinuousOn (fun y => ∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2) (Icc (G.x 0) (G.x G.N)) := by
      have := intervalIntegral.continuousOn_primitive_interval (a := G.x 0) (b := G.x G.N) (μ := volume) (f := fun s => UE r.J rW th l 2 s ^ 2)
        (by rw [uIcc_of_le x0N]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le x0N).1 u2)
      rw [uIcc_of_le x0N] at this
      rwa [h.x0] at this ⊢
    have gc : ContinuousOn (fun y => wA rW y * (th 1 y * ∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2) ^ 2) (Icc (G.x 0) (G.x G.N)) := wc.continuousOn.mul ((c1.continuousOn.mul pc).pow 2)
    have ii : ∀ j, j < G.N → IntervalIntegrable (fun y => wA rW y * (th 1 y * ∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2) ^ 2) volume (G.x j) (G.x (j + 1)) := fun j hj =>
      (gc.mono (Icc_subset_Icc (h.x_le j (Nat.zero_le _) hj.le) (h.x_le _ hj le_rfl))).intervalIntegrable_of_Icc (h.mono j hj)
    have : CellInt G.x 0 G.N (fun y => wA rW y * (th 1 y * ∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2) ^ 2) ((r.f : ℝ) ^ 2) := by
      refine ⟨fun j => G.S2 j ^ 2 * w j, fun j _ hj => ?_, w2⟩
      have fc : Continuous fun y => wA rW y * th 1 y ^ 2 := by fun_prop
      refine cell_mul (h.mono j hj) (ii j hj) (fc.intervalIntegrable _ _) (sq_nonneg _) (G := fun y => (∫ s in (0 : ℝ)..y, UE r.J rW th l 2 s ^ 2) ^ 2)
        (fun y _ => le_of_eq (by ring)) (fun y hy => ?_) (fun y => mul_nonneg (wa_pos y).le (sq_nonneg _)) (w1 j hj)
      have y0 : 0 ≤ y := (h.x_nn j hj.le).trans hy.1.le
      exact pow_le_pow_left₀ (intervalIntegral.integral_nonneg y0 fun s _ => sq_nonneg _) (h.S2_le hr hR hj ⟨hy.1.le, hy.2.le⟩) 2
    have := this.le (Nat.zero_le _) fun j _ hj => ii j hj
    rwa [h.x0, h.xN] at this

/-- The factor of the drift in the damping. -/
theorem G_abs {x : ℝ} (hx : 0 ≤ x) : |phW x * sg x + 4 * (x / 32)| ≤ 121 / 100 * sg x ∧ x * |phW x * sg x + 4 * (x / 32)| ≤ 20 * sg x ∧ (16 ≤ x → 0 ≤ phW x * sg x + 4 * (x / 32)) := by
  have s0 := sg_pos x
  have hq : x / 8 ≤ 1 / 2 * sg x := by unfold sg; nlinarith [sq_nonneg (x / 8 - 1)]
  have a1 : |phW x * sg x + 4 * (x / 32)| ≤ 12 / 10 * sg x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos s0, abs_of_nonneg (show 0 ≤ 4 * (x / 32) by positivity)]
    have := mul_le_mul_of_nonneg_right (phW_abs hx) s0.le
    linarith
  have a3 : 16 ≤ x → 0 ≤ phW x * sg x + 4 * (x / 32) := fun h => by
    rw [phW_ge h]
    have x0 : 0 < x := by linarith
    have : -(5 / 2 / x) * sg x + 4 * (x / 32) = (11 / 128 * x ^ 2 - 5 / 2) / x := by unfold sg; field_simp; ring
    rw [this]; exact div_nonneg (by nlinarith) x0.le
  refine ⟨a1.trans (by linarith), ?_, a3⟩
  rcases le_total x 16 with h | h
  · calc x * |phW x * sg x + 4 * (x / 32)| ≤ 16 * (12 / 10 * sg x) := mul_le_mul h a1 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · rw [abs_of_nonneg (a3 h)]
    have p0 := mul_nonpos_of_nonpos_of_nonneg (phW_nonpos hx) s0.le
    have : x * (phW x * sg x + 4 * (x / 32)) ≤ x * (x / 8) := mul_le_mul_of_nonneg_left (by linarith) hx
    refine this.trans ?_
    unfold sg; nlinarith

/-- `P2W.Cert4F`. -/
theorem TimeM.cert4 (h : TimeM r G th thT l lT c the theT) (hr : r.OK) (H : WtCert) (hR : RB th thT l lT the theT) :
    Cert4F r.C r.Q r.J rW phW ph1W th thT l lT c := by
  have l4 := h.l444 hr
  have lp : 0 < l := by linarith
  have PQ := hr.posQ
  have P := hr.pos
  obtain ⟨-, -, -, -, da, cu⟩ := hr.2.2.2.2
  have da' := cst da; have cu' := cst cu
  push_cast at da' cu'
  have R1 := hR.rf_eq (m := 1) le_rfl (by norm_num)
  have R2 := hR.rf_eq (m := 2) (by norm_num) (by norm_num)
  have R3 := hR.rf_eq (m := 3) (by norm_num) (by norm_num)
  have R4 := hR.rf_eq (m := 4) (by norm_num) (by norm_num)
  have R5 := hR.rf_eq (m := 5) (by norm_num) (by norm_num)
  have c2 := hR.jet.cont (j := 2) (by norm_num)
  have c3 := hR.jet.cont (j := 3) (by norm_num)
  have c4 := hR.jet.cont (j := 4) (by norm_num)
  have c5 := hR.jet.cont (j := 5) (by norm_num)
  have wc := wa_cont
  have tc := tF_c l
  have j20 : (0 : ℝ) ≤ r.j2 := Rat.cast_nonneg.2 (Row.j2_nn hr)
  have j10 : (0 : ℝ) ≤ r.j1 := Rat.cast_nonneg.2 (Row.j1_nn hr)
  have K1 := h.kk2; have K2 := h.gx; have K3 := h.R2; have K4 := h.j1
  simp only [R2, R3, R4, R5] at K1 K2 K4
  have gm0 : (0 : ℝ) ≤ r.Gm := by
    unfold Row.Gm; push_cast
    have : (0 : ℝ) ≤ r.gk := P.gk
    have : (0 : ℝ) ≤ qA0 := by norm_num [qA0]
    positivity
  have rm0 : (0 : ℝ) ≤ r.rm := P.rm
  refine
    { wt := H.wt4 l4 (by norm_num [Row.Q]) (by norm_num [Row.Q]) (by norm_num [Row.Q]) (by norm_num [Row.Q]) (by norm_num [Row.Q])
      kk2 := by have := K1.wl2 (Nat.zero_le _) PQ.kk2 (by fun_prop); rwa [h.x0, h.xN] at this
      gx := by have := K2.wl2 (Nat.zero_le _) PQ.gx (by fun_prop); rwa [h.x0, h.xN] at this
      R2 := ?_
      Gm := le_of_eq (by simp only [Row.C, Row.J, Row.Gm]; push_cast; ring)
      g4 := fun x hx => ?_
      g3 := fun x hx => ?_
      g2 := fun x hx => ?_
      g1 := fun x hx => ?_
      a2 := fun x hx => ?_
      q1 := by
        have := K4.wl2 (Nat.zero_le _) j10 (wc.mul (((c2.const_mul 2).div wc fun y => (wa_pos y).ne').pow 2))
        rw [h.x0, h.xN] at this; exact this
      q2 := ?_
      q0 := j20
      qJ := le_of_eq (by simp only [Row.Q, Row.J])
      damp := fun x hx => ?_
      cut := fun x hx => ?_ }
  · refine wl2_le_of_sq_le PQ.R2 ?_
    have gc : Continuous fun y => wA rW y * (tF l y ^ 4) ^ 2 := by fun_prop
    have ae : ∀ a b : ℝ, ∫ y in a..b, wA rW y * (tF l y ^ 4) ^ 2 * r2 th thT l lT c y ^ 2 = ∫ y in a..b, wA rW y * (tF l y ^ 4) ^ 2 * rho2Of th thT c y ^ 2 := fun a b =>
      intervalIntegral.integral_congr_ae (by filter_upwards [hR.r2_eq (c := c)] with y hy _; rw [hy])
    have : CellInt G.x 0 G.N (fun y => wA rW y * (tF l y ^ 4) ^ 2 * rho2Of th thT c y ^ 2) ((r.R2 : ℝ) ^ 2) := by
      obtain ⟨v, v1, v2⟩ := K3
      exact ⟨v, fun j a b => by rw [← ae]; exact v1 j a b, v2⟩
    have := this.le (Nat.zero_le _) fun _ _ _ => hR.rho2_ii c gc _ _
    rw [h.x0, h.xN] at this
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun y _ => ?_)) this
    show wA rW y * (tF l y ^ 4 * rho2Of th thT c y) ^ 2 = _
    ring
  · obtain ⟨j, a, b, u⟩ := h.cell hr hR hx
    have e := h.g4 j a x b; rw [R1] at e
    refine le_trans ?_ e
    have s0 := (sg_pos x).le
    have u1 := u 1 le_rfl (by norm_num); have n1 := UE_nn (th := th) (l := l) r.J rW 1 x; have U1 := h.u0 1 j
    gcongr
  · obtain ⟨j, a, b, u⟩ := h.cell hr hR hx
    have e := h.g3 j a x b; rw [R1, R2] at e
    refine le_trans ?_ e
    have s0 := (sg_pos x).le
    have u1 := u 1 le_rfl (by norm_num); have n1 := UE_nn (th := th) (l := l) r.J rW 1 x; have U1 := h.u0 1 j
    have u2 := u 2 (by norm_num) (by norm_num); have n2 := UE_nn (th := th) (l := l) r.J rW 2 x; have U2 := h.u0 2 j
    gcongr
  · obtain ⟨j, a, b, u⟩ := h.cell hr hR hx
    have e := h.g2 j a x b; rw [R1, R2, R3] at e
    refine le_trans ?_ e
    have u1 := u 1 le_rfl (by norm_num); have n1 := UE_nn (th := th) (l := l) r.J rW 1 x; have U1 := h.u0 1 j
    have u2 := u 2 (by norm_num) (by norm_num); have n2 := UE_nn (th := th) (l := l) r.J rW 2 x; have U2 := h.u0 2 j
    gcongr
  · obtain ⟨j, a, b, u⟩ := h.cell hr hR hx
    have e := h.g1 j a x b; rw [R1, R2, R3, R4] at e
    refine le_trans ?_ e
    have u1 := u 1 le_rfl (by norm_num); have n1 := UE_nn (th := th) (l := l) r.J rW 1 x; have U1 := h.u0 1 j
    have u2 := u 2 (by norm_num) (by norm_num); have n2 := UE_nn (th := th) (l := l) r.J rW 2 x; have U2 := h.u0 2 j
    have u3 := u 3 (by norm_num) (by norm_num); have n3 := UE_nn (th := th) (l := l) r.J rW 3 x; have U3 := h.u0 3 j
    gcongr
  · obtain ⟨j, a, b, u⟩ := h.cell hr hR hx
    have e := h.a2 j a x b; rw [R2, R3] at e
    refine le_trans ?_ e
    have u2 := u 2 (by norm_num) (by norm_num); have n2 := UE_nn (th := th) (l := l) r.J rW 2 x; have U2 := h.u0 2 j
    have u3 := u 3 (by norm_num) (by norm_num); have n3 := UE_nn (th := th) (l := l) r.J rW 3 x; have U3 := h.u0 3 j
    gcongr
  · have ii := fun {i j : ℕ} (a : i ≤ j) (b : j ≤ G.N) => h.ii hr hR (φ := fun q => q.2 ^ 2 / wA rW q.1)
      ((continuous_snd.pow 2).div (wc.comp continuous_fst) fun q => (wa_pos q.1).ne') a b
    have : CellInt G.x 0 G.N (fun y => UE r.J rW th l 2 y ^ 2 / wA rW y) ((r.j2 : ℝ) ^ 2) :=
      ⟨fun j => G.u 2 j ^ 2 / wA rW (G.x (j + 1)) * G.h j, fun j _ hj => cell_sup (h.mono j hj) (ii (Nat.le_succ j) hj) fun y hy => by
        have u := h.UE_Ioo hr hR (a := 2) (by norm_num) (by norm_num) hj hy
        have u0 := UE_nn (th := th) (l := l) r.J rW 2 y
        exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ u0 u 2) (wa_pos _) (wa_le ((h.x_nn j hj.le).trans hy.1.le) hy.2.le), h.j2⟩
    have := this.le (Nat.zero_le _) fun j _ hj => ii (Nat.le_succ j) hj
    rw [h.x0, h.xN] at this; exact this
  · show 7 / 2 * (th 2 x ^ 2 + 2 * |th 2 x| * UE r.J rW th l 2 x + UE r.J rW th l 2 x ^ 2 - c + r.Gm) * sg x ^ 2
      - 1 / 2 * (Qf (kOf th) x - c * x) * (phW x * sg x + 4 * (x / 32)) * sg x + 1 / 2 * ((r.rm : ℝ) + r.Gm * x) * |phW x * sg x + 4 * (x / 32)| * sg x
        ≤ -(17 / 100) * sg x ^ 2 + 9 / 20
    obtain ⟨j, a, b, u⟩ := h.cell hr hR hx
    obtain ⟨v, v1, v3, -⟩ := h.rm
    have s0 := (sg_pos x).le
    have X : 2 * |th 2 x| * UE r.J rW th l 2 x + UE r.J rW th l 2 x ^ 2 ≤ r.dX := by
      have e := (v1 j a x b).trans (v3 j a); rw [R2] at e
      refine le_trans ?_ e
      have u2 := u 2 (by norm_num) (by norm_num); have n2 := UE_nn (th := th) (l := l) r.J rW 2 x; have U2 := h.u0 2 j
      gcongr
    obtain ⟨g1, g2, g3⟩ := G_abs hx.1
    have base : 7 / 2 * (th 2 x ^ 2 - c) * sg x ^ 2 - 1 / 2 * (Qf (kOf th) x - c * x) * (phW x * sg x + 4 * (x / 32)) * sg x ≤ -(9 / 50) * sg x ^ 2 + 9 / 20 := by
      rcases le_total x 16 with h' | h'
      · exact h.dI x ⟨hx.1, h'⟩
      · have e := h.dO x ⟨h', hx.2⟩; rw [R2] at e
        have q0 : 0 ≤ Qf (kOf th) x := intervalIntegral.integral_nonneg hx.1 fun s _ => sq_nonneg _
        have := mul_nonneg (mul_nonneg q0 (g3 h')) s0
        nlinarith
    have e1 : 7 / 2 * (2 * |th 2 x| * UE r.J rW th l 2 x + UE r.J rW th l 2 x ^ 2 + r.Gm) * sg x ^ 2 ≤ 7 / 2 * ((r.dX : ℝ) + r.Gm) * sg x ^ 2 := by gcongr
    have e2 : 1 / 2 * ((r.rm : ℝ) + r.Gm * x) * |phW x * sg x + 4 * (x / 32)| * sg x ≤ 1 / 2 * (121 / 100 * r.rm + 20 * r.Gm) * sg x ^ 2 := by
      have f1 := mul_le_mul_of_nonneg_left g1 rm0
      have f2 := mul_le_mul_of_nonneg_left g2 gm0
      have := mul_le_mul_of_nonneg_right (add_le_add f1 f2) s0
      nlinarith
    have e3 := mul_le_mul_of_nonneg_right da' (sq_nonneg (sg x))
    nlinarith
  · show Qf (kOf th) x - c * x + ((r.rm : ℝ) + r.Gm * x) + x * lT / l ≤ 0
    have a := h.Hsum hr hR hx
    have e : Qf (kOf th) x + x * (lT - c * l + Qf (kOf th) l) / l - x * Qf (kOf th) l / l = Qf (kOf th) x - c * x + x * lT / l := by field_simp; ring
    rw [e] at a
    have x1 : x ≤ 19 / 10 * (r.l1 : ℝ) := hx.2.trans (by linarith [h.l1])
    have := mul_le_mul_of_nonneg_left x1 gm0
    linarith
end

/-- info: 'CWFlow.Hairclip.P2W2.TimeM.sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TimeM.sup
/-- info: 'CWFlow.Hairclip.P2W2.TimeM.cert0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TimeM.cert0
/-- info: 'CWFlow.Hairclip.P2W2.TimeM.cert4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms TimeM.cert4

end CWFlow.Hairclip.P2W2
