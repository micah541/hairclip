import CWFlow.Hairclip.P2.FourPt
import CWFlow.Hairclip.P2.Arith4

/-!
# P2, level 4 on a slab (unit P2L1, KC7): `(N₄²)′ ≤ -α N₄² + C (N₀² + B²) + 2Φ`

`N₄² = ∫ w σ⁴ ζ⁸ (u⁗)²`, `σ = 1 + x²/64`, `t = √σ ζ`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

def sg (x : ℝ) : ℝ := 1 + x ^ 2 / 64
theorem sg_pos (x : ℝ) : 0 < sg x := by unfold sg; positivity
theorem sg_der (x : ℝ) : HasDerivAt sg (x / 32) x :=
  (((hasDerivAt_pow 2 x).div_const 64).const_add 1).congr_deriv (by push_cast; ring)
theorem sg_cont : Continuous sg := by unfold sg; fun_prop

/-- `t = √σ ζ`. -/
def tF (l x : ℝ) : ℝ := √(sg x) * cz l x
/-- `ω = w σ⁴ ζ⁸` and its derivatives. -/
def om (r : ℝ → ℝ) (l x : ℝ) : ℝ := wA r x * (sg x ^ 4 * cz l x ^ 8)
def om1 (r ph : ℝ → ℝ) (l x : ℝ) : ℝ :=
  wA r x * sg x ^ 3 * cz l x ^ 7 * ((ph x * sg x + 4 * (x / 32)) * cz l x + 8 * sg x * cz1 l x)
def om2p (ph ph1 : ℝ → ℝ) (l x : ℝ) : ℝ :=
  (ph1 x + ph x ^ 2) * sg x ^ 2 * cz l x ^ 2 + 2 * ph x * sg x * cz l x * (4 * (x / 32) * cz l x + 8 * sg x * cz1 l x)
    + (12 * (x / 32) ^ 2 + 4 * sg x * (1 / 32)) * cz l x ^ 2 + 64 * sg x * (x / 32) * cz l x * cz1 l x + 56 * sg x ^ 2 * cz1 l x ^ 2
    + 8 * sg x ^ 2 * cz l x * cz2 l x
def om2 (r ph ph1 : ℝ → ℝ) (l x : ℝ) : ℝ := wA r x * sg x ^ 2 * cz l x ^ 6 * om2p ph ph1 l x

/-- `N₄²`. -/
def E4 (r : ℝ → ℝ) (l : ℝ) (u : ℕ → ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..(19 / 10 * l), om r l x * u 4 x ^ 2

/-- Bounds of the logarithmic derivatives (weight and cut-off only; denominators multiplied out). -/
structure Wt4 (C : C4) (ph ph1 : ℝ → ℝ) (l : ℝ) : Prop where
  p1 : ∀ x ∈ Icc 0 (19 / 10 * l), |(ph x * sg x + 4 * (x / 32)) * cz l x + 8 * sg x * cz1 l x| ≤ C.p1 * √(sg x)
  p2 : ∀ x ∈ Icc 0 (19 / 10 * l), |om2p ph ph1 l x| ≤ C.p2 * sg x
  s3 : ∀ x ∈ Icc 0 (19 / 10 * l), |(ph x * sg x + 1 * (x / 32)) * cz l x + 2 * sg x * cz1 l x| ≤ C.s3 * √(sg x)
  s4 : ∀ x ∈ Icc 0 (19 / 10 * l), |(ph x * sg x + 2 * (x / 32)) * cz l x + 4 * sg x * cz1 l x| ≤ C.s4 * √(sg x)
  s5 : ∀ x ∈ Icc 0 (19 / 10 * l), |(ph x * sg x + 3 * (x / 32)) * cz l x + 6 * sg x * cz1 l x| ≤ C.s5 * √(sg x)

section
variable {r ph ph1 : ℝ → ℝ} {l X : ℝ}

theorem sq_sg (x : ℝ) : √(sg x) ^ 2 = sg x := Real.sq_sqrt (sg_pos x).le
theorem tF_cont (l : ℝ) : Continuous (tF l) := by
  have := zP_cont; have := sg_cont; unfold tF cz; fun_prop
theorem tF_nonneg (l x : ℝ) : 0 ≤ tF l x := mul_nonneg (Real.sqrt_nonneg _) (cz_nonneg l x)

theorem om_der (hw : LogWgt X r ph ph1) {x : ℝ} (hx : x ∈ Icc 0 X) : HasDerivAt (om r l) (om1 r ph l x) x := by
  refine ((hw.wgt.der1 x hx).mul (((sg_der x).pow 4).mul ((cz_der l x).pow 8))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, om1, wA, wA1]; push_cast; ring

theorem om1_der (hw : LogWgt X r ph ph1) {x : ℝ} (hx : x ∈ Ioo 0 X) : HasDerivWithinAt (om1 r ph l) (om2 r ph ph1 l x) (Ioi x) x := by
  have w := ((hw.wgt.der1 x (Ioo_subset_Icc_self hx)).hasDerivWithinAt (s := Ioi x))
  have p := hw.der2 x hx
  have s := (sg_der x).hasDerivWithinAt (s := Ioi x)
  have z := (cz_der l x).hasDerivWithinAt (s := Ioi x)
  have z1 := (cz1_der l x).hasDerivWithinAt (s := Ioi x)
  have i := (((hasDerivAt_id x).div_const 32).const_mul 4).hasDerivWithinAt (s := Ioi x)
  refine (((w.mul (s.pow 3)).mul (z.pow 7)).mul ((((p.mul s).add i).mul z).add ((s.const_mul 8).mul z1))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, id, om2, om2p, wA, wA1]; push_cast; ring

/-- The weights of the chain. -/
def Pw (r : ℝ → ℝ) (l : ℝ) (m : ℕ) (x : ℝ) : ℝ := wA r x * (sg x ^ (m + 1) * cz l x ^ (2 * m + 2))
def Pw1 (r ph : ℝ → ℝ) (l : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  wA r x * (sg x ^ m * cz l x ^ (2 * m + 1)) * ((ph x * sg x + (m + 1) * (x / 32)) * cz l x + (2 * m + 2) * sg x * cz1 l x)

theorem Pw_der (hw : LogWgt X r ph ph1) (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 X) : HasDerivAt (Pw r l m) (Pw1 r ph l m x) x := by
  refine ((hw.wgt.der1 x hx).mul (((sg_der x).pow (m + 1)).mul ((cz_der l x).pow (2 * m + 2)))).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, Pw1, wA, wA1, Nat.add_sub_cancel, show 2 * m + 2 - 1 = 2 * m + 1 from rfl]; push_cast; ring

theorem tF_even (l x : ℝ) (m : ℕ) : tF l x ^ (2 * (m + 1)) = sg x ^ (m + 1) * cz l x ^ (2 * m + 2) := by
  unfold tF; rw [mul_pow, pow_mul, sq_sg]; ring_nf
theorem tF_odd (l x : ℝ) (m : ℕ) : tF l x ^ (2 * m + 1) = √(sg x) * (sg x ^ m * cz l x ^ (2 * m + 1)) := by
  unfold tF; rw [mul_pow, pow_succ, pow_mul, sq_sg]; ring

/-- `W4` for these weights. -/
theorem w4_of {C : C4} (hC : C.Pos) (hw : LogWgt (19 / 10 * l) r ph ph1) (h : Wt4 C ph ph1 l) :
    W4 (19 / 10 * l) (wA r) (tF l) (om r l) (om1 r ph l) (om2 r ph ph1 l) C.p1 C.p2 where
  wc := hw.wgt.cont
  wn x _ := sq_nonneg _
  tc := (tF_cont l).continuousOn
  tn x _ := tF_nonneg l x
  eω x _ := by rw [show 8 = 2 * (3 + 1) from rfl, tF_even]; rfl
  b1 x hx := by
    have a : 0 ≤ wA r x * sg x ^ 3 * cz l x ^ 7 := mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sg_pos x).le _)) (pow_nonneg (cz_nonneg l x) _)
    rw [show 7 = 2 * 3 + 1 from rfl, tF_odd]
    unfold om1
    rw [abs_mul, abs_of_nonneg a]
    exact (mul_le_mul_of_nonneg_left (h.p1 x hx) a).trans (le_of_eq (by ring))
  b2 x hx := by
    have a : 0 ≤ wA r x * sg x ^ 2 * cz l x ^ 6 := mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sg_pos x).le _)) (pow_nonneg (cz_nonneg l x) _)
    rw [show 6 = 2 * (2 + 1) from rfl, tF_even]
    unfold om2
    rw [abs_mul, abs_of_nonneg a]
    exact (mul_le_mul_of_nonneg_left (h.p2 x hx) a).trans (le_of_eq (by ring))
  p1n := hC.p1
  p2n := hC.p2

theorem pw_bd {m : ℕ} {s : ℝ} (x : ℝ) (h : |(ph x * sg x + (m + 1) * (x / 32)) * cz l x + (2 * m + 2) * sg x * cz1 l x| ≤ s * √(sg x)) :
    |Pw1 r ph l m x| ≤ s * (wA r x * tF l x ^ (2 * m + 1)) := by
  have a : 0 ≤ wA r x * (sg x ^ m * cz l x ^ (2 * m + 1)) := mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (sg_pos x).le _) (pow_nonneg (cz_nonneg l x) _))
  rw [tF_odd]
  unfold Pw1
  rw [abs_mul, abs_of_nonneg a]
  exact (mul_le_mul_of_nonneg_left h a).trans (le_of_eq (by ring))
end

/-- Certificates and sizes at one time, level 4. `X = 1.9 l`. -/
structure At4 (C : C4) (r ph ph1 : ℝ → ℝ) (θ th thT : ℕ → ℝ → ℝ) (l lT cb cf : ℝ) : Prop where
  wt : Wt4 C ph ph1 l
  sz : Sz4 (19 / 10 * l) (tF l) θ th C.g1 C.g2 C.g3 C.g4 C.a2
  qJ : wl2 (wA r) 0 (19 / 10 * l) (fun x => (θ 2 x + th 2 x) / wA r x) ≤ C.qJ
  kk2 : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * th 3 x) ≤ C.kk2
  gx : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * (x * th 5 x + 4 * th 4 x)) ≤ C.gx
  R2 : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * rho2Of th thT cb x) ≤ C.R2
  damp : ∀ x ∈ Icc 0 (19 / 10 * l), 7 / 2 * (θ 2 x ^ 2 - cf) * sg x ^ 2 - 1 / 2 * Af θ cf x * (ph x * sg x + 4 * (x / 32)) * sg x ≤ -C.m * sg x ^ 2 + C.n
  cut : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), Af θ cf x + x * lT / l ≤ 0

/-! Pieces of `level4_at` (kept apart so that every declaration stays small). -/

section
variable {X l lT cb cf : ℝ} {r ph ph1 : ℝ → ℝ} {θ th thT : ℕ → ℝ → ℝ}

theorem rho2_bm (X0 : 0 ≤ X) (hb : Jet 5 X th) (b6 : BM X (th 6)) (hbT : Jet 4 X thT) : BM X (rho2Of th thT cb) := by
  have b1 := hb.cont (j := 1) (by norm_num)
  have b2 := hb.cont (j := 2) (by norm_num)
  have b3 := hb.cont (j := 3) (by norm_num)
  have b4 := hb.cont (j := 4) (by norm_num)
  have cAb : ContinuousOn (Af th cb) (Icc 0 X) := (prim_cont X0 (b2.pow 2)).sub (continuousOn_const.mul continuousOn_id)
  have e : rho2Of th thT cb = fun x => th 6 x + (thT 2 x - (Af th cb x * th 3 x + 2 * (th 2 x ^ 2 - cb) * th 2 x + 2 * th 2 x * th 3 x * th 1 x
      - (th 1 x ^ 2 * th 4 x + 6 * th 1 x * th 2 x * th 3 x + 2 * th 2 x ^ 3))) := by funext x; unfold rho2Of angRHS2; ring
  have := hbT.cont (j := 2) (by norm_num)
  rw [e]
  exact b6.add (BM.of_cont (by fun_prop))

theorem cz2_cont (l : ℝ) : Continuous (cz2 l) := (zP2_cont.comp (continuous_id.div_const l)).div_const (l ^ 2)

theorem om_reg (hW : WgtOK r ph ph1) (l X : ℝ) : ContinuousOn (om1 r ph l) (Icc 0 X) ∧ BM X (om2 r ph ph1 l) := by
  have hw := hW.log X
  have wc : ContinuousOn (wA r) (Icc 0 X) := hw.wgt.cont
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have z1c : Continuous (cz1 l) := continuous_iff_continuousAt.2 fun x => (cz1_der l x).continuousAt
  have z2c := cz2_cont l
  have sc := sg_cont
  have pc := hw.cont
  have bph1 : BM X ph1 := ⟨hW.meas1 X, hW.bdd1 X⟩
  refine ⟨by unfold om1; fun_prop, ?_⟩
  have e : om2 r ph ph1 l = fun x => ph1 x * (wA r x * sg x ^ 2 * cz l x ^ 6 * (sg x ^ 2 * cz l x ^ 2)) + wA r x * sg x ^ 2 * cz l x ^ 6 *
      (ph x ^ 2 * sg x ^ 2 * cz l x ^ 2 + 2 * ph x * sg x * cz l x * (4 * (x / 32) * cz l x + 8 * sg x * cz1 l x)
  + (12 * (x / 32) ^ 2 + 4 * sg x * (1 / 32)) * cz l x ^ 2 + 64 * sg x * (x / 32) * cz l x * cz1 l x + 56 * sg x ^ 2 * cz1 l x ^ 2
  + 8 * sg x ^ 2 * cz l x * cz2 l x) := by funext x; unfold om2 om2p; ring
  rw [e]
  exact (bph1.mul (BM.of_cont (by fun_prop))).add (BM.of_cont (by fun_prop))

theorem damp4 {C : C4} (hC : C.Pos) (hl : 0 < l) (h : At4 C r ph ph1 θ th thT l lT cb cf) {x : ℝ} (hx : x ∈ Icc 0 (19 / 10 * l)) :
    7 / 2 * om r l x * (θ 2 x ^ 2 - cf) - 1 / 2 * om1 r ph l x * Af θ cf x
      + 1 / 2 * (wA r x * (sg x ^ 4 * (8 * cz l x ^ 7 * (-(x * lT / l) * cz1 l x)))) ≤ wA r x * (-C.m * tF l x ^ 8 + C.n * tF l x ^ 4) := by
  have W : 0 ≤ wA r x := sq_nonneg _
  have z0 := cz_nonneg l x
  have s0 := sg_pos x
  have hdm := mul_le_mul_of_nonneg_left (h.damp x hx) (by positivity : 0 ≤ wA r x * sg x ^ 2 * cz l x ^ 8)
  have hcut : 0 ≤ cz1 l x * (Af θ cf x + x * lT / l) := by
    rcases le_total x (51 / 50 * l) with hc | hc
    · rw [cz1_one hl hc, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos (cz1_nonpos hl x) (h.cut x ⟨hc, hx.2⟩)
  have h3 := mul_nonneg (by positivity : 0 ≤ 4 * (wA r x * sg x ^ 4 * cz l x ^ 7)) hcut
  have h5 : wA r x * sg x ^ 2 * cz l x ^ 8 * C.n ≤ wA r x * sg x ^ 2 * cz l x ^ 4 * C.n := by
    have : cz l x ^ 8 ≤ cz l x ^ 4 := pow_le_pow_of_le_one z0 (cz_le_one l x) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hC.n
  have e4 : tF l x ^ 4 = sg x ^ 2 * cz l x ^ 4 := by rw [show 4 = 2 * (1 + 1) from rfl, tF_even]
  have e8 : tF l x ^ 8 = sg x ^ 4 * cz l x ^ 8 := by rw [show 8 = 2 * (3 + 1) from rfl, tF_even]
  rw [e4, e8]
  unfold om om1
  have a1 : 7 / 2 * (wA r x * (sg x ^ 4 * cz l x ^ 8)) * (θ 2 x ^ 2 - cf)
      - 1 / 2 * (wA r x * sg x ^ 3 * cz l x ^ 7 * ((ph x * sg x + 4 * (x / 32)) * cz l x + 8 * sg x * cz1 l x)) * Af θ cf x
      + 1 / 2 * (wA r x * (sg x ^ 4 * (8 * cz l x ^ 7 * (-(x * lT / l) * cz1 l x)))) =
      wA r x * sg x ^ 2 * cz l x ^ 8 * (7 / 2 * (θ 2 x ^ 2 - cf) * sg x ^ 2 - 1 / 2 * Af θ cf x * (ph x * sg x + 4 * (x / 32)) * sg x)
        - 4 * (wA r x * sg x ^ 4 * cz l x ^ 7) * (cz1 l x * (Af θ cf x + x * lT / l)) := by ring
  have a2 : wA r x * (-C.m * (sg x ^ 4 * cz l x ^ 8) + C.n * (sg x ^ 2 * cz l x ^ 4)) =
      wA r x * sg x ^ 2 * cz l x ^ 8 * (-C.m * sg x ^ 2 + C.n) - wA r x * sg x ^ 2 * cz l x ^ 8 * C.n + wA r x * sg x ^ 2 * cz l x ^ 4 * C.n := by ring
  rw [a1, a2]
  linarith

theorem interps4 {C : C4} (hC : C.Pos) (hW : WgtOK r ph ph1) (hl : 0 < l) (hX : X = 19 / 10 * l) (wt : Wt4 C ph ph1 l) {u : ℕ → ℝ → ℝ} {v2 : ℝ → ℝ}
    (hu : Jet 5 X u) (bv : BM X v2) (hv2 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt (u 5) (v2 x) (Ioi x) x) (u20 : u 2 0 = 0) (u40 : u 4 0 = 0) :
    Ma X (wA r) (tF l) u 1 ^ 2 ≤ Ma X (wA r) (tF l) u 0 * Ma X (wA r) (tF l) u 2 + C.s3 * Ma X (wA r) (tF l) u 0 * Ma X (wA r) (tF l) u 1 ∧
    Ma X (wA r) (tF l) u 2 ^ 2 ≤ Ma X (wA r) (tF l) u 1 * Ma X (wA r) (tF l) u 3 + C.s4 * Ma X (wA r) (tF l) u 1 * Ma X (wA r) (tF l) u 2 ∧
    Ma X (wA r) (tF l) u 3 ^ 2 ≤ Ma X (wA r) (tF l) u 2 * wl2 (wA r) 0 X (fun x => tF l x ^ 4 * v2 x)
      + C.s5 * Ma X (wA r) (tF l) u 2 * Ma X (wA r) (tF l) u 3 := by
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have hw := hW.log X
  have wc : ContinuousOn (wA r) (Icc 0 X) := hw.wgt.cont
  have wn : ∀ x ∈ Icc 0 X, 0 ≤ wA r x := fun x _ => sq_nonneg _
  have tc : ContinuousOn (tF l) (Icc 0 X) := (tF_cont l).continuousOn
  have tn : ∀ x ∈ Icc 0 X, 0 ≤ tF l x := fun x _ => tF_nonneg l x
  have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
  have z1c : Continuous (cz1 l) := continuous_iff_continuousAt.2 fun x => (cz1_der l x).continuousAt
  have sc := sg_cont
  have pc := hw.cont
  have PX : ∀ m, Pw r l m X = 0 := fun m => by simp [Pw, hX, cz_zero hl le_rfl]
  have cPw : ∀ m, ContinuousOn (Pw1 r ph l m) (Icc 0 X) := fun m => by unfold Pw1; fun_prop
  have rd : ∀ j < 5, ∀ x ∈ Ioo 0 X, HasDerivWithinAt (u j) (u (j + 1) x) (Ioi x) x := fun j hj x hx =>
    (hu.der j hj x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  refine ⟨?_, ?_, ?_⟩
  · exact interp4 (m := 0) (P := Pw r l 0) X0 wc wn tc tn (fun x _ => by rw [tF_even]; rfl) (fun x hx => Pw_der hw 0 hx) (cPw 0)
      (fun x hx => pw_bd x (by have := wt.s3 x (by rw [← hX]; exact hx); refine le_trans (le_of_eq (congrArg abs ?_)) this; push_cast; ring)) hC.s3
      (hu.cont (j := 2) (by norm_num)) (hu.cont (j := 3) (by norm_num)) (BM.of_cont (hu.cont (j := 4) (by norm_num))) (rd 2 (by norm_num))
      (rd 3 (by norm_num)) (by rw [u20, zero_mul]) (PX 0)
  · exact interp4 (m := 1) (P := Pw r l 1) X0 wc wn tc tn (fun x _ => by rw [tF_even]; rfl) (fun x hx => Pw_der hw 1 hx) (cPw 1)
      (fun x hx => pw_bd x (by have := wt.s4 x (by rw [← hX]; exact hx); refine le_trans (le_of_eq (congrArg abs ?_)) this; push_cast; ring)) hC.s4
      (hu.cont (j := 3) (by norm_num)) (hu.cont (j := 4) (by norm_num)) (BM.of_cont (hu.cont (j := 5) le_rfl)) (rd 3 (by norm_num))
      (rd 4 (by norm_num)) (by rw [u40, mul_zero]) (PX 1)
  · exact interp4 (m := 2) (P := Pw r l 2) X0 wc wn tc tn (fun x _ => by rw [tF_even]; rfl) (fun x hx => Pw_der hw 2 hx) (cPw 2)
      (fun x hx => pw_bd x (by have := wt.s5 x (by rw [← hX]; exact hx); refine le_trans (le_of_eq (congrArg abs ?_)) this; push_cast; ring)) hC.s5
      (hu.cont (j := 4) (by norm_num)) (hu.cont (j := 5) le_rfl) bv (rd 4 (by norm_num)) hv2 (by rw [u40, zero_mul]) (PX 2)

theorem e4_sq (hX0 : 0 ≤ 19 / 10 * l) (u : ℕ → ℝ → ℝ) : wl2 (wA r) 0 (19 / 10 * l) (fun x => tF l x ^ 4 * u 4 x) ^ 2 = E4 r l u := by
  have wn : ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ wA r x := fun x _ => sq_nonneg _
  rw [wl2_sq hX0 wn]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e8 : tF l x ^ 8 = sg x ^ 4 * cz l x ^ 8 := by rw [show 8 = 2 * (3 + 1) from rfl, tF_even]
  show wA r x * (tF l x ^ 4 * u 4 x) ^ 2 = wA r x * (sg x ^ 4 * cz l x ^ 8) * u 4 x ^ 2
  rw [← e8]; ring
end

/-- **Level 4 at one time.** -/
theorem level4_at {C : C4} (hC : C.Pos) {g0 α Cc Φ : ℝ} (hA : Arith4 C g0 α Cc Φ) {r ph ph1 : ℝ → ℝ} (hW : WgtOK r ph ph1) {l lT cb cf G N B : ℝ}
    {θ θT th thT : ℕ → ℝ → ℝ} (hl : 0 < l) (hθ : JetR 6 θ) (hθT : JetR 4 θT) (eθ : ∀ x, θT 0 x = angRHS θ cf x) (hb : Jet 5 (19 / 10 * l) th)
    (hb6 : ∀ x ∈ Ioo 0 (19 / 10 * l), HasDerivWithinAt (th 5) (th 6 x) (Ioi x) x) (b6 : BM (19 / 10 * l) (th 6)) (hbT : Jet 4 (19 / 10 * l) thT)
    (p2 : θ 2 0 = 0) (p4 : θ 4 0 = 0) (q2 : th 2 0 = 0) (q4 : th 4 0 = 0) (pT : θT 2 0 = 0) (qT : thT 2 0 = 0) (hG : cf = cb + G)
    (h : At4 C r ph ph1 θ th thT l lT cb cf) (N0 : 0 ≤ N) (hGN : |G| ≤ g0 * N)
    (hF1 : wl2 (wA r) 0 (19 / 10 * l) (uOf θ th 1) ^ 2 ≤ C.kF * (N ^ 2 + B ^ 2) + C.δF)
    (hF2 : wl2 (wA r) 0 (19 / 10 * l) (uOf θ th 2) ^ 2 ≤ C.kF * (N ^ 2 + B ^ 2) + C.δF) :
    (∫ x in (0 : ℝ)..(19 / 10 * l), om r l x * uOf θ th 4 x * uOf θT thT 4 x)
        + 1 / 2 * (∫ x in (0 : ℝ)..(19 / 10 * l), wA r x * (sg x ^ 4 * (8 * cz l x ^ 7 * (-(x * lT / l) * cz1 l x))) * uOf θ th 4 x ^ 2) ≤
      -(α / 2) * E4 r l (uOf θ th) + Cc / 2 * (N ^ 2 + B ^ 2) + Φ := by
  set X := 19 / 10 * l with hXd
  have X0 : 0 ≤ X := by rw [hXd]; positivity
  have hw := hW.log X
  have wc : ContinuousOn (wA r) (Icc 0 X) := hw.wgt.cont
  have wp : ∀ x ∈ Icc 0 X, 0 < wA r x := fun x _ => by have := hW.pos x; unfold wA; positivity
  have wn : ∀ x ∈ Icc 0 X, 0 ≤ wA r x := fun x hx => (wp x hx).le
  have h4 := w4_of hC hw h.wt
  have hu : Jet 5 X (uOf θ th) := Jet.sub' hθ hb (by norm_num) le_rfl
  have hV : Jet 4 X (uOf θT thT) := Jet.sub' hθT hbT le_rfl le_rfl
  have bc : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → BM X f := fun h => BM.of_cont h
  have θc : ∀ j ≤ 6, ContinuousOn (θ j) (Icc 0 X) := fun j hj => (hθ.cont hj).continuousOn
  have bv : BM X (fun x => θ 6 x - th 6 x) := (bc (θc 6 le_rfl)).sub b6
  have hv2 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt (uOf θ th 5) ((fun x => θ 6 x - th 6 x) x) (Ioi x) x := fun x hx =>
    ((hθ.der 5 (by norm_num) x).hasDerivWithinAt).sub (hb6 x hx)
  have bρ : BM X (rho2Of th thT cb) := rho2_bm X0 hb b6 hbT
  obtain ⟨bR, hh⟩ := src_bound (cb := cb) X0 wc wp h4.tc h4.tn hθ hb bρ h.sz hC.g4 hC.g3 hC.g2 hC.g1 hC.qJ h.qJ h.kk2 h.R2
  obtain ⟨om1c, bom2⟩ := om_reg hW l X
  have t1 := θc 1 (by norm_num)
  have t2 := θc 2 (by norm_num)
  have t3 := θc 3 (by norm_num)
  have b2 := hb.cont (j := 2) (by norm_num)
  have b3 := hb.cont (j := 3) (by norm_num)
  have zX : cz l X = 0 := cz_zero hl le_rfl
  have bRf : BM X (fun x => Rsrc θ th thT cb x - G * (x * th 3 x + 2 * th 2 x)) := bR.sub (bc (by fun_prop))
  obtain ⟨iI, eI⟩ := id4 (V := uOf θT thT) (A := Af θ cf) (A1 := fun x => θ 2 x ^ 2 - cf) (A2 := fun x => 2 * θ 2 x * θ 3 x)
    (R := fun x => Rsrc θ th thT cb x - G * (x * th 3 x + 2 * th 2 x)) X0 hu hV hv2 bv bRf
    (fun x hx => om_der (l := l) hw hx) om1c (fun x hx => om1_der (l := l) hw hx) bom2 (fun x _ => (Af_der hθ cf x).continuousAt.continuousWithinAt)
    (by fun_prop) (by fun_prop) (fun x _ => Af_der hθ cf x)
    (fun x _ => (((hθ.der 2 (by norm_num) x).pow 2).sub_const cf).congr_deriv (by push_cast; ring))
    (fun x _ => by
      have := second_eq (th := th) (thT := thT) (flow_two hθ hθT eθ x) hG
      show θT 2 x - thT 2 x = _
      rw [this])
    (by simp [uOf, p2, q2]) (by simp [uOf, p4, q4]) (by simp [uOf, pT, qT]) (by simp [om1, hW.even, cz1_one hl (show (0 : ℝ) ≤ 51 / 50 * l by positivity)])
    (by simp [Af]) (by simp [om, zX]) (by simp [om1, zX])
  obtain ⟨iI0, hgx'⟩ := gx_bound (G := G) (R := Rsrc θ th thT cb) X0 h4 hu hb hv2 bv (fun x hx => om_der (l := l) hw hx) om1c
    (fun x hx => om1_der (l := l) hw hx) bom2 (by simp [uOf, p4, q4]) q2 (by simp [om, zX]) (by simp [om1, zX]) iI h.gx
  have cτ : ContinuousOn (fun x => wA r x * (sg x ^ 4 * (8 * cz l x ^ 7 * (-(x * lT / l) * cz1 l x)))) (Icc 0 X) := by
    have zc : Continuous (cz l) := continuous_iff_continuousAt.2 fun x => (cz_der l x).continuousAt
    have z1c : Continuous (cz1 l) := continuous_iff_continuousAt.2 fun x => (cz1_der l x).continuousAt
    have sc := sg_cont
    fun_prop
  have hbd := bound4 (m4 := C.m) (n4 := C.n) X0 h4 hu bv bR (by fun_prop) cτ iI0 hC.a2 h.sz.a2 (fun x hx => damp4 hC hl h hx) hh
  have hbd2 := add_le_add hbd (le_refl (|G| * C.gx * wl2 (wA r) 0 X (fun x => tF l x ^ 4 * uOf θ th 4 x)))
  have hbd' := (add_le_add hgx' (le_refl (1 / 2 * ∫ x in (0 : ℝ)..X, wA r x * (sg x ^ 4 * (8 * cz l x ^ 7 * (-(x * lT / l) * cz1 l x))) * uOf θ th 4 x ^ 2))).trans
    ((add_right_comm _ _ _).le.trans hbd2)
  obtain ⟨i3, i4, i5⟩ := interps4 hC hW hl hXd h.wt hu bv hv2 (by simp [uOf, p2, q2]) (by simp [uOf, p4, q4])
  have eN4 := e4_sq (r := r) (l := l) X0 (uOf θ th)
  have eM2 : Ma X (wA r) (tF l) (uOf θ th) 0 = wl2 (wA r) 0 X (uOf θ th 2) := by unfold Ma; simp
  have F1n := wl2_nonneg (wA r) 0 X (uOf θ th 1)
  have F2n := wl2_nonneg (wA r) 0 X (uOf θ th 2)
  have fin := arith4 (N4 := wl2 (wA r) 0 X (fun x => tF l x ^ 4 * uOf θ th 4 x)) hC hA (wl2_nonneg (wA r) 0 X (fun x => tF l x ^ 4 * (θ 6 x - th 6 x)))
    (wl2_nonneg _ _ _ _ : 0 ≤ Ma X (wA r) (tF l) (uOf θ th) 0) (wl2_nonneg _ _ _ _ : 0 ≤ Ma X (wA r) (tF l) (uOf θ th) 1)
    (wl2_nonneg _ _ _ _ : 0 ≤ Ma X (wA r) (tF l) (uOf θ th) 2) (wl2_nonneg _ _ _ _ : 0 ≤ Ma X (wA r) (tF l) (uOf θ th) 3)
    (F := max (wl2 (wA r) 0 X (uOf θ th 1)) (wl2 (wA r) 0 X (uOf θ th 2))) (F1n.trans (le_max_left _ _)) (le_max_left _ _)
    (eM2.le.trans (le_max_right _ _)) i3 i4 i5
    (by rcases max_choice (wl2 (wA r) 0 X (uOf θ th 1)) (wl2 (wA r) 0 X (uOf θ th 2)) with e | e <;> rw [e] <;> assumption)
    (abs_nonneg G) N0 (wl2_nonneg _ _ _ _) hGN (by rw [← eM2]; rfl) hbd'
  rw [eN4] at fin
  rw [eI]
  exact fin

/-- info: 'CWFlow.Hairclip.P2.level4_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level4_at

end CWFlow.Hairclip.P2
