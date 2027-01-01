import CWFlow.Hairclip.Redux3.Quad.Leaf
import CWFlow.Hairclip.Redux.CellsSplit

/-!
# REDUX3 item 5 (4/n): from a checked tree to the fields of `CellN` and `HJWCertN`

`goal_apply`: a checked tree on the root box gives the bound of its `Goal` for every state with `lo ≤ Λ ≤ hi`, `rad2 ≤ Q²`.
The four theorems `cell_box, cell_rad, hjw_box, hjw_rad` compare the integers of the `Goal` with the numbers of the Lean statement.
On the face `rad2 = Q²` the right side `½ Q²` is written as `¼ Q² + ¼ rad2`.
-/

namespace CWFlow.Hairclip.Redux3.Qd
open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells CWFlow.Hairclip.HJW CWFlow.Hairclip.HJWN CWFlow.Hairclip.Redux

/-- The root box `0 ≤ S xᵢ ≤ uᵢ` contains `10⁷ S Λ ≤ hi7`, `10⁷ S rad2 ≤ R7`. -/
def rootB (hi7 R7 : ℕ) (u : List ℕ) : Bool :=
  Nat.ble (hi7 * S) (10000000 * (nth 0 u 0 * nth 0 u 0)) && (Nat.ble (hi7 * S) (100 * (nth 0 u 1 * nth 0 u 1)) &&
  (Nat.ble (R7 * S) (100 * (nth 0 u 2 * nth 0 u 2)) && (Nat.ble (hi7 * S) (800000 * (nth 0 u 3 * nth 0 u 3)) &&
  (Nat.ble (hi7 * S) (24 * (nth 0 u 4 * nth 0 u 4)) && Nat.ble (R7 * S) (24 * (nth 0 u 5 * nth 0 u 5))))))
/-- The whole test of a cell: root box and tree. -/
noncomputable def cellB (G : Goal) (R7 : ℕ) (u : List ℕ) (T : Tree) : Bool :=
  rootB G.hi7 R7 u && tree G T [0, 0, 0, 0, 0, 0] u

theorem root_le {k R u : ℕ} {x t : ℝ} (h : Nat.ble (R * S) (k * (u * u)) = true) (hk : 0 < k)
    (h1 : k * x ^ 2 ≤ t) (h2 : t * S ≤ R) : x * S ≤ u := by
  have h' : (R : ℝ) * S ≤ k * (u * u) := by exact_mod_cast Nat.ble_eq.mp h
  have hS := S_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : k * (x * S) ^ 2 ≤ k * (u : ℝ) ^ 2 := by
    have i1 := mul_le_mul_of_nonneg_right h2 hS.le
    have i2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hS.le) hS.le
    nlinarith
  exact le_of_sq_le_sq (le_of_mul_le_mul_left e hk') (Nat.cast_nonneg u)

theorem goal_apply {G : Goal} {R7 : ℕ} {u : List ℕ} {T : Tree} (h : cellB G R7 u T = true) {x : VState} (hx : x.Nonneg)
    (hlo : (G.lo7 : ℝ) ≤ 10 ^ 7 * lyap x * S) (hhi : 10 ^ 7 * lyap x * S ≤ G.hi7) (hr : 10 ^ 7 * rad2 x * S ≤ R7) : G.Holds x := by
  simp only [cellB, rootB, Bool.and_eq_true] at h
  obtain ⟨⟨r0, r1, r2, r3, r4, r5⟩, ht⟩ := h
  refine tree_sound ht hx ?_ hlo hhi
  obtain ⟨xA, xB, xD, xV0, xV2, xV4⟩ := hx
  have hS := S_pos.le
  have sA := sq_nonneg x.A; have sB := sq_nonneg x.B; have sD := sq_nonneg x.D4
  have s0 := sq_nonneg x.V0; have s2 := sq_nonneg x.V2; have s4 := sq_nonneg x.V4
  simp only [lyap, rad2, epsQ, muQ, epsIQ] at hhi hr
  push_cast at hhi hr
  have u0 := root_le (x := x.A) r0 (by norm_num) (by push_cast; nlinarith) hhi
  have u1 := root_le (x := x.B) r1 (by norm_num) (by push_cast; nlinarith) hhi
  have u2 := root_le (x := x.D4) r2 (by norm_num) (by push_cast; nlinarith) hr
  have u3 := root_le (x := x.V0) r3 (by norm_num) (by push_cast; nlinarith) hhi
  have u4 := root_le (x := x.V2) r4 (by norm_num) (by push_cast; nlinarith) hhi
  have u5 := root_le (x := x.V4) r5 (by norm_num) (by push_cast; nlinarith) hr
  intro i hi
  interval_cases i <;> simp only [vars, nth, Nat.cast_zero] <;> exact ⟨by positivity, by assumption⟩

/-! ### The dissipation as a diagonal form -/
theorem neg_eq (x : VState) : totS_NEG (normsOfVState x) =
    (e02C.thOmega - e02C.PI3) * x.A ^ 2 + (1 - 1 / e02C.thFM) * x.B ^ 2 + 1 / 200000 * x.D4 ^ 2
      + 2 / 25 * eiC.MU1 * x.V0 ^ 2 + (1 / 25 + 3 / 1250000 * eiC.MU2) * x.V2 ^ 2 + 3 / 2500000 * x.V4 ^ 2 := by
  simp only [totS_NEG, neg0, neg2, normsOfVState, epsQ, muQ, epsIQ]; push_cast; ring
theorem negV_eq (x : VState) : NEGV (normsOfVState x) =
    2 / 25 * eiC.MU1 * x.V0 ^ 2 + (1 / 25 + 3 / 1250000 * eiC.MU2) * x.V2 ^ 2 + 3 / 2500000 * x.V4 ^ 2 := by
  simp only [NEGV, normsOfVState, muQ, epsIQ]; push_cast; ring

/-- `Nᵢ ≤ S cᵢ`, `K0 ≤ S k` give `K0 + NegF ≤ S (k + Σ cᵢ xᵢ²)`. -/
theorem negF_le {G : Goal} {x : VState} {k c0 c1 c2 c3 c4 c5 : ℝ} (hk : (G.K0 : ℝ) ≤ k * S)
    (h0 : ((nth 0 G.N 0 : ℤ) : ℝ) ≤ c0 * S) (h1 : ((nth 0 G.N 1 : ℤ) : ℝ) ≤ c1 * S) (h2 : ((nth 0 G.N 2 : ℤ) : ℝ) ≤ c2 * S)
    (h3 : ((nth 0 G.N 3 : ℤ) : ℝ) ≤ c3 * S) (h4 : ((nth 0 G.N 4 : ℤ) : ℝ) ≤ c4 * S) (h5 : ((nth 0 G.N 5 : ℤ) : ℝ) ≤ c5 * S) :
    G.K0 + NegF G x ≤ (k + (c0 * x.A ^ 2 + c1 * x.B ^ 2 + c2 * x.D4 ^ 2 + c3 * x.V0 ^ 2 + c4 * x.V2 ^ 2 + c5 * x.V4 ^ 2)) * S := by
  have i0 := mul_le_mul_of_nonneg_right h0 (sq_nonneg x.A); have i1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x.B)
  have i2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x.D4); have i3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg x.V0)
  have i4 := mul_le_mul_of_nonneg_right h4 (sq_nonneg x.V2); have i5 := mul_le_mul_of_nonneg_right h5 (sq_nonneg x.V4)
  simp only [NegF]; linarith

/-- The integers of a goal against real numbers. -/
structure GoalOK (G : Goal) (L : Bool) (R7 : ℕ) (aup lo hi Q2 k c0 c1 c2 c3 c4 c5 : ℝ) : Prop where
  L : G.L = L
  au : aup * S ≤ G.au
  lo : (G.lo7 : ℝ) ≤ 10 ^ 7 * lo * S
  hi : 10 ^ 7 * hi * S ≤ G.hi7
  R : 10 ^ 7 * Q2 * S ≤ R7
  k : (G.K0 : ℝ) ≤ k * S
  h0 : ((nth 0 G.N 0 : ℤ) : ℝ) ≤ c0 * S
  h1 : ((nth 0 G.N 1 : ℤ) : ℝ) ≤ c1 * S
  h2 : ((nth 0 G.N 2 : ℤ) : ℝ) ≤ c2 * S
  h3 : ((nth 0 G.N 3 : ℤ) : ℝ) ≤ c3 * S
  h4 : ((nth 0 G.N 4 : ℤ) : ℝ) ≤ c4 * S
  h5 : ((nth 0 G.N 5 : ℤ) : ℝ) ≤ c5 * S

theorem apply_ok {G : Goal} {L : Bool} {R7 : ℕ} {u : List ℕ} {T : Tree} {aup lo hi Q2 k c0 c1 c2 c3 c4 c5 : ℝ}
    (g : GoalOK G L R7 aup lo hi Q2 k c0 c1 c2 c3 c4 c5) (h : cellB G R7 u T = true) {x : VState} (hx : x.Nonneg)
    (hlo : lo ≤ lyap x) (hhi : lyap x ≤ hi) (hr : rad2 x ≤ Q2) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ aup) :
    HL L a x ≤ k + (c0 * x.A ^ 2 + c1 * x.B ^ 2 + c2 * x.D4 ^ 2 + c3 * x.V0 ^ 2 + c4 * x.V2 ^ 2 + c5 * x.V4 ^ 2) := by
  have hS := S_pos
  have j1 := mul_le_mul_of_nonneg_right hlo hS.le; have j2 := mul_le_mul_of_nonneg_right hhi hS.le
  have j3 := mul_le_mul_of_nonneg_right hr hS.le
  have := goal_apply h hx (by have := g.lo; nlinarith) (by have := g.hi; nlinarith) (by have := g.R; nlinarith) a ha
    ((mul_le_mul_of_nonneg_right ha' hS.le).trans g.au)
  rw [g.L] at this
  exact le_of_mul_le_mul_right (this.trans (negF_le g.k g.h0 g.h1 g.h2 g.h3 g.h4 g.h5)) hS

/-! ### The four kinds of bounds -/
theorem cell_box {F0 : ℝ} {c : Cell} {G : Goal} {R7 : ℕ} {u : List ℕ} {T : Tree} (ha : 0 ≤ (c.aup : ℝ))
    (g : GoalOK G true R7 c.aup c.lo c.hi (cellQ2 c) (-F0) (e02C.thOmega - e02C.PI3 + c.U) (1 - 1 / e02C.thFM + c.U / 100000)
      (1 / 200000) (2 / 25 * eiC.MU1 + 2 / 25 * c.U) (1 / 25 + 3 / 1250000 * eiC.MU2 + 3 / 1250000 * c.U) (3 / 2500000))
    (h : cellB G R7 u T = true) (x : VState) (hx : x.Nonneg) (hlo : (c.lo : ℝ) ≤ lyap x) (hhi : lyap x ≤ (c.hi : ℝ))
    (hr : rad2 x ≤ cellQ2 c) : totS (c.aup : ℝ) x + F0 ≤ (c.U : ℝ) * lyap x := by
  have := apply_ok g h hx hlo hhi hr ha le_rfl
  rw [totS_split, neg_eq]
  simp only [HL, hH, lyap, epsQ, muQ, epsIQ] at *
  push_cast; linarith
theorem cell_rad {c : Cell} {G : Goal} {R7 : ℕ} {u : List ℕ} {T : Tree} (ha : 0 ≤ (c.aup : ℝ))
    (g : GoalOK G true R7 c.aup c.lo c.hi (cellQ2 c) (1 / 4 * cellQ2 c) 0 0 (1 / 400000) 0 0 (3 / 5000000))
    (h : cellB G R7 u T = true) (x : VState) (hx : x.Nonneg) (hlo : (c.lo : ℝ) ≤ lyap x) (hhi : lyap x ≤ (c.hi : ℝ))
    (hr : rad2 x = cellQ2 c) : hH (c.aup : ℝ) x + totS_L (c.aup : ℝ) (normsOfVState x) ≤ 1 / 2 * cellQ2 c := by
  have := apply_ok g h hx hlo hhi hr.le ha le_rfl
  have e : 1 / 4 * rad2 x = 1 / 400000 * x.D4 ^ 2 + 3 / 5000000 * x.V4 ^ 2 := by
    simp only [rad2, epsQ, muQ, epsIQ]; push_cast; ring
  simp only [HL, hH] at *
  linarith
theorem hjw_box {c : HJWCellQ} {G : Goal} {R7 : ℕ} {u : List ℕ} {T : Tree}
    (g : GoalOK G false R7 c.aup c.hi c.hi c.Q2 (max (c.r1 : ℝ) 0 * c.hi) (4 / 5 * (e02C.thOmega - e02C.PI3)) (4 / 5 * (1 - 1 / e02C.thFM))
      (4 / 5 * (1 / 200000)) (19 / 25 * (2 / 25 * eiC.MU1)) (19 / 25 * (1 / 25 + 3 / 1250000 * eiC.MU2)) (19 / 25 * (3 / 2500000)))
    (h : cellB G R7 u T = true) : HJWBoxBound c := by
  intro a x ha ha' hx hl hr
  have := apply_ok g h hx hl.ge hl.le hr ha ha'
  simp only [hPart, negTh, neg_eq, negV_eq, HL, deltaH, thetaH, hH] at *
  linarith
theorem hjw_rad {c : HJWCellQ} {G : Goal} {R7 : ℕ} {u : List ℕ} {T : Tree}
    (g : GoalOK G false R7 c.aup c.hi c.hi c.Q2 (19 / 100 * c.Q2) 0 0 (19 / 10000000) 0 0 (57 / 125000000))
    (h : cellB G R7 u T = true) : HJWRadialTest c := by
  intro a x ha ha' hx hl hr
  have := apply_ok g h hx hl.ge hl.le hr.le ha ha'
  have e : 19 / 100 * rad2 x = 19 / 10000000 * x.D4 ^ 2 + 57 / 125000000 * x.V4 ^ 2 := by
    simp only [rad2, epsQ, muQ, epsIQ]; push_cast; ring
  simp only [HL, hH, deltaH, thetaH] at *
  linarith

end CWFlow.Hairclip.Redux3.Qd
