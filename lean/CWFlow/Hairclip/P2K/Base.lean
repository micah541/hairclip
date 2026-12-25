import CWFlow.Hairclip.P2K.Spline
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# P2K: the base of step 4 as a function of finitely many numbers

`SlabData` holds the numbers of one slab.  The slab coordinate is `s ∈ [-1, 1]`; every unknown is a polynomial of degree `8` in `s`.
Knots: `0 = t₀ < … < t₄₀` fixed, `40 (1 + C_j ℓ³)^{1/3}` moving with `ℓ = ℓ(s)`, the last one is `ℓ`.  At knot `j` the derivative of order `m ≤ 4` of the
curvature is `y_{j,m}(s)/H_j^m`, `H_j` the geometric mean of the neighbouring steps; at the tip orders `0, 1, 3` are `K₀, 0, 0`, **at `ℓ` orders
`1, 3` are `0`**.  This is the definition of the program (`step4/t1/rep.py`, `t6/base.py`), with monomial coefficients in `s`.

`SlabData.fixed`: everything about regularity and symmetry in `x` follows from `t₀ = 0` and the positivity of the steps.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.P2 (JetR)

structure SlabData where
  /-- number of moving interior knots -/
  nC : ℕ
  tk : ℕ → ℝ
  C : ℕ → ℝ
  K0 : ℝ
  /-- coefficients of `ℓ` and of `ln λ` -/
  lc : ℕ → ℝ
  gc : ℕ → ℝ
  /-- nodal unknowns: knot, order, power of `s` -/
  nd : ℕ → ℕ → ℕ → ℝ
  /-- interior unknowns: element, `0/1`, power of `s` -/
  bb : ℕ → ℕ → ℕ → ℝ

namespace SlabData

variable (D : SlabData)

def pol (a : ℕ → ℝ) (s : ℝ) : ℝ := ∑ r ∈ Finset.range 9, a r * s ^ r

def l (s : ℝ) : ℝ := pol D.lc s
def lam (s : ℝ) : ℝ := exp (pol D.gc s)
/-- index of the last element; the last knot is `last + 1` -/
def last : ℕ := 40 + D.nC

def x (s : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 40 then D.tk j else if j ≤ 40 + D.nC then 40 * (1 + D.C (j - 41) * D.l s ^ 3) ^ (1 / 3 : ℝ) else D.l s
def h (s : ℝ) (e : ℕ) : ℝ := D.x s (e + 1) - D.x s e
def H (s : ℝ) (j : ℕ) : ℝ := if j = 0 then D.h s 0 else if j = D.last + 1 then D.h s D.last else √(D.h s (j - 1) * D.h s j)

/-- Derivatives of the curvature at the knots. -/
def v (s : ℝ) (j m : ℕ) : ℝ :=
  if (j = 0 ∨ j = D.last + 1) ∧ (m = 1 ∨ m = 3) then 0 else if j = 0 ∧ m = 0 then D.K0 else pol (D.nd j m) s / D.H s j ^ m

/-- `k s j x`: `j`-th `x`-derivative of the curvature, reflected beyond `ℓ`; `th`: the angle and its derivatives. -/
def k (s : ℝ) : ℕ → ℝ → ℝ := kB (D.x s) (D.v s) (fun e => pol (D.bb e 0) s) (fun e => pol (D.bb e 1) s) D.last
def th (s : ℝ) : ℕ → ℝ → ℝ := thB (D.x s) (D.v s) (fun e => pol (D.bb e 0) s) (fun e => pol (D.bb e 1) s) D.last
/-- the scale rate (tip formula), and the angle at `ℓ` -/
def c (s : ℝ) : ℝ := -(D.k s 4 0 + D.K0 ^ 2 * D.k s 2 0) / D.K0
def the (s : ℝ) : ℝ := D.th s 0 (D.l s)

variable {D} {s : ℝ}

/-- What has to be checked for one value of `s`: the knots increase. -/
structure Mesh (D : SlabData) (s : ℝ) : Prop where
  t0 : D.tk 0 = 0
  pos : ∀ e ≤ D.last, 0 < D.h s e

theorem x_last (D : SlabData) (s : ℝ) : D.x s (D.last + 1) = D.l s := by
  unfold x last; rw [if_neg (by omega), if_neg (by omega)]

theorem x_zero (hM : Mesh D s) : D.x s 0 = 0 := by unfold x; rw [if_pos (by norm_num), hM.t0]

theorem x_lt (hM : Mesh D s) : ∀ e ≤ D.last, D.x s e < D.x s (e + 1) := fun e he => sub_pos.1 (hM.pos e he)

theorem x_pos (hM : Mesh D s) : ∀ j ≤ D.last, 0 < D.x s (j + 1)
  | 0, h => by have := x_lt hM 0 h; rwa [x_zero hM] at this
  | j + 1, h => (x_pos hM j (by omega)).trans (x_lt hM (j + 1) h)

theorem l_pos (hM : Mesh D s) : 0 < D.l s := by have := x_pos hM D.last le_rfl; rwa [x_last] at this

theorem v_zero {j m : ℕ} (hj : j = 0 ∨ j = D.last + 1) (hm : m = 1 ∨ m = 3) : D.v s j m = 0 := by unfold v; rw [if_pos ⟨hj, hm⟩]

/-- **Regularity and symmetry of the base at one time**, for all data; in particular across the reflection point `ℓ`. -/
structure Fixed (D : SlabData) (s : ℝ) : Prop where
  lpos : 0 < D.l s
  jet : JetR 5 (D.th s)
  jetk : JetR 4 (D.k s)
  jet6 : ∀ x, HasDerivWithinAt (D.th s 5) (D.th s 6 x) (Ioi x) x
  meas6 : Measurable (D.th s 6)
  bdd6 : ∀ R, ∃ M, ∀ x, |x| ≤ R → |D.th s 6 x| ≤ M
  par0 : D.th s 0 0 = 0
  par2 : D.th s 2 0 = 0
  par4 : D.th s 4 0 = 0
  end2 : D.th s 2 (D.l s) = 0
  end4 : D.th s 4 (D.l s) = 0
  refl : ∀ x, D.th s 0 (2 * D.l s - x) = 2 * D.the s - D.th s 0 x

theorem fixed (hM : Mesh D s) : Fixed D s := by
  have hx := x_lt hM
  have h1 : D.v s (D.last + 1) 1 = 0 := v_zero (Or.inr rfl) (Or.inl rfl)
  have h3 : D.v s (D.last + 1) 3 = 0 := v_zero (Or.inr rfl) (Or.inr rfl)
  have z : D.x s 0 < D.x s (D.last + 1) := by rw [x_zero hM]; exact x_pos hM _ le_rfl
  have n0 : ∀ m ≤ 4, D.k s m 0 = D.v s 0 m := fun m hm => by
    have := kB_node (v := D.v s) (p := fun e => pol (D.bb e 0) s) (q := fun e => pol (D.bb e 1) s) hx z (by omega) hm
    rwa [x_zero hM] at this
  have e := kB_at_end (p := fun e => pol (D.bb e 0) s) (q := fun e => pol (D.bb e 1) s) hx h1 h3
  rw [x_last] at e
  have rd := kB_rd (x := D.x s) (v := D.v s) (p := fun e => pol (D.bb e 0) s) (q := fun e => pol (D.bb e 1) s) (n := D.last)
  exact
    { lpos := l_pos hM
      jet := thB_jet hx h1 h3
      jetk := kB_jet hx h1 h3
      jet6 := rd.d
      meas6 := rd.meas
      bdd6 := rd.bd
      par0 := intervalIntegral.integral_same
      par2 := (n0 1 (by norm_num)).trans (v_zero (Or.inl rfl) (Or.inl rfl))
      par4 := (n0 3 (by norm_num)).trans (v_zero (Or.inl rfl) (Or.inr rfl))
      end2 := e.1
      end4 := e.2
      refl := fun y => by have := thB_refl (p := fun e => pol (D.bb e 0) s) (q := fun e => pol (D.bb e 1) s) hx h1 h3 y
                          rw [x_last] at this; exact this }

end SlabData

/-- info: 'CWFlow.Hairclip.P2K.SlabData.fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SlabData.fixed

end CWFlow.Hairclip.P2K
