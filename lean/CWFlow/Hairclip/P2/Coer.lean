import CWFlow.Hairclip.P2.Energy
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# P2: the coercivity lemma, and its use for the cut-off function `ζ u` (unit P2L1, KC4)

`TAKEOVER/P2KA/LEMMA.md` with the corrections of `R_P2NEW/REVIEW.md` F-1, F-4.  `coer_of_tables`: if a symmetric `4 × 4` matrix function
`M(x)` satisfies `N(x) ≥ 0` (`Nm`) on `(0, X)`, `M_bb(0) ≥ 0` and the `(V, G)`-block of `M(X)` is `≤ diag(0, K)`, then
`F_w(v) + ∫ th w v″² + r₀ ∫ w v² ≤ K g(v)²` for every `v` with `v(0) = 0`, `v(X) = v′(X) = 0`, `v″` continuous.  The reserve `th` may depend
on `x`.  No third derivative of `v` is used, so `v = ζ u` with a `C²` cut-off `ζ` is allowed; `v″(0) = 0` is needed only to identify
`F_w(v)` with `⟨L v, v⟩_w`, not here.
-/

open Set Real MeasureTheory intervalIntegral Filter Matrix
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

/-- The weight `w = r²` with `r′ = (φ/2) r`, `φ = w′/w` continuous with an integrable right derivative `φ₁`. -/
structure LogWgt (X : ℝ) (r ph ph1 : ℝ → ℝ) : Prop where
  der : ∀ x ∈ Icc 0 X, HasDerivAt r (ph x / 2 * r x) x
  cont : ContinuousOn ph (Icc 0 X)
  der2 : ∀ x ∈ Ioo 0 X, HasDerivWithinAt ph (ph1 x) (Ioi x) x
  int2 : IntegrableOn ph1 (Icc 0 X)

def wA (r : ℝ → ℝ) (x : ℝ) : ℝ := r x ^ 2
def wA1 (r ph : ℝ → ℝ) (x : ℝ) : ℝ := ph x * r x ^ 2
def wA2 (r ph ph1 : ℝ → ℝ) (x : ℝ) : ℝ := (ph1 x + ph x ^ 2) * r x ^ 2

section

variable {X : ℝ} {r ph ph1 : ℝ → ℝ} {k v : ℕ → ℝ → ℝ} {c : ℝ}

theorem LogWgt.rc (h : LogWgt X r ph ph1) : ContinuousOn r (Icc 0 X) := fun x hx => (h.der x hx).continuousAt.continuousWithinAt

theorem LogWgt.wgt (h : LogWgt X r ph ph1) : Wgt X (wA r) (wA1 r ph) (wA2 r ph ph1) where
  der1 x hx := ((h.der x hx).pow 2).congr_deriv (by unfold wA1; push_cast; ring)
  cont1 := h.cont.mul (h.rc.pow 2)
  der2 x hx := ((h.der2 x hx).mul ((h.der x (Ioo_subset_Icc_self hx)).pow 2).hasDerivWithinAt).congr_deriv (by
    unfold wA2; simp only [Pi.pow_apply]; push_cast; ring)
  int2 := (h.int2.add (h.cont.pow 2).integrableOn_Icc).mul_continuousOn (h.rc.pow 2) isCompact_Icc

/-- The state matrix: `s = (r v, r v′, r V, G)`, `s′ = A s + r v″ e_b`. -/
def Am (r ph : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ph x / 2, 1, 0, 0; 0, ph x / 2, 0, 0; k 3 x, 0, ph x / 2, 0; r x * (x * k 0 x), 0, 0, 0]

/-- `α = -(c - k′²)/2 - φ (c x - Q)/2 + 2 k k″ - r₀`. -/
def alA (ph : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (c r0 x : ℝ) : ℝ :=
  -(c - k 1 x ^ 2) / 2 - ph x * (c * x - Qf k x) / 2 + 2 * k 0 x * k 2 x - r0

def Q0m (ph : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (c r0 x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![alA ph k c r0 x, 0, -k 0 x, 0; 0, 0, 0, 0; -k 0 x, 0, 0, 0; 0, 0, 0, 0]

/-- `σ = M e_b + S_a e_a + φ e_b`, `S_a = (φ² + φ₁ + k²)/2`. -/
def sgA (ph ph1 : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (M : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) : Fin 4 → ℝ :=
  ![M x 0 1 + (ph x ^ 2 + ph1 x + k 0 x ^ 2) / 2, M x 1 1 + ph x, M x 2 1, M x 3 1]

/-- The certified matrix `N = M′ + AᵀM + MA + Q₀ - σσᵀ/(1 - th)`. No test function occurs. -/
def Nm (r ph ph1 : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (c r0 : ℝ) (th : ℝ → ℝ) (M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  dM x + ((Am r ph k x)ᵀ * M x + M x * Am r ph k x) + Q0m ph k c r0 x
    - (1 - th x)⁻¹ • vecMulVec (sgA ph ph1 k M x) (sgA ph ph1 k M x)

/-- **The certificate** (Riccati tables). -/
structure RicCert (X : ℝ) (r ph ph1 : ℝ → ℝ) (k : ℕ → ℝ → ℝ) (c r0 K : ℝ) (th : ℝ → ℝ) (M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ) :
    Prop where
  cont : ∀ i j, ContinuousOn (fun x => M x i j) (Icc 0 X)
  der : ∀ i j, ∀ x ∈ Ioo 0 X, HasDerivWithinAt (fun x => M x i j) (dM x i j) (Ioi x) x
  sym : ∀ x ∈ Icc 0 X, ∀ i j, M x i j = M x j i
  th_lt : ∀ x ∈ Ioo 0 X, th x < 1
  th_int : IntegrableOn th (Icc 0 X)
  psd : ∀ x ∈ Ioo 0 X, ∀ s : Fin 4 → ℝ, 0 ≤ s ⬝ᵥ (Nm r ph ph1 k c r0 th M dM x) *ᵥ s
  tip : 0 ≤ M 0 1 1
  far : ∀ p q : ℝ, M X 2 2 * p ^ 2 + 2 * M X 2 3 * p * q + M X 3 3 * q ^ 2 ≤ K * q ^ 2

/-- The state. -/
def sA (r : ℝ → ℝ) (k v : ℕ → ℝ → ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun x => r x * v 0 x, fun x => r x * v 1 x, fun x => r x * Vf k v x,
    fun x => ∫ y in (0 : ℝ)..x, wA r y * (y * k 0 y) * v 0 y]

def dsA (r ph : ℝ → ℝ) (k v : ℕ → ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  ![ph x / 2 * (r x * v 0 x) + r x * v 1 x, ph x / 2 * (r x * v 1 x) + r x * v 2 x,
    ph x / 2 * (r x * Vf k v x) + k 3 x * (r x * v 0 x), wA r x * (x * k 0 x) * v 0 x]

/-- The pointwise identity plus completion of the square. -/
theorem ric_point {r ph ph1 k0 k1 k2 k3 c x Q v v1 v2 V G th r0 F i : ℝ} (hi : (1 - th) * i = 1) (h1 : 0 < 1 - th)
    {M D : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ a b, M a b = M b a) {A Z N : Matrix (Fin 4) (Fin 4) ℝ} {sg s ds : Fin 4 → ℝ}
    (hA : A = !![ph / 2, 1, 0, 0; 0, ph / 2, 0, 0; k3, 0, ph / 2, 0; r * (x * k0), 0, 0, 0])
    (hZ : Z = !![-(c - k1 ^ 2) / 2 - ph * (c * x - Q) / 2 + 2 * k0 * k2 - r0, 0, -k0, 0; 0, 0, 0, 0; -k0, 0, 0, 0; 0, 0, 0, 0])
    (hsg : sg = ![M 0 1 + (ph ^ 2 + ph1 + k0 ^ 2) / 2, M 1 1 + ph, M 2 1, M 3 1])
    (hN : N = D + (Aᵀ * M + M * A) + Z - i • vecMulVec sg sg)
    (hsv : s = ![r * v, r * v1, r * V, G])
    (hds : ds = ![ph / 2 * (r * v) + r * v1, ph / 2 * (r * v1) + r * v2, ph / 2 * (r * V) + k3 * (r * v), r ^ 2 * (x * k0) * v])
    (hF : F = -r ^ 2 * v2 ^ 2 - 2 * (ph * r ^ 2) * v1 * v2 - (ph1 + ph ^ 2) * r ^ 2 * (v * v2) + r ^ 2 * k0 ^ 2 * v1 ^ 2
      + (ph * r ^ 2 * k0 ^ 2 + 2 * r ^ 2 * k0 * k1) * v * v1
      + (ph * r ^ 2 * (c * x - Q) + r ^ 2 * (c - k1 ^ 2)) / 2 * v ^ 2 - 2 * r ^ 2 * k0 * k2 * v ^ 2 + 2 * r ^ 2 * k0 * v * V)
    (hp : 0 ≤ s ⬝ᵥ N *ᵥ s) :
    F + th * (r ^ 2 * v2 ^ 2) + r0 * (r ^ 2 * v ^ 2) ≤
      (∑ a, ∑ b, (ds a * M a b * s b + s a * D a b * s b + s a * M a b * ds b))
        + ((ph * r ^ 2 * k0 ^ 2 + 2 * r ^ 2 * k0 * k1) * v * v1 + r ^ 2 * k0 ^ 2 * (v1 ^ 2 + v * v2)) := by
  have hi0 : 0 < i := by
    by_contra h
    nlinarith [mul_nonneg h1.le (neg_nonneg.2 (not_lt.1 h))]
  set τ := sg ⬝ᵥ s with hτ
  have hsq : 0 ≤ (1 - th) * (r * v2) ^ 2 + 2 * (r * v2) * τ + i * τ ^ 2 := by
    have : (1 - th) * (r * v2) ^ 2 + 2 * (r * v2) * τ + i * τ ^ 2 = (1 - th) * (r * v2 + i * τ) ^ 2 := by
      linear_combination (-(2 * (r * v2) * τ) - i * τ ^ 2) * hi
    rw [this]; positivity
  refine le_of_sub_nonneg ?_
  refine (add_nonneg hsq hp).trans_eq ?_
  have m10 := hs 1 0
  have m20 := hs 2 0
  have m30 := hs 3 0
  have m21 := hs 2 1
  have m31 := hs 3 1
  have m32 := hs 3 2
  subst hA hZ hsg hN hsv hds hF
  rw [hτ]
  simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_apply,
    transpose_apply, Fin.sum_univ_four, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, empty_val', cons_val_fin_one,
    m10, m20, m30, m21, m31, m32]
  ring

/-- **KC4, the coercivity lemma.** -/
theorem coer_of_tables {r0 K : ℝ} {th : ℝ → ℝ} {M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ} (hX : 0 ≤ X) (hw : LogWgt X r ph ph1)
    (hk : Jet 3 X k) (hC : RicCert X r ph ph1 k c r0 K th M dM) (hv : Jet 2 X v) (v00 : v 0 0 = 0) (vX : v 0 X = 0) (v1X : v 1 X = 0) :
    (∫ x in (0 : ℝ)..X, Fint (wA r) (wA1 r ph) (wA2 r ph ph1) k c v (Vf k v) x)
      + (∫ x in (0 : ℝ)..X, th x * (wA r x * v 2 x ^ 2)) + r0 * (∫ x in (0 : ℝ)..X, wA r x * v 0 x ^ 2)
      ≤ K * gf (wA r) k v X ^ 2 := by
  have rc := hw.rc
  have w0 : ContinuousOn (wA r) (Icc 0 X) := rc.pow 2
  have u0 := hv.cont (j := 0) (by norm_num)
  have u1 := hv.cont (j := 1) (by norm_num)
  have u2 := hv.cont (j := 2) le_rfl
  have k0 := hk.cont (j := 0) (by norm_num)
  have vc := Vf_cont hX hk u0
  have hgc : ContinuousOn (fun y => wA r y * (y * k 0 y) * v 0 y) (Icc 0 X) := by fun_prop
  have gc := prim_cont hX hgc
  have iF := Fint_int (c := c) hX hw.wgt hk hv vc
  have iT : IntegrableOn (fun x => th x * (wA r x * v 2 x ^ 2)) (Icc 0 X) := hC.th_int.mul_continuousOn (w0.mul (u2.pow 2)) isCompact_Icc
  have iR : IntegrableOn (fun x => r0 * (wA r x * v 0 x ^ 2)) (Icc 0 X) := (continuousOn_const.mul (w0.mul (u0.pow 2))).integrableOn_Icc
  have sc : ∀ i, ContinuousOn (sA r k v i) (Icc 0 X) := by
    intro i
    fin_cases i
    · exact rc.mul u0
    · exact rc.mul u1
    · exact rc.mul vc
    · exact gc
  have sd : ∀ i, ∀ x ∈ Ioo 0 X, HasDerivWithinAt (sA r k v i) (dsA r ph k v x i) (Ioi x) x := by
    intro i x hx
    have hx' := Ioo_subset_Icc_self hx
    have dr := (hw.der x hx').hasDerivWithinAt (s := Ioi x)
    have d0 := (hv.der 0 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
    have d1 := (hv.der 1 (by norm_num) x hx').hasDerivWithinAt (s := Ioi x)
    have dV : HasDerivWithinAt (Vf k v) (k 3 x * v 0 x) (Ioi x) x := (prim_deriv ((hk.cont le_rfl).mul u0) hx).hasDerivWithinAt
    fin_cases i
    · exact (dr.mul d0).congr_deriv (by simp [dsA]; ring)
    · exact (dr.mul d1).congr_deriv (by simp [dsA]; ring)
    · exact (dr.mul dV).congr_deriv (by simp [dsA]; ring)
    · exact (prim_deriv hgc hx).hasDerivWithinAt
  have key := integral_le_sub_of_hasDeriv_right_of_le hX
    (g := fun x => (∑ a, ∑ b, sA r k v a x * M x a b * sA r k v b x) + wA r x * k 0 x ^ 2 * v 0 x * v 1 x)
    (φ := fun x => Fint (wA r) (wA1 r ph) (wA2 r ph ph1) k c v (Vf k v) x + th x * (wA r x * v 2 x ^ 2) + r0 * (wA r x * v 0 x ^ 2))
    (g' := fun x => (∑ a, ∑ b, (dsA r ph k v x a * M x a b * sA r k v b x + sA r k v a x * dM x a b * sA r k v b x
        + sA r k v a x * M x a b * dsA r ph k v x b))
      + ((ph x * r x ^ 2 * k 0 x ^ 2 + 2 * r x ^ 2 * k 0 x * k 1 x) * v 0 x * v 1 x + r x ^ 2 * k 0 x ^ 2 * (v 1 x ^ 2 + v 0 x * v 2 x)))
    ((continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ((sc a).mul (hC.cont a b)).mul (sc b)).add
      (by fun_prop))
    (fun x hx => by
      have hx' := Ioo_subset_Icc_self hx
      refine HasDerivWithinAt.add (HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ =>
        (((sd a x hx).mul (hC.der a b x hx)).mul (sd b x hx)).congr_deriv (by simp only [Pi.mul_apply]; ring)) ?_
      have d0 := hv.der 0 (by norm_num) x hx'
      have d1 := hv.der 1 (by norm_num) x hx'
      refine ((((hw.wgt.der1 x hx').mul ((hk.der 0 (by norm_num) x hx').pow 2)).mul d0).mul d1).hasDerivWithinAt.congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply, wA, wA1]
      push_cast
      ring)
    ((iF.add iT).add iR)
    (fun x hx => by
      have h1 := sub_pos.2 (hC.th_lt x hx)
      exact ric_point (Q := Qf k x) (i := (1 - th x)⁻¹) (mul_inv_cancel₀ h1.ne') h1 (hC.sym x (Ioo_subset_Icc_self hx))
        (A := Am r ph k x) (Z := Q0m ph k c r0 x) (sg := sgA ph ph1 k M x) (s := fun a => sA r k v a x) (ds := dsA r ph k v x)
        rfl rfl rfl rfl
        (by funext a; fin_cases a <;> rfl) rfl rfl (hC.psd x hx _))
  rw [intervalIntegral.integral_add ((ii_of hX iF).add (ii_of hX iT)) (ii_of hX iR), intervalIntegral.integral_add (ii_of hX iF) (ii_of hX iT), intervalIntegral.integral_const_mul] at key
  refine key.trans ?_
  have z0 : Vf k v 0 = 0 := integral_same
  have hG : sA r k v 3 X = gf (wA r) k v X := rfl
  have hfar := hC.far (r X * Vf k v X) (gf (wA r) k v X)
  have htip := mul_nonneg hC.tip (sq_nonneg (r 0 * v 1 0))
  have h32 := hC.sym X (right_mem_Icc.2 hX) 3 2
  simp only [Fin.sum_univ_four, hG]
  simp only [sA, cons_val_zero, cons_val_one, cons_val, vX, v1X, v00, z0, integral_same, h32]
  linarith

/-! ### The cut-off -/

/-- The cut-off `z = ζ(·/ℓ)` with two continuous derivatives. -/
theorem cut_wgt {w w1 w2 z z1 z2 : ℝ → ℝ} (hw : Wgt X w w1 w2) (hz : ∀ x ∈ Icc 0 X, HasDerivAt z (z1 x) x)
    (hz1 : ∀ x ∈ Icc 0 X, HasDerivAt z1 (z2 x) x) (hz2 : ContinuousOn z2 (Icc 0 X)) :
    Wgt X (fun x => w x * z x ^ 2) (fun x => w1 x * z x ^ 2 + w x * (2 * z x * z1 x))
      (fun x => w2 x * z x ^ 2 + 2 * w1 x * (2 * z x * z1 x) + w x * (2 * (z1 x ^ 2 + z x * z2 x))) := by
  have zc : ContinuousOn z (Icc 0 X) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have z1c : ContinuousOn z1 (Icc 0 X) := fun x hx => (hz1 x hx).continuousAt.continuousWithinAt
  have w0 := hw.cont
  have w1c := hw.cont1
  refine ⟨fun x hx => ?_, by fun_prop, fun x hx => ?_, ?_⟩
  · exact ((hw.der1 x hx).mul ((hz x hx).pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  · have hx' := Ioo_subset_Icc_self hx
    have dz := (hz x hx').hasDerivWithinAt (s := Ioi x)
    have dz1 := (hz1 x hx').hasDerivWithinAt (s := Ioi x)
    exact (((hw.der2 x hx).mul (dz.pow 2)).add ((hw.der1 x hx').hasDerivWithinAt.mul ((dz.const_mul 2).mul dz1))).congr_deriv (by
      simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring)
  · have h1 : IntegrableOn (fun x => w2 x * z x ^ 2) (Icc 0 X) := hw.int2.mul_continuousOn (zc.pow 2) isCompact_Icc
    have h2 : ContinuousOn (fun x => 2 * w1 x * (2 * z x * z1 x) + w x * (2 * (z1 x ^ 2 + z x * z2 x))) (Icc 0 X) := by fun_prop
    refine (h1.add h2.integrableOn_Icc).congr_fun (fun x _ => ?_) measurableSet_Icc
    simp only [Pi.add_apply]; ring

/-- The jet of `v = z u`. -/
def zjet (z z1 z2 : ℝ → ℝ) (u : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => z x * u 0 x
  | 1, x => z1 x * u 0 x + z x * u 1 x
  | 2, x => z2 x * u 0 x + 2 * z1 x * u 1 x + z x * u 2 x
  | _, _ => 0

theorem zjet_jet {z z1 z2 : ℝ → ℝ} {u : ℕ → ℝ → ℝ} (hz : ∀ x ∈ Icc 0 X, HasDerivAt z (z1 x) x)
    (hz1 : ∀ x ∈ Icc 0 X, HasDerivAt z1 (z2 x) x) (hz2 : ContinuousOn z2 (Icc 0 X)) (hu : Jet 2 X u) : Jet 2 X (zjet z z1 z2 u) := by
  have zc : ContinuousOn z (Icc 0 X) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have z1c : ContinuousOn z1 (Icc 0 X) := fun x hx => (hz1 x hx).continuousAt.continuousWithinAt
  have u0 := hu.cont (j := 0) (by norm_num)
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) le_rfl
  refine ⟨fun j hj x hx => ?_, ?_⟩
  · interval_cases j
    · exact (hz x hx).mul (hu.der 0 (by norm_num) x hx)
    · exact (((hz1 x hx).mul (hu.der 0 (by norm_num) x hx)).add ((hz x hx).mul (hu.der 1 (by norm_num) x hx))).congr_deriv (by
        simp only [zjet]; ring)
  · show ContinuousOn (fun x => z2 x * u 0 x + 2 * z1 x * u 1 x + z x * u 2 x) _
    fun_prop

/-- The commutator integrand `F_{w z²}(u) - F_w(z u)` without the transport part. `Vu`, `Vz` are the nonlocal functions of `u`, `z u`. -/
def Com (w w1 w2 z z1 z2 : ℝ → ℝ) (k u : ℕ → ℝ → ℝ) (Vu Vz : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * z1 x * (w x * z1 x + w1 x * z x) * u 1 x ^ 2 - 2 * z1 x * (w x * z1 x + w1 x * z x) * (u 0 x * u 2 x)
    + (4 * w x * z1 x * z2 x + 2 * w1 x * (z x * z2 x + 2 * z1 x ^ 2) + 2 * (w2 x * (z x * z1 x))) * (u 0 x * u 1 x)
    + (w x * z2 x ^ 2 + w2 x * (z x * z2 x) + 2 * w1 x * z1 x * z2 x - w x * k 0 x ^ 2 * z1 x ^ 2
      - z x * z1 x * (w1 x * k 0 x ^ 2 + 2 * w x * k 0 x * k 1 x)) * u 0 x ^ 2
    + 2 * w x * k 0 x * (z x * u 0 x) * (z x * Vu x - Vz x)

/-- Pointwise: the form with weight `w z²` on `u` is the form with weight `w` on `z u` plus the commutator plus the transport term. -/
theorem form_cut_point (w w1 w2 z z1 z2 : ℝ → ℝ) (k u : ℕ → ℝ → ℝ) (Vu Vz : ℝ → ℝ) (c x : ℝ) :
    Fint (fun x => w x * z x ^ 2) (fun x => w1 x * z x ^ 2 + w x * (2 * z x * z1 x))
      (fun x => w2 x * z x ^ 2 + 2 * w1 x * (2 * z x * z1 x) + w x * (2 * (z1 x ^ 2 + z x * z2 x))) k c u Vu x =
    Fint w w1 w2 k c (zjet z z1 z2 u) Vz x + Com w w1 w2 z z1 z2 k u Vu Vz x
      + w x * (z x * z1 x) * (c * x - Qf k x) * u 0 x ^ 2 := by
  simp only [Fint, Com, zjet]
  ring

/-- **Sign of the moving cut-off** (`PROOF.md` §4(a)). `Z = ζ²` with `Z' = 2 z z₁ ≤ 0`, the time derivative of `ζ(x/ℓ(τ))²` is
`-2 z z₁ x ℓ'/ℓ`. If `Q(x) + x D/ℓ ≤ x Q(ℓ)/ℓ`, `D = ℓ' - cℓ + Q(ℓ)`, then transport and motion together are `≤ 0`. -/
theorem moving_nonpos {w z z1 c x Q l l' Ql : ℝ} (hw : 0 ≤ w) (hz : z * z1 ≤ 0) (hl : 0 < l)
    (hD : Q + x * (l' - c * l + Ql) / l ≤ x * Ql / l) : w * (z * z1) * (c * x - Q) + 1 / 2 * (w * (-(2 * z * z1) * (x * l' / l))) ≤ 0 := by
  have e : w * (z * z1) * (c * x - Q) + 1 / 2 * (w * (-(2 * z * z1) * (x * l' / l))) =
      w * (z * z1) * (x * Ql / l - (Q + x * (l' - c * l + Ql) / l)) := by field_simp; ring
  rw [e]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hz) (sub_nonneg.2 hD)

/-- **F-1 of the review.** The feedback uses `g = a - e` (weight `w ζ²`), the certificate `a = g(ζ u)`; a slightly larger feedback constant
absorbs the difference: `K a² - K' (a - e)² ≤ K K'/(K' - K) e²` (`8`, `8.1`: `648 e²`). -/
theorem feedback_split {K K' a e : ℝ} (hK : K < K') : K * a ^ 2 - K' * (a - e) ^ 2 ≤ K * K' / (K' - K) * e ^ 2 := by
  have h := sub_pos.2 hK
  have e1 : K * K' / (K' - K) * e ^ 2 - (K * a ^ 2 - K' * (a - e) ^ 2) = ((K' - K) * a - K' * e) ^ 2 / (K' - K) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg ((K' - K) * a - K' * e)) h.le
  linarith

end

/-- info: 'CWFlow.Hairclip.P2.coer_of_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coer_of_tables

end CWFlow.Hairclip.P2
