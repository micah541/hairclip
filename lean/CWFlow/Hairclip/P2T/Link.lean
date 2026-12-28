import CWFlow.Hairclip.P2T.Norms
import CWFlow.Hairclip.P2.Sup
import CWFlow.Hairclip.P2.Slab4
import CWFlow.Hairclip.P2.Flow
import CWFlow.Hairclip.P2K.Base

/-!
# P2T 11: the link to the shared base (`P2KL/BASE_LINK.md`) and to the norms of the energy argument

`baseOf E U dg XB`: the base arc of the hand-off, from one `P2K.SlabData` at `s = 1`; its structure facts are theorems (`SlabData.fixed`), so
`normCert_of` needs only the numerical clauses `NormNum`. `norms_of_p2`: the norms of `P2.p2_bounds` (`EN`, `E4`, `Mid`) give the hypothesis of
`EnergyOut`, in particular the norm of `u‴` used by the amended `RayCert.h3`.
-/

open Set Real Filter
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Curve CWFlow.Hairclip Step3 MeasureTheory K6 Toolkit

/-- The base arc from a slab at `s = 1`. -/
def baseOf (E : P2K.SlabData) (U : ℕ → ℝ → ℝ) (dg : ℝ → ℝ) (XB : ℝ) : Base where
  ft j x := E.th 1 j x - if j = 0 then π / 2 else 0
  gt x := ∫ y in (0 : ℝ)..x, Complex.exp (((E.th 1 0 y - π / 2 : ℝ) : ℂ) * Complex.I)
  U := U
  dg := dg
  XB := XB

/-- The weights `w σᵃ`. -/
def Wg (r : ℝ → ℝ) (a : ℕ) (x : ℝ) : ℝ := P2.wA r x * P2.sg x ^ a

/-- The numerical clauses of `NormCert`. -/
structure NormNum (b : Base) (W : ℕ → ℝ → ℝ) (n : ℕ → ℝ) (cK cC cF : CylData) : Prop where
  XB_nn : 0 ≤ b.XB
  n_nn : ∀ a ≤ 4, 0 ≤ n a
  pos : ∀ x ∈ Icc 0 b.XB, 0 ≤ b.dg x ∧ (∫ s in (0 : ℝ)..x, (W 0 s)⁻¹) * n 0 ^ 2 ≤ b.dg x ^ 2
  jet : ∀ j ≤ 3, ∀ x ∈ Icc 0 b.XB, ∃ p q m m' : ℝ, p < q ∧ x ∈ Icc p q ∧ Icc p q ⊆ Icc 0 b.XB ∧ 0 < m ∧ 0 < m' ∧
    (∀ y ∈ Icc p q, m ^ 2 ≤ W j y ∧ m' ^ 2 ≤ W (j + 1) y) ∧ 0 ≤ b.U j x ∧
    (n j / m) ^ 2 / (q - p) + 2 * (n j / m) * (n (j + 1) / m') ≤ b.U j x ^ 2
  L2 : ∀ c ∈ [cK, cC, cF], 0 ≤ c.G ∧ ∀ xc ∈ Icc c.a c.b, Icc (xc - c.G) (xc + c.G) ⊆ Icc 0 b.XB ∧ ∃ m s : ℝ, 0 < m ∧ 0 ≤ s ∧
    (∀ y ∈ Icc (xc - c.G) (xc + c.G), m ^ 2 ≤ W 4 y) ∧ ∫ x in (xc - c.G)..(xc + c.G), b.ft 4 x ^ 2 ≤ s ^ 2 ∧ (s + n 4 / m) ^ 2 ≤ c.e3

/-- **Structure facts of the base are theorems.** -/
theorem normCert_of {E : P2K.SlabData} (hM : P2K.SlabData.Mesh E 1) {r : ℝ → ℝ} (rc : Continuous r) (rp : ∀ x, 0 < r x) {U : ℕ → ℝ → ℝ} {dg : ℝ → ℝ}
    {XB : ℝ} {n : ℕ → ℝ} {cK cC cF : CylData} (H : NormNum (baseOf E U dg XB) (Wg r) n cK cC cF) : NormCert (baseOf E U dg XB) (Wg r) n cK cC cF := by
  have F := P2K.SlabData.fixed hM
  have c0 : Continuous (E.th 1 0) := F.jet.cont (by norm_num)
  have cE : Continuous fun y : ℝ => Complex.exp (((E.th 1 0 y - π / 2 : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (c0.sub continuous_const)).mul continuous_const)
  refine
    { XB_nn := H.XB_nn, n_nn := H.n_nn, pos := H.pos, jet := H.jet, L2 := H.L2
      ft_der := fun j hj x _ => ?_
      ft_cont := ?_
      gt_zero := intervalIntegral.integral_same
      gt_der := fun x _ => ?_
      W_cont := fun a _ => ?_
      W_pos := fun a _ x _ => mul_pos (pow_pos (rp x) 2) (pow_pos (P2.sg_pos x) a) }
  · show HasDerivAt (fun x => E.th 1 j x - if j = 0 then π / 2 else 0) (E.th 1 (j + 1) x - if j + 1 = 0 then π / 2 else 0) x
    exact ((F.jet.der j (by omega) x).sub_const _).congr_deriv (by simp)
  · exact ((F.jet.cont (by norm_num) : Continuous (E.th 1 4)).sub continuous_const).continuousOn
  · show HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, Complex.exp (((E.th 1 0 y - π / 2 : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((E.th 1 0 x - if (0 : ℕ) = 0 then π / 2 else 0 : ℝ) : ℂ) * Complex.I)) x
    rw [if_pos rfl]
    exact intervalIntegral.integral_hasDerivAt_right (cE.intervalIntegrable _ _) cE.stronglyMeasurable.stronglyMeasurableAtFilter cE.continuousAt
  · exact ((rc.pow 2).mul (P2.sg_cont.pow a)).continuousOn

/-- A weighted norm on `[0, 1.9 l]` with cut-off bounds the integral without cut-off on `[0, XB]`, `XB ≤ 1.02 l`. -/
theorem norm_drop {l XB A : ℝ} (hl : 0 < l) (h0 : 0 ≤ XB) (hX : XB ≤ 51 / 50 * l) {W W' f f' : ℝ → ℝ} (cW : ContinuousOn W (Icc 0 (19 / 10 * l)))
    (cf : ContinuousOn f (Icc 0 (19 / 10 * l))) (hW : ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ W x)
    (e : ∀ x ∈ Icc 0 XB, W' x * f' x ^ 2 = W x * f x ^ 2) (h : ∫ x in (0 : ℝ)..(19 / 10 * l), W x * f x ^ 2 ≤ A ^ 2) :
    ∫ x in (0 : ℝ)..XB, W' x * f' x ^ 2 ≤ A ^ 2 := by
  have hXl : XB ≤ 19 / 10 * l := by linarith
  rw [intervalIntegral.integral_congr (g := fun x => W x * f x ^ 2) fun x hx => e x (by rwa [uIcc_of_le h0] at hx)]
  refine le_trans (intervalIntegral.integral_mono_interval le_rfl h0 hXl ?_ ?_) h
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => mul_nonneg (hW x (Ioc_subset_Icc_self hx)) (sq_nonneg _))
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (h0.trans hXl)]; exact cW.mul (cf.pow 2))

/-- **The norms `n₀, …, n₄` from the energy argument**: `N₀`, `N₄` and the interpolated norms `Mid` (`P2.sup_bounds`). -/
theorem norms_of_p2 {r : ℝ → ℝ} (rc : Continuous r) {l XB : ℝ} (hl : 0 < l) (h0 : 0 ≤ XB) (hX : XB ≤ 51 / 50 * l) {u : ℕ → ℝ → ℝ}
    (cu : ∀ a ≤ 4, ContinuousOn (u a) (Icc 0 (19 / 10 * l))) {n : ℕ → ℝ} (nn : ∀ a ≤ 4, 0 ≤ n a) (i0 : P2.EN r 0 l u ≤ n 0 ^ 2)
    (i4 : P2.E4 r l u ≤ n 4 ^ 2) (im : P2.Mid r l u (n 1) (n 2) (n 3)) :
    ∀ a ≤ 4, ∫ x in (0 : ℝ)..XB, Wg r a x * u a x ^ 2 ≤ n a ^ 2 := by
  have Y : 0 ≤ 19 / 10 * l := by positivity
  have zc : Continuous (P2.cz l) := continuous_iff_continuousAt.2 fun x => (P2.cz_der l x).continuousAt
  have wc : Continuous (P2.wA r) := rc.pow 2
  have sc := P2.sg_cont
  have wn : ∀ x, 0 ≤ P2.wA r x := fun x => sq_nonneg _
  have z1 : ∀ x ∈ Icc 0 XB, P2.cz l x = 1 := fun x hx => P2.cz_one hl (hx.2.trans hX)
  have pc : ∀ a e, ContinuousOn (P2.pn r l a e) (Icc 0 (19 / 10 * l)) := fun a e => by unfold P2.pn; fun_prop
  have pnn : ∀ a e, ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ P2.pn r l a e x := fun a e x _ =>
    mul_nonneg (wn x) (mul_nonneg (pow_nonneg (P2.sg_pos x).le _) (pow_nonneg (P2.cz_nonneg l x) _))
  have mid : ∀ a e, a ≤ 4 → wl2 (P2.pn r l a e) 0 (19 / 10 * l) (u a) ≤ n a → ∫ x in (0 : ℝ)..XB, Wg r a x * u a x ^ 2 ≤ n a ^ 2 := fun a e ha h =>
    norm_drop hl h0 hX (pc a e) (cu a ha) (pnn a e) (fun x hx => by simp only [Wg, P2.pn, z1 x hx, one_pow, mul_one])
      (by rw [← wl2_sq Y (pnn a e)]; exact pow_le_pow_left₀ (wl2_nonneg _ _ _ _) h 2)
  intro a ha
  interval_cases a
  · have cv : ContinuousOn (P2.vOf l u 0) (Icc 0 (19 / 10 * l)) := by
      show ContinuousOn (fun x => P2.cz l x * u 0 x) _
      exact zc.continuousOn.mul (cu 0 (by norm_num))
    refine norm_drop hl h0 hX wc.continuousOn cv (fun x _ => wn x) (fun x hx => ?_) (by rw [← wl2_sq Y fun x _ => wn x]; exact i0)
    show P2.wA r x * P2.sg x ^ 0 * u 0 x ^ 2 = P2.wA r x * (P2.cz l x * u 0 x) ^ 2
    rw [z1 x hx]; ring
  · exact mid 1 4 (by norm_num) im.1
  · exact mid 2 6 (by norm_num) im.2.1
  · exact mid 3 7 (by norm_num) im.2.2
  · refine norm_drop hl h0 hX (W := P2.om r l) (f := u 4) (by unfold P2.om; fun_prop) (cu 4 le_rfl) (fun x _ =>
      mul_nonneg (wn x) (mul_nonneg (pow_nonneg (P2.sg_pos x).le _) (pow_nonneg (P2.cz_nonneg l x) _))) (fun x hx => ?_) i4
    simp only [Wg, P2.om, z1 x hx, one_pow, mul_one]

/-- The error in the form of `EnergyOut`: flow angle `θ = -scJ` (arm of decreasing parameter), base `th`. -/
theorem armJ_sub (E : P2K.SlabData) (U : ℕ → ℝ → ℝ) (dg : ℝ → ℝ) (XB : ℝ) (γ : ℝ × ℝ → ℂ) (t l : ℝ) (a : ℕ) (x : ℝ) :
    armJ γ t l a x - (baseOf E U dg XB).ft a x = P2.uOf (fun j x => -P2.scJ γ π t l j x) (E.th 1) a x := by
  show (-P2.scJ γ π t l a x - if a = 0 then π / 2 else 0) - (E.th 1 a x - if a = 0 then π / 2 else 0) = -P2.scJ γ π t l a x - E.th 1 a x
  ring

/-- **What is left of `EnergyOut`**, in the notation of `P2`: norms at one time. -/
theorem energy_norms {E : P2K.SlabData} (hM : P2K.SlabData.Mesh E 1) {r : ℝ → ℝ} (rc : Continuous r) {U : ℕ → ℝ → ℝ} {dg : ℝ → ℝ} {XB : ℝ} (h0 : 0 ≤ XB)
    (hX : XB ≤ 51 / 50 * E.l 1) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) {t l : ℝ} (ht : t ∈ I) {n : ℕ → ℝ} (nn : ∀ a ≤ 4, 0 ≤ n a)
    (i0 : P2.EN r 0 (E.l 1) (P2.uOf (fun j x => -P2.scJ γ π t l j x) (E.th 1)) ≤ n 0 ^ 2)
    (i4 : P2.E4 r (E.l 1) (P2.uOf (fun j x => -P2.scJ γ π t l j x) (E.th 1)) ≤ n 4 ^ 2)
    (im : P2.Mid r (E.l 1) (P2.uOf (fun j x => -P2.scJ γ π t l j x) (E.th 1)) (n 1) (n 2) (n 3)) :
    ∀ a ≤ 4, ∫ x in (0 : ℝ)..XB, Wg r a x * (armJ γ t l a x - (baseOf E U dg XB).ft a x) ^ 2 ≤ n a ^ 2 := fun a ha => by
  have F := P2K.SlabData.fixed hM
  have := norms_of_p2 rc F.lpos h0 hX (fun a ha => ?_) nn i0 i4 im a ha
  · simpa only [armJ_sub] using this
  · have c1 : Continuous (P2.scJ γ π t l a) := continuous_iff_continuousAt.2 fun x => (P2.scJ_der h t l ht a x).continuousAt
    exact (c1.neg.sub (F.jet.cont (by omega))).continuousOn

/-- info: 'CWFlow.Hairclip.P2T.normCert_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms normCert_of
/-- info: 'CWFlow.Hairclip.P2T.energy_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms energy_norms

end CWFlow.Hairclip.P2T
