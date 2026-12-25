import CWFlow.Hairclip.P2T.Jets
import CWFlow.Hairclip.Defs2Families
import CWFlow.Hairclip.Gauge.Gauge

/-!
# P2T 3: graph arcs over the cylinders of the Lemma O families (T7 of `P2NEW/PROOF_v2.md`)

One centre, one time. The arc is given by its tangent angle (`Arc`), the centre is `x = 0`. From bounds of the curvature jets on `|x| ≤ G`:
the points of the cylinder near the centre form one parameter interval (`ArcAt`), and the graph has the jets `Hj` (`cylArc`).
`oData_of_arc`, `k4_of_arc`: the clauses `OData` and `K4At` from rational inequalities `CylNum`.
The highest jet enters only through `∫ φ⁗²`.
-/

open Set Real Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate Interval

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Curve CWFlow.Hairclip Step3 Gauge Chart

namespace Arc

variable {c : ℝ → ℂ} {v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}

theorem c_deriv (A : Arc c v P φ) (x : ℝ) :
    deriv c (P x) = ((v / deriv P x : ℝ) : ℂ) * Complex.exp ((φ 0 x : ℂ) * Complex.I) := by
  have h1 := (A.cd (P x)).hasDerivAt.scomp x (A.Ps.differentiable (by simp) x).hasDerivAt
  have h2 : deriv P x • deriv c (P x) = (v : ℂ) * Complex.exp ((φ 0 x : ℂ) * Complex.I) := h1.unique (A.tan x)
  have hp : ((deriv P x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (A.Pne x)
  rw [Complex.real_smul] at h2
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hp, mul_comm]; exact h2

/-- The unit tangent in the direction of increasing parameter. -/
theorem c_unit (A : Arc c v P φ) {x : ℝ} (hP : 0 < deriv P x) :
    deriv c (P x) / (‖deriv c (P x)‖ : ℂ) = Complex.exp ((φ 0 x : ℂ) * Complex.I) := by
  have h0 : 0 < v / deriv P x := div_pos A.v_pos hP
  rw [A.c_deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 h0.ne')

end Arc

/-- `|φ(x) − φ(0)| ≤ k₀|x|`. -/
theorem angle_le {φ : ℕ → ℝ → ℝ} (hφ : ∀ j x, HasDerivAt (φ j) (φ (j + 1) x) x) {k0 G : ℝ} (hk : ∀ x, |x| ≤ G → |φ 1 x| ≤ k0) {x : ℝ}
    (hx : |x| ≤ G) : |φ 0 x - φ 0 0| ≤ k0 * |x| := by
  have h := (convex_Icc (-G) G).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ 0) (C := k0)
    (fun y _ => (hφ 0 y).hasDerivWithinAt) (fun y hy => hk y (abs_le.2 hy))
    (show (0 : ℝ) ∈ Icc (-G) G from ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩) (abs_le.1 hx)
  simpa [Real.norm_eq_abs] using h

theorem cos_low {ψ ψm : ℝ} (h : |ψ| ≤ ψm) : 1 - ψm ^ 2 / 2 ≤ cos ψ := by
  have h2 : ψ ^ 2 ≤ ψm ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]

/-- **T7, geometry.** The arc through the centre `x = 0` is a graph arc over the cylinder, with the jets of T3. -/
theorem cylArc {γ : ℝ × ℝ → ℂ} {t₁ v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc (fun θ => γ (t₁, θ)) v P φ)
    (hP : ∀ x, 0 < deriv P x) {C : Cyl} (hz : C.z0 = γ (t₁, P 0)) (he : C.e = Complex.exp ((φ 0 0 : ℂ) * Complex.I)) {G ψm : ℝ}
    (hG : 0 < G) (hψ : ∀ x, |x| ≤ G → |φ 0 x - φ 0 0| ≤ ψm) (hc : 0 < 1 - ψm ^ 2 / 2) (hreach : C.X < v / C.L * G * (1 - ψm ^ 2 / 2)) :
    ∃ ya yb : ℝ, -G < ya ∧ ya < yb ∧ yb < G ∧ ArcAt γ C t₁ (P 0) (P ya) (P yb) ∧
      ∃ m : ℝ → ℝ, m ya = -C.X ∧ m yb = C.X ∧ (∀ x, HasDerivAt m (v / C.L * cos (φ 0 x - φ 0 0)) x) ∧
        ∀ j, 1 ≤ j → j ≤ 5 → ∀ x ∈ Icc ya yb, LemmaO.dx C.X (h0Fn γ C t₁ (P ya) (P yb)) j 0 (m x) = Hj φ (v / C.L) (φ 0 0) j x := by
  set β := φ 0 0 with hβ
  set z₀ := γ (t₁, P 0) with hz₀
  have hL := C.L_pos
  have hX := C.X_pos
  have hv := A.v_pos
  set c : ℝ → ℂ := fun θ => γ (t₁, θ) with hcd
  set r := v / C.L with hr
  have hr0 : 0 < r := div_pos hv hL
  set m : ℝ → ℝ := fun x => Arc.xi c P β z₀ x / C.L with hm
  have hmd : ∀ x, HasDerivAt m (r * cos (φ 0 x - β)) x := fun x =>
    ((A.xi_deriv β z₀ x).div_const C.L).congr_deriv (by rw [hr]; ring)
  have hcosl : ∀ x, |x| ≤ G → 1 - ψm ^ 2 / 2 ≤ cos (φ 0 x - β) := fun x hx => cos_low (hψ x hx)
  have hcos : ∀ x, |x| ≤ G → 0 < cos (φ 0 x - β) := fun x hx => hc.trans_le (hcosl x hx)
  have hm0 : m 0 = 0 := by simp [hm, Arc.xi, hz₀, hcd]
  have hmono : StrictMonoOn m (Icc (-G) G) := mono_of_pos (fun x _ => hmd x) fun x hx => mul_pos hr0 (hcos x (abs_le.2 hx))
  have hlow := (convex_Icc (-G) G).mul_sub_le_image_sub_of_le_deriv (f := m) (C := r * (1 - ψm ^ 2 / 2))
    (fun x _ => (hmd x).continuousAt.continuousWithinAt) (fun x _ => (hmd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hmd x).deriv]; exact mul_le_mul_of_nonneg_left (hcosl x (abs_le.2 (interior_subset hx : x ∈ Icc (-G) G))) hr0.le)
  have mC : (0 : ℝ) ∈ Icc (-G) G := ⟨by linarith, hG.le⟩
  have h1 := hlow _ (left_mem_Icc.2 (by linarith)) _ mC (by linarith)
  have h2 := hlow _ mC _ (right_mem_Icc.2 (by linarith)) hG.le
  rw [hm0] at h1 h2
  have hmc : ContinuousOn m (Icc (-G) G) := fun x _ => (hmd x).continuousAt.continuousWithinAt
  obtain ⟨ya, hya, hya'⟩ := intermediate_value_Ioo (by linarith : -G ≤ 0) (hmc.mono (Icc_subset_Icc_right hG.le))
    (show -C.X ∈ Ioo (m (-G)) (m 0) by rw [hm0]; constructor <;> nlinarith)
  obtain ⟨yb, hyb, hyb'⟩ := intermediate_value_Ioo hG.le (hmc.mono (Icc_subset_Icc_left (by linarith)))
    (show C.X ∈ Ioo (m 0) (m G) by rw [hm0]; constructor <;> nlinarith)
  have hab : ya < yb := hya.2.trans hyb.1
  have hsub : ∀ x ∈ Icc ya yb, |x| ≤ G := fun x hx => abs_le.2 ⟨by linarith [hx.1, hya.1], by linarith [hx.2, hyb.2]⟩
  have hPm : StrictMono P := strictMono_of_deriv_pos hP
  -- coordinates in the cylinder
  have hxi : ∀ x, xiOf C γ (t₁, P x) = C.L * m x := fun x => by
    simp only [xiOf, Cyl.xi, hm, Arc.xi, hcd, hz, he]; field_simp
  have hpθ : ∀ x, |x| ≤ G → 0 < pθ (xiOf C γ) (t₁, P x) := fun x hx => by
    have hpos : 0 < v / deriv P x := div_pos hv (hP x)
    have h3 : HasDerivAt (fun u => xiOf C γ (t₁, u)) (v / deriv P x * cos (φ 0 x - β)) (P x) := by
      have h4 := (((A.cd (P x)).hasDerivAt.sub_const z₀).mul_const (conj (Complex.exp ((β : ℂ) * Complex.I))))
      have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (P x) h4
      refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      · rw [Complex.reCLM_apply, A.c_deriv, ← Complex.exp_conj, mul_assoc, ← Complex.exp_add, Complex.re_ofReal_mul,
          show (φ 0 x : ℂ) * Complex.I + (starRingEnd ℂ) ((β : ℂ) * Complex.I) = ((φ 0 x - β : ℝ) : ℂ) * Complex.I by simp; ring,
          Complex.exp_ofReal_mul_I_re]
      · simp only [xiOf, Cyl.xi, hz, he, Function.comp, Complex.reCLM_apply, hcd]
    show 0 < deriv (fun u => xiOf C γ (t₁, u)) (P x)
    rw [h3.deriv]; exact mul_pos hpos (hcos x hx)
  have hgr : GraphArc γ C t₁ t₁ (fun _ => P ya) (fun _ => P yb) := by
    refine ⟨continuousOn_const, continuousOn_const, fun _ _ => hPm.monotone hab.le, fun t ht u hu => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · obtain rfl : t = t₁ := le_antisymm ht.2 ht.1
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le A.Ps.continuous.continuousOn hu
      exact hpθ x (hsub x hx)
    · obtain rfl : t = t₁ := le_antisymm ht.2 ht.1
      rw [hxi, hya']; ring
    · obtain rfl : t = t₁ := le_antisymm ht.2 ht.1
      rw [hxi, hyb']; ring
  refine ⟨ya, yb, hya.1, hab, hyb.2, ⟨hgr, hPm.monotone hya.2.le, hPm.monotone hyb.1.le⟩, m, hya', hyb', hmd, ?_⟩
  -- the graph function along the arc
  set h := h0Fn γ C t₁ (P ya) (P yb) with hh
  have hstd := monoArc_std C hgr
  have h0 : ∀ x ∈ Icc ya yb, h (0, m x) = Arc.eta c P β z₀ x / C.L := fun x hx => by
    have hmx : m x ∈ Icc (-C.X) C.X := by
      rw [← hya', ← hyb']
      have hI : ∀ y ∈ Icc ya yb, y ∈ Icc (-G) G := fun y hy => abs_le.1 (hsub y hy)
      exact ⟨hmono.monotoneOn (hI _ (left_mem_Icc.2 hab.le)) (hI x hx) hx.1, hmono.monotoneOn (hI x hx) (hI _ (right_mem_Icc.2 hab.le)) hx.2⟩
    have hz' : t₁ + C.L ^ 4 * 0 = t₁ := by ring
    have hpar := hstd.eq_invCoord (t := 0) (y := m x) (u := P x) ⟨le_rfl, by simp⟩ hmx ⟨hPm.monotone hx.1, hPm.monotone hx.2⟩ (by
      show (stdCurve γ C t₁ (0, P x)).re = m x
      have := hxi x
      simp only [xiOf, Cyl.xi] at this
      simp only [stdCurve, hz', Complex.div_ofReal_re, this]
      field_simp)
    show (stdCurve γ C t₁ (0, stdParam γ C t₁ (fun _ => P ya) (fun _ => P yb) (0, m x))).im = _
    unfold stdParam
    simp only
    rw [← hpar]
    simp only [stdCurve, hz', Complex.div_ofReal_im, Arc.eta, hz, he, hcd]
  have key := graphJets (n := 5) (G := fun j x => if j = 0 then Arc.eta c P β z₀ x / C.L else Hj φ r β j x) (h := fun y => h (0, y))
    hab (fun x _ => hmd x) (by
      have : Continuous fun x => r * cos (φ 0 x - β) := continuous_const.mul (Real.continuous_cos.comp ((A.cont 0).sub continuous_const))
      exact this.continuousOn)
    (fun x hx => mul_pos hr0 (hcos x (hsub x hx)))
    (fun j hj x hx => by
      have hcx := (hcos x (hsub x hx)).ne'
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [if_true, Nat.zero_add, one_ne_zero, if_false]
        refine ((A.eta_deriv β z₀ x).div_const C.L).congr_deriv ?_
        simp only [Hj, Hpoly, Real.tan_eq_sin_div_cos, hr]; field_simp
      · simp only [hj0.ne', if_false, Nat.succ_ne_zero]
        exact Hj_deriv A.jet hr0.ne' hcx hj0 hj)
    (fun x hx => by simp only [if_true]; exact h0 x hx)
  intro j h1j h5j x hx
  have := key j h5j x hx
  rw [hya', hyb'] at this
  rw [if_neg (by omega)] at this
  exact this

/-! ### Bounds -/

/-- The lower-order part of `h⁽⁵⁾/q⁶`. -/
def Rpoly (t q K0 K1 K2 : ℝ) : ℝ :=
  15 * K0 * K2 * t + 10 * K1 ^ 2 * t + 19 * K0 ^ 2 * K1 * q ^ 2 + 86 * K0 ^ 2 * K1 * t ^ 2 + 60 * K0 ^ 4 * t ^ 3 + 45 * K0 ^ 4 * t * q ^ 2

/-- The jets `h′, …, h⁗` and the remainder are bounded by the same polynomials at the bounds. -/
theorem Hpoly_le {t q K0 K1 K2 K3 T Q κ0 κ1 κ2 : ℝ} (ht : |t| ≤ T) (hq0 : 0 ≤ q) (hq : q ≤ Q) (h0 : |K0| ≤ κ0) (h1 : |K1| ≤ κ1)
    (h2 : |K2| ≤ κ2) : (∀ j ≤ 4, |Hpoly t q K0 K1 K2 K3 j| ≤ Hpoly T Q κ0 κ1 κ2 0 j) ∧ |Rpoly t q K0 K1 K2| ≤ Rpoly T Q κ0 κ1 κ2 := by
  have hT := (abs_nonneg _).trans ht
  have hQ := hq0.trans hq
  have k0 := (abs_nonneg _).trans h0
  have k1 := (abs_nonneg _).trans h1
  have k2 := (abs_nonneg _).trans h2
  have hqa : |q| ≤ Q := by rwa [abs_of_nonneg hq0]
  have M : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have D : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a + b| ≤ A + B := fun ha hb => (abs_add_le _ _).trans (add_le_add ha hb)
  have W : ∀ {a A : ℝ} (n : ℕ), |a| ≤ A → |a ^ n| ≤ A ^ n := fun n ha => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha n
  have N : ∀ n : ℕ, |(n : ℝ)| ≤ n := fun n => (abs_of_nonneg (Nat.cast_nonneg n)).le
  have n3 := N 3
  have n10 := N 10
  have n12 := N 12
  have n15 := N 15
  have n19 := N 19
  have n86 := N 86
  have n60 := N 60
  have n45 := N 45
  push_cast at n3 n10 n12 n15 n19 n86 n60 n45
  refine ⟨fun j hj => ?_, ?_⟩
  · interval_cases j
    · simp [Hpoly]
    · exact ht
    · exact M (W 3 hqa) h0
    · exact M (W 4 hqa) (D h1 (M (M n3 (W 2 h0)) ht))
    · exact M (W 5 hqa) (D (D (D h2 (M (M (M n10 h0) h1) ht)) (M (M n12 (W 3 h0)) (W 2 ht))) (M (M n3 (W 3 h0)) (W 2 hqa)))
  · exact D (D (D (D (D (M (M (M n15 h0) h2) ht) (M (M n10 (W 2 h1)) ht)) (M (M (M n19 (W 2 h0)) h1) (W 2 hqa)))
      (M (M (M n86 (W 2 h0)) h1) (W 2 ht))) (M (M n60 (W 4 h0)) (W 3 ht))) (M (M (M n45 (W 4 h0)) ht) (W 2 hqa))

/-- **The rational inequalities of one cylinder.** `k₀, k₁, k₂` bound `|φ′|, |φ″|, |φ‴|` on `|x| ≤ G`, `e₃` bounds `∫_{-G}^{G} φ⁗²`;
`r₀ ≤ v/L ≤ r₁`. `Q` bounds `1/cos ψ`, `κ_j` the curvature jets in cylinder units. -/
structure CylNum (X k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2 : ℝ) : Prop where
  G_pos : 0 < G
  r0_pos : 0 < r0
  k0_nn : 0 ≤ k0
  Q_ge : 1 ≤ Q * (1 - (k0 * G) ^ 2 / 2)
  Q_pos : 0 < Q
  reach : X < r0 * G * (1 - (k0 * G) ^ 2 / 2)
  κ0_ge : k0 ≤ κ0 * r0
  κ1_ge : k1 ≤ κ1 * r0 ^ 2
  κ2_ge : k2 ≤ κ2 * r0 ^ 3

/-- The bound of `h^{(j)}`, `j ≤ 4`. -/
def cylB (k0 G Q κ0 κ1 κ2 : ℝ) (j : ℕ) : ℝ := Hpoly (Q * (k0 * G)) Q κ0 κ1 κ2 0 j

/-- The bound of `∫ (h⁽⁵⁾)²`. -/
def cylB5 (k0 e3 G r0 r1 Q κ0 κ1 κ2 : ℝ) : ℝ := 2 * Q ^ 11 * (e3 / r0 ^ 7 + 2 * G * r1 * Rpoly (Q * (k0 * G)) Q κ0 κ1 κ2 ^ 2)

/-- **T7.** The arc through the centre and the bounds of its jets. -/
theorem cylBounds {γ : ℝ × ℝ → ℂ} {t₁ v : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc (fun θ => γ (t₁, θ)) v P φ)
    (hP : ∀ x, 0 < deriv P x) {C : Cyl} (hz : C.z0 = γ (t₁, P 0)) (he : C.e = Complex.exp ((φ 0 0 : ℂ) * Complex.I))
    {k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2 : ℝ} (N : CylNum C.X k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2) (hr0 : r0 ≤ v / C.L) (hr1 : v / C.L ≤ r1)
    (h1 : ∀ x, |x| ≤ G → |φ 1 x| ≤ k0) (h2 : ∀ x, |x| ≤ G → |φ 2 x| ≤ k1) (h3 : ∀ x, |x| ≤ G → |φ 3 x| ≤ k2)
    (h4 : ∫ x in (-G)..G, φ 4 x ^ 2 ≤ e3) :
    ∃ a b : ℝ, ArcAt γ C t₁ (P 0) a b ∧
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ y ∈ Icc (-C.X) C.X, |LemmaO.dx C.X (h0Fn γ C t₁ a b) j 0 y| ≤ cylB k0 G Q κ0 κ1 κ2 j) ∧
      ∫ y in (-C.X)..C.X, LemmaO.dx C.X (h0Fn γ C t₁ a b) 5 0 y ^ 2 ≤ cylB5 k0 e3 G r0 r1 Q κ0 κ1 κ2 := by
  obtain ⟨hG, hr00, hk0, hQ1, hQ0, hre, hκ0, hκ1, hκ2⟩ := N
  set ψm := k0 * G with hψm
  have hψm0 : 0 ≤ ψm := by positivity
  have hψ : ∀ x, |x| ≤ G → |φ 0 x - φ 0 0| ≤ ψm := fun x hx => (angle_le A.jet h1 hx).trans (mul_le_mul_of_nonneg_left hx hk0)
  have hc : 0 < 1 - ψm ^ 2 / 2 := by
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hQ0.le (not_lt.1 hn)]
  set r := v / C.L with hr
  have hrp : 0 < r := hr00.trans_le hr0
  obtain ⟨ya, yb, g1, g2, g3, harc, m, ma, mb, hmd, hj⟩ := cylArc A hP hz he hG hψ hc (hre.trans_le (by gcongr))
  have hsub : ∀ x ∈ Icc ya yb, |x| ≤ G := fun x hx => abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcl : ∀ x ∈ Icc ya yb, 1 - ψm ^ 2 / 2 ≤ cos (φ 0 x - φ 0 0) := fun x hx => cos_low (hψ x (hsub x hx))
  have hcp : ∀ x ∈ Icc ya yb, 0 < cos (φ 0 x - φ 0 0) := fun x hx => hc.trans_le (hcl x hx)
  have hq : ∀ x ∈ Icc ya yb, (cos (φ 0 x - φ 0 0))⁻¹ ≤ Q := fun x hx => by
    rw [inv_le_iff_one_le_mul₀ (hcp x hx)]
    exact hQ1.trans (mul_le_mul_of_nonneg_left (hcl x hx) hQ0.le)
  have ht : ∀ x ∈ Icc ya yb, |Real.tan (φ 0 x - φ 0 0)| ≤ Q * ψm := fun x hx => by
    rw [Real.tan_eq_sin_div_cos, div_eq_inv_mul, abs_mul, abs_of_pos (inv_pos.2 (hcp x hx))]
    exact mul_le_mul (hq x hx) ((Real.abs_sin_le_abs).trans (hψ x (hsub x hx))) (abs_nonneg _) hQ0.le
  have hKb : ∀ (i : ℕ) (k κ : ℝ), (∀ x, |x| ≤ G → |φ (i + 1) x| ≤ k) → k ≤ κ * r0 ^ (i + 1) → ∀ x ∈ Icc ya yb, |Kj φ r i x| ≤ κ :=
    fun i k κ hk hκ x hx => by
      have hk' := hk x (hsub x hx)
      have hκ' : 0 ≤ κ := by
        by_contra hn
        have : κ * r0 ^ (i + 1) < 0 := mul_neg_of_neg_of_pos (not_le.1 hn) (by positivity)
        linarith [abs_nonneg (φ (i + 1) x)]
      unfold Kj
      rw [abs_div, abs_of_pos (by positivity : 0 < r ^ (i + 1)), div_le_iff₀ (by positivity)]
      exact (hk'.trans hκ).trans (by gcongr)
  have hB := fun x (hx : x ∈ Icc ya yb) => Hpoly_le (K3 := Kj φ r 3 x) (ht x hx) (inv_pos.2 (hcp x hx)).le (hq x hx)
    (hKb 0 k0 κ0 h1 (by simpa using hκ0) x hx) (hKb 1 k1 κ1 h2 hκ1 x hx) (hKb 2 k2 κ2 h3 hκ2 x hx)
  refine ⟨P ya, P yb, harc, fun j h1j h4j y hy => ?_, ?_⟩
  · rw [← ma, ← mb] at hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc g2.le (fun x _ => (hmd x).continuousAt.continuousWithinAt) hy
    rw [hj j h1j (by omega) x hx]
    exact (hB x hx).1 j h4j
  · have hcv := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := ya) (b := yb) (f := m) (f' := fun x => r * cos (φ 0 x - φ 0 0))
      (g := fun y => LemmaO.dx C.X (h0Fn γ C t₁ (P ya) (P yb)) 5 0 y ^ 2) (fun x _ => (hmd x).continuousAt.continuousWithinAt)
      (fun x _ => hmd x) (fun x hx => by
        rw [min_eq_left g2.le, max_eq_right g2.le] at hx
        exact mul_nonneg hrp.le (hcp x (Ioo_subset_Icc_self hx)).le)
    rw [ma, mb] at hcv
    rw [← hcv]
    set Rb := Rpoly (Q * ψm) Q κ0 κ1 κ2 with hRb
    have hφ4 : Continuous (φ 4) := A.cont 4
    have hmaj : ∀ x ∈ Icc ya yb, ((fun y => LemmaO.dx C.X (h0Fn γ C t₁ (P ya) (P yb)) 5 0 y ^ 2) ∘ m) x * (r * cos (φ 0 x - φ 0 0))
        ≤ 2 * Q ^ 11 * (φ 4 x ^ 2 / r0 ^ 7 + r1 * Rb ^ 2) := fun x hx => by
      simp only [Function.comp]
      rw [hj 5 (by norm_num) le_rfl x hx]
      have hcx := hcp x hx
      set q := (cos (φ 0 x - φ 0 0))⁻¹ with hqd
      have hq0 : 0 < q := inv_pos.2 hcx
      have hqc : q * cos (φ 0 x - φ 0 0) = 1 := inv_mul_cancel₀ hcx.ne'
      set R' := Rpoly (Real.tan (φ 0 x - φ 0 0)) q (Kj φ r 0 x) (Kj φ r 1 x) (Kj φ r 2 x) with hR'
      have hR2 : R' ^ 2 ≤ Rb ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx).2 2
      have e1 : Hj φ r (φ 0 0) 5 x = q ^ 6 * (Kj φ r 3 x + R') := rfl
      rw [e1, show (q ^ 6 * (Kj φ r 3 x + R')) ^ 2 * (r * cos (φ 0 x - φ 0 0)) = q ^ 11 * ((Kj φ r 3 x + R') ^ 2 * r) * (q * cos (φ 0 x - φ 0 0)) by ring,
        hqc, mul_one]
      have e2 : (Kj φ r 3 x + R') ^ 2 * r ≤ 2 * (φ 4 x ^ 2 / r0 ^ 7 + r1 * Rb ^ 2) := by
        have e3 : (Kj φ r 3 x) ^ 2 * r = φ 4 x ^ 2 / r ^ 7 := by unfold Kj; field_simp; ring
        have e4 : φ 4 x ^ 2 / r ^ 7 ≤ φ 4 x ^ 2 / r0 ^ 7 := by gcongr
        have e5 : R' ^ 2 * r ≤ Rb ^ 2 * r1 := mul_le_mul hR2 hr1 hrp.le (sq_nonneg _)
        have e6 : 0 ≤ (Kj φ r 3 x - R') ^ 2 * r := by positivity
        nlinarith
      calc q ^ 11 * ((Kj φ r 3 x + R') ^ 2 * r) ≤ Q ^ 11 * (2 * (φ 4 x ^ 2 / r0 ^ 7 + r1 * Rb ^ 2)) :=
            mul_le_mul (pow_le_pow_left₀ hq0.le (hq x hx) 11) e2 (by positivity) (by positivity)
        _ = _ := by ring
    have hnn : ∀ x ∈ Icc ya yb, 0 ≤ ((fun y => LemmaO.dx C.X (h0Fn γ C t₁ (P ya) (P yb)) 5 0 y ^ 2) ∘ m) x * (r * cos (φ 0 x - φ 0 0)) :=
      fun x hx => mul_nonneg (sq_nonneg _) (mul_nonneg hrp.le (hcp x hx).le)
    have hmc : Continuous fun x => 2 * Q ^ 11 * (φ 4 x ^ 2 / r0 ^ 7 + r1 * Rb ^ 2) := by fun_prop
    have hr1p : 0 < r1 := hrp.trans_le hr1
    calc _ ≤ ∫ x in ya..yb, 2 * Q ^ 11 * (φ 4 x ^ 2 / r0 ^ 7 + r1 * Rb ^ 2) := by
          rw [intervalIntegral.integral_of_le g2.le, intervalIntegral.integral_of_le g2.le]
          refine integral_mono_of_nonneg ?_ ((hmc.integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_
          · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hnn x (Ioc_subset_Icc_self hx))
          · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hmaj x (Ioc_subset_Icc_self hx))
      _ ≤ ∫ x in (-G)..G, 2 * Q ^ 11 * (φ 4 x ^ 2 / r0 ^ 7 + r1 * Rb ^ 2) :=
          intervalIntegral.integral_mono_interval g1.le g2.le g3.le (Eventually.of_forall fun x => by
            simp only [Pi.zero_apply]; positivity) (hmc.intervalIntegrable _ _)
      _ = 2 * Q ^ 11 * ((∫ x in (-G)..G, φ 4 x ^ 2) / r0 ^ 7 + 2 * G * r1 * Rb ^ 2) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((by fun_prop : Continuous fun x => φ 4 x ^ 2 / r0 ^ 7).intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ _ := by unfold cylB5; gcongr

/-- The remaining rational inequalities for the data `OData` of a family member. -/
structure FamNum (F : OFamily) (k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2 : ℝ) : Prop where
  cyl : CylNum F.X k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2
  s0 : cylB k0 G Q κ0 κ1 κ2 1 ≤ F.s0
  m2 : cylB k0 G Q κ0 κ1 κ2 2 ≤ F.m2
  n3 : 2 * F.X * cylB k0 G Q κ0 κ1 κ2 3 ^ 2 ≤ F.n3 ^ 2
  M : ∀ j, 1 ≤ j → j ≤ 4 → cylB k0 G Q κ0 κ1 κ2 j ≤ F.M
  M5 : cylB5 k0 e3 G r0 r1 Q κ0 κ1 κ2 ≤ F.M ^ 2

/-- **T7, families.** The member with centre `P 0` satisfies the clause of `OHandOff`. -/
theorem oData_of_arc {F : OFamily} {γ : ℝ × ℝ → ℂ} {t₁ v lam1 : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc (fun θ => γ (t₁, θ)) v P φ)
    (hP : ∀ x, 0 < deriv P x) {k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2 : ℝ} (N : FamNum F k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2)
    (hr0 : r0 ≤ v / (F.Lrel * lam1)) (hr1 : v / (F.Lrel * lam1) ≤ r1)
    (h1 : ∀ x, |x| ≤ G → |φ 1 x| ≤ k0) (h2 : ∀ x, |x| ≤ G → |φ 2 x| ≤ k1) (h3 : ∀ x, |x| ≤ G → |φ 3 x| ≤ k2)
    (h4 : ∫ x in (-G)..G, φ 4 x ^ 2 ≤ e3) :
    ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) (P 0) (F.Lrel * lam1) F.X C → ∃ a b : ℝ, ArcAt γ C t₁ (P 0) a b ∧ OData F γ C t₁ a b := by
  rintro C ⟨cz, ce, cL, cX⟩
  rw [A.c_unit (hP 0)] at ce
  obtain ⟨a, b, harc, hj, h5⟩ := cylBounds A hP cz ce (cX.symm ▸ N.cyl) (cL.symm ▸ hr0) (cL.symm ▸ hr1) h1 h2 h3 h4
  refine ⟨a, b, harc, ⟨fun j h1j h4j y hy => (hj j h1j h4j y hy).trans (N.M j h1j h4j), h5.trans N.M5⟩,
    fun y hy => (hj 1 le_rfl (by norm_num) y hy).trans N.s0, fun y hy => (hj 2 (by norm_num) (by norm_num) y hy).trans N.m2, ?_⟩
  have hX := C.X_pos
  have hb := fun y hy => hj 3 (by norm_num) (by norm_num) y hy
  have hle : ∀ y ∈ Ι (-C.X) C.X, ‖LemmaO.dx C.X (h0Fn γ C t₁ a b) 3 0 y ^ 2‖ ≤ cylB k0 G Q κ0 κ1 κ2 3 ^ 2 := fun y hy => by
    rw [uIoc_of_le (by linarith)] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y (Ioc_subset_Icc_self hy)) 2
  have h6 := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [show |C.X - -C.X| = 2 * C.X by rw [abs_of_pos (by linarith)]; ring] at h6
  refine (le_abs_self _).trans (h6.trans ?_)
  rw [cX, mul_comm]; exact N.n3

/-- **T7, `h3_K4`.** -/
theorem k4_of_arc {γ : ℝ × ℝ → ℂ} {t₁ v lam1 : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc (fun θ => γ (t₁, θ)) v P φ)
    (hP : ∀ x, 0 < deriv P x) {k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2 : ℝ} (N : CylNum 3 k0 k1 k2 e3 G r0 r1 Q κ0 κ1 κ2)
    (hK : cylB k0 G Q κ0 κ1 κ2 4 ≤ 6 / 100) (hr0 : r0 ≤ v / (50 * lam1)) (hr1 : v / (50 * lam1) ≤ r1)
    (h1 : ∀ x, |x| ≤ G → |φ 1 x| ≤ k0) (h2 : ∀ x, |x| ≤ G → |φ 2 x| ≤ k1) (h3 : ∀ x, |x| ≤ G → |φ 3 x| ≤ k2)
    (h4 : ∫ x in (-G)..G, φ 4 x ^ 2 ≤ e3) : K4At γ t₁ lam1 (P 0) := by
  rintro C ⟨cz, ce, cL, cX⟩
  rw [A.c_unit (hP 0)] at ce
  obtain ⟨a, b, harc, hj, -⟩ := cylBounds A hP cz ce (cX.symm ▸ N) (cL.symm ▸ hr0) (cL.symm ▸ hr1) h1 h2 h3 h4
  exact ⟨a, b, harc, fun y hy => (hj 4 (by norm_num) le_rfl y hy).trans hK⟩

/-- info: 'CWFlow.Hairclip.P2T.oData_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms oData_of_arc
/-- info: 'CWFlow.Hairclip.P2T.k4_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k4_of_arc

end CWFlow.Hairclip.P2T
