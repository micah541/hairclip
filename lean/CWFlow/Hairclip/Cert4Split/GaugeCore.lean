import CWFlow.Hairclip.Cert4Split.GaugeJet
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Normalised arclength, its inverse, the angle and the clock (unit GAUGEL)

One-dimensional part of the link A2, without geometry. `v` is the speed `|γ_θ|`, `q = κ v`, `ev = v_t`, `qt = ∂_t ∫₀^θ q`.
`aF` is the normalised arclength, `pF` its inverse in `θ`, `ThF = ∫₀^{p} q - α` the angle fluctuation, `clk` the clock `S`.
-/

open Set Function Real MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.Cert4Split

open CWFlow.Curve

/-- Primitive in `θ` from `0`. -/
def PF (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := ∫ u in (0 : ℝ)..q.2, f (q.1, u)
/-- Length. -/
def ellF (v : ℝ × ℝ → ℝ) (t : ℝ) : ℝ := PF v (t, 2 * π)
/-- Normalised arclength. -/
def aF (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := 2 * π / ellF v q.1 * PF v q
/-- Its inverse in `θ`. -/
def pF (v : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := invFun (fun θ => aF v (q.1, θ)) q.2
/-- The angle fluctuation. -/
def ThF (v q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := PF q (x.1, pF v x) - x.2
/-- The clock. -/
def clk (v : ℝ × ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, (2 * π / ellF v r) ^ 4
/-- The inverse clock. -/
def tauF (v : ℝ × ℝ → ℝ) (σ : ℝ) : ℝ := invFun (clk v) σ

/-! ### Primitives -/

section Prim

variable {f : ℝ × ℝ → ℝ}

theorem cont_sl (hf : Continuous f) (t : ℝ) : Continuous fun u => f (t, u) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem PF_deriv (hf : Continuous f) (t θ : ℝ) : HasDerivAt (fun x => PF f (t, x)) (f (t, θ)) θ :=
  integral_hasDerivAt_right ((cont_sl hf t).intervalIntegrable 0 θ)
    ((cont_sl hf t).stronglyMeasurableAtFilter volume (𝓝 θ)) (cont_sl hf t).continuousAt

theorem PF_cont (hf : Continuous f) : Continuous (PF f) :=
  continuous_parametric_primitive_of_continuous (f := fun t u => f (t, u)) (a₀ := 0) (μ := volume) hf

theorem PF_sc {n : ℕ} (hf : SC n f) : SC (n + 1) (PF f) := by
  refine ⟨PF_cont hf.cont, fun t θ => (PF_deriv hf.cont t θ).differentiableAt, ?_⟩
  have e : pθ (PF f) = f := funext fun q => (PF_deriv hf.cont q.1 q.2).deriv
  rw [e]; exact hf

theorem PF_zero (t : ℝ) : PF f (t, 0) = 0 := integral_same

theorem PF_odd {t : ℝ} (he : ∀ θ, f (t, -θ) = f (t, θ)) (θ : ℝ) : PF f (t, -θ) = -PF f (t, θ) := by
  have h := integral_comp_neg (f := fun u => f (t, u)) (a := 0) (b := θ)
  simp only [he, neg_zero] at h
  show (∫ u in (0 : ℝ)..(-θ), f (t, u)) = -∫ u in (0 : ℝ)..θ, f (t, u)
  rw [h, integral_symm]

theorem PF_period (hf : Continuous f) {t : ℝ} (hp : ∀ θ, f (t, θ + 2 * π) = f (t, θ)) (θ : ℝ) :
    PF f (t, θ + 2 * π) = PF f (t, θ) + PF f (t, 2 * π) := by
  have hc := cont_sl hf t
  have hP : Periodic (fun u => f (t, u)) (2 * π) := hp
  have h := hP.intervalIntegral_add_eq θ 0
  rw [zero_add] at h
  show (∫ u in (0 : ℝ)..(θ + 2 * π), f (t, u)) = (∫ u in (0 : ℝ)..θ, f (t, u)) + ∫ u in (0 : ℝ)..(2 * π), f (t, u)
  rw [← h, integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

/-- Joint derivative of a primitive whose `t`-derivative is a jointly continuous function. -/
theorem PF_fderiv {g : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t ∈ I, ∀ θ, HasDerivAt (fun s => PF f (s, θ)) (g (t, θ)) t) {t : ℝ} (ht : t ∈ I) (θ : ℝ) :
    HasFDerivAt (PF f) (g (t, θ) • ContinuousLinearMap.fst ℝ ℝ ℝ + f (t, θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, θ) := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t, θ)) (f := fun s x => PF f (s, x))
    (f₁ := fun s x => g (s, x) • ContinuousLinearMap.id ℝ ℝ) (f₂ := fun s x => f (s, x) • ContinuousLinearMap.id ℝ ℝ)
    (by
      have : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, θ), z.1 ∈ I := continuous_fst.continuousAt.eventually_mem (hI.mem_nhds ht)
      filter_upwards [this] with z hz
      exact (hd z.1 hz z.2).hasFDerivAt.congr_fderiv (by ext; simp [HasUncurry.uncurry]))
    (Eventually.of_forall fun z => (PF_deriv hf z.1 z.2).hasFDerivAt.congr_fderiv (by ext; simp [HasUncurry.uncurry]))
    ((hg.smul continuous_const).continuousAt) ((hf.smul continuous_const).continuousAt)
  exact h.hasFDerivAt.congr_fderiv (by ext <;> simp [HasUncurry.uncurry])

end Prim

/-- The inverse of a family of increasing bijections is jointly continuous. -/
theorem inv_cont {G : ℝ × ℝ → ℝ} (hc : Continuous G) (hm : ∀ t, StrictMono fun θ => G (t, θ))
    (hs : ∀ t, Surjective fun θ => G (t, θ)) : Continuous fun q : ℝ × ℝ => invFun (fun θ => G (q.1, θ)) q.2 := by
  have hr : ∀ q : ℝ × ℝ, G (q.1, invFun (fun θ => G (q.1, θ)) q.2) = q.2 := fun q => rightInverse_invFun (hs q.1) q.2
  rw [continuous_iff_continuousAt]
  intro q₀
  have hb : ∀ b, Continuous fun q : ℝ × ℝ => G (q.1, b) := fun b => hc.comp (continuous_fst.prodMk continuous_const)
  refine tendsto_order.2 ⟨fun b hb' => ?_, fun b hb' => ?_⟩
  · have h0 : G (q₀.1, b) < q₀.2 := by have := hm q₀.1 hb'; simpa only [hr] using this
    filter_upwards [(hb b).continuousAt.eventually_lt continuous_snd.continuousAt h0] with q hq
    exact (hm q.1).lt_iff_lt.1 (by simpa only [hr] using hq)
  · have h0 : q₀.2 < G (q₀.1, b) := by have := hm q₀.1 hb'; simpa only [hr] using this
    filter_upwards [continuous_snd.continuousAt.eventually_lt (hb b).continuousAt h0] with q hq
    exact (hm q.1).lt_iff_lt.1 (by simpa only [hr] using hq)

/-- Input of the core. All functions are defined and continuous for all `t` (clamped time); `t`-derivatives only on `(0, T)`. -/
structure Core (T : ℝ) (v q ev qt : ℝ × ℝ → ℝ) : Prop where
  v_sc : ∀ n, SC n v
  vi_sc : ∀ n, SC n (fun x => (v x)⁻¹)
  q_sc : ∀ n, SC n q
  v_pos : ∀ x, 0 < v x
  v_even : ∀ t θ, v (t, -θ) = v (t, θ)
  v_per : ∀ t θ, v (t, θ + 2 * π) = v (t, θ)
  q_even : ∀ t θ, q (t, -θ) = q (t, θ)
  q_per : ∀ t θ, q (t, θ + 2 * π) = q (t, θ)
  q_tot : ∀ t, PF q (t, 2 * π) = 2 * π
  ell_bdd : ∃ M, ∀ t, ellF v t ≤ M
  ev_c : Continuous ev
  qt_c : Continuous qt
  v_t : ∀ t ∈ Ioo 0 T, ∀ θ, HasDerivAt (fun s => PF v (s, θ)) (PF ev (t, θ)) t
  q_t : ∀ t ∈ Ioo 0 T, ∀ θ, HasDerivAt (fun s => PF q (s, θ)) (qt (t, θ)) t

namespace Core

variable {T : ℝ} {v q ev qt : ℝ × ℝ → ℝ} (h : Core T v q ev qt)
include h

theorem v_c : Continuous v := (h.v_sc 0).cont
theorem q_c : Continuous q := (h.q_sc 0).cont

theorem ell_pos (t : ℝ) : 0 < ellF v t :=
  intervalIntegral_pos_of_pos_on ((cont_sl h.v_c t).intervalIntegrable _ _) (fun _ _ => h.v_pos _) Real.two_pi_pos

theorem ell_cont : Continuous (ellF v) := (PF_cont h.v_c).comp (continuous_id.prodMk continuous_const)

theorem r_pos (t : ℝ) : 0 < 2 * π / ellF v t := div_pos Real.two_pi_pos (h.ell_pos t)

theorem r_cont : Continuous fun t => 2 * π / ellF v t := continuous_const.div h.ell_cont fun t => (h.ell_pos t).ne'

theorem a_deriv (t θ : ℝ) : HasDerivAt (fun x => aF v (t, x)) (2 * π / ellF v t * v (t, θ)) θ :=
  HasDerivAt.const_mul (2 * π / ellF v t) (PF_deriv h.v_c t θ)

theorem a_sc (n : ℕ) : SC n (aF v) := by
  cases n with
  | zero => exact ((h.r_cont.comp continuous_fst).mul (PF_cont h.v_c))
  | succ n => exact (SC.cst h.r_cont _).mul (PF_sc (h.v_sc n))

theorem a_mono (t : ℝ) : StrictMono fun θ => aF v (t, θ) :=
  strictMono_of_deriv_pos fun θ => by rw [(h.a_deriv t θ).deriv]; exact mul_pos (h.r_pos t) (h.v_pos _)

theorem a_odd (t θ : ℝ) : aF v (t, -θ) = -aF v (t, θ) := by
  unfold aF; simp only [PF_odd (h.v_even t) θ, mul_neg]

theorem a_period (t θ : ℝ) : aF v (t, θ + 2 * π) = aF v (t, θ) + 2 * π := by
  unfold aF
  simp only [PF_period h.v_c (h.v_per t) θ]
  have := (h.ell_pos t).ne'
  change 2 * π / ellF v t * (PF v (t, θ) + ellF v t) = _
  field_simp

omit h in
theorem a_zero (t : ℝ) : aF v (t, 0) = 0 := by unfold aF; simp only [PF_zero, mul_zero]

theorem a_surj (t : ℝ) : Surjective fun θ => aF v (t, θ) := by
  intro α
  have hc : Continuous fun θ => aF v (t, θ) := cont_sl (h.a_sc 0).cont t
  have hP : Periodic (fun θ => aF v (t, θ) - θ) (2 * π) := fun θ => by
    show aF v (t, θ + 2 * π) - (θ + 2 * π) = aF v (t, θ) - θ
    rw [h.a_period]; ring
  obtain ⟨n, hn⟩ := exists_nat_ge (|α| / (2 * π))
  rw [div_le_iff₀ Real.two_pi_pos] at hn
  have h1 : aF v (t, n * (2 * π)) = n * (2 * π) := by
    have := hP.nat_mul_eq n
    simp only [a_zero, sub_zero] at this
    linarith
  refine mem_range_of_exists_le_of_exists_ge hc ⟨-(n * (2 * π)), ?_⟩ ⟨n * (2 * π), ?_⟩
  · show aF v (t, -(n * (2 * π))) ≤ α
    rw [h.a_odd, h1]; linarith [neg_abs_le α]
  · show α ≤ aF v (t, n * (2 * π))
    rw [h1]; exact (le_abs_self α).trans hn

theorem a_p (t α : ℝ) : aF v (t, pF v (t, α)) = α := rightInverse_invFun (h.a_surj t) α
theorem p_a (t θ : ℝ) : pF v (t, aF v (t, θ)) = θ := leftInverse_invFun (h.a_mono t).injective θ

theorem p_cont : Continuous (pF v) := inv_cont (h.a_sc 0).cont h.a_mono h.a_surj

theorem p_deriv (t α : ℝ) :
    HasDerivAt (fun x => pF v (t, x)) ((2 * π / ellF v t)⁻¹ * (v (t, pF v (t, α)))⁻¹) α := by
  rw [← mul_inv]
  exact (h.a_deriv t (pF v (t, α))).of_local_left_inverse (cont_sl h.p_cont t).continuousAt
    (mul_pos (h.r_pos t) (h.v_pos _)).ne' (Eventually.of_forall fun x => h.a_p t x)

theorem p_sc (n : ℕ) : SC n (pF v) := by
  induction n with
  | zero => exact h.p_cont
  | succ n ih =>
    refine ⟨h.p_cont, fun t α => (h.p_deriv t α).differentiableAt, ?_⟩
    have e : pθ (pF v) = fun x => (fun t => (2 * π / ellF v t)⁻¹) x.1 * (fun y => (v y)⁻¹) (x.1, pF v x) :=
      funext fun x => (h.p_deriv x.1 x.2).deriv
    rw [e]
    exact (SC.cst (h.r_cont.inv₀ fun t => (h.r_pos t).ne') n).mul ((h.vi_sc n).comp ih)

theorem p_odd (t α : ℝ) : pF v (t, -α) = -pF v (t, α) := by
  conv_lhs => rw [← h.a_p t α, ← h.a_odd, h.p_a]

theorem p_period (t α : ℝ) : pF v (t, α + 2 * π) = pF v (t, α) + 2 * π := by
  conv_lhs => rw [← h.a_p t α, ← h.a_period, h.p_a]

theorem p_zero (t : ℝ) : pF v (t, 0) = 0 := by
  conv_lhs => rw [← a_zero (v := v) t, h.p_a]

theorem p_two_pi (t : ℝ) : pF v (t, 2 * π) = 2 * π := by
  have := h.p_period t 0
  rw [zero_add, h.p_zero, zero_add] at this
  exact this

/-! ### The angle fluctuation -/

theorem Th_sc (n : ℕ) : SC n (ThF v q) := by
  have h1 : SC n (fun x => PF q (x.1, pF v x)) := (PF_sc (h.q_sc n)).mono.comp (h.p_sc n)
  have e : ThF v q = fun x => PF q (x.1, pF v x) + (fun _ : ℝ => (-1 : ℝ)) x.1 * x.2 := by
    funext x; unfold ThF; ring
  rw [e]
  exact h1.add ((SC.cst continuous_const n).mul (SC.snd n))

theorem Th_odd (t α : ℝ) : ThF v q (t, -α) = -ThF v q (t, α) := by
  unfold ThF
  simp only [h.p_odd, PF_odd (h.q_even t)]
  ring

theorem Th_period (t α : ℝ) : ThF v q (t, α + 2 * π) = ThF v q (t, α) := by
  unfold ThF
  simp only [h.p_period, PF_period h.q_c (h.q_per t), h.q_tot]
  ring

/-- `a + th(a)` is the turning angle. -/
theorem a_add_Th (t θ : ℝ) : aF v (t, θ) + ThF v q (t, aF v (t, θ)) = PF q (t, θ) := by
  unfold ThF
  simp only [h.p_a]
  ring

/-! ### Time derivatives -/

theorem ell_t {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (ellF v) (PF ev (t, 2 * π)) t := h.v_t t ht (2 * π)

/-- Time derivative of the inverse at fixed `α`. -/
theorem p_t {t : ℝ} (ht : t ∈ Ioo 0 T) (α : ℝ) :
    HasDerivAt (fun s => pF v (s, α))
      ((α / (2 * π) * PF ev (t, 2 * π) - PF ev (t, pF v (t, α))) / v (t, pF v (t, α))) t := by
  set p := pF v (t, α) with hp
  have hl := (h.ell_pos t).ne'
  have hv := (h.v_pos (t, p)).ne'
  have hr : HasDerivAt (fun s => 2 * π / ellF v s) (-(2 * π * PF ev (t, 2 * π)) / ellF v t ^ 2) t :=
    ((hasDerivAt_const t (2 * π)).div (h.ell_t ht) hl).congr_deriv (by ring)
  have hrF : HasFDerivAt (fun x : ℝ × ℝ => 2 * π / ellF v x.1)
      ((-(2 * π * PF ev (t, 2 * π)) / ellF v t ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, p) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s => 2 * π / ellF v s) (t, p) hr hasFDerivAt_fst
  have hF := PF_fderiv isOpen_Ioo h.v_c (PF_cont h.ev_c) h.v_t ht p
  set b : ℝ := -(2 * π * PF ev (t, 2 * π)) / ellF v t ^ 2 * PF v (t, p) + 2 * π / ellF v t * PF ev (t, p) with hb
  set c : ℝ := 2 * π / ellF v t * v (t, p) with hc
  have hc0 : c ≠ 0 := (mul_pos (h.r_pos t) (h.v_pos _)).ne'
  have hA : HasFDerivAt (aF v) (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, p) :=
    (hrF.mul hF).congr_fderiv (by ext <;> simp [hb, hc] <;> ring)
  -- the map `(t, θ) ↦ (t, a)` and its inverse
  let f1 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let f2 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have h12 : LeftInverse f2 f1 := fun x => by
    ext <;> simp [f1, f2]
    field_simp
  have h21 : RightInverse f2 f1 := fun x => by
    ext <;> simp [f1, f2]
    field_simp
    ring
  let E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse f1 f2 h12 h21
  have hG : HasFDerivAt (fun x : ℝ × ℝ => (x.1, aF v x)) (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) ((fun x : ℝ × ℝ => (x.1, pF v x)) (t, α)) :=
    hasFDerivAt_fst.prodMk hA
  have hP : HasFDerivAt (fun x : ℝ × ℝ => (x.1, pF v x)) (E.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t, α) :=
    hG.of_local_left_inverse (continuous_fst.prodMk h.p_cont).continuousAt
      (Eventually.of_forall fun x => Prod.ext rfl (h.a_p x.1 x.2))
  have hs : HasDerivAt (fun s : ℝ => ((s, α) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t α)
  have hfin := (hasFDerivAt_snd (p := (t, p))).comp_hasDerivAt t (hP.comp_hasDerivAt t hs)
  have hval : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((E.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) ((1, 0) : ℝ × ℝ)) = c⁻¹ * -b := by
    show (f2 ((1, 0) : ℝ × ℝ)).2 = _
    simp [f2]
  refine (hfin.congr_deriv hval).congr_deriv ?_
  have hap : 2 * π / ellF v t * PF v (t, p) = α := h.a_p t α
  have hb' : b = -(PF ev (t, 2 * π) / ellF v t) * α + 2 * π / ellF v t * PF ev (t, p) := by
    rw [hb, ← hap]; field_simp
  rw [hb', hc]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- Time derivative of the angle fluctuation at fixed `α`. -/
theorem Th_t {t : ℝ} (ht : t ∈ Ioo 0 T) (α : ℝ) :
    HasDerivAt (fun s => ThF v q (s, α))
      (qt (t, pF v (t, α)) + q (t, pF v (t, α)) *
        ((α / (2 * π) * PF ev (t, 2 * π) - PF ev (t, pF v (t, α))) / v (t, pF v (t, α)))) t := by
  have hF := PF_fderiv isOpen_Ioo h.q_c h.qt_c h.q_t ht (pF v (t, α))
  have hs := (hasDerivAt_id t).prodMk (h.p_t ht α)
  have := (HasFDerivAt.comp_hasDerivAt (l := PF q) t hF hs).sub_const α
  exact this.congr_deriv (by simp)

/-! ### The clock -/

theorem rate_cont : Continuous fun t => (2 * π / ellF v t) ^ 4 := h.r_cont.pow 4

theorem clk_deriv (t : ℝ) : HasDerivAt (clk v) ((2 * π / ellF v t) ^ 4) t :=
  integral_hasDerivAt_right (h.rate_cont.intervalIntegrable 0 t)
    (h.rate_cont.stronglyMeasurableAtFilter volume (𝓝 t)) h.rate_cont.continuousAt

omit h in
theorem clk_zero : clk v 0 = 0 := integral_same

theorem clk_cont : Continuous (clk v) := continuous_iff_continuousAt.2 fun t => (h.clk_deriv t).continuousAt

theorem clk_mono : StrictMono (clk v) :=
  strictMono_of_deriv_pos fun t => by rw [(h.clk_deriv t).deriv]; exact pow_pos (h.r_pos t) 4

theorem clk_surj : Surjective (clk v) := by
  obtain ⟨M, hM⟩ := h.ell_bdd
  have hM0 : 0 < M := (h.ell_pos 0).trans_le (hM 0)
  set c := (2 * π / M) ^ 4 with hc
  have hc0 : 0 < c := pow_pos (div_pos Real.two_pi_pos hM0) 4
  have hd : ∀ t, HasDerivAt (fun s => clk v s - c * s) ((2 * π / ellF v t) ^ 4 - c * 1) t := fun t =>
    (h.clk_deriv t).sub ((hasDerivAt_id t).const_mul c)
  have hm : Monotone fun s => clk v s - c * s :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv, mul_one, sub_nonneg]
      exact pow_le_pow_left₀ (div_pos Real.two_pi_pos hM0).le
        (div_le_div_of_nonneg_left Real.two_pi_pos.le (h.ell_pos t) (hM t)) 4
  intro y
  refine mem_range_of_exists_le_of_exists_ge h.clk_cont ⟨-(|y| / c), ?_⟩ ⟨|y| / c, ?_⟩
  · have h1 := hm (neg_nonpos.2 (div_nonneg (abs_nonneg y) hc0.le))
    simp only [clk_zero, mul_zero, sub_zero] at h1
    have h2 : c * -(|y| / c) = -|y| := by field_simp
    rw [h2] at h1
    linarith [neg_abs_le y]
  · have h1 := hm (div_nonneg (abs_nonneg y) hc0.le)
    simp only [clk_zero, mul_zero, sub_zero] at h1
    have h2 : c * (|y| / c) = |y| := by field_simp
    rw [h2] at h1
    linarith [le_abs_self y]

theorem clk_tau (σ : ℝ) : clk v (tauF v σ) = σ := rightInverse_invFun h.clk_surj σ
theorem tau_clk (t : ℝ) : tauF v (clk v t) = t := leftInverse_invFun h.clk_mono.injective t

theorem tau_cont : Continuous (tauF v) :=
  (inv_cont (G := fun x => clk v x.2) (h.clk_cont.comp continuous_snd) (fun _ => h.clk_mono) fun _ => h.clk_surj).comp
    (continuous_const.prodMk continuous_id : Continuous fun σ : ℝ => ((0, σ) : ℝ × ℝ))

theorem tau_deriv (σ : ℝ) : HasDerivAt (tauF v) (((2 * π / ellF v (tauF v σ)) ^ 4)⁻¹) σ :=
  (h.clk_deriv (tauF v σ)).of_local_left_inverse h.tau_cont.continuousAt (pow_pos (h.r_pos _) 4).ne'
    (Eventually.of_forall fun x => h.clk_tau x)

theorem tau_mem {σ : ℝ} (hσ : σ ∈ Icc 0 (clk v T)) : tauF v σ ∈ Icc 0 T :=
  ⟨h.clk_mono.le_iff_le.1 (by rw [clk_zero, h.clk_tau]; exact hσ.1), h.clk_mono.le_iff_le.1 (by rw [h.clk_tau]; exact hσ.2)⟩

theorem tau_mem_Ioo {σ : ℝ} (hσ : σ ∈ Ioo 0 (clk v T)) : tauF v σ ∈ Ioo 0 T :=
  ⟨h.clk_mono.lt_iff_lt.1 (by rw [clk_zero, h.clk_tau]; exact hσ.1), h.clk_mono.lt_iff_lt.1 (by rw [h.clk_tau]; exact hσ.2)⟩

end Core

/-- info: 'CWFlow.Hairclip.Cert4Split.Core.Th_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Core.Th_t
/-- info: 'CWFlow.Hairclip.Cert4Split.Core.Th_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Core.Th_sc
/-- info: 'CWFlow.Hairclip.Cert4Split.Core.tau_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Core.tau_deriv

end CWFlow.Hairclip.Cert4Split
