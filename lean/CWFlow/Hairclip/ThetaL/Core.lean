import CWFlow.Hairclip.ThetaL.Alg
import CWFlow.Hairclip.E02S.Gard2

/-!
# THETA: from the cell inequalities to the integral inequality

For `v` with `v, v′` differentiable and `v″` continuous on `[0, X]`, `v′(0) = 0`, `v(X) = v′(X) = 0` and `∫₀^X ρ v f_i = 0`:
`0 ≤ ∫₀^X ℓ` (`ell_integral_nonneg`), `ℓ = ellP(r v, r v′, r v″)`.
On each cell `x ↦ sᵀW s + ∫₀^x ℓ` is monotone (`point_identity`, `N ≥ 0`); `W` agrees at the nodes; induction over the cells.
-/

open Matrix Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI

theorem rh_sq (x : ℝ) : rh x * rh x = rho x := by
  rw [rh, rho, ← Real.exp_add]; congr 1; ring

theorem rh_hasDerivAt (x : ℝ) : HasDerivAt rh (-(dphi x / 2) * rh x) x := by
  have h := (((hasDerivAt_phi x).div_const 2).neg).exp
  refine h.congr_deriv ?_
  simp only [rh, Pi.neg_apply]; ring

theorem rh_continuous : Continuous rh :=
  continuous_iff_continuousAt.2 fun x => (rh_hasDerivAt x).continuousAt

/-- Derivative of the primitive of a function continuous on `[0, X]`. -/
theorem prim_hasDerivAt {f : ℝ → ℝ} {X x : ℝ} (hf : ContinuousOn f (Icc 0 X)) (hx : x ∈ Ioo 0 X) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, f t) (f x) x := by
  refine integral_hasDerivAt_right ?_ ?_ (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))
  · exact (hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx

theorem prim_continuousOn {f : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X) (hf : ContinuousOn f (Icc 0 X)) :
    ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, f t) (Icc 0 X) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := 0)
    (hf.intervalIntegrable_of_Icc hX) (by rw [uIcc_of_le hX]; exact ⟨le_rfl, hX⟩)
  rwa [uIcc_of_le hX] at h

/-- The state `s = (r v, r v′, ∫₀^x ρ v f₁, ∫₀^x ρ v f₂, ∫₀^x ρ v f₃)`. -/
def stS (S : Shrinker) (D : SlowData) (v v1 : ℝ → ℝ) (x : ℝ) : Fin 5 → ℝ :=
  ![rh x * v x, rh x * v1 x, ∫ t in (0 : ℝ)..x, rho t * v t * f1 S t, ∫ t in (0 : ℝ)..x, rho t * v t * f2 S t,
    ∫ t in (0 : ℝ)..x, rho t * v t * D.f3 t]

section
variable {S : Shrinker} {D : SlowData} {v v1 v2 : ℝ → ℝ} {X : ℝ}

theorem stS_hasDerivAt (hf1 : Continuous (f1 S)) (hf2 : Continuous (f2 S)) (hf3 : Continuous D.f3)
    (c0 : ContinuousOn v (Icc 0 X)) (d0 : ∀ x ∈ Ioo 0 X, HasDerivAt v (v1 x) x)
    (d1 : ∀ x ∈ Ioo 0 X, HasDerivAt v1 (v2 x) x) {x : ℝ} (hx : x ∈ Ioo 0 X) (i : Fin 5) :
    HasDerivAt (fun y => stS S D v v1 y i) (sDot S D x (rh x * v2 x) (stS S D v v1 x) i) x := by
  have cr := continuous_rhoE
  have hz : ∀ f : ℝ → ℝ, Continuous f → HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, rho t * v t * f t)
      (rh x * f x * (rh x * v x)) x := by
    intro f hf
    have h := prim_hasDerivAt (f := fun t => rho t * v t * f t) (X := X) (by fun_prop) hx
    refine h.congr_deriv ?_
    rw [← rh_sq]; ring
  fin_cases i
  · refine ((rh_hasDerivAt x).mul (d0 x hx)).congr_deriv ?_
    simp [sDot, driftM, stS]; ring
  · refine ((rh_hasDerivAt x).mul (d1 x hx)).congr_deriv ?_
    simp [sDot, driftM, stS]; ring
  · refine (hz _ hf1).congr_deriv ?_
    simp [sDot, driftM, stS]; ring
  · refine (hz _ hf2).congr_deriv ?_
    simp [sDot, driftM, stS]; ring
  · refine (hz _ hf3).congr_deriv ?_
    simp [sDot, driftM, stS]; ring

theorem stS_continuousOn (hX : 0 ≤ X) (hf1 : Continuous (f1 S)) (hf2 : Continuous (f2 S)) (hf3 : Continuous D.f3)
    (c0 : ContinuousOn v (Icc 0 X)) (c1 : ContinuousOn v1 (Icc 0 X)) (i : Fin 5) :
    ContinuousOn (fun y => stS S D v v1 y i) (Icc 0 X) := by
  have cr := continuous_rhoE
  have ch := rh_continuous
  have hz : ∀ f : ℝ → ℝ, Continuous f → ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, rho t * v t * f t) (Icc 0 X) :=
    fun f hf => prim_continuousOn hX (by fun_prop)
  fin_cases i
  · exact ch.continuousOn.mul c0
  · exact ch.continuousOn.mul c1
  · exact hz _ hf1
  · exact hz _ hf2
  · exact hz _ hf3

/-- `sᵀ W s` on the cell `n`. -/
def gQ (S : Shrinker) (D : SlowData) (T : RTab) (v v1 : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  stS S D v v1 x ⬝ᵥ (T.W n x *ᵥ stS S D v v1 x)

/-- `ℓ` along the state. -/
def ellF (S : Shrinker) (K ω : ℝ) (v v1 v2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  ellP S K ω x (rh x * v x) (rh x * v1 x) (rh x * v2 x)

theorem ellF_eq (K ω x : ℝ) : ellF S K ω v v1 v2 x
    = rho x * (K⁻¹ * v2 x ^ 2 - 2 * dphi x * v1 x * v2 x + (dphi x ^ 2 - dphi2 x + S.k x ^ 2) * v x * v2 x
      + l1 (S.k x) (S.m x) (S.q x) * v x * v1 x - (GraphOp.c0 (S.k x) (S.m x) (S.p x) + ω) * v x ^ 2) := by
  rw [ellF, ellP, ← rh_sq]; ring

theorem continuous_dphi2 : Continuous dphi2 := K6.contDiff_dphi.continuous_deriv (by norm_num)

theorem ellF_continuousOn (K ω : ℝ) (c0 : ContinuousOn v (Icc 0 X)) (c1 : ContinuousOn v1 (Icc 0 X))
    (c2 : ContinuousOn v2 (Icc 0 X)) : ContinuousOn (ellF S K ω v v1 v2) (Icc 0 X) := by
  have ch := rh_continuous
  have e1 := continuous_dphiE
  have e2 := continuous_dphi2
  have := K6.continuous_k S; have := K6.continuous_m S; have := K6.continuous_p S; have := K6.continuous_q S
  unfold ellF ellP l1 GraphOp.c0
  fun_prop

variable {K ω : ℝ} {T : RTab} {M : ℕ}

/-- **One cell**: `sᵀWs + ∫₀^x ℓ` does not decrease. -/
theorem cell_mono (hK : 0 < K) (hX : 0 ≤ X) (hf1 : Continuous (f1 S)) (hf2 : Continuous (f2 S)) (hf3 : Continuous D.f3)
    (c0 : ContinuousOn v (Icc 0 X)) (c1 : ContinuousOn v1 (Icc 0 X)) (c2 : ContinuousOn v2 (Icc 0 X))
    (d0 : ∀ x ∈ Ioo 0 X, HasDerivAt v (v1 x) x) (d1 : ∀ x ∈ Ioo 0 X, HasDerivAt v1 (v2 x) x)
    {n : ℕ} {u w : ℝ} (h0u : 0 ≤ u) (huw : u ≤ w) (hwX : w ≤ X)
    (hN : ∀ x ∈ Ioo u w, ∀ s : Fin 5 → ℝ, 0 ≤ s ⬝ᵥ (Nmat S D K ω T n x *ᵥ s)) :
    gQ S D T v v1 n u + ∫ t in (0 : ℝ)..u, ellF S K ω v v1 v2 t
      ≤ gQ S D T v v1 n w + ∫ t in (0 : ℝ)..w, ellF S K ω v v1 v2 t := by
  have hsub : Icc u w ⊆ Icc 0 X := Icc_subset_Icc h0u hwX
  have hℓ := ellF_continuousOn (S := S) K ω c0 c1 c2
  have cs := fun i => stS_continuousOn (S := S) (D := D) hX hf1 hf2 hf3 c0 c1 i
  have cW : ∀ i j, Continuous fun y => T.W n y i j := fun i j =>
    continuous_iff_continuousAt.2 fun x => (T.w_hasDerivAt n _ x).continuousAt
  have hc : ContinuousOn (fun x => gQ S D T v v1 n x + ∫ t in (0 : ℝ)..x, ellF S K ω v v1 v2 t) (Icc u w) := by
    refine ContinuousOn.mono (ContinuousOn.add ?_ (prim_continuousOn hX hℓ)) hsub
    unfold gQ
    simp only [dotProduct, mulVec]
    exact continuousOn_finset_sum _ fun i _ => (cs i).mul
      (continuousOn_finset_sum _ fun j _ => (cW i j).continuousOn.mul (cs j))
  have hd : ∀ x ∈ Ioo u w, HasDerivAt (fun x => gQ S D T v v1 n x + ∫ t in (0 : ℝ)..x, ellF S K ω v v1 v2 t)
      (K⁻¹ * (rh x * v2 x + K * (sigV S T n x ⬝ᵥ stS S D v v1 x)) ^ 2
        + stS S D v v1 x ⬝ᵥ (Nmat S D K ω T n x *ᵥ stS S D v v1 x)) x := by
    intro x hx
    have hx' : x ∈ Ioo 0 X := ⟨h0u.trans_lt hx.1, hx.2.trans_le hwX⟩
    have h1 := quadW_hasDerivAt T n (fun i => stS_hasDerivAt (S := S) (D := D) hf1 hf2 hf3 c0 d0 d1 hx' i)
    have h2 := prim_hasDerivAt hℓ hx'
    refine (h1.add h2).congr_deriv ?_
    rw [← point_identity S D T n hK.ne' ω x (rh x * v2 x) (stS S D v v1 x), add_comm]
    rfl
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u w) hc
    (fun x hx => by
      rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      have := hN x hx (stS S D v v1 x)
      positivity)
  exact hmono (left_mem_Icc.2 huw) (right_mem_Icc.2 huw) huw

theorem gQ_zero (hv1 : v1 0 = 0) : gQ S D T v v1 0 0 = T.Y 0 0 * (rh 0 * v 0) ^ 2 := by
  have h : stS S D v v1 0 = ![rh 0 * v 0, 0, 0, 0, 0] := by simp [stS, hv1]
  have hW : T.W 0 0 0 0 = T.Y 0 0 := by simp [RTab.W, eIx, T.w_zero]
  rw [gQ, h]
  simp [dotProduct, mulVec, Fin.sum_univ_five, hW]
  ring

/-- Induction over the cells. -/
theorem cells_nonneg (hK : 0 < K) (hC : ThetaCertT S D K ω T M) (hY : 0 ≤ T.Y 0 0)
    (hf1 : Continuous (f1 S)) (hf2 : Continuous (f2 S)) (hf3 : Continuous D.f3)
    (c0 : ContinuousOn v (Icc 0 S.xChi1)) (c1 : ContinuousOn v1 (Icc 0 S.xChi1)) (c2 : ContinuousOn v2 (Icc 0 S.xChi1))
    (d0 : ∀ x ∈ Ioo 0 S.xChi1, HasDerivAt v (v1 x) x) (d1 : ∀ x ∈ Ioo 0 S.xChi1, HasDerivAt v1 (v2 x) x)
    (hv1 : v1 0 = 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ x : ℝ, 0 ≤ x → x ≤ S.xChi1 → x ≤ (m : ℝ) / 2 →
      ∃ n : ℕ, n + 1 ≤ m ∧ (n : ℝ) / 2 ≤ x ∧ x ≤ ((n : ℝ) + 1) / 2 ∧
        0 ≤ gQ S D T v v1 n x + ∫ t in (0 : ℝ)..x, ellF S K ω v v1 v2 t := by
  have step : ∀ n < M, ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ S.xChi1 → (n : ℝ) / 2 ≤ u → w ≤ ((n : ℝ) + 1) / 2 →
      gQ S D T v v1 n u + ∫ t in (0 : ℝ)..u, ellF S K ω v v1 v2 t
        ≤ gQ S D T v v1 n w + ∫ t in (0 : ℝ)..w, ellF S K ω v v1 v2 t := fun n hn u w h0 huw hw h1 h2 =>
    cell_mono hK hC.range.1 hf1 hf2 hf3 c0 c1 c2 d0 d1 h0 huw hw fun x hx =>
      hC.cell n hn x (h1.trans hx.1.le) (hx.2.le.trans h2) (hx.2.le.trans hw)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hM x h0 hX hx
    refine ⟨0, le_rfl, by simpa using h0, by simpa using hx, ?_⟩
    have h := step 0 (by omega) 0 x le_rfl h0 hX (by simp) (by simpa using hx)
    rw [gQ_zero hv1, integral_same, add_zero] at h
    exact (mul_nonneg hY (sq_nonneg _)).trans h
  | succ m hm ih =>
    intro hM x h0 hX hx
    rcases le_total x ((m : ℝ) / 2) with hxm | hxm
    · obtain ⟨n, h1, h2⟩ := ih (by omega) x h0 hX hxm
      exact ⟨n, by omega, h2⟩
    · have hy0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
      obtain ⟨n, h1, h2, h3, h4⟩ := ih (by omega) ((m : ℝ) / 2) hy0 (hxm.trans hX) le_rfl
      have hnm : n + 1 = m := by
        have : (m : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have : m ≤ n + 1 := by exact_mod_cast this
        omega
      subst hnm
      refine ⟨n + 1, le_rfl, hxm, by push_cast at hx ⊢; linarith, ?_⟩
      have h := step (n + 1) (by omega) ((((n + 1 : ℕ)) : ℝ) / 2) x hy0 hxm hX le_rfl (by push_cast at hx ⊢; linarith)
      have hg : gQ S D T v v1 n (((n + 1 : ℕ) : ℝ) / 2) = gQ S D T v v1 (n + 1) (((n + 1 : ℕ) : ℝ) / 2) := by
        rw [gQ, gQ, T.W_node n (by push_cast; ring)]
      rw [hg] at h4
      exact h4.trans h

/-- **`0 ≤ ∫₀^X ℓ`** from the cell inequalities, the tip condition and the three orthogonality relations. -/
theorem ell_integral_nonneg (hK : 0 < K) (hC : ThetaCertT S D K ω T M) (hM : 1 ≤ M) (hY : 0 ≤ T.Y 0 0)
    (hf1 : Continuous (f1 S)) (hf2 : Continuous (f2 S)) (hf3 : Continuous D.f3)
    (c0 : ContinuousOn v (Icc 0 S.xChi1)) (c1 : ContinuousOn v1 (Icc 0 S.xChi1)) (c2 : ContinuousOn v2 (Icc 0 S.xChi1))
    (d0 : ∀ x ∈ Ioo 0 S.xChi1, HasDerivAt v (v1 x) x) (d1 : ∀ x ∈ Ioo 0 S.xChi1, HasDerivAt v1 (v2 x) x)
    (hv1 : v1 0 = 0) (hvX : v S.xChi1 = 0) (hv1X : v1 S.xChi1 = 0) (hp : Perp123 S D v) :
    0 ≤ ∫ t in (0 : ℝ)..S.xChi1, ellF S K ω v v1 v2 t := by
  obtain ⟨n, -, -, -, h⟩ := cells_nonneg hK hC hY hf1 hf2 hf3 c0 c1 c2 d0 d1 hv1 M hM le_rfl S.xChi1 hC.range.1 le_rfl
    hC.range.2
  have hs : stS S D v v1 S.xChi1 = 0 := by
    obtain ⟨p1, p2, p3⟩ := hp
    unfold ipRho at p1 p2 p3
    funext i
    fin_cases i <;> simp [stS, hvX, hv1X, p1, p2, p3]
  have hg : gQ S D T v v1 n S.xChi1 = 0 := by rw [gQ, hs]; simp
  rwa [hg, zero_add] at h

end

/-- info: 'CWFlow.Hairclip.ThetaL.ell_integral_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ell_integral_nonneg

end CWFlow.Hairclip.ThetaL
