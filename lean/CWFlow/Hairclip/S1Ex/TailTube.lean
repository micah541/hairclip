import CWFlow.Hairclip.S1Ex.TailCore

/-!
# S1Ex, far field (4): the tube around the ansatz, uniformly in the starting point

Records: `s1spec/writeup/lean_wp/TAKEOVER/S1EX_T/LOG.md` §2. `Tube ε μ u`: the state `u` at `σ = 4μ³` is the ansatz with
parameter `ε` up to the explicit errors. `core`: a solution of the clamped system on `[μ₀, m1]` that starts at `m1` on
the ansatz stays in the tube; the tube does not depend on `m1`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex.Tail

/-- The far-field enclosure at `σ = 4μ³`. -/
structure Tube (ε μ : ℝ) (u : E4) : Prop where
  V : VV (D0 ε μ u) (D1 ε μ u) (D2 ε μ u) ≤ 6 * zt ^ 2 * rh μ ^ 2
  A : |D0 ε μ u - D1 ε μ u + D2 ε μ u| ≤ 3 * al * rh μ
  r : |u 3 - 4 * μ ^ 3| ≤ vr * en μ ^ 2

theorem rh_pos {μ : ℝ} (hμ : 15 / 8 ≤ μ) : 0 < rh μ := by
  have : 0 < μ := by linarith
  rw [rh]; positivity

theorem rh_le_one {μ : ℝ} (hμ : 15 / 8 ≤ μ) : rh μ ≤ 1 := by
  have hμ0 : 0 < μ := by linarith
  exact pow_le_one₀ (by positivity) ((div_le_one hμ0).2 hμ)

theorem tt_pos {μ : ℝ} (hμ : 15 / 8 ≤ μ) : 0 < tt μ := by
  have : 0 < μ := by linarith
  rw [tt]; positivity

theorem tt_le {μ : ℝ} (hμ : 15 / 8 ≤ μ) : tt μ ≤ (t0 : ℚ) := by
  have h : 3 * (15 / 8 : ℝ) ^ 4 ≤ 3 * μ ^ 4 := by gcongr
  refine (one_div_le_one_div_of_le (by norm_num) h).trans_eq ?_
  norm_num [t0]

theorem en_le_one {μ : ℝ} (hμ : 15 / 8 ≤ μ) : en μ ≤ 1 := by
  have h : 3 * (15 / 8 : ℝ) ^ 4 ≤ 3 * μ ^ 4 := by gcongr
  exact Real.exp_le_one_iff.2 (by linarith)

theorem u0_eq {μ : ℝ} (hμ : 0 < μ) (u : E4) : u 0 = 15 / 8 / μ * N0 μ u * en μ := by
  have : 15 / 8 / μ * N0 μ u * en μ = ex μ * en μ * u 0 := by rw [N0]; field_simp
  rw [this, ex_en, one_mul]
theorem u1_eq (μ : ℝ) (u : E4) : u 1 = 15 / 8 * N1 μ u * en μ := by
  have : 15 / 8 * N1 μ u * en μ = ex μ * en μ * u 1 := by rw [N1]; field_simp
  rw [this, ex_en, one_mul]
theorem u2_eq {μ : ℝ} (hμ : 0 < μ) (u : E4) : u 2 = 4 * μ * (15 / 8) * N2 μ u * en μ := by
  have : 4 * μ * (15 / 8) * N2 μ u * en μ = ex μ * en μ * u 2 := by rw [N2]; field_simp
  rw [this, ex_en, one_mul]

namespace Tube
variable {ε μ : ℝ} {u : E4}

theorem dev (h : Tube ε μ u) (hμ : 15 / 8 ≤ μ) : |D0 ε μ u| ≤ (al + 2 * zt) * rh μ ∧
    |D1 ε μ u| ≤ (al + 2 * zt) * rh μ ∧ |D2 ε μ u| ≤ (al + 2 * zt) * rh μ :=
  dev_le (rh_pos hμ) h.V h.A

theorem eta (h : Tube ε μ u) (hμ : 15 / 8 ≤ μ) (hε : |ε| ≤ eb) :
    |N0 μ u| ≤ HH ∧ |N1 μ u| ≤ HH ∧ |N2 μ u| ≤ HH := by
  obtain ⟨h0, h1, h2⟩ := h.dev hμ
  have a := (tt_pos hμ).le
  have b := tt_le hμ
  exact ⟨eta_le (rh_le_one hμ) h0 hε (abs_Y0 a b), eta_le (rh_le_one hμ) h1 hε (abs_Y1 a b),
    eta_le (rh_le_one hμ) h2 hε (abs_Y2 a b)⟩

/-- the bounds of `k, m, p` in the scaled variable -/
theorem bd (h : Tube ε μ u) (hμ : 15 / 8 ≤ μ) (hε : |ε| ≤ eb) :
    |u 0| ≤ HH * en μ ∧ |u 1| ≤ 15 / 8 * HH * en μ ∧ |u 2| ≤ 4 * μ * (15 / 8) * HH * en μ := by
  obtain ⟨h0, h1, h2⟩ := h.eta hμ hε
  have hμ0 : 0 < μ := by linarith
  have he := en_pos μ
  have hH : 0 < HH := by norm_num [HH]
  refine ⟨?_, ?_, ?_⟩
  · rw [u0_eq hμ0 u, abs_mul, abs_mul, abs_of_pos he, abs_of_pos (by positivity : 0 < 15 / 8 / μ)]
    have : 15 / 8 / μ ≤ 1 := (div_le_one hμ0).2 hμ
    calc _ ≤ 1 * HH * en μ := by gcongr
      _ = _ := by ring
  · rw [u1_eq μ u, abs_mul, abs_mul, abs_of_pos he, abs_of_pos (by positivity : (0 : ℝ) < 15 / 8)]
    gcongr
  · rw [u2_eq hμ0 u, abs_mul, abs_mul, abs_of_pos he, abs_of_pos (by positivity : 0 < 4 * μ * (15 / 8))]
    gcongr

/-- in the tube the clamp is inactive -/
theorem le_M (h : Tube ε μ u) (hμ : 15 / 8 ≤ μ) (hε : |ε| ≤ eb) {M : ℝ} (hM : 4 * μ ^ 3 + 1 ≤ M) : ∀ j, |u j| ≤ M := by
  obtain ⟨h0, h1, h2⟩ := h.bd hμ hε
  have hμ0 : 0 < μ := by linarith
  have he := en_le_one hμ
  have he0 := en_pos μ
  have hH : 0 < HH := by norm_num [HH]
  have hH1 : HH ≤ 1 / 100 := by norm_num [HH]
  have hv : 0 < vr := by norm_num [vr]
  have hv1 : vr ≤ 1 := by norm_num [vr]
  have hμ3 : μ ≤ 4 * μ ^ 3 := by nlinarith [mul_pos hμ0 hμ0, mul_le_mul_of_nonneg_left hμ hμ0.le]
  have a0 : HH * en μ ≤ 1 / 100 := by nlinarith
  intro j
  fin_cases j
  · show |u 0| ≤ M
    nlinarith
  · show |u 1| ≤ M
    nlinarith
  · show |u 2| ≤ M
    have : 4 * μ * (15 / 8) * HH * en μ ≤ μ := by nlinarith [mul_le_mul_of_nonneg_left a0 hμ0.le]
    linarith
  · show |u 3| ≤ M
    have hr := h.r
    have : vr * en μ ^ 2 ≤ 1 := by
      have : en μ ^ 2 ≤ 1 := pow_le_one₀ he0.le he
      nlinarith
    have h4 : |u 3| ≤ |u 3 - 4 * μ ^ 3| + |4 * μ ^ 3| := by
      have := abs_add_le (u 3 - 4 * μ ^ 3) (4 * μ ^ 3)
      rwa [sub_add_cancel] at this
    rw [abs_of_pos (by positivity : 0 < 4 * μ ^ 3)] at h4
    linarith

end Tube

/-- The five barrier functions. -/
def ph (ε : ℝ) (w : ℝ → E4) : Fin 5 → ℝ → ℝ := ![
  fun μ => VV (D0 ε μ (w μ)) (D1 ε μ (w μ)) (D2 ε μ (w μ)) - 6 * zt ^ 2 * rh μ ^ 2,
  fun μ => (D0 ε μ (w μ) - D1 ε μ (w μ) + D2 ε μ (w μ)) - 3 * al * rh μ,
  fun μ => -(D0 ε μ (w μ) - D1 ε μ (w μ) + D2 ε μ (w μ)) - 3 * al * rh μ,
  fun μ => (w μ 3 - 4 * μ ^ 3) - vr * en μ ^ 2,
  fun μ => -(w μ 3 - 4 * μ ^ 3) - vr * en μ ^ 2]

theorem tube_of_ph {ε μ : ℝ} {w : ℝ → E4} (h : ∀ i, ph ε w i μ ≤ 0) : Tube ε μ (w μ) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [ph, Matrix.cons_val] at h0 h1 h2 h3 h4
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The derivatives of the five functions, at a point where the clamp is inactive. -/
theorem ph_der {ε μ : ℝ} {w : ℝ → E4} {S : Set ℝ} (hμ : 0 < μ)
    (hw : HasDerivWithinAt w ((12 * μ ^ 2) • F (w μ)) S μ) :
    ∀ i, HasDerivWithinAt (ph ε w i) ((![
      12 * μ ^ 3 * (2 * (D0 ε μ (w μ) * (D0 ε μ (w μ) + D1 ε μ (w μ) + tt μ * D0 ε μ (w μ) / 4 +
          ε * ((r0 : ℚ) * tt μ ^ 23)) + D1 ε μ (w μ) * (D1 ε μ (w μ) + D2 ε μ (w μ) + ε * ((r1 : ℚ) * tt μ ^ 23)) +
          D2 ε μ (w μ) * (D2 ε μ (w μ) - D0 ε μ (w μ) - tt μ * D2 ε μ (w μ) / 4 -
            (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3) + ε * ((r2 : ℚ) * tt μ ^ 23))) -
        2 / 3 * (D0 ε μ (w μ) - D1 ε μ (w μ) + D2 ε μ (w μ)) * (tt μ * (D0 ε μ (w μ) - D2 ε μ (w μ)) / 4 -
          (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3)) + 48 * zt ^ 2 * tt μ * rh μ ^ 2),
      12 * μ ^ 3 * ((tt μ * (D0 ε μ (w μ) - D2 ε μ (w μ)) / 4 - (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3)) +
        12 * al * tt μ * rh μ),
      12 * μ ^ 3 * (-(tt μ * (D0 ε μ (w μ) - D2 ε μ (w μ)) / 4 - (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3)) +
        12 * al * tt μ * rh μ),
      48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2 + 24 * μ ^ 3 * vr * en μ ^ 2,
      -(48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2) + 24 * μ ^ 3 * vr * en μ ^ 2] :
      Fin 5 → ℝ) i) S μ := by
  have hc := hasDerivWithinAt_pi.1 hw
  have d0 := D0_der hμ ε (hc 0)
  have d1 := D1_der hμ ε (hc 1)
  have d2 := D2_der hμ ε (hc 2)
  have d3 := R_der hμ (hc 3)
  have dr := (hasDerivAt_rh hμ).hasDerivWithinAt (s := S)
  have de := (hasDerivAt_en2 μ).hasDerivWithinAt (s := S)
  have hp : ((r0 : ℚ) : ℝ) - (r1 : ℚ) + (r2 : ℚ) = 0 := by exact_mod_cast congrArg (fun x : ℚ => (x : ℝ)) r_perp
  have hr1 : ((r1 : ℚ) : ℝ) = (r0 : ℚ) + (r2 : ℚ) := by linarith
  have hm : rh μ / μ = 3 * μ ^ 3 * (tt μ * rh μ) := by
    have := tt_eq hμ
    rw [div_eq_iff hμ.ne']
    linear_combination (-(rh μ)) * this
  have dA := (d0.sub d1).add d2
  intro i
  fin_cases i
  · have h := (((d0.pow 2).add (d1.pow 2)).add (d2.pow 2)).sub ((dA.pow 2).div_const 3) |>.sub
      ((dr.pow 2).const_mul (6 * zt ^ 2))
    refine h.congr_deriv ?_
    have e : ∀ x : ℝ, -(16 * x / μ) = -(16 * (x / μ)) := fun x => by ring
    simp only [Pi.sub_apply, Pi.add_apply, e, hm, hr1]
    push_cast
    generalize D0 ε μ (w μ) = x0
    generalize D1 ε μ (w μ) = x1
    generalize D2 ε μ (w μ) = x2
    generalize (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3) = g
    ring
  · have h := dA.sub (dr.const_mul (3 * al))
    refine h.congr_deriv ?_
    have e : -(16 * rh μ / μ) = -(16 * (rh μ / μ)) := by ring
    simp only [e, hm, hr1]
    show _ = 12 * μ ^ 3 * _
    generalize (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3) = g
    ring
  · have h := dA.neg.sub (dr.const_mul (3 * al))
    refine h.congr_deriv ?_
    have e : -(16 * rh μ / μ) = -(16 * (rh μ / μ)) := by ring
    simp only [e, hm, hr1]
    show _ = 12 * μ ^ 3 * _
    generalize (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3) = g
    ring
  · have h := d3.sub (de.const_mul vr)
    refine h.congr_deriv ?_
    show _ = 48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2 + 24 * μ ^ 3 * vr * en μ ^ 2
    ring
  · have h := d3.neg.sub (de.const_mul vr)
    refine h.congr_deriv ?_
    show _ = -(48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2) + 24 * μ ^ 3 * vr * en μ ^ 2
    ring

/-- **The far-field enclosure, uniform in the starting point `m1`.** -/
theorem core {ε m1 M : ℝ} (hε : |ε| ≤ eb) (hm1 : 15 / 8 ≤ m1) (hM : 4 * m1 ^ 3 + 1 ≤ M) {w : ℝ → E4}
    (hw : ∀ μ ∈ Icc (15 / 8) m1, HasDerivWithinAt w ((12 * μ ^ 2) • G M (w μ)) (Icc (15 / 8) m1) μ)
    (h0 : D0 ε m1 (w m1) = 0) (h1 : D1 ε m1 (w m1) = 0) (h2 : D2 ε m1 (w m1) = 0) (h3 : w m1 3 = 4 * m1 ^ 3) :
    ∀ μ ∈ Icc (15 / 8) m1, Tube ε μ (w μ) := by
  have hz : 0 < zt := by norm_num [zt]
  have hal : 0 < al := by norm_num [al]
  have hv : 0 < vr := by norm_num [vr]
  have hcw : ContinuousOn w (Icc (15 / 8) m1) := fun μ hμ => (hw μ hμ).continuousWithinAt
  have hc : ∀ i, ContinuousOn (fun μ => w μ i) (Icc (15 / 8) m1) := fun i => (continuous_apply i).comp_continuousOn hcw
  have hpos : ∀ μ ∈ Icc (15 / 8 : ℝ) m1, 0 < μ := fun μ hμ => by linarith [hμ.1]
  have cex : ContinuousOn ex (Icc (15 / 8) m1) := fun μ _ => (hasDerivAt_ex μ).continuousAt.continuousWithinAt
  have cen : ContinuousOn (fun μ => en μ ^ 2) (Icc (15 / 8) m1) := fun μ _ =>
    (hasDerivAt_en2 μ).continuousAt.continuousWithinAt
  have crh : ContinuousOn rh (Icc (15 / 8) m1) := fun μ hμ =>
    (hasDerivAt_rh (hpos μ hμ)).continuousAt.continuousWithinAt
  have cY : ∀ l, ContinuousOn (fun μ => ev l (tt μ)) (Icc (15 / 8) m1) := fun l μ hμ =>
    (hasDerivAt_Y l (hpos μ hμ)).continuousAt.continuousWithinAt
  have c0 : ContinuousOn (fun μ => D0 ε μ (w μ)) (Icc (15 / 8) m1) :=
    (((cex.mul continuousOn_id).mul (hc 0)).div_const _).sub (continuousOn_const.mul (cY a0))
  have c1 : ContinuousOn (fun μ => D1 ε μ (w μ)) (Icc (15 / 8) m1) :=
    ((cex.mul (hc 1)).div_const _).sub (continuousOn_const.mul (cY a1))
  have c2 : ContinuousOn (fun μ => D2 ε μ (w μ)) (Icc (15 / 8) m1) :=
    ((cex.mul (hc 2)).div (by fun_prop) fun μ hμ => by have := hpos μ hμ; positivity).sub
      (continuousOn_const.mul (cY a2))
  have c3 : ContinuousOn (fun μ => w μ 3 - 4 * μ ^ 3) (Icc (15 / 8) m1) := (hc 3).sub (by fun_prop)
  have cA := (c0.sub c1).add c2
  have hcont : ∀ i, ContinuousOn (ph ε w i) (Icc (15 / 8) m1) := by
    intro i
    fin_cases i
    · exact ((((c0.pow 2).add (c1.pow 2)).add (c2.pow 2)).sub ((cA.pow 2).div_const 3)).sub
        (continuousOn_const.mul (crh.pow 2))
    · exact cA.sub (continuousOn_const.mul crh)
    · exact cA.neg.sub (continuousOn_const.mul crh)
    · exact c3.sub (continuousOn_const.mul cen)
    · exact c3.neg.sub (continuousOn_const.mul cen)
  have hend : ∀ i, ph ε w i m1 < 0 := by
    have hr := rh_pos hm1
    have he := en_pos m1
    intro i
    fin_cases i
    · show VV (D0 ε m1 (w m1)) (D1 ε m1 (w m1)) (D2 ε m1 (w m1)) - 6 * zt ^ 2 * rh m1 ^ 2 < 0
      rw [h0, h1, h2, VV]
      have : 0 < 6 * zt ^ 2 * rh m1 ^ 2 := by positivity
      linarith
    · show (D0 ε m1 (w m1) - D1 ε m1 (w m1) + D2 ε m1 (w m1)) - 3 * al * rh m1 < 0
      rw [h0, h1, h2]
      have : 0 < 3 * al * rh m1 := by positivity
      linarith
    · show -(D0 ε m1 (w m1) - D1 ε m1 (w m1) + D2 ε m1 (w m1)) - 3 * al * rh m1 < 0
      rw [h0, h1, h2]
      have : 0 < 3 * al * rh m1 := by positivity
      linarith
    · show (w m1 3 - 4 * m1 ^ 3) - vr * en m1 ^ 2 < 0
      rw [h3]
      have : 0 < vr * en m1 ^ 2 := by positivity
      linarith
    · show -(w m1 3 - 4 * m1 ^ 3) - vr * en m1 ^ 2 < 0
      rw [h3]
      have : 0 < vr * en m1 ^ 2 := by positivity
      linarith
  have hall := barrier hcont hend ?_
  · exact fun μ hμ => tube_of_ph fun i => (hall μ hμ i).le
  intro μ hμ hle i hi
  have hT := tube_of_ph hle
  have hμ8 := hμ.1
  have hμ0 := hpos μ hμ
  have hMμ : 4 * μ ^ 3 + 1 ≤ M := by
    have : μ ^ 3 ≤ m1 ^ 3 := by gcongr; exact hμ.2
    linarith
  have hw' := hw μ hμ
  rw [G_eq (hT.le_M hμ8 hε hMμ)] at hw'
  refine ⟨_, ?_, ph_der hμ0 hw' i⟩
  obtain ⟨n0, n1, n2⟩ := hT.eta hμ8 hε
  have hg := g_le hμ8 n0 hT.r
  have ht := tt_pos hμ8
  have hρ := rh_pos hμ8
  have hx : 0 < 12 * μ ^ 3 := by positivity
  have hAp := abs_lt.1 (A_pos ht hρ hT.V hg)
  have hrp := abs_lt.1 (r_pos hμ8 (en_pos μ) n0 n2)
  fin_cases i
  · have hV : VV (D0 ε μ (w μ)) (D1 ε μ (w μ)) (D2 ε μ (w μ)) - 6 * zt ^ 2 * rh μ ^ 2 = 0 := hi
    exact mul_pos hx (V_pos ht (tt_le hμ8) hρ (sub_eq_zero.1 hV) hT.A hg hε (by positivity) (t23_le hμ8))
  · exact mul_pos hx (by linarith [hAp.1])
  · exact mul_pos hx (by linarith [hAp.2])
  · show 0 < 48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2 + 24 * μ ^ 3 * vr * en μ ^ 2
    linarith [hrp.1]
  · show 0 < -(48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2) + 24 * μ ^ 3 * vr * en μ ^ 2
    linarith [hrp.2]

end CWFlow.Hairclip.S1Ex.Tail

/-- info: 'CWFlow.Hairclip.S1Ex.Tail.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.core
