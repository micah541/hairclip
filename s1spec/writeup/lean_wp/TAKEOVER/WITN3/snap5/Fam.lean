import CWFlow.Hairclip.P2W5.Pos

/-!
# P2W5 2: the graph function of a base arc over a cell and its derivatives

`footF_s`, `footV_along`: derivatives of the foot equations.  `footFam`: for one frame `q` the foot points `x(s)` of an arc with angle jets `ft` over a cell form a differentiable family with
`x′ = L (1 - k u)/cos d`, `u′ = (1 - k u) tan d` (`d` = angle difference at the foot, `u = footV` at the foot).  `uJ_within`: the derivatives of `u` are the formulas `uJ` (chain rule; the
computation of `P2T.uJ_deriv`, on closed cells and with three derivatives of the angle only).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.P2W5

open CWFlow.Hairclip CWFlow.Hairclip.K6 Step3 P2K P2W P2A P2W2 P2T P2W3 P2W4
open CWFlow.Hairclip.P2 hiding sg_cont

local notation "⟪" x ", " y "⟫" => inner ℝ x y

section
variable {S : Shrinker} {b : Base}

theorem TT1 (S : Shrinker) (s : ℝ) : ⟪S.T s, S.T s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.norm_T]; norm_num
theorem Tnu (S : Shrinker) (s : ℝ) : ⟪S.T s, S.nu s⟫ = 0 := by rw [real_inner_comm]; exact nuT S s

/-- `∂_s` of the foot equation at a fixed point. -/
theorem footF_s (q : Fin 3 → ℝ) (x s : ℝ) : HasDerivAt (fun s => footF S b q s x) (-1 + S.k s * footV S b q s x) s := by
  have h := ((GraphOp.Fr.hasDerivAt_Γ S s).const_sub (zF q (b.gt x))).inner ℝ (GraphOp.Fr.hasDerivAt_T S s)
  refine h.congr_deriv ?_
  rw [inner_neg_left, TT1, ← Complex.real_smul, real_inner_smul_right]; unfold footV; ring

/-- Derivative of the normal value along a family of foot points. -/
theorem footV_along (hb : BaseReg b) (q : Fin 3 → ℝ) {I : Set ℝ} {x : ℝ → ℝ} {x' s : ℝ} (hx : HasDerivWithinAt x x' I s) (h0 : footF S b q s (x s) = 0) :
    HasDerivWithinAt (fun s => footV S b q s (x s)) (x' * ((q 1)⁻¹ * sin (b.ft 0 (x s) - thS S s))) I s := by
  have z : HasDerivWithinAt (fun s => zF q (b.gt (x s))) (x' • ((q 1)⁻¹ • Complex.exp ((b.ft 0 (x s) : ℂ) * Complex.I))) I s := by
    have h1 : HasDerivAt (fun x => zF q (b.gt x)) ((q 1)⁻¹ • Complex.exp ((b.ft 0 (x s) : ℂ) * Complex.I)) (x s) := by
      simp only [zF_smul]; exact ((hb.gt_der (x s)).sub_const ((q 0 : ℝ) : ℂ)).const_smul ((q 1)⁻¹)
    exact h1.scomp_hasDerivWithinAt s hx
  have h := (z.sub (GraphOp.Fr.hasDerivAt_Γ S s).hasDerivWithinAt).inner ℝ (GraphOp.Fr.hasDerivAt_nu S s).hasDerivWithinAt
  refine h.congr_deriv ?_
  have e := inner_nu S 1 (b.ft 0 (x s)) s
  rw [Complex.ofReal_one, one_mul, one_mul] at e
  have e2 : ⟪zF q (b.gt (x s)) - S.Γ s, -(S.k s : ℂ) * S.T s⟫ = 0 := by
    rw [show -(S.k s : ℂ) * S.T s = (-S.k s) • S.T s by rw [Complex.real_smul]; push_cast; ring, real_inner_smul_right]
    unfold P2W3.footF at h0; rw [h0, mul_zero]
  change ⟪zF q (b.gt (x s)) - S.Γ s, -(S.k s : ℂ) * S.T s⟫ + ⟪x' • ((q 1)⁻¹ • Complex.exp ((b.ft 0 (x s) : ℂ) * Complex.I)) - S.T s, S.nu s⟫ = _
  rw [e2, inner_sub_left, Tnu, real_inner_smul_left, real_inner_smul_left, e]; ring

/-- **The family of foot points over a cell.** -/
theorem footFam (hb : BaseReg b) {q : Fin 3 → ℝ} (qp : 0 < q 1) {s0 s1 xl xh mc ε sx : ℝ} {X : ℝ → ℝ} (m0 : 0 < mc) (hc : ∀ s ∈ Icc s0 s1, ∀ x ∈ Icc xl xh, mc ≤ cos (b.ft 0 x - thS S s))
    (hX : ∀ s ∈ Icc s0 s1, xl ≤ X s - sx ∧ X s + sx ≤ xh) (hε : ∀ s ∈ Icc s0 s1, |footF S b q s (X s)| ≤ ε) (hsx : ε * q 1 ≤ mc * sx) :
    ∃ x : ℝ → ℝ, ∀ s ∈ Icc s0 s1, x s ∈ Icc xl xh ∧ |x s - X s| ≤ sx ∧ footF S b q s (x s) = 0 ∧
      HasDerivWithinAt x ((1 - S.k s * footV S b q s (x s)) * q 1 / cos (b.ft 0 (x s) - thS S s)) (Icc s0 s1) s ∧
      HasDerivWithinAt (fun s => footV S b q s (x s)) (J1 (S.k s) (footV S b q s (x s)) (Real.tan (b.ft 0 (x s) - thS S s))) (Icc s0 s1) s := by
  have qi : 0 < (q 1)⁻¹ := inv_pos.2 qp
  -- existence
  have ex : ∀ s, ∃ x, s ∈ Icc s0 s1 → x ∈ Icc xl xh ∧ |x - X s| ≤ sx ∧ footF S b q s x = 0 := fun s => by
    by_cases hs : s ∈ Icc s0 s1
    swap; · exact ⟨0, fun h => absurd h hs⟩
    have ε0 : 0 ≤ ε := (abs_nonneg _).trans (hε s hs)
    have sx0 : 0 ≤ sx := nonneg_of_mul_nonneg_right ((mul_nonneg ε0 qp.le).trans hsx) m0
    obtain ⟨w1, w2⟩ := hX s hs
    have slope : ∀ y ∈ Icc xl xh, ∀ z ∈ Icc xl xh, y ≤ z → (q 1)⁻¹ * mc * (z - y) ≤ footF S b q s z - footF S b q s y := fun y hy z hz hyz =>
      (convex_Icc xl xh).mul_sub_le_image_sub_of_le_deriv (f := footF S b q s) (C := (q 1)⁻¹ * mc) (fun z _ => (footF_der hb q s z).continuousAt.continuousWithinAt)
        (fun z _ => (footF_der hb q s z).differentiableAt.differentiableWithinAt)
        (fun z hz => by rw [(footF_der hb q s z).deriv]; exact mul_le_mul_of_nonneg_left (hc s hs z (interior_subset hz)) qi.le) y hy z hz hyz
    have big : ε ≤ (q 1)⁻¹ * mc * sx := by rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ qp]; exact hsx
    have f1 := slope _ ⟨w1, by linarith⟩ (X s) ⟨by linarith, by linarith⟩ (by linarith)
    have f2 := slope (X s) ⟨by linarith, by linarith⟩ _ ⟨by linarith, w2⟩ (by linarith)
    rw [sub_sub_cancel] at f1
    rw [add_sub_cancel_left] at f2
    obtain ⟨b1, b2⟩ := abs_le.1 (hε s hs)
    have cF : ContinuousOn (footF S b q s) (Icc (X s - sx) (X s + sx)) := fun z _ => (footF_der hb q s z).continuousAt.continuousWithinAt
    obtain ⟨x, hx, fx⟩ := intermediate_value_Icc (by linarith) cF (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    exact ⟨x, fun _ => ⟨⟨w1.trans hx.1, hx.2.trans w2⟩, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, fx⟩⟩
  choose x hx using ex
  refine ⟨x, fun s hs => ?_⟩
  obtain ⟨x1, x2, x3⟩ := hx s hs
  suffices H : HasDerivWithinAt x ((1 - S.k s * footV S b q s (x s)) * q 1 / cos (b.ft 0 (x s) - thS S s)) (Icc s0 s1) s by
    refine ⟨x1, x2, x3, H, (footV_along hb q H x3).congr_deriv ?_⟩
    have c0 : cos (b.ft 0 (x s) - thS S s) ≠ 0 := (m0.trans_le (hc s hs _ x1)).ne'
    unfold J1; rw [Real.tan_eq_sin_div_cos]; field_simp
  -- mean value theorem between two foot points
  have mv : ∀ s', ∃ ξ, s' ∈ Icc s0 s1 → ξ ∈ Icc xl xh ∧ |ξ - x s| ≤ |x s' - x s| ∧ (q 1)⁻¹ * cos (b.ft 0 ξ - thS S s') * (x s' - x s) = -footF S b q s' (x s) := fun s' => by
    by_cases hs' : s' ∈ Icc s0 s1
    swap; · exact ⟨0, fun h => absurd h hs'⟩
    obtain ⟨y1, y2, y3⟩ := hx s' hs'
    rcases lt_trichotomy (x s) (x s') with h | h | h
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (footF S b q s') _ h (fun z _ => (footF_der hb q s' z).continuousAt.continuousWithinAt) fun z _ => footF_der hb q s' z
      refine ⟨ξ, fun _ => ⟨⟨x1.1.trans hξ.1.le, hξ.2.le.trans y1.2⟩, ?_, ?_⟩⟩
      · rw [abs_of_pos (sub_pos.2 hξ.1), abs_of_pos (sub_pos.2 h)]; linarith [hξ.2]
      · rw [e, y3, zero_sub, div_mul_cancel₀ _ (sub_pos.2 h).ne']
    · exact ⟨x s, fun _ => ⟨x1, by simp, by rw [← h, sub_self, mul_zero, h, y3, neg_zero]⟩⟩
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (footF S b q s') _ h (fun z _ => (footF_der hb q s' z).continuousAt.continuousWithinAt) fun z _ => footF_der hb q s' z
      refine ⟨ξ, fun _ => ⟨⟨y1.1.trans hξ.1.le, hξ.2.le.trans x1.2⟩, ?_, ?_⟩⟩
      · rw [abs_of_neg (sub_neg.2 hξ.2), abs_of_neg (sub_neg.2 h)]; linarith [hξ.1]
      · rw [e, y3, sub_zero]
        have := (sub_pos.2 h).ne'
        field_simp; ring
  choose ξ hξ using mv
  have hF := footF_s (S := S) (b := b) q (x s) s
  have cF : Tendsto (fun s' => q 1 / mc * |footF S b q s' (x s)|) (𝓝[Icc s0 s1] s) (𝓝 0) := by
    have t := (hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Icc s0 s1))).abs
    have := t.const_mul (q 1 / mc)
    simpa [x3] using this
  have lip : ∀ s' ∈ Icc s0 s1, |x s' - x s| ≤ q 1 / mc * |footF S b q s' (x s)| := fun s' hs' => by
    obtain ⟨h1, -, h3⟩ := hξ s' hs'
    have c1 := hc s' hs' _ h1
    rw [← abs_neg (footF S b q s' (x s)), ← h3, abs_mul, abs_of_pos (mul_pos qi (m0.trans_le c1))]
    rw [show q 1 / mc * ((q 1)⁻¹ * cos (b.ft 0 (ξ s') - thS S s') * |x s' - x s|) = cos (b.ft 0 (ξ s') - thS S s') / mc * |x s' - x s| by field_simp]
    exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_div m0).2 c1)
  have me : ∀ᶠ s' in 𝓝[Icc s0 s1] s, s' ∈ Icc s0 s1 := self_mem_nhdsWithin
  have tξ : Tendsto ξ (𝓝[Icc s0 s1] s) (𝓝 (x s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ cF
    filter_upwards [me] with s' hs'
    rw [Real.dist_eq]; exact (hξ s' hs').2.1.trans (lip s' hs')
  have tc : Tendsto (fun s' => cos (b.ft 0 (ξ s') - thS S s')) (𝓝[Icc s0 s1] s) (𝓝 (cos (b.ft 0 (x s) - thS S s))) :=
    (Real.continuous_cos.continuousAt.tendsto).comp ((((hb.ft_der 0 (by norm_num) (x s)).continuousAt.tendsto).comp tξ).sub ((continuous_thS S).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have c0 : cos (b.ft 0 (x s) - thS S s) ≠ 0 := (m0.trans_le (hc s hs _ x1)).ne'
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have tF := (hasDerivWithinAt_iff_tendsto_slope.1 (hF.hasDerivWithinAt (s := Icc s0 s1)))
  have lim := (tF.neg.mul_const (q 1)).div (tc.mono_left (nhdsWithin_mono s sdiff_subset)) c0
  have ev : (fun s' => -slope (fun σ => footF S b q σ (x s)) s s' * q 1 / cos (b.ft 0 (ξ s') - thS S s')) =ᶠ[𝓝[Icc s0 s1 \ {s}] s] slope x s := by
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    obtain ⟨h1, -, h3⟩ := hξ s' hs'.1
    have n1 : s' - s ≠ 0 := sub_ne_zero.2 hs'.2
    have n2 : cos (b.ft 0 (ξ s') - thS S s') ≠ 0 := (m0.trans_le (hc s' hs'.1 _ h1)).ne'
    have n3 := qp.ne'
    simp only [slope_def_field, x3, sub_zero]
    rw [show footF S b q s' (x s) = -((q 1)⁻¹ * cos (b.ft 0 (ξ s') - thS S s') * (x s' - x s)) by rw [h3, neg_neg]]
    field_simp
  have lim' : Tendsto (fun s' => -slope (fun σ => footF S b q σ (x s)) s s' * q 1 / cos (b.ft 0 (ξ s') - thS S s')) (𝓝[Icc s0 s1 \ {s}] s)
      (𝓝 (-(-1 + S.k s * footV S b q s (x s)) * q 1 / cos (b.ft 0 (x s) - thS S s))) := lim
  have e1 := lim'.congr' ev
  convert e1 using 2
  ring

/-- **The derivatives of the graph function** on a closed cell are the formulas `uJ`. -/
theorem uJ_within {φ : ℕ → ℝ → ℝ} {v : ℝ} (hv0 : 0 < v) (jet : ∀ j ≤ 2, ∀ x, HasDerivAt (φ j) (φ (j + 1) x) x) {I : Set ℝ} {u y : ℝ → ℝ}
    (hu : ∀ σ ∈ I, HasDerivWithinAt u (J1 (S.k σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ))) I σ) (hy : ∀ σ ∈ I, HasDerivWithinAt y (JM v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹) I σ)
    (hcos : ∀ σ ∈ I, cos (φ 0 (y σ) - thS S σ) ≠ 0) :
    ∀ j < 3, ∀ σ ∈ I, HasDerivWithinAt (uJ S v φ u y j) (uJ S v φ u y (j + 1) σ) I σ := by
  intro j hj σ hσ
  have hv := hv0.ne'
  have hc := hcos σ hσ
  have hu := hu σ hσ
  have hy := hy σ hσ
  have hd : HasDerivWithinAt (fun σ => φ 0 (y σ) - thS S σ) (JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) I σ :=
    (((jet 0 (by norm_num) (y σ)).comp_hasDerivWithinAt σ hy).sub (hasDerivAt_thS S σ).hasDerivWithinAt).congr_deriv (by unfold JD1; ring)
  have ht : HasDerivWithinAt (fun σ => Real.tan (φ 0 (y σ) - thS S σ))
      ((1 + Real.tan (φ 0 (y σ) - thS S σ) ^ 2) * JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) I σ := by
    refine ((Real.hasDerivAt_tan hc).comp_hasDerivWithinAt σ hd).congr_deriv ?_
    rw [one_div, ← Real.inv_one_add_tan_sq hc, inv_inv]
  have hq : HasDerivWithinAt (fun σ => (cos (φ 0 (y σ) - thS S σ))⁻¹)
      ((cos (φ 0 (y σ) - thS S σ))⁻¹ * Real.tan (φ 0 (y σ) - thS S σ) * JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) I σ := by
    refine (((Real.hasDerivAt_cos _).comp_hasDerivWithinAt σ hd).inv hc).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; simp only [Function.comp]; field_simp
  have h1 := (jet 1 (by norm_num) (y σ)).comp_hasDerivWithinAt σ hy
  have hk := (GraphOp.Fr.hasDerivAt_k S σ).hasDerivWithinAt (s := I)
  have hm := (GraphOp.Fr.hasDerivAt_m S σ).hasDerivWithinAt (s := I)
  have fu : ∀ i, uJ S v φ u y i = fun σ => uJ S v φ u y i σ := fun i => rfl
  interval_cases j
  · exact hu
  · refine (((hasDerivWithinAt_const σ I (1 : ℝ)).sub (hk.mul hu)).mul ht).congr_deriv ?_
    simp only [uJ, J2, JE1, Pi.sub_apply, Pi.mul_apply]; ring
  · have hE : HasDerivWithinAt (fun σ => 1 - S.k σ * u σ) (JE1 (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ))) I σ :=
      ((hk.mul hu).const_sub 1).congr_deriv (by unfold JE1; ring)
    have hJ1 : HasDerivWithinAt (fun σ => J1 (S.k σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)))
        (J2 v (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) I σ :=
      (hE.mul ht).congr_deriv (by unfold J2; ring)
    have hE1 : HasDerivWithinAt (fun σ => JE1 (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)))
        (JE2 v (S.k σ) (S.m σ) (S.p σ / 4) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) I σ :=
      ((hm.mul hu).add (hk.mul hJ1)).neg.congr_deriv (by unfold JE2; ring)
    have hM : HasDerivWithinAt (fun σ => JM v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹)
        (JM1 v (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ))) I σ :=
      ((hE.mul hq).div_const v).congr_deriv (by unfold JM1; ring)
    have hD : HasDerivWithinAt (fun σ => JD1 v (S.k σ) (u σ) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ)))
        (JD2 v (S.k σ) (S.m σ) (u σ) (Real.tan (φ 0 (y σ) - thS S σ)) (cos (φ 0 (y σ) - thS S σ))⁻¹ (φ 1 (y σ)) (φ 2 (y σ))) I σ :=
      ((hM.mul h1).sub hk).congr_deriv (by unfold JD2; simp only [Function.comp]; ring)
    refine ((hE1.mul ht).add (hE.mul (((ht.pow 2).const_add 1).mul hD))).congr_deriv ?_
    simp only [uJ, J3, Pi.pow_apply, Pi.mul_apply]; push_cast; ring

/-- The jets of `w = u - α ψ₃ - α² h₂` along the family: derivatives of each other. -/
theorem wJ_within {D : SlowData} {α : ℝ} {I : Set ℝ} {z : ℕ → ℝ → ℝ} (hz : ∀ j < 3, ∀ σ ∈ I, HasDerivWithinAt (z j) (z (j + 1) σ) I σ) :
    ∀ j < 3, ∀ σ ∈ I, HasDerivWithinAt (fun σ => wJ D α σ (fun j => z j σ) j) (wJ D α σ (fun j => z j σ) (j + 1)) I σ :=
  fun j hj σ hσ => ((hz j hj σ hσ).sub ((jets_of_contDiff (n := 4) (by exact_mod_cast D.psi3_contDiff) (by omega) σ).const_mul α).hasDerivWithinAt).sub
    ((jets_of_contDiff (n := 4) (by exact_mod_cast D.h2_contDiff) (by omega) σ).const_mul (α ^ 2)).hasDerivWithinAt
end

/-- info: 'CWFlow.Hairclip.P2W5.footFam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms footFam
/-- info: 'CWFlow.Hairclip.P2W5.uJ_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uJ_within

end CWFlow.Hairclip.P2W5
