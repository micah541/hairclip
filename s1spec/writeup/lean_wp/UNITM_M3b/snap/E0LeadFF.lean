import CWFlow.Hairclip.ModM.E2Mod
import CWFlow.Hairclip.ModM.FFields

/-!
# Unit M (M3b, RM5 F-1): lead-exact `E`-row pieces from `NumModFF`

`NumMod.EA*/EB*` lump the `u₀`-part and the `w`-part of `E_kj`. For the E0 lemma the `α`-lead of the `E`-loop
is kept exact, so the `w`-part is needed alone, at certificate size. With `χA₀ = χA₁(u₀)`, `χB₀ = χB₁(u₀)`
(`E2Mod.chiA0/chiB0`) and a test function `f = f_j` with `⟨w̃, f⟩ = 0`:

* `EAw_of_FF`: `|⟨χA₁(u), f⟩ − ⟨χA₀, f⟩| ≤ Pq1_j W₁ + ISq_j S₁ + C_{A0} A ‖f‖`;
* `EBw_of_FF`: `|⟨χB₁(u), f⟩ − ⟨χB₀, f⟩| ≤ Pc1_j W₁ + ISc_j S₁ + C_{B0} A ‖f‖`.

Split: `χA₁(u) − χA₀ = −w̃ + χw′q/α_g(u) + χu₀′q(1/α_g(u) − 1/α_g(u₀))`; the middle term by `row_core` (with zero
`u₀`-part; `pq1`, `isq`, `α_g(u) ≥ AGL`), the last pointwise by `C_{A0}|w̃|` (`NumE0T.drift`) and Cauchy–Schwarz.
Also `EA0_of_FF`, `EB0_of_FF`: `|⟨χA₀, f_j⟩| ≤ e1_j|α|`, `|⟨χB₀, f_j⟩| ≤ e2_j|α|` (`EA_of_FF` at `w = 0`).
Records: `writeup/lean_wp/UNITM_M3b/`.
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.K6
  CWFlow.Hairclip.Toolkit

/-! ### Copies of `FFDerive` helpers (namespace `FFc`)

`FFDerive` and `E2Mod` cannot be imported together (both declare `ModM.cont_u0'`); neither may be edited now. The
helpers below are verbatim copies of `FFDerive.lean` (section "Small facts" through `deriv_uOf_eq`) in the
namespace `ModM.FFc`. -/

namespace FFc

variable {S : Shrinker} {D : SlowData}

/-! ### Small facts -/

theorem chi_mem01 (x : ℝ) : 0 ≤ S.chi x ∧ S.chi x ≤ 1 := ⟨chi32_nonneg _, chi32_le_one _⟩

theorem cont_dpsi3 : Continuous (deriv D.psi3) := D.psi3_contDiff.continuous_deriv (by norm_num)
theorem cont_dh2 : Continuous (deriv D.h2) := D.h2_contDiff.continuous_deriv (by norm_num)

theorem deriv_u0_eq (α x : ℝ) : deriv (u0 D α) x = α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x := by
  have h1 : DifferentiableAt ℝ D.psi3 x := D.psi3_contDiff.differentiable (by norm_num) x
  have h2 : DifferentiableAt ℝ D.h2 x := D.h2_contDiff.differentiable (by norm_num) x
  show deriv (fun y => α * D.psi3 y + α ^ 2 * D.h2 y) x = _
  exact ((h1.hasDerivAt.const_mul α).add (h2.hasDerivAt.const_mul (α ^ 2))).deriv

theorem cont_du0 (α : ℝ) : Continuous (deriv (u0 D α)) := by
  have e : deriv (u0 D α) = fun x => α * deriv D.psi3 x + α ^ 2 * deriv D.h2 x := funext (deriv_u0_eq α)
  rw [e]; exact (continuous_const.mul cont_dpsi3).add (continuous_const.mul cont_dh2)

theorem cont_u0' (α : ℝ) : Continuous (u0 D α) := (u0_contDiff D α).continuous

theorem abs_lin_le {α a b : ℝ} (hα : |α| ≤ 1e-3) : |α * a + α ^ 2 * b| ≤ |α| * (|a| + 1e-3 * |b|) := by
  have h1 : |α * a + α ^ 2 * b| ≤ |α| * |a| + |α| ^ 2 * |b| := by
    calc _ ≤ |α * a| + |α ^ 2 * b| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_pow]
  have h2 : |α| ^ 2 * |b| ≤ |α| * (1e-3 * |b|) := by
    have := mul_le_mul_of_nonneg_left hα (abs_nonneg α)
    nlinarith [abs_nonneg b, abs_nonneg α]
  nlinarith

theorem abs_lin_le' {α a b : ℝ} (hα : |α| ≤ 1e-3) : |α * a + α ^ 2 * b| ≤ 1e-3 * |a| + 1e-6 * |b| := by
  have h := abs_lin_le (a := a) (b := b) hα
  have h3 : |α| * (|a| + 1e-3 * |b|) ≤ 1e-3 * (|a| + 1e-3 * |b|) :=
    mul_le_mul_of_nonneg_right hα (by positivity)
  linarith

/-- `α_g ≥ AGL` on `[0, x_χ₁]` (`agC`, `agS`, `EBox`). -/
theorem alG_ge {C : ModC} (F : NumModFF S D C) {α : ℝ} {w : ℝ → ℝ} (he : EBox S α w) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) S.xChi1) : AGL ≤ alG (S.k x) (uOf D α w x) := by
  have hu : |u0 D α x| ≤ 1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| := abs_lin_le' he.1
  have hk := abs_nonneg (S.k x)
  have key : ∀ η : ℝ, |w x| ≤ η → |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + η) ≤ 1 - AGL →
      AGL ≤ alG (S.k x) (uOf D α w x) := by
    intro η hw hb
    have : S.k x * (u0 D α x + w x) ≤ |S.k x| * (1e-3 * |D.psi3 x| + 1e-6 * |D.h2 x| + η) := by
      calc S.k x * (u0 D α x + w x) ≤ |S.k x * (u0 D α x + w x)| := le_abs_self _
        _ = |S.k x| * |u0 D α x + w x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hk
    unfold alG uOf; linarith
  rcases le_total x S.xChi0 with h | h
  · exact key 0.01 (he.2.1 x ⟨hx.1, h⟩) (F.agC x ⟨hx.1, h⟩)
  · exact key 0.02 (he.2.2 x ⟨h, hx.2⟩) (F.agS x ⟨h, hx.2⟩)

theorem iteratedDeriv_chi_left {x : ℝ} (hx : x < S.xChi0) {k : ℕ} (hk : 1 ≤ k) : iteratedDeriv k S.chi x = 0 := by
  have he : S.chi =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun z hz => S.chi_of_le (le_of_lt hz)
  rw [he.iteratedDeriv_eq k, iteratedDeriv_const, if_neg (by omega)]

theorem deriv_chi_le {x : ℝ} (hx : x ≤ S.xChi0) : deriv S.chi x = 0 := by
  rcases lt_or_eq_of_le hx with hl | he
  · simpa [iteratedDeriv_one] using iteratedDeriv_chi_left hl (k := 1) le_rfl
  · subst he
    have := chi_jet_zero_left (S := S) (k := 1) le_rfl (by norm_num)
    simpa [iteratedDeriv_one] using this

theorem ga_abs {b : ℝ} {f : ℝ → ℝ} (hf : GA b f) : GA b fun x => |f x| := by
  obtain ⟨hm, M, hM⟩ := hf
  refine ⟨?_, M, ?_⟩
  · have := hm.norm; simpa [Real.norm_eq_abs] using this
  · filter_upwards [hM] with x hx; rwa [abs_abs]

/-! ### `W₁` dominates `‖w′‖_{ρ,[0,x_χ₀]}` -/

theorem wl2_dw_le_W1 (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {w : ℝ → ℝ}
    (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) : wl2 rho 0 S.xChi0 (deriv w) ≤ (normsOf S w).W1 := by
  have hX0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hX01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hX1 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have sub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hwt : ContDiffOn ℝ 1 (wTilde S w) (Ioo (-1) 61) :=
    ((EI.contDiff_chi S).of_le (by norm_num)).contDiffOn.mul h1
  have cdt : ContinuousOn (iteratedDeriv 1 (wTilde S w)) (Icc 0 S.xChi1) :=
    (EI.continuousOn_iteratedDeriv_of isOpen_Ioo hwt (j := 1) le_rfl).mono sub
  have eq : ∀ x ∈ Icc (0 : ℝ) S.xChi0, iteratedDeriv 1 (wTilde S w) x = deriv w x := by
    intro x hx
    have hxo : x ∈ Ioo (-1 : ℝ) 61 := sub ⟨hx.1, hx.2.trans hX01⟩
    have dw : DifferentiableAt ℝ w x := (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hxo)
    have dc : DifferentiableAt ℝ S.chi x := (EI.contDiff_chi S).differentiable (by norm_num) x
    rw [iteratedDeriv_one]
    show deriv (fun y => S.chi y * w y) x = _
    have hd : HasDerivAt (fun y => S.chi y * w y) (deriv S.chi x * w x + S.chi x * deriv w x) x :=
      dc.hasDerivAt.mul dw.hasDerivAt
    rw [hd.deriv, deriv_chi_le hx.2, S.chi_of_le hx.2]; ring
  have e1 : wl2 rho 0 S.xChi0 (deriv w) = wl2 rho 0 S.xChi0 (iteratedDeriv 1 (wTilde S w)) := by
    unfold wl2; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hX0] at hx
    simp only [eq x hx]
  rw [e1]
  have hii : IntervalIntegrable (fun x => rho x * iteratedDeriv 1 (wTilde S w) x ^ 2) volume 0 S.xChi1 :=
    ii_of_cont (xChi1_nonneg' hhi) (continuous_rhoE.continuousOn.mul (cdt.pow 2))
  exact wl2_mono_interval (W := rho) (f := iteratedDeriv 1 (wTilde S w)) (a := 0) (b := S.xChi0) (c := 0)
    (d := S.xChi1) le_rfl hX0 hX01 (fun x _ => (rho_pos' x).le) hii

/-! ### The `E` rows -/

section rows

variable {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (F : NumModFF S D C)
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)

include h F hlo hhi hf3

omit h F hlo hhi in
theorem cont_fJ (j : Fin 3) : Continuous (fJ S D j) := by
  fin_cases j
  · exact cont_chi.mul (EIMod.continuous_p S)
  · exact cont_chi.mul continuous_psi2
  · exact hf3

omit F hlo hhi hf3 in
theorem vec_nn (j : Fin 3) :
    0 ≤ e1V C j ∧ 0 ≤ Pq1V C j ∧ 0 ≤ Pq0V C j ∧ 0 ≤ ISqV C j ∧ 0 ≤ ISqkV C j ∧
      0 ≤ e2V C j ∧ 0 ≤ Pc1V C j ∧ 0 ≤ Pc0V C j ∧ 0 ≤ IScV C j ∧ 0 ≤ ISckV C j := by
  fin_cases j
  · exact ⟨h.e1_0_nn, h.Pq1_0_nn, h.Pq0_0_nn, h.ISq_0_nn, h.ISqk_0_nn, h.e2_0_nn, h.Pc1_0_nn, h.Pc0_0_nn,
      h.ISc_0_nn, h.ISck_0_nn⟩
  · exact ⟨h.e1_1_nn, h.Pq1_1_nn, h.Pq0_1_nn, h.ISq_1_nn, h.ISqk_1_nn, h.e2_1_nn, h.Pc1_1_nn, h.Pc0_1_nn,
      h.ISc_1_nn, h.ISck_1_nn⟩
  · exact ⟨h.e1_2_nn, h.Pq1_2_nn, h.Pq0_2_nn, h.ISq_2_nn, h.ISqk_2_nn, h.e2_2_nn, h.Pc1_2_nn, h.Pc0_2_nn,
      h.ISc_2_nn, h.ISck_2_nn⟩

/-- The common setting of the two rows: `X₀ ≤ X₁`, `w` differentiable on `[0, X₁]`, `α_g ≥ AGL`. -/
theorem row_setting {α : ℝ} {w : ℝ → ℝ} (he : EBox S α w) (h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61)) :
    0 ≤ S.xChi0 ∧ S.xChi0 ≤ S.xChi1 ∧ (∀ x ∈ Icc (0 : ℝ) S.xChi1, DifferentiableAt ℝ w x) ∧
      ContinuousOn w (Icc 0 S.xChi1) ∧ ContinuousOn (deriv w) (Icc 0 S.xChi1) ∧
      ContinuousOn (fun x => alG (S.k x) (uOf D α w x)) (Icc 0 S.xChi1) ∧
      (∀ x ∈ Icc (0 : ℝ) S.xChi1, AGL ≤ alG (S.k x) (uOf D α w x)) := by
  have hX0 : 0 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hX01 : S.xChi0 ≤ S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith
  have hX1 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have sub : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-1) 61 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have cw : ContinuousOn w (Icc 0 S.xChi1) := h1.continuousOn.mono sub
  have cdw : ContinuousOn (deriv w) (Icc 0 S.xChi1) := by
    have := (EI.continuousOn_iteratedDeriv_of isOpen_Ioo h1 (j := 1) le_rfl).mono sub
    simpa [iteratedDeriv_one] using this
  refine ⟨hX0, hX01, fun x hx => (h1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds (sub hx)),
    cw, cdw, ?_, fun x hx => alG_ge F he hx⟩
  unfold alG uOf
  exact continuousOn_const.sub ((EIMod.continuous_k S).continuousOn.mul ((cont_u0' α).continuousOn.add cw))

omit h F hlo hhi hf3 in
theorem deriv_uOf_eq {α : ℝ} {w : ℝ → ℝ} {x : ℝ} (hw : DifferentiableAt ℝ w x) :
    deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := by
  have h0 : DifferentiableAt ℝ (u0 D α) x := (u0_contDiff D α).differentiable (by norm_num) x
  show deriv (fun y => u0 D α y + w y) x = _
  exact deriv_add h0 hw


end rows

end FFc

open FFc

variable {S : Shrinker} {D : SlowData}

/-- The two denominators dominate `ag = 1 − |k|(|u₀| + 0.02)` where `|w| ≤ 0.02`. -/
theorem ag_both {k U W : ℝ} (hw : |W| ≤ 0.02) :
    1 - |k| * (|U| + 0.02) ≤ alG k (U + W) ∧ 1 - |k| * (|U| + 0.02) ≤ alG k U := by
  have hk := abs_nonneg k
  constructor
  · have : k * (U + W) ≤ |k| * (|U| + 0.02) :=
      calc k * (U + W) ≤ |k * (U + W)| := le_abs_self _
        _ = |k| * |U + W| := abs_mul _ _
        _ ≤ |k| * (|U| + 0.02) := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hk
    unfold alG; linarith
  · have : k * U ≤ |k| * (|U| + 0.02) :=
      calc k * U ≤ |k * U| := le_abs_self _
        _ = |k| * |U| := abs_mul _ _
        _ ≤ |k| * (|U| + 0.02) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg W]) hk
    unfold alG; linarith

/-- The cross term `u₁q(1/α_g(U + W) − 1/α_g(U))` (`a`-row) and `u₁c(…)` (`b`-row), pointwise. -/
theorem cross_le {k U W U1 c ag : ℝ} (hag : 0 < ag) (h1 : ag ≤ alG k (U + W)) (h0 : ag ≤ alG k U) :
    |U1 * c / alG k (U + W) - U1 * c / alG k U| ≤ |c| * |U1| * |k| / ag ^ 2 * |W| := by
  have d1 : 0 < alG k (U + W) := hag.trans_le h1
  have d0 : 0 < alG k U := hag.trans_le h0
  have e : U1 * c / alG k (U + W) - U1 * c / alG k U = U1 * c * (k * W) / (alG k (U + W) * alG k U) := by
    field_simp; unfold alG; ring
  rw [e, abs_div, abs_of_pos (mul_pos d1 d0), abs_mul, abs_mul, abs_mul]
  have hp : ag ^ 2 ≤ alG k (U + W) * alG k U := by
    rw [sq]; exact mul_le_mul h1 h0 hag.le d1.le
  have hn : 0 ≤ |U1| * |c| * (|k| * |W|) := by positivity
  calc |U1| * |c| * (|k| * |W|) / (alG k (U + W) * alG k U) ≤ |U1| * |c| * (|k| * |W|) / ag ^ 2 :=
        div_le_div_of_nonneg_left hn (by positivity) hp
    _ = |c| * |U1| * |k| / ag ^ 2 * |W| := by ring

section rows

variable {C : ModC} {CE : EIC} {C2 : E02C} (h : ModArith C CE C2) (F : NumModFF S D C)
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)

include h F hlo hhi hf3

/-- **`w`-part of the `a`-row, lead exact.** -/
theorem EAw_of_FF (j : Fin 3) {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ} {S1 : ℝ} (he : EBox S α w)
    (hr : EIReg D B w) (hT : NumE0T S D e02C) (h0 : E0Box α w)
    (hs : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ S1) (hc : ipRho S (wTilde S w) (fJ S D j) = 0) :
    |ipRho S (chiA1 S D α w) (fJ S D j) - ipRho S (chiA0 S D α) (fJ S D j)|
      ≤ Pq1V C j * (normsOf S w).W1 + ISqV C j * S1 + e02C.CA0 * (normsOf S w).A * nrm S (fJ S D j) := by
  have h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61) := hr.w4.of_le (by norm_num)
  obtain ⟨hX0, hX01, dw, cw, cdw, cg, hg⟩ := row_setting h F hlo hhi hf3 he h1
  have hX1 : 0 ≤ S.xChi1 := hX0.trans hX01
  have cf := (cont_fJ (S := S) hf3 j).continuousOn (s := Icc 0 S.xChi1)
  have cq := (EIMod.continuous_q S).continuousOn (s := Icc 0 S.xChi1)
  have cchi := (cont_chi (S := S)).continuousOn (s := Icc 0 S.xChi1)
  set g : ℝ → ℝ := fun x => alG (S.k x) (uOf D α w x) with hgdef
  have hgne : ∀ x ∈ Icc (0 : ℝ) S.xChi1, g x ≠ 0 := fun x hx => (AGL_pos.trans_le (hg x hx)).ne'
  set p1 : ℝ → ℝ := fun x => S.chi x * (deriv w x * S.q x / g x) with hp1
  have cp1 : ContinuousOn p1 (Icc 0 S.xChi1) := cchi.mul ((cdw.mul cq).div cg hgne)
  have gp1 : GA S.xChi1 p1 := GA.of_cont cp1
  have hα : |α| ≤ 2.5e-4 := h0.1
  have gA1 : GA S.xChi1 (chiA1 S D α w) := ga_chiA1 hlo hr hT (by norm_num [e02C]) h0
  have gA0 : GA S.xChi1 (chiA0 S D α) := ga_chiA0 hlo hT (by norm_num [e02C]) hα
  have gwt : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have gf : GA S.xChi1 (fJ S D j) := GA.of_cont cf
  set p2 : ℝ → ℝ := fun x => chiA1 S D α w x - chiA0 S D α x + wTilde S w x - p1 x with hp2
  have gp2 : GA S.xChi1 p2 := ((gA1.sub gA0).add gwt).sub gp1
  -- linear split
  have esp : ipRho S (chiA1 S D α w) (fJ S D j) - ipRho S (chiA0 S D α) (fJ S D j)
      = ipRho S p1 (fJ S D j) + ipRho S p2 (fJ S D j) := by
    have e1 : (fun x => p1 x + p2 x) = fun x => 1 * chiA1 S D α w x + (-1) * chiA0 S D α x + 1 * wTilde S w x := by
      funext x; simp only [hp2]; ring
    have l := ipRho_lin3 hhi gA1 gA0 gwt gf 1 (-1) 1
    rw [← e1, ipRho_add hhi gp1 gp2 gf, hc] at l
    linarith
  rw [esp]
  -- p1: row_core with zero u₀-part
  have rc := row_core (pa := fun _ => (0 : ℝ)) (al := (0 : ℝ)) (Ga := fun _ => (0 : ℝ)) hX0 hX01 AGL_pos cf
    continuousOn_const cq cg cchi cdw continuousOn_const hg (fun x _ => chi_mem01 x)
    (fun x hx => S.chi_of_le hx.2) (fun x _ => by simp) hs
  have ep1 : ipRho S p1 (fJ S D j)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (deriv w x * S.q x / g x)) * fJ S D j x := by
    unfold ipRho; refine intervalIntegral.integral_congr fun x _ => ?_; simp only [hp1]
  obtain ⟨-, n2, -, -, -, -, -, -, -, -⟩ := vec_nn h j
  have hW1 := wl2_dw_le_W1 hlo hhi h1
  have hP := wl2_le_of_sq_le (W := rho) (a := 0) (b := S.xChi0) (f := fun x => S.q x * fJ S D j x / AGL) n2 (F.pq1 j)
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩)
  have t2 := mul_le_mul hW1 hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (F.isq j) hS1
  have b1 : |ipRho S p1 (fJ S D j)| ≤ Pq1V C j * (normsOf S w).W1 + ISqV C j * S1 := by
    rw [ep1]; simp only [abs_zero, zero_mul, zero_add] at rc ⊢
    linarith [mul_comm (Pq1V C j) (normsOf S w).W1, mul_comm (ISqV C j) S1]
  -- p2: pointwise cross term
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |p2 x| ≤ e02C.CA0 * |wTilde S w x| := by
    intro x hx
    obtain ⟨hd, -, -, -, hCA0, -⟩ := hT.drift x hx α hα
    have e0 : u0d D α x 0 = u0 D α x := by simp [u0d]
    have e1 : u0d D α x 1 = deriv (u0 D α) x := by simp [u0d]
    rw [e0] at hd hCA0; rw [e1] at hCA0
    set ag := 1 - |S.k x| * (|u0 D α x| + 0.02) with hagd
    have hagm : (0 : ℝ) < e02C.AG_MIN := by norm_num [e02C]
    have hag : 0 < ag := hagm.trans_le hd
    have hw : |w x| ≤ 0.02 := h0.2 x ⟨hx.1, hx.2.trans (E02S.xChi1_le hlo)⟩
    obtain ⟨g1, g0'⟩ := ag_both (k := S.k x) (U := u0 D α x) hw
    have hdu : deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := deriv_uOf_eq (dw x hx)
    have ep : p2 x = S.chi x * (deriv (u0 D α) x * S.q x / alG (S.k x) (u0 D α x + w x)
        - deriv (u0 D α) x * S.q x / alG (S.k x) (u0 D α x)) := by
      simp only [hp2, hp1, chiA1, chiA0, A1, wTilde, g, hdu]
      rw [show uOf D α w x = u0 D α x + w x from rfl]
      have d1 : alG (S.k x) (u0 D α x + w x) ≠ 0 := (hag.trans_le g1).ne'
      field_simp; ring
    rw [ep, abs_mul, show |wTilde S w x| = |S.chi x| * |w x| from abs_mul _ _]
    have cr := cross_le (U1 := deriv (u0 D α) x) (c := S.q x) hag g1 g0'
    have hc0 := abs_nonneg (S.chi x)
    have i2 : |S.q x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| ≤ e02C.CA0 * |w x| :=
      mul_le_mul_of_nonneg_right hCA0 (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left (cr.trans i2) hc0
    linarith
  have hCA0n : (0 : ℝ) ≤ e02C.CA0 := by norm_num [e02C]
  have n2b : nrm S p2 ≤ e02C.CA0 * nrm S (wTilde S w) := by
    have := nrm_comb hhi hCA0n (le_refl (0 : ℝ)) gp2 gwt gwt (fun x hx => by
      have := hpt x hx; linarith [abs_nonneg (wTilde S w x)])
    linarith
  have cs := ipRho_cs hhi gp2 gf
  have b2 : |ipRho S p2 (fJ S D j)| ≤ e02C.CA0 * (normsOf S w).A * nrm S (fJ S D j) := by
    rw [normsA_eq]
    exact cs.trans (by nlinarith [nrm_nonneg' (S := S) (fJ S D j), nrm_nonneg' (S := S) p2])
  exact (abs_add_le _ _).trans (by linarith)

/-- **`w`-part of the `b`-row, lead exact.** -/
theorem EBw_of_FF (j : Fin 3) {B : Finset ℝ} {α : ℝ} {w : ℝ → ℝ} {S1 : ℝ} (he : EBox S α w)
    (hr : EIReg D B w) (hT : NumE0T S D e02C) (h0 : E0Box α w)
    (hs : ∀ x ∈ Icc S.xChi0 S.xChi1, |deriv w x| ≤ S1) :
    |ipRho S (chiB1 S D α w) (fJ S D j) - ipRho S (chiB0 S D α) (fJ S D j)|
      ≤ Pc1V C j * (normsOf S w).W1 + IScV C j * S1 + e02C.CB0 * (normsOf S w).A * nrm S (fJ S D j) := by
  have h1 : ContDiffOn ℝ 1 w (Ioo (-1) 61) := hr.w4.of_le (by norm_num)
  obtain ⟨hX0, hX01, dw, cw, cdw, cg, hg⟩ := row_setting h F hlo hhi hf3 he h1
  have cf := (cont_fJ (S := S) hf3 j).continuousOn (s := Icc 0 S.xChi1)
  have cc := (EIMod.continuous_cosTh S).continuousOn (s := Icc 0 S.xChi1)
  have cchi := (cont_chi (S := S)).continuousOn (s := Icc 0 S.xChi1)
  set g : ℝ → ℝ := fun x => alG (S.k x) (uOf D α w x) with hgdef
  have hgne : ∀ x ∈ Icc (0 : ℝ) S.xChi1, g x ≠ 0 := fun x hx => (AGL_pos.trans_le (hg x hx)).ne'
  set p1 : ℝ → ℝ := fun x => S.chi x * (deriv w x * cosTh S x / g x) with hp1
  have cp1 : ContinuousOn p1 (Icc 0 S.xChi1) := cchi.mul ((cdw.mul cc).div cg hgne)
  have gp1 : GA S.xChi1 p1 := GA.of_cont cp1
  have hα : |α| ≤ 2.5e-4 := h0.1
  have gB1 : GA S.xChi1 (chiB1 S D α w) := ga_chiB1 hlo hr hT (by norm_num [e02C]) h0
  have gB0 : GA S.xChi1 (chiB0 S D α) := ga_chiB0 hlo hT (by norm_num [e02C]) hα
  have gwt : GA S.xChi1 (wTilde S w) := GA.of_cont (cont_wTilde hlo hr)
  have gf : GA S.xChi1 (fJ S D j) := GA.of_cont cf
  set p2 : ℝ → ℝ := fun x => chiB1 S D α w x - chiB0 S D α x - p1 x with hp2
  have gp2 : GA S.xChi1 p2 := (gB1.sub gB0).sub gp1
  have esp : ipRho S (chiB1 S D α w) (fJ S D j) - ipRho S (chiB0 S D α) (fJ S D j)
      = ipRho S p1 (fJ S D j) + ipRho S p2 (fJ S D j) := by
    have e1 : (fun x => p1 x + p2 x) = fun x => 1 * chiB1 S D α w x + (-1) * chiB0 S D α x + 0 * wTilde S w x := by
      funext x; simp only [hp2]; ring
    have l := ipRho_lin3 hhi gB1 gB0 gwt gf 1 (-1) 0
    rw [← e1, ipRho_add hhi gp1 gp2 gf] at l
    linarith
  rw [esp]
  have rc := row_core (pa := fun _ => (0 : ℝ)) (al := (0 : ℝ)) (Ga := fun _ => (0 : ℝ)) hX0 hX01 AGL_pos cf
    continuousOn_const cc cg cchi cdw continuousOn_const hg (fun x _ => chi_mem01 x)
    (fun x hx => S.chi_of_le hx.2) (fun x _ => by simp) hs
  have ep1 : ipRho S p1 (fJ S D j)
      = ∫ x in (0 : ℝ)..S.xChi1, rho x * (S.chi x * (deriv w x * cosTh S x / g x)) * fJ S D j x := by
    unfold ipRho; refine intervalIntegral.integral_congr fun x _ => ?_; simp only [hp1]
  obtain ⟨-, -, -, -, -, -, n2, -, -, -⟩ := vec_nn h j
  have hW1 := wl2_dw_le_W1 hlo hhi h1
  have hP := wl2_le_of_sq_le (W := rho) (a := 0) (b := S.xChi0) (f := fun x => cosTh S x * fJ S D j x / AGL) n2
    (F.pc1 j)
  have hS1 : 0 ≤ S1 := (abs_nonneg _).trans (hs S.xChi0 ⟨le_rfl, hX01⟩)
  have t2 := mul_le_mul hW1 hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have t3 := mul_le_mul_of_nonneg_left (F.isc j) hS1
  have b1 : |ipRho S p1 (fJ S D j)| ≤ Pc1V C j * (normsOf S w).W1 + IScV C j * S1 := by
    rw [ep1]; simp only [abs_zero, zero_mul, zero_add] at rc ⊢
    linarith [mul_comm (Pc1V C j) (normsOf S w).W1, mul_comm (IScV C j) S1]
  have hpt : ∀ x ∈ Icc (0 : ℝ) S.xChi1, |p2 x| ≤ e02C.CB0 * |wTilde S w x| := by
    intro x hx
    obtain ⟨hd, -, -, -, -, hCB0⟩ := hT.drift x hx α hα
    have e0 : u0d D α x 0 = u0 D α x := by simp [u0d]
    have e1 : u0d D α x 1 = deriv (u0 D α) x := by simp [u0d]
    rw [e0] at hd hCB0; rw [e1] at hCB0
    set ag := 1 - |S.k x| * (|u0 D α x| + 0.02) with hagd
    have hagm : (0 : ℝ) < e02C.AG_MIN := by norm_num [e02C]
    have hag : 0 < ag := hagm.trans_le hd
    have hw : |w x| ≤ 0.02 := h0.2 x ⟨hx.1, hx.2.trans (E02S.xChi1_le hlo)⟩
    obtain ⟨g1, g0'⟩ := ag_both (k := S.k x) (U := u0 D α x) hw
    have hdu : deriv (uOf D α w) x = deriv (u0 D α) x + deriv w x := deriv_uOf_eq (dw x hx)
    have ep : p2 x = S.chi x * (deriv (u0 D α) x * cosTh S x / alG (S.k x) (u0 D α x + w x)
        - deriv (u0 D α) x * cosTh S x / alG (S.k x) (u0 D α x)) := by
      simp only [hp2, hp1, chiB1, chiB0, B1, g, hdu]
      rw [show uOf D α w x = u0 D α x + w x from rfl]
      have d1 : alG (S.k x) (u0 D α x + w x) ≠ 0 := (hag.trans_le g1).ne'
      field_simp; ring
    rw [ep, abs_mul, show |wTilde S w x| = |S.chi x| * |w x| from abs_mul _ _]
    have cr := cross_le (U1 := deriv (u0 D α) x) (c := cosTh S x) hag g1 g0'
    have hc0 := abs_nonneg (S.chi x)
    have hcs := EIMod.abs_cosTh_le S x
    have i1 : |cosTh S x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x|
        ≤ |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| := by
      have : 0 ≤ |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| := by positivity
      have e : |cosTh S x| * |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x|
          = |cosTh S x| * (|deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x|) := by ring
      rw [e]; exact mul_le_of_le_one_left this hcs
    have i2 : |deriv (u0 D α) x| * |S.k x| / ag ^ 2 * |w x| ≤ e02C.CB0 * |w x| :=
      mul_le_mul_of_nonneg_right hCB0 (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left ((cr.trans i1).trans i2) hc0
    linarith
  have hCB0n : (0 : ℝ) ≤ e02C.CB0 := by norm_num [e02C]
  have n2b : nrm S p2 ≤ e02C.CB0 * nrm S (wTilde S w) := by
    have := nrm_comb hhi hCB0n (le_refl (0 : ℝ)) gp2 gwt gwt (fun x hx => by
      have := hpt x hx; linarith [abs_nonneg (wTilde S w x)])
    linarith
  have cs := ipRho_cs hhi gp2 gf
  have b2 : |ipRho S p2 (fJ S D j)| ≤ e02C.CB0 * (normsOf S w).A * nrm S (fJ S D j) := by
    rw [normsA_eq]
    exact cs.trans (by nlinarith [nrm_nonneg' (S := S) (fJ S D j), nrm_nonneg' (S := S) p2])
  exact (abs_add_le _ _).trans (by linarith)

end rows

/-- info: 'CWFlow.Hairclip.ModM.EAw_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EAw_of_FF

/-- info: 'CWFlow.Hairclip.ModM.EBw_of_FF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EBw_of_FF

end CWFlow.Hairclip.ModM
