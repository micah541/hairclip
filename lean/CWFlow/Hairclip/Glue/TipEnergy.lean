import CWFlow.Hairclip.Glue.TipBoxLam
import CWFlow.Hairclip.Glue.TipRayCompare
import CWFlow.Hairclip.EI.ModShape
import CWFlow.Hairclip.GraphOpKss
import CWFlow.Hairclip.GraphOpReparam

/-!
# Far/energy M10: the tip-region `L²` curvature bound

`SCOPE_FAR_ENERGY.md` §4, modules M10a/M10b (planned `FarEnergy/GraphCurvBound.lean`, `FarEnergy/TipL2.lean`;
merged and placed in `Glue/`). `PROGRESS_LOG.md` §58.

**STATUS: compiled 2026-12-08** (`lake build CWFlow.Hairclip.Glue.TipEnergy`, after proof-level repairs; see
`PROGRESS_LOG.md` §58).

For a smooth regular curve `c` with a (GS) tip chart `(u, θ)` (`IsTipChart`, `|k u| ≤ ½`, `|u′| ≤ 1`), a smooth
representative `ū = u` on `[−60, 60]`, `|α| ≤ 1` and `Λ(w) ≤ Λ̄` for `w = u − αψ̂₃ − α²ĥ₂`:

  `|∫_{θ(0)}^{θ(31)} κ_c² |c′| dθ| ≤ E₀`,

with `E₀` depending only on `S`, `D`, `Λ̄` (`tip_energy`). Steps:

* `curv_sq_norm_graph`: on the normal graph `g(x) = Ψ(x, ū(x))`, `κ_g² |g′| ≤ 64 C₀² + 144 ū″²`
  (`κ = N/J³`, `N = k J² + al ū″ − ū′ al′`, `J ≥ al ≥ ½`; `GraphOp.hasDerivAt_graph`, `inner_z2_z1`);
* `tip_integral_le`: change of variables `φ = θ(x)` (`intervalIntegral.integral_comp_mul_deriv`) and
  `κ_g(x)² |g′(x)| = κ_c(θ x)² |c′(θ x)| |θ′(x)|`. The chart `θ` is only `C¹` in `IsTipChart`; it is `C²` on
  `(−60, 60)` because `θ′ = ⟨c′∘θ, g′⟩/|c′∘θ|²` there (`GraphOp.rp_curv` then gives `κ_g = ±κ_c∘θ`);
* `int_deriv2_sq_le`: `∫_0^{31} ū″² ≤ 31(3M_ψ² + 3M_h²) + (3/ρ_min) Λ/ε`. **The scope's flagged item is resolved:**
  `normRhoSq` integrates over `[0, x_χ₁]` (`DefsEnergy.lean:128`) and `w̃ = χ w = w` on `x ≤ x_χ₀ = 29 − σ_tip ≥ 31.249`
  (`chi_of_le`), so `ε ∫_0^{31} ρ w″² ≤ ε‖w̃″‖²_ρ ≤ Λ` (`epsE_mul_shapeRhoSq_two_le_Lam`).

The constants `K = sup|k|`, `M = sup|k′|`, `M_ψ = sup|ψ̂₃″|`, `M_h = sup|ĥ₂″|`, `ρ_min = min ρ` on `[0, 31]` come from
compactness (no certificate). The endpoint `31` is chosen `< x_χ₀` and such that the tip point `θ(31)` is a ray-chart
point with `y ∈ [28, 60]` (M11, `ArmCoreS`).

No new hypothesis, no certificate, no `def … : Prop`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue.TipEnergy

open CWFlow.Curve CWFlow.Hairclip Step3

/-! ### 1. Curvature of the normal graph -/

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem iter2_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

theorem graphCurve_contDiff (S : Shrinker) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) :
    ContDiff ℝ ∞ (GraphOp.graphCurve S ub) := by
  show ContDiff ℝ ∞ (fun y => S.Γ y + (ub y : ℂ) * (Complex.I * S.T y))
  exact S.smooth.add ((Complex.ofRealCLM.contDiff.comp hub).mul (contDiff_const.mul S.contDiff_T))

/-- **`κ_g² |g′| ≤ 64 C₀² + 144 ū″²`** on the normal graph `g = Ψ(·, ū)` at a point with `|kū| ≤ ½`, `|ū′| ≤ 1`,
`|ū| ≤ 61`, `|k| ≤ K`, `|k′| ≤ M`; `C₀ = 13K/4 + 61M + K`. -/
theorem curv_sq_norm_graph (S : Shrinker) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) {y K M : ℝ}
    (hk : |S.k y * ub y| ≤ 1 / 2) (hd : |deriv ub y| ≤ 1) (hu : |ub y| ≤ 61)
    (hK : |S.k y| ≤ K) (hM : |S.m y| ≤ M) :
    curv (GraphOp.graphCurve S ub) y ^ 2 * ‖deriv (GraphOp.graphCurve S ub) y‖ ≤
      64 * (K * (13 / 4) + 61 * M + K) ^ 2 + 144 * iteratedDeriv 2 ub y ^ 2 := by
  have hU0 : ∀ z, HasDerivAt ub (deriv ub z) z := fun z => (hub.differentiable (by simp) z).hasDerivAt
  have hU1 : ∀ z, HasDerivAt (deriv ub) (iteratedDeriv 2 ub z) z := fun z => by
    rw [iter2_eq]
    exact (((contDiff_infty_iff_deriv.mp hub).2.differentiable (by simp)) z).hasDerivAt
  have hd1 : deriv (GraphOp.graphCurve S ub) = fun z => GraphOp.z1 S ub z * S.T z :=
    funext fun z => (GraphOp.hasDerivAt_graph S (hU0 z)).deriv
  have hdd : deriv (deriv (GraphOp.graphCurve S ub)) y = GraphOp.z2 S ub y * S.T y := by
    rw [hd1]; exact (GraphOp.hasDerivAt_z1T S (hU0 y) (hU1 y)).deriv
  have hc : curv (GraphOp.graphCurve S ub) y =
      (S.k y * (GraphOp.gA S ub y ^ 2 + deriv ub y ^ 2) + GraphOp.gA S ub y * iteratedDeriv 2 ub y
        - deriv ub y * (-(S.m y * ub y) - S.k y * deriv ub y)) /
        Real.sqrt (GraphOp.gA S ub y ^ 2 + deriv ub y ^ 2) ^ 3 := by
    unfold curv
    rw [hdd, hd1, GraphOp.inner_z2_z1, GraphOp.norm_z1T]
  have hnm : ‖deriv (GraphOp.graphCurve S ub) y‖ = Real.sqrt (GraphOp.gA S ub y ^ 2 + deriv ub y ^ 2) := by
    rw [hd1, GraphOp.norm_z1T]
  rw [hc, hnm]
  set A := GraphOp.gA S ub y with hA
  set d := deriv ub y with hdd'
  set u2 := iteratedDeriv 2 ub y with hu2
  set J := Real.sqrt (A ^ 2 + d ^ 2) with hJ
  have hAe : A = 1 - S.k y * ub y := rfl
  have hA1 : 1 / 2 ≤ A := by rw [hAe]; linarith [(abs_le.1 hk).2]
  have hA2 : A ≤ 3 / 2 := by rw [hAe]; linarith [(abs_le.1 hk).1]
  have hAabs : |A| ≤ 3 / 2 := abs_le.2 ⟨by linarith, hA2⟩
  have hd2 : d ^ 2 ≤ 1 := by
    have := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2; linarith
  have hA2' : A ^ 2 ≤ (3 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hA2 2
  have hA1' : (1 / 2 : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by norm_num) hA1 2
  have hJ2 : A ^ 2 + d ^ 2 ≤ 13 / 4 := by linarith
  have hJ0 : 1 / 2 ≤ J := by
    rw [hJ, show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg d])
  have hJp : 0 < J := by linarith
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hK
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  set N := S.k y * (A ^ 2 + d ^ 2) + A * u2 - d * (-(S.m y * ub y) - S.k y * d) with hN
  have h1 : |S.k y * (A ^ 2 + d ^ 2)| ≤ K * (13 / 4) :=
    abs_mul_le_of hK (by rw [abs_of_nonneg (by positivity)]; exact hJ2)
  have h2 : |A * u2| ≤ 3 / 2 * |u2| := abs_mul_le_of hAabs le_rfl
  have h3 : |-(S.m y * ub y) - S.k y * d| ≤ M * 61 + K * 1 := by
    have a1 : |S.m y * ub y| ≤ M * 61 := abs_mul_le_of hM hu
    have a2 : |S.k y * d| ≤ K * 1 := abs_mul_le_of hK hd
    calc |-(S.m y * ub y) - S.k y * d| ≤ |-(S.m y * ub y)| + |S.k y * d| := abs_sub _ _
      _ ≤ M * 61 + K * 1 := by rw [abs_neg]; linarith
  have h4 : |d * (-(S.m y * ub y) - S.k y * d)| ≤ 1 * (M * 61 + K * 1) := abs_mul_le_of hd h3
  have hNb : |N| ≤ (K * (13 / 4) + 61 * M + K) + 3 / 2 * |u2| := by
    calc |N| ≤ |S.k y * (A ^ 2 + d ^ 2) + A * u2| + |d * (-(S.m y * ub y) - S.k y * d)| := abs_sub _ _
      _ ≤ |S.k y * (A ^ 2 + d ^ 2)| + |A * u2| + |d * (-(S.m y * ub y) - S.k y * d)| := by
          linarith [abs_add_le (S.k y * (A ^ 2 + d ^ 2)) (A * u2)]
      _ ≤ _ := by linarith
  set C₀ := K * (13 / 4) + 61 * M + K with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  have hN2 : N ^ 2 ≤ 2 * C₀ ^ 2 + 9 / 2 * u2 ^ 2 := by
    have e : N ^ 2 = |N| ^ 2 := (sq_abs N).symm
    have hle : |N| ^ 2 ≤ (C₀ + 3 / 2 * |u2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hNb 2
    have hu2a : |u2| ^ 2 = u2 ^ 2 := sq_abs u2
    linarith [sq_nonneg (C₀ - 3 / 2 * |u2|)]
  have hJ5 : 1 / 32 ≤ J ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hJ0 5
    norm_num at this ⊢; linarith
  have e : (N / J ^ 3) ^ 2 * J = N ^ 2 / J ^ 5 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [e, div_le_iff₀ (by positivity)]
  have hP : (0 : ℝ) ≤ 64 * C₀ ^ 2 + 144 * u2 ^ 2 := by positivity
  have hJP := mul_le_mul_of_nonneg_left hJ5 hP
  linarith

/-! ### 2. Change of variables on the tip chart -/

/-- **The tip integral is dominated by the graph integral.** For a smooth regular `c` with tip chart `(u, θ)`
(`IsTipChart`, `θ` only `C¹`), a smooth `ū = u` on `[−60, 60]` and `0 ≤ X < 60`, any integrable bound `G` of
`κ_g²|g′|` (`g = Ψ(·, ū)`) on `[0, X]` bounds `|∫_{θ 0}^{θ X} κ_c² |c′||`. -/
theorem tip_integral_le (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hreg : ∀ φ, deriv c φ ≠ 0)
    {u θ ub : ℝ → ℝ} (ht : IsTipChart S c XS u θ) (hub : ContDiff ℝ ∞ ub)
    (heq : EqOn ub u (Icc (-XS) XS)) {X : ℝ} (hX0 : 0 ≤ X) (hX : X < XS) {G : ℝ → ℝ}
    (hG : IntervalIntegrable G volume 0 X)
    (hbd : ∀ x ∈ Icc 0 X,
      curv (GraphOp.graphCurve S ub) x ^ 2 * ‖deriv (GraphOp.graphCurve S ub) x‖ ≤ G x) :
    |∫ φ in θ 0..θ X, curv c φ ^ 2 * ‖deriv c φ‖| ≤ ∫ x in (0 : ℝ)..X, G x := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  set O : Set ℝ := Ioo (-XS) XS with hO
  set g := GraphOp.graphCurve S ub with hgdef
  have hOI : O ⊆ Icc (-XS) XS := Ioo_subset_Icc_self
  have hg : ContDiff ℝ ∞ g := graphCurve_contDiff S hub
  have hcc : ∀ y ∈ O, g y = c (θ y) := fun y hy => by
    show S.Psi y (ub y) = c (θ y)
    rw [heq (hOI hy), ht.graph y (hOI hy)]
  have hθd : ∀ y ∈ O, HasDerivAt θ (deriv θ y) y := fun y hy =>
    ((ht.θ_contDiffOn.differentiableOn one_ne_zero y (hOI hy)).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
  have hθne : ∀ y ∈ O, deriv θ y ≠ 0 := fun y hy => by
    have := ht.θ_deriv_ne y (hOI hy)
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)] at this
  have hdg : ∀ y ∈ O, deriv g y = ((deriv θ y : ℝ) : ℂ) * deriv c (θ y) := fun y hy =>
    GraphOp.rp_deriv hc isOpen_Ioo (fun z hz => (hθd z hz).differentiableAt) hcc hy
  -- `θ′ = ⟨c′∘θ, g′⟩ / |c′∘θ|²`
  set F : ℝ → ℝ := fun y => ((deriv c (θ y)).re * (deriv g y).re + (deriv c (θ y)).im * (deriv g y).im) /
    ((deriv c (θ y)).re ^ 2 + (deriv c (θ y)).im ^ 2) with hFdef
  have hden : ∀ y, (deriv c (θ y)).re ^ 2 + (deriv c (θ y)).im ^ 2 ≠ 0 := fun y => by
    have := Complex.normSq_pos.2 (hreg (θ y))
    rw [Complex.normSq_apply] at this
    nlinarith
  have hθF : ∀ y ∈ O, deriv θ y = F y := fun y hy => by
    simp only [hFdef]
    rw [hdg y hy]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    field_simp [hden y]
  have hc1 : ContDiff ℝ 1 (deriv c) := (contDiff_infty_iff_deriv.mp hc).2.of_le (Lift.natCast_le_infty 1)
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.of_le (Lift.natCast_le_infty 1)
  have hθ1 : ContDiffOn ℝ 1 θ O := ht.θ_contDiffOn.mono hOI
  have hcθ : ContDiffOn ℝ 1 (fun y => deriv c (θ y)) O := hc1.comp_contDiffOn hθ1
  have hre : ContDiffOn ℝ 1 (fun y => (deriv c (θ y)).re) O := Complex.reCLM.contDiff.comp_contDiffOn hcθ
  have him : ContDiffOn ℝ 1 (fun y => (deriv c (θ y)).im) O := Complex.imCLM.contDiff.comp_contDiffOn hcθ
  have hgre : ContDiffOn ℝ 1 (fun y => (deriv g y).re) O :=
    (Complex.reCLM.contDiff.comp hg1).contDiffOn
  have hgim : ContDiffOn ℝ 1 (fun y => (deriv g y).im) O :=
    (Complex.imCLM.contDiff.comp hg1).contDiffOn
  have hF1 : ContDiffOn ℝ 1 F O :=
    ((hre.mul hgre).add (him.mul hgim)).div ((hre.pow 2).add (him.pow 2)) fun y _ => hden y
  have hD1 : ContDiffOn ℝ 1 (deriv θ) O := hF1.congr fun y hy => hθF y hy
  have hθ2 : ContDiffOn ℝ 2 θ O := by
    have : ContDiffOn ℝ (1 + 1) θ O := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun y hy => (hθd y hy).differentiableAt.differentiableWithinAt,
        fun h => (WithTop.one_ne_top h).elim, hD1⟩
    exact this
  -- the curvature and the speed of `g` against those of `c ∘ θ`
  have hcurv : ∀ y ∈ O, curv g y ^ 2 = curv c (θ y) ^ 2 := by
    intro y hy
    rcases lt_or_gt_of_ne (hθne y hy) with hneg | hpos
    · have := GraphOp.rp_curv hc isOpen_Ioo hθ2 hcc (σ := -1) (by norm_num) hy
        (by rw [abs_of_neg hneg]; ring) (hθne y hy)
      rw [this]; ring
    · have := GraphOp.rp_curv hc isOpen_Ioo hθ2 hcc (σ := 1) (by norm_num) hy
        (by rw [abs_of_pos hpos]; ring) (hθne y hy)
      rw [this]; ring
  have hnorm : ∀ y ∈ O, ‖deriv g y‖ = |deriv θ y| * ‖deriv c (θ y)‖ := fun y hy => by
    rw [hdg y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  -- substitution
  have hsubO : uIcc 0 X ⊆ O := by
    rw [uIcc_of_le hX0]
    exact Icc_subset_Ioo (by linarith) hX
  have hFc : Continuous fun φ => curv c φ ^ 2 * ‖deriv c φ‖ :=
    ((CWFlow.Curve.contDiff_curv hc hreg).continuous.pow 2).mul (hc.continuous_deriv (by simp)).norm
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := X) (f := θ) (f' := deriv θ)
    (g := fun φ => curv c φ ^ 2 * ‖deriv c φ‖) (fun x hx => hθd x (hsubO hx))
    (hD1.continuousOn.mono hsubO) hFc
  rw [← hsub, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hX0 (Eventually.of_forall fun x hx => ?_) hG
  have hxO : x ∈ O := hsubO (by rw [uIcc_of_le hX0]; exact Ioc_subset_Icc_self hx)
  have hxI : x ∈ Icc 0 X := Ioc_subset_Icc_self hx
  show ‖(curv c (θ x) ^ 2 * ‖deriv c (θ x)‖) * deriv θ x‖ ≤ G x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have e : curv c (θ x) ^ 2 * ‖deriv c (θ x)‖ * |deriv θ x| = curv g x ^ 2 * ‖deriv g x‖ := by
    rw [hcurv x hxO, hnorm x hxO]; ring
  rw [e]; exact hbd x hxI

/-! ### 3. `L²` of `ū″` on `[0, 31]` from `Λ` -/

/-- **`∫_0^{31} ū″² ≤ 31(3M_ψ² + 3M_h²) + (3/ρ_min) Λ(w)/ε`**, `w = ū − αψ̂₃ − α²ĥ₂`, `|α| ≤ 1`, `σ_tip ≤ −2.249`
(so `χ = 1` on `[0, 31]`). -/
theorem int_deriv2_sq_le (S : Shrinker) (D : SlowData) (hσ : S.sigmaTip ≤ -2.249) {ρm : ℝ} (hρm : 0 < ρm)
    (hρ : ∀ x ∈ Icc (0 : ℝ) 31, ρm ≤ rho x) {Mψ Mh : ℝ}
    (hψ : ∀ x ∈ Icc (0 : ℝ) 31, |iteratedDeriv 2 D.psi3 x| ≤ Mψ)
    (hh : ∀ x ∈ Icc (0 : ℝ) 31, |iteratedDeriv 2 D.h2 x| ≤ Mh) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub)
    {α : ℝ} (hα : |α| ≤ 1) :
    ∫ x in (0 : ℝ)..31, iteratedDeriv 2 ub x ^ 2 ≤
      31 * (3 * Mψ ^ 2 + 3 * Mh ^ 2) + 3 / ρm * (Lam S (wOf D α ub) / epsE) := by
  set wb := wOf D α ub with hwb
  have h24 : ((2 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show (2 : ℕ) ≤ 4 by norm_num)
  have h34 : ((3 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show (3 : ℕ) ≤ 4 by norm_num)
  have hwb4 : ContDiff ℝ 4 wb := by
    show ContDiff ℝ 4 (fun y => ub y - α * D.psi3 y - α ^ 2 * D.h2 y)
    exact ((hub.of_le (Lift.natCast_le_infty 4)).sub (contDiff_const.mul D.psi3_contDiff)).sub
      (contDiff_const.mul D.h2_contDiff)
  have hwt : ContDiff ℝ 3 (wTilde S wb) := by
    show ContDiff ℝ 3 (fun x => S.chi x * wb x)
    exact (EIMod.contDiff_chi S).mul (hwb4.of_le h34)
  have hcont2 : Continuous (iteratedDeriv 2 (wTilde S wb)) :=
    hwt.continuous_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num))
  have hρc : Continuous rho := EIMod.continuous_rho
  have hRc : Continuous fun x => rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2 := hρc.mul (hcont2.pow 2)
  have hu2c : Continuous fun x => iteratedDeriv 2 ub x ^ 2 :=
    (hub.continuous_iteratedDeriv 2 (Lift.natCast_le_infty 2)).pow 2
  have hxc0 : (31 : ℝ) < S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hxc1 : (31 : ℝ) ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  -- pointwise bound
  have hpt : ∀ x ∈ Icc (0 : ℝ) 31, iteratedDeriv 2 ub x ^ 2 ≤
      (3 * Mψ ^ 2 + 3 * Mh ^ 2) + 3 / ρm * (rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2) := by
    intro x hx
    have hw : iteratedDeriv 2 wb x =
        iteratedDeriv 2 ub x - α * iteratedDeriv 2 D.psi3 x - α ^ 2 * iteratedDeriv 2 D.h2 x :=
      iteratedDeriv_wOf (hub.contDiffAt.of_le (Lift.natCast_le_infty 2))
        (D.psi3_contDiff.contDiffAt.of_le h24) (D.h2_contDiff.contDiffAt.of_le h24)
    have hwt2 : iteratedDeriv 2 (wTilde S wb) x = iteratedDeriv 2 wb x := by
      refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hx.2 hxc0)] with z hz
      exact wTilde_of_le S wb (le_of_lt hz)
    have hb1 : |α * iteratedDeriv 2 D.psi3 x| ≤ 1 * Mψ := abs_mul_le_of hα (hψ x hx)
    have hb2 : |α ^ 2 * iteratedDeriv 2 D.h2 x| ≤ 1 * Mh := by
      refine abs_mul_le_of ?_ (hh x hx)
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hα
    set a := iteratedDeriv 2 wb x
    set b := α * iteratedDeriv 2 D.psi3 x
    set e := α ^ 2 * iteratedDeriv 2 D.h2 x
    have hu : iteratedDeriv 2 ub x = a + b + e := by rw [hw]; ring
    have hb1' : b ^ 2 ≤ Mψ ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have hb2' : e ^ 2 ≤ Mh ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have ha : a ^ 2 ≤ 1 / ρm * (rho x * a ^ 2) := by
      rw [show 1 / ρm * (rho x * a ^ 2) = rho x * a ^ 2 / ρm by ring, le_div_iff₀ hρm]
      nlinarith [hρ x hx, sq_nonneg a]
    rw [hwt2, hu]
    have : (a + b + e) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * e ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - e), sq_nonneg (a - e)]
    have e3 : 3 / ρm * (rho x * a ^ 2) = 3 * (1 / ρm * (rho x * a ^ 2)) := by ring
    rw [e3]; linarith
  have hRi : IntervalIntegrable (fun x => 3 / ρm * (rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2))
      volume 0 31 := (continuous_const.mul hRc).intervalIntegrable _ _
  have hI1 : (∫ x in (0 : ℝ)..31, iteratedDeriv 2 ub x ^ 2) ≤
      ∫ x in (0 : ℝ)..31, ((3 * Mψ ^ 2 + 3 * Mh ^ 2) +
        3 / ρm * (rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2)) :=
    intervalIntegral.integral_mono_on (by norm_num) (hu2c.intervalIntegrable _ _)
      (intervalIntegrable_const.add hRi) hpt
  have hI2 : (∫ x in (0 : ℝ)..31, ((3 * Mψ ^ 2 + 3 * Mh ^ 2) +
        3 / ρm * (rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2))) =
      31 * (3 * Mψ ^ 2 + 3 * Mh ^ 2) +
        3 / ρm * ∫ x in (0 : ℝ)..31, rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hRi, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero]
  have hmono : (∫ x in (0 : ℝ)..31, rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2) ≤
      shapeRhoSq S wb 2 := by
    show _ ≤ ∫ x in (0 : ℝ)..S.xChi1, rho x * iteratedDeriv 2 (wTilde S wb) x ^ 2
    exact intervalIntegral.integral_mono_interval le_rfl (by norm_num) hxc1
      (Eventually.of_forall fun x => mul_nonneg (rho_pos x).le (sq_nonneg _)) (hRc.intervalIntegrable _ _)
  have hshape : shapeRhoSq S wb 2 ≤ Lam S wb / epsE := by
    rw [le_div_iff₀ (by norm_num [epsE])]
    have := epsE_mul_shapeRhoSq_two_le_Lam S (by linarith) wb
    linarith
  have h3 : 0 ≤ 3 / ρm := by positivity
  have := mul_le_mul_of_nonneg_left (hmono.trans hshape) h3
  linarith

/-! ### 4. The tip energy -/

/-- **M10: the tip-region `L²` curvature bound.** There is `E₀ ≥ 0` (depending only on `S`, `D`, `Λ̄`) such that for
every smooth regular `c` with a (GS) tip chart `(u, θ)` (`|ku| ≤ ½`, `|u′| ≤ 1`), a smooth `ū = u` on `[−60, 60]`,
`|α| ≤ 1` and `Λ(u − αψ̂₃ − α²ĥ₂) ≤ Λ̄`: `|∫_{θ(0)}^{θ(31)} κ_c² |c′|| ≤ E₀`. Premises on `S`: `Num.TipS`,
`−2.25 ≤ σ_tip ≤ −2.249` (`SigmaTipBox`). -/
theorem tip_energy (S : Shrinker) (D : SlowData) (hN : Hairclip.Num.TipS S) (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) {Λbar : ℝ} (hΛ : 0 ≤ Λbar) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ {c : ℝ → ℂ} {u θ ub : ℝ → ℝ} {α : ℝ}, ContDiff ℝ ∞ c → (∀ φ, deriv c φ ≠ 0) →
      IsTipChart S c XS u θ → (∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2) →
      (∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1) → ContDiff ℝ ∞ ub →
      EqOn ub u (Icc (-XS) XS) → |α| ≤ 1 → Lam S (wOf D α u) ≤ Λbar →
      |∫ φ in θ 0..θ 31, curv c φ ^ 2 * ‖deriv c φ‖| ≤ E₀ := by
  have hI : IsCompact (Icc (0 : ℝ) 31) := isCompact_Icc
  have h24 : ((2 : ℕ) : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (show (2 : ℕ) ≤ 4 by norm_num)
  obtain ⟨K, hK⟩ := hI.exists_bound_of_continuousOn (GraphOp.Fr.contDiff_k S).continuous.continuousOn
  obtain ⟨M, hM⟩ := hI.exists_bound_of_continuousOn
    ((GraphOp.Fr.contDiff_k S).continuous_deriv (by simp)).continuousOn
  obtain ⟨Mψ, hMψ⟩ := hI.exists_bound_of_continuousOn
    (D.psi3_contDiff.continuous_iteratedDeriv 2 h24).continuousOn
  obtain ⟨Mh, hMh⟩ := hI.exists_bound_of_continuousOn
    (D.h2_contDiff.continuous_iteratedDeriv 2 h24).continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := hI.exists_isMinOn (nonempty_Icc.2 (by norm_num)) EIMod.continuous_rho.continuousOn
  set ρm := rho x₀ with hρm
  have hρm0 : 0 < ρm := rho_pos x₀
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 31 := ⟨le_rfl, by norm_num⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
  set C₀ := K * (13 / 4) + 61 * M + K with hC₀
  set E₀ := 31 * (64 * C₀ ^ 2) + 144 * (31 * (3 * Mψ ^ 2 + 3 * Mh ^ 2) + 3 / ρm * (Λbar / epsE))
    with hE₀
  have hε : (0 : ℝ) < epsE := by norm_num [epsE]
  refine ⟨E₀, by positivity, ?_⟩
  intro c u θ ub α hc hreg ht hk hd hub heq hα hL
  have hXS : (31 : ℝ) < XS := by norm_num [XS]
  have hsub : Icc (0 : ℝ) 31 ⊆ Icc (-XS) XS := Icc_subset_Icc (by norm_num [XS]) hXS.le
  have h61 := abs_le_61_of_gs S hN ht.u_contDiffOn hk hd
  -- pointwise graph bound on `[0, 31]`
  have hbd : ∀ x ∈ Icc (0 : ℝ) 31,
      curv (GraphOp.graphCurve S ub) x ^ 2 * ‖deriv (GraphOp.graphCurve S ub) x‖ ≤
        64 * C₀ ^ 2 + 144 * iteratedDeriv 2 ub x ^ 2 := by
    intro x hx
    have hxI := hsub hx
    have hxo : x ∈ Ioo (-XS) XS := ⟨by have := hx.1; norm_num [XS]; linarith, lt_of_le_of_lt hx.2 hXS⟩
    have hdu : derivWithin u (Icc (-XS) XS) x = deriv ub x := by
      rw [← derivWithin_congr heq (heq hxI), derivWithin_of_mem_nhds (Icc_mem_nhds hxo.1 hxo.2)]
    have hk' : |S.k x * ub x| ≤ 1 / 2 := by rw [heq hxI]; exact hk x hxI
    have hd' : |deriv ub x| ≤ 1 := by rw [← hdu]; exact hd x hxI
    have hu' : |ub x| ≤ 61 := by rw [heq hxI]; exact h61 x hxI
    have hKx : |S.k x| ≤ K := by have := hK x hx; rwa [Real.norm_eq_abs] at this
    have hMx : |S.m x| ≤ M := by have := hM x hx; rwa [Real.norm_eq_abs] at this
    exact curv_sq_norm_graph S hub hk' hd' hu' hKx hMx
  have hGi : IntervalIntegrable (fun x => 64 * C₀ ^ 2 + 144 * iteratedDeriv 2 ub x ^ 2) volume 0 31 :=
    (continuous_const.add (continuous_const.mul
      ((hub.continuous_iteratedDeriv 2 (Lift.natCast_le_infty 2)).pow 2))).intervalIntegrable _ _
  have h1 := tip_integral_le S hc hreg ht hub heq (by norm_num) hXS hGi hbd
  have hi2 : IntervalIntegrable (fun x => 144 * iteratedDeriv 2 ub x ^ 2) volume 0 31 :=
    (continuous_const.mul ((hub.continuous_iteratedDeriv 2 (Lift.natCast_le_infty 2)).pow 2)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h1
  have hψ : ∀ x ∈ Icc (0 : ℝ) 31, |iteratedDeriv 2 D.psi3 x| ≤ Mψ := fun x hx => by
    have := hMψ x hx; rwa [Real.norm_eq_abs] at this
  have hh : ∀ x ∈ Icc (0 : ℝ) 31, |iteratedDeriv 2 D.h2 x| ≤ Mh := fun x hx => by
    have := hMh x hx; rwa [Real.norm_eq_abs] at this
  have h2 := int_deriv2_sq_le S D hhi hρm0 (fun x hx => hmin hx) hψ hh hub hα
  have hLb : Lam S (wOf D α ub) ≤ Λbar := by
    have hw : EqOn (wOf D α ub) (wOf D α u) (Icc (-XS) XS) := fun x hx => by
      simp only [wOf]; rw [heq hx]
    rw [Lam_congr_XS hlo hhi hw]; exact hL
  have h3 : 3 / ρm * (Lam S (wOf D α ub) / epsE) ≤ 3 / ρm * (Λbar / epsE) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLb hε.le) (by positivity)
  have h4 : 144 * ∫ x in (0 : ℝ)..31, iteratedDeriv 2 ub x ^ 2 ≤
      144 * (31 * (3 * Mψ ^ 2 + 3 * Mh ^ 2) + 3 / ρm * (Λbar / epsE)) :=
    mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by norm_num)
  rw [hE₀]
  linarith

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Glue.TipEnergy.curv_sq_norm_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms curv_sq_norm_graph

/-- info: 'CWFlow.Hairclip.Glue.TipEnergy.tip_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_integral_le

/-- info: 'CWFlow.Hairclip.Glue.TipEnergy.int_deriv2_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_deriv2_sq_le

/-- info: 'CWFlow.Hairclip.Glue.TipEnergy.tip_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_energy

end CWFlow.Hairclip.Glue.TipEnergy
