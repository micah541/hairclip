import CWFlow.Hairclip.Glue.HandOffInst
import CWFlow.Hairclip.U1P.U1Main
import CWFlow.Hairclip.U1P.Graph
import CWFlow.Hairclip.ModM.ContSetM
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# M2 `TipChartExt` of `SCOPE_TIP_BOX.md`: a smooth regular representative of the tip-chart remainder

`ModM.wAt S D γ θtip P = wOf D α (gsU …)` is only determined on `[−60, 60]` (PROGRESS_LOG §44), while
`EIS.EIReg D B w` (`EIS/Hyp.lean:33`) reads `w` on `(−1, 61)`. Here, at every frame point `Q` with
`tlx Q ∈ 𝒪_GS` (in particular the hand-off frame and every point of `ModM.BmodM`), a representative
`w̄ = wOf D α ū` with `EIReg D (BU1 S) w̄`, `E02Tip w̄` and `EqOn w̄ (wAt … Q) (Icc (-XS) XS)` is built.

Construction (`tipChartExt`):
* `U1P.local_GSo` (`U1P/Graph.lean:43`, IFT + symmetry): an open `v ⊇ [−60, 60]` and `𝒰` jointly `C^∞` with
  `gsU (Q) = 𝒰 (tlx Q, ·)` on `[−60, 60]`;
* `exists_contDiff_ext_of_contDiffOn`: `ū = χ · 𝒰(tlx Q, ·)` with `χ` a `ContDiffBump` at `0`, `χ = 1` on
  `[−60 − ε/3, 60 + ε/3]`, support in `(−60 − 2ε/3, 60 + 2ε/3) ⊂ v`; so `ū` is `C^∞` on `ℝ` and `ū = gsU(Q)` on
  `[−60, 60]`;
* evenness of `ū` on `[−60, 60]`: `U1P.gsU_even` (`U1P/Graph.lean:126`).

Where each `EIReg D (BU1 S) w̄` field comes from (`eiReg_wOf_of_contDiff`, as `U1P.eiReg_of_U1ConclX`):
* `w4`, `w5`: `ū ∈ C^∞(ℝ)`; `ψ̂₃, ĥ₂ ∈ C⁴` (`SlowData` fields) and `C^∞` off `BU1 S` (`SlowData5.psi3_contDiffAt`);
* `w5b`: `ū⁽⁵⁾` continuous on the compact `[0, 60]`, plus `SlowData5.psi3_jet_bound`/`h2_jet_bound`;
* `s5`, `s5b`: `SlowData5` piecewise regularity (`U1P/Slow.lean`); `zB`: `U1P.zB_BU1`;
* `even` and `E02Tip`: `ū` even on `[−60, 60]`, `ψ̂₃, ĥ₂` even (`SlowData` fields), `U1P.iteratedDeriv_odd_zero`.

No norm bounds are part of `EIReg`. Premises: flow `IsCDF`, `SymAbout` and `tlx Q ∈ 𝒪_GS` only (for the hand-off:
`HandOffWith` + `t₁ ∈ I`). The data `D` must be `SlowData5` (piecewise-`C^∞` slow functions).
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P

/-! ### Extension of a function smooth near `[−60, 60]` -/

/-- A function `C^∞` on an open `v ⊇ [−60, 60]` agrees on `[−60, 60]` with a `C^∞` function on `ℝ` (cutoff by a
`ContDiffBump`). -/
theorem exists_contDiff_ext_of_contDiffOn {v : Set ℝ} {g : ℝ → ℝ} (hv : IsOpen v) (hIv : Icc (-XS) XS ⊆ v)
    (hg : ContDiffOn ℝ ∞ g v) : ∃ ub : ℝ → ℝ, ContDiff ℝ ∞ ub ∧ EqOn ub g (Icc (-XS) XS) := by
  have hX : (0 : ℝ) < XS := by norm_num [XS]
  have h60 : (XS : ℝ) ∈ v := hIv ⟨by linarith, le_rfl⟩
  have hm60 : (-XS : ℝ) ∈ v := hIv ⟨le_rfl, by linarith⟩
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hv _ h60
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp hv _ hm60
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hε1 : ε ≤ ε₁ := min_le_left _ _
  have hε2 : ε ≤ ε₂ := min_le_right _ _
  have hsub : ∀ x : ℝ, |x| < XS + ε → x ∈ v := by
    intro x hx
    rcases le_or_gt |x| XS with h | h
    · exact hIv ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx h
        apply hb₁
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · rw [abs_of_neg h0] at hx h
        apply hb₂
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨XS + ε / 3, XS + 2 * ε / 3, by positivity, by linarith⟩
  refine ⟨fun x => χ x * g x, ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge |x| (XS + ε) with h | h
    · have hg' : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hv.mem_nhds (hsub x h))
      exact (χ.contDiffAt (n := (⊤ : ℕ∞))).mul hg'
    · have hev : (fun y => χ y * g y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hO : {y : ℝ | XS + 2 * ε / 3 < |y|} ∈ 𝓝 x :=
          (isOpen_lt continuous_const continuous_abs).mem_nhds (show XS + 2 * ε / 3 < |x| by linarith)
        filter_upwards [hO] with y hy
        rw [χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact le_of_lt hy), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall (by
      have hrin : χ.rIn = XS + ε / 3 := rfl
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le, hrin]
      constructor <;> linarith [hx.1, hx.2])
    show χ x * g x = g x
    rw [h1, one_mul]

/-! ### The smooth even extension of the (GS°) chart -/

/-- **A `C^∞` extension of the (GS°) chart at `Q`**, even on `[−60, 60]`, for every `Q` with `tlx Q ∈ 𝒪_GS`
(from `U1P.local_GSo` and `U1P.gsU_even`). -/
theorem tipChartExt (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) {Q : P4} (hQ : tlx Q ∈ OGS S I γ θtip) :
    ∃ ub : ℝ → ℝ, ContDiff ℝ ∞ ub ∧ EqOn ub (gsU S γ θtip (toFP Q)) (Icc (-XS) XS) ∧
      ∀ x ∈ Icc (-XS) XS, ub (-x) = ub x := by
  obtain ⟨𝒩, v, 𝒰, -, hq𝒩, -, hvo, hIv, h𝒰, heq⟩ := local_GSo S hγ hsym hQ
  have hg : ContDiffOn ℝ ∞ (fun x => 𝒰 (tlx Q, x)) v :=
    h𝒰.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨hq𝒩, hx⟩)
  obtain ⟨ub, hub, hEq⟩ := exists_contDiff_ext_of_contDiffOn hvo hIv hg
  have hgs : EqOn ub (gsU S γ θtip (toFP Q)) (Icc (-XS) XS) := fun x hx => by
    rw [hEq hx]; exact (heq (tlx Q) hq𝒩 Q.2.2.2 x hx).symm
  refine ⟨ub, hub, hgs, fun x hx => ?_⟩
  have hx' : -x ∈ Icc (-XS) XS := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hgs hx', hgs hx]
  exact gsU_even S hsym hQ Q.2.2.2 hx

/-! ### `EIReg` and `E02Tip` of `wOf D α ū` -/

theorem iteratedDeriv_wOf {D : SlowData} {ub : ℝ → ℝ} {α x : ℝ} {k : ℕ} (hu : ContDiffAt ℝ k ub x)
    (hψ : ContDiffAt ℝ k D.psi3 x) (hh : ContDiffAt ℝ k D.h2 x) :
    iteratedDeriv k (wOf D α ub) x
      = iteratedDeriv k ub x - α * iteratedDeriv k D.psi3 x - α ^ 2 * iteratedDeriv k D.h2 x := by
  have h1 : ContDiffAt ℝ k (fun y => ub y - α * D.psi3 y) x := hu.sub (contDiffAt_const.mul hψ)
  show iteratedDeriv k (fun y => ub y - α * D.psi3 y - α ^ 2 * D.h2 y) x = _
  rw [iteratedDeriv_fun_sub (f := fun y => ub y - α * D.psi3 y) (g := fun y => α ^ 2 * D.h2 y) h1
    (contDiffAt_const.mul hh), iteratedDeriv_fun_sub (f := fun y => ub y) (g := fun y => α * D.psi3 y) hu
    (contDiffAt_const.mul hψ), iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

/-- **`EIReg D (BU1 S)` and `E02Tip` for `wOf D α ū`**, `ū` `C^∞` on `ℝ` and even on `[−60, 60]`. -/
theorem eiReg_wOf_of_contDiff (S : Shrinker) (D : SlowData5) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub)
    (hev : ∀ x ∈ Icc (-XS) XS, ub (-x) = ub x) (α : ℝ) :
    EIS.EIReg D.toSlowData (BU1 S) (wOf D.toSlowData α ub) ∧ E02S.E02Tip (wOf D.toSlowData α ub) := by
  have hsl : ∀ x, ContDiffAt ℝ ∞ ub x := fun x => hub.contDiffAt
  have h4 : ∀ x, ContDiffAt ℝ 4 (wOf D.toSlowData α ub) x := fun x => by
    show ContDiffAt ℝ 4 (fun y => ub y - α * D.psi3 y - α ^ 2 * D.h2 y) x
    exact (((hsl x).of_le (Lift.natCast_le_infty 4)).sub (contDiffAt_const.mul (D.psi3_contDiff.contDiffAt))).sub
      (contDiffAt_const.mul (D.h2_contDiff.contDiffAt))
  obtain ⟨M1, hM1⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 60)).exists_bound_of_continuousOn
    ((hub.continuous_iteratedDeriv 5 (Lift.natCast_le_infty 5)).continuousOn)
  obtain ⟨M2, hM2⟩ := D.psi3_jet_bound S 5
  obtain ⟨M3, hM3⟩ := D.h2_jet_bound S 5
  have h60' : ∀ x ∈ Icc (0 : ℝ) 60, x ∈ Icc (-60 : ℝ) 60 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hwev : ∀ y ∈ Icc (-XS) XS, wOf D.toSlowData α ub (-y) = wOf D.toSlowData α ub y := fun y hy => by
    show ub (-y) - α * D.psi3 (-y) - α ^ 2 * D.h2 (-y) = ub y - α * D.psi3 y - α ^ 2 * D.h2 y
    rw [hev y hy, D.psi3_even, D.h2_even]
  have hevN : ∀ᶠ y in 𝓝 (0 : ℝ), wOf D.toSlowData α ub (-y) = wOf D.toSlowData α ub y :=
    Filter.eventually_of_mem (Icc_mem_nhds (a := -XS) (b := XS) (by norm_num [XS]) (by norm_num [XS])) hwev
  refine ⟨⟨fun x _ => (h4 x).contDiffWithinAt, fun x _ hB => ?_, ⟨M1 + |α| * M2 + |α| ^ 2 * M3, fun x hx hB => ?_⟩,
    fun x _ hB => ⟨(D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5),
      (D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5)⟩,
    ⟨max M2 M3, fun x hx hB => ⟨(hM2 x (h60' x hx) hB).trans (le_max_left _ _),
      (hM3 x (h60' x hx) hB).trans (le_max_right _ _)⟩⟩, zB_BU1 S, ?_, ?_⟩, fun x hx => ?_⟩
  · show ContDiffAt ℝ 5 (fun y => ub y - α * D.psi3 y - α ^ 2 * D.h2 y) x
    exact (((hsl x).of_le (Lift.natCast_le_infty 5)).sub (contDiffAt_const.mul
      ((D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5)))).sub
      (contDiffAt_const.mul ((D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5)))
  · rw [iteratedDeriv_wOf ((hsl x).of_le (Lift.natCast_le_infty 5))
      ((D.psi3_contDiffAt hB).of_le (Lift.natCast_le_infty 5)) ((D.h2_contDiffAt hB).of_le (Lift.natCast_le_infty 5))]
    have h1 : |iteratedDeriv 5 ub x| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 x hx
    have h3 := hM2 x (h60' x hx) hB
    have h4' := hM3 x (h60' x hx) hB
    have e1 := abs_sub (iteratedDeriv 5 ub x - α * iteratedDeriv 5 D.psi3 x) (α ^ 2 * iteratedDeriv 5 D.h2 x)
    have e2 := abs_sub (iteratedDeriv 5 ub x) (α * iteratedDeriv 5 D.psi3 x)
    rw [abs_mul] at e2; rw [abs_mul, abs_pow] at e1
    have m1 : |α| * |iteratedDeriv 5 D.psi3 x| ≤ |α| * M2 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have m2 : |α| ^ 2 * |iteratedDeriv 5 D.h2 x| ≤ |α| ^ 2 * M3 :=
      mul_le_mul_of_nonneg_left h4' (sq_nonneg _)
    linarith
  · rw [← iteratedDeriv_one]; exact U1P.iteratedDeriv_odd_zero hevN (by decide)
  · exact U1P.iteratedDeriv_odd_zero hevN (by decide)
  · exact hwev x ⟨by have := hx.1; unfold XS; linarith, by have := hx.2; unfold XS; linarith⟩

/-! ### The regular representative of `wAt` -/

/-- **The `hreg` premise of `ModM.subM_point` / `subM_statement` / `contSet_BmodM` at one point**: at every `Q`
with `tlx Q ∈ 𝒪_GS`, a `w̄` with `EIReg D (BU1 S) w̄`, `E02Tip w̄`, `w̄ = wAt Q` on `[−60, 60]`. -/
theorem exists_regular_wAt (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {Q : P4} (hQ : tlx Q ∈ OGS S I γ θtip) :
    ∃ wb : ℝ → ℝ, EIS.EIReg D.toSlowData (BU1 S) wb ∧ E02S.E02Tip wb ∧
      EqOn wb (ModM.wAt S D.toSlowData γ θtip Q) (Icc (-XS) XS) := by
  obtain ⟨ub, hub, heq, hev⟩ := tipChartExt S hγ hsym hQ
  obtain ⟨hr, ht⟩ := eiReg_wOf_of_contDiff S D hub hev Q.2.2.2
  refine ⟨wOf D.toSlowData Q.2.2.2 ub, hr, ht, fun x hx => ?_⟩
  show ub x - Q.2.2.2 * D.psi3 x - Q.2.2.2 ^ 2 * D.h2 x
    = gsU S γ θtip (toFP Q) x - Q.2.2.2 * D.psi3 x - Q.2.2.2 ^ 2 * D.h2 x
  rw [heq hx]

/-- **The `hreg` premise of `ModM.subM_statement` / `contSet_BmodM(_Iend)` / `bmodM_cMod_const_of_sol`
discharged on all of `BmodM`** (every point of `BmodM` is in `𝒪_GS` through its (GS) clause). -/
theorem hreg_BmodM (S : Shrinker) (D : SlowData5) {I J : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip Λbar : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hJI : J ⊆ I) :
    ∀ P ∈ ModM.BmodM S D.toSlowData J γ θtip Λbar, ∃ wb : ℝ → ℝ, EIS.EIReg D.toSlowData (BU1 S) wb ∧
      E02S.E02Tip wb ∧ EqOn wb (ModM.wAt S D.toSlowData γ θtip P) (Icc (-XS) XS) := by
  intro P hP
  obtain ⟨⟨hGS, -, -⟩, hPJ, hl, -, -⟩ := hP
  exact exists_regular_wAt S D hγ hsym ⟨hJI hPJ, hl, hGS.gso⟩

/-- **M2 at the hand-off frame**: `w̄` regular, equal on `[−60, 60]` to `wAt Q₁` and to the hand-off remainder
`wOf D α₁ u` (via `gsU_eq_of_handOff`). Premises: flow `IsCDF`, `SymAbout`, `HandOffWith`, `t₁ ∈ I`. -/
theorem exists_regular_handOff (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {Q : P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D.toSlowData γ θtip (toFP Q) u θ h ϑ θend) (ht : Q.1 ∈ I) :
    ∃ wb : ℝ → ℝ, EIS.EIReg D.toSlowData (BU1 S) wb ∧ E02S.E02Tip wb ∧
      EqOn wb (ModM.wAt S D.toSlowData γ θtip Q) (Icc (-XS) XS) ∧
      EqOn wb (wOf D.toSlowData Q.2.2.2 u) (Icc (-XS) XS) := by
  obtain ⟨wb, hr, ht', heq⟩ := exists_regular_wAt S D hγ hsym (Q := Q) ⟨ht, H.lam_pos, H.gsAt.gso⟩
  refine ⟨wb, hr, ht', heq, fun x hx => ?_⟩
  rw [heq hx]
  show gsU S γ θtip (toFP Q) x - Q.2.2.2 * D.psi3 x - Q.2.2.2 ^ 2 * D.h2 x
    = u x - Q.2.2.2 * D.psi3 x - Q.2.2.2 ^ 2 * D.h2 x
  rw [gsU_eq_of_handOff H hx]

/-- info: 'CWFlow.Hairclip.Glue.tipChartExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipChartExt

/-- info: 'CWFlow.Hairclip.Glue.eiReg_wOf_of_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eiReg_wOf_of_contDiff

/-- info: 'CWFlow.Hairclip.Glue.exists_regular_wAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_regular_wAt

/-- info: 'CWFlow.Hairclip.Glue.hreg_BmodM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hreg_BmodM

/-- info: 'CWFlow.Hairclip.Glue.exists_regular_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_regular_handOff

end CWFlow.Hairclip.Glue
