import CWFlow.Hairclip.Glue.SupCont
import CWFlow.Hairclip.Glue.ChartReg
import CWFlow.Hairclip.U1P.U1Main
import CWFlow.Hairclip.U1P.U1C

/-!
# B-M2: continuity in `τ` of the tip-chart bootstrap quantities (`.b1c`, `.f2`, the `wD2` part of `.b2core`)

`SCOPE_REG_CONT_SLOPE.md` §2.4 row B3, §2.5 block "B-M2". Step towards `cont_left_statement` /
`cont_right_statement` (`Glue/BootstrapInst.lean`).

## Route
* **Generic (`U1Concl`)**: for any `BSData` whose chart function is the U-1 chart `uC` on the rectangle
  `[τ₁, τ′] × [−60, 60]` and whose amplitude is the U-1 path `α`:
  * `w_eq_dxk` — the **`derivWithin` ↔ `dxk` congruence**: on the closed chart interval (end points included)
    `w = ∂ₓ⁰w`, `wD1 w = ∂ₓw`, `wD2 w = ∂ₓ²w` of `wFun α uC` (the slice is `C²` at every point of the closed
    interval because `uC` is `C^∞` on the open `W ⊇ rect`, so the one-sided derivatives equal the two-sided ones);
  * `supR_tip_continuousOn` — every clipped supremum over a compact `[c, d] ⊆ [−60, 60]` of a continuous expression
    in `(x, w, wD1 w, wD2 w)` is continuous in `τ` (`U1Concl.w_cont`, k ≤ 2, plus `supR_Icc_continuousOn`);
  * `shapeRhoSq_continuousOn_of_U1` — `A² = ‖w̃‖²_ρ` (`U1Concl.A_deriv`) and `W₁² = ‖w̃′‖²_ρ` (`contOn_param`);
  * `contOn_tip_of_U1` — hence `qB1c` and the `wD2` part of `qB2core` are continuous on `[τ₁, τ′]`.
* **`bsOfMod`**: `qF2_continuousOn_bsOfMod` (`a, b = 𝒜₀, 𝒜₁(P)`, `AMod_smooth` + path continuity, no U-1 needed);
  `contOn_tip_bsOfMod` (spec signature; U-1 via `U1_holds` with `𝒪 = OMod`, `(Aa, Ab, Aβ) = AMod`, the tip
  charts of `MemGS` identified with `uC` by `U1Concl.u_chart`); the one-sided forms used by `cont_left` /
  `cont_right`: `contLeft_tip_bsOfMod`, `contRight_tip_bsOfMod`.

## Provenance of the hypotheses (bsOfMod theorems)
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow side, G6a (`flowIend_of_maxCDF` / heavy
  `flowIend_of_gamma0` on `Iend`);
* `htip : SigmaTipBox S` — shrinker table (`U1/Defs.lean`);
* `hsol` — the solution clause of `U1P.modulation_bc` (first two conjuncts) on the closed window (as in
  `smooth_input_bsOfMod`, `slopeEq_input_bsOfMod`; G4/G5, `exists_bsOfMod`);
* `hreg` — bootstrap member `Reg` (= `MemReg`, in `BS σ` and in the `Reg`-premises of `cont_left` / `cont_right`);
  only its GS half `MemGS` is used.
No `a ≤ ¼` / F2 is needed for these quantities (U-1 (a) needs only GS°). No hypothesis mentions continuity of a
bootstrap quantity; no new `…Hyp` structure.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### Generic facts -/

/-- `supR` only sees the values on the set. -/
theorem supR_congr {X : Type*} {s : Set X} {f g : X → ℝ} (h : EqOn f g s) : supR s f = supR s g := by
  unfold supR
  have e : (fun x => min (f x) 2) '' s = (fun x => min (g x) 2) '' s :=
    image_congr fun x hx => by simp only [h hx]
  rw [e]

/-- max of continuous functions (local name; Mathlib's lattice form is ContinuousOn.sup). -/
theorem contOn_max {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => max (f x) (g x)) s :=
  continuous_max.comp_continuousOn (hf.prodMk hg)

/-- **`iteratedDerivWithin` on a closed interval = `iteratedDeriv` of a function that agrees on the interval and is
`Cⁿ` at the point** (end points included). -/
theorem iteratedDerivWithin_Icc_congr {f g : ℝ → ℝ} {a b x : ℝ} {n : ℕ} (hab : a < b)
    (hfg : EqOn f g (Icc a b)) (hg : ContDiffAt ℝ n g x) (hx : x ∈ Icc a b) :
    iteratedDerivWithin n f (Icc a b) x = iteratedDeriv n g x := by
  rw [iteratedDerivWithin_congr hfg hx, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg hx]

/-! ### From the U-1 conclusion -/

section tip

variable {S : Shrinker} {D : SlowData5} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {Aa Ab Aβ : P4 → ℝ}
  {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ} {B : BSData}

/-- The `x`-slice of the U-1 remainder `wFun α uC` is `Cⁿ` (`n ≤ 4`) at every point of the closed chart interval. -/
theorem wFun_slice_contDiffAt (hU : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) {τ x : ℝ}
    (hτ : τ ∈ Icc τ₁ τ') (hx : x ∈ Icc (-XS) XS) {n : ℕ} (hn : n ≤ 4) :
    ContDiffAt ℝ n (fun y => wFun D.toSlowData α uC (τ, y)) x := by
  have hsl : ContDiffAt ℝ ∞ (fun y => uC (τ, y)) x :=
    contDiffAt_slice hU.W_open hU.u_smooth (hU.rect_sub ⟨hτ, hx⟩)
  show ContDiffAt ℝ n (fun y => uC (τ, y) - α τ * D.psi3 y - α τ ^ 2 * D.h2 y) x
  exact ((hsl.of_le (by exact_mod_cast le_top)).sub (contDiffAt_const.mul
    ((D.psi3_contDiff.of_le (by exact_mod_cast hn)).contDiffAt))).sub
    (contDiffAt_const.mul ((D.h2_contDiff.of_le (by exact_mod_cast hn)).contDiffAt))

/-- **The `derivWithin` ↔ `dxk` congruence.** If `B`'s chart function is the U-1 chart on the rectangle and its
amplitude is the U-1 path (premises `hu`, `hα`, as in `U1P.sa_w_eq_of_U1Concl`), then on the **closed** interval
`[−60, 60]` the bootstrap derivatives `wD1`, `wD2` (`derivWithin`, `iteratedDerivWithin` on `Icc (−60) 60`) are
the U-1 `x`-derivatives `dxk 1`, `dxk 2` of `wFun α uC`. -/
theorem w_eq_dxk (hU : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hu : ∀ p ∈ U1.rect τ₁ τ', B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) {τ x : ℝ}
    (hτ : τ ∈ Icc τ₁ τ') (hx : x ∈ Icc (-XS) XS) :
    B.w D.toSlowData τ x = U1.dxk 0 (wFun D.toSlowData α uC) (τ, x) ∧
      wD1 (B.w D.toSlowData τ) x = U1.dxk 1 (wFun D.toSlowData α uC) (τ, x) ∧
      wD2 (B.w D.toSlowData τ) x = U1.dxk 2 (wFun D.toSlowData α uC) (τ, x) := by
  have hEq : EqOn (B.w D.toSlowData τ) (fun y => wFun D.toSlowData α uC (τ, y)) (Icc (-XS) XS) :=
    fun y hy => sa_w_eq_of_U1Concl B hu hα hτ y hy
  have hab : -XS < XS := by norm_num [XS]
  refine ⟨?_, ?_, ?_⟩
  · simp only [U1.dxk, iteratedDeriv_zero]; exact hEq hx
  · show derivWithin (B.w D.toSlowData τ) (Icc (-XS) XS) x = _
    rw [← iteratedDerivWithin_one]
    exact iteratedDerivWithin_Icc_congr hab hEq (wFun_slice_contDiffAt hU hτ hx (by norm_num)) hx
  · exact iteratedDerivWithin_Icc_congr hab hEq (wFun_slice_contDiffAt hU hτ hx (by norm_num)) hx

/-- **Clipped suprema of the tip jets are continuous in `τ`**: for `[c, d] ⊆ [−60, 60]` and any continuous
`Φ(x, w, w′, w″)`. Source of continuity: `U1Concl.w_cont` (`k ≤ 2`) and `supR_Icc_continuousOn` (B-M1). -/
theorem supR_tip_continuousOn (hU : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (hu : ∀ p ∈ U1.rect τ₁ τ', B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) {c d : ℝ}
    (hcd : Icc c d ⊆ Icc (-XS) XS) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΦ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2.1 p.2.2.2) :
    ContinuousOn (fun τ => supR (Icc c d) fun x =>
      Φ x (B.w D.toSlowData τ x) (wD1 (B.w D.toSlowData τ) x) (wD2 (B.w D.toSlowData τ) x)) (Icc τ₁ τ') := by
  have hsub : Icc τ₁ τ' ×ˢ Icc c d ⊆ U1.rect τ₁ τ' := prod_mono le_rfl hcd
  have hc : ∀ k ≤ 4, ContinuousOn (U1.dxk k (wFun D.toSlowData α uC)) (Icc τ₁ τ' ×ˢ Icc c d) :=
    fun k hk => (hU.w_cont k hk).1.mono hsub
  have hF : ContinuousOn (fun q : ℝ × ℝ => Φ q.2 (U1.dxk 0 (wFun D.toSlowData α uC) q)
      (U1.dxk 1 (wFun D.toSlowData α uC) q) (U1.dxk 2 (wFun D.toSlowData α uC) q))
      (Icc τ₁ τ' ×ˢ Icc c d) :=
    hΦ.comp_continuousOn (continuousOn_snd.prodMk ((hc 0 (by norm_num)).prodMk
      ((hc 1 (by norm_num)).prodMk (hc 2 (by norm_num)))))
  refine (supR_Icc_continuousOn hF).congr fun τ hτ => supR_congr fun x hx => ?_
  obtain ⟨e0, e1, e2⟩ := w_eq_dxk hU hu hα hτ (hcd hx)
  simp only [e0, e1, e2]

theorem xChi1_bounds (htip : SigmaTipBox S) : 0 ≤ S.xChi1 ∧ S.xChi1 < XS := by
  have h1 := htip.1
  have h2 := htip.2
  unfold Shrinker.xChi1 XS
  constructor <;> linarith

/-- The shape norms of `B`'s remainder are those of the U-1 remainder (the integrand lives on
`[0, 32 − σ_tip] ⊆ (−60, 60)`, where `w = wFun α uC` near every point). -/
theorem shapeRhoSq_eq_of_U1 (htip : SigmaTipBox S) (hu : ∀ p ∈ U1.rect τ₁ τ', B.u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') (j : ℕ) :
    shapeRhoSq S (B.w D.toSlowData τ) j = shapeRhoSq S (fun y => wFun D.toSlowData α uC (τ, y)) j := by
  obtain ⟨h0, h1⟩ := xChi1_bounds htip
  unfold shapeRhoSq normRhoSq
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le h0] at hx
  have hxo : x ∈ Ioo (-XS) XS := ⟨by norm_num [XS] at h1 ⊢; linarith [hx.1], lt_of_le_of_lt hx.2 h1⟩
  have hev : wTilde S (B.w D.toSlowData τ) =ᶠ[𝓝 x] wTilde S (fun y => wFun D.toSlowData α uC (τ, y)) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hxo.1 hxo.2) fun y hy => by
      simp only [wTilde, sa_w_eq_of_U1Concl B hu hα hτ y (Ioo_subset_Icc_self hy)]
  simp only [Filter.EventuallyEq.iteratedDeriv_eq j hev]

/-- **`A² = ‖w̃‖²_ρ` and `W₁² = ‖w̃′‖²_ρ` are continuous in `τ`.** `j = 0`: `U1Concl.A_deriv`; `j = 1`:
`w̃′ = χ′w + χw′`, joint continuity from `U1Concl.w_cont`, then `U1P.contOn_param`. -/
theorem shapeRhoSq_continuousOn_of_U1 (hU : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC)
    (htip : SigmaTipBox S) (hu : ∀ p ∈ U1.rect τ₁ τ', B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) :
    ContinuousOn (fun τ => shapeRhoSq S (B.w D.toSlowData τ) 0) (Icc τ₁ τ') ∧
      ContinuousOn (fun τ => shapeRhoSq S (B.w D.toSlowData τ) 1) (Icc τ₁ τ') := by
  obtain ⟨h0, h1⟩ := xChi1_bounds htip
  have hA : ContinuousOn (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α uC (σ, y)) 0) (Icc τ₁ τ') :=
    fun τ hτ => (hU.A_deriv τ hτ).continuousWithinAt
  have hW1 : ContinuousOn (fun σ => shapeRhoSq S (fun y => wFun D.toSlowData α uC (σ, y)) 1) (Icc τ₁ τ') := by
    by_cases hle : τ₁ ≤ τ'
    swap
    · rw [Icc_eq_empty hle]; exact continuousOn_empty _
    have hsx : Icc 0 S.xChi1 ⊆ Icc (-XS) XS :=
      Icc_subset_Icc (by norm_num [XS]) h1.le
    have hsub : Icc τ₁ τ' ×ˢ Icc 0 S.xChi1 ⊆ U1.rect τ₁ τ' := prod_mono le_rfl hsx
    have hchi := EI.contDiff_chi S
    have hF : ContinuousOn (fun q : ℝ × ℝ => rho q.2 * (deriv S.chi q.2 * U1.dxk 0 (wFun D.toSlowData α uC) q
        + S.chi q.2 * U1.dxk 1 (wFun D.toSlowData α uC) q) ^ 2) (Icc τ₁ τ' ×ˢ Icc 0 S.xChi1) := by
      have c0 := (hU.w_cont 0 (by norm_num)).1.mono hsub
      have c1 := (hU.w_cont 1 (by norm_num)).1.mono hsub
      have cr : Continuous rho := EI.continuous_rho
      have cdc : Continuous (deriv S.chi) := hchi.continuous_deriv (by norm_num)
      have cc : Continuous S.chi := hchi.continuous
      exact ((cr.comp continuous_snd).continuousOn).mul
        (((((cdc.comp continuous_snd).continuousOn).mul c0).add
          (((cc.comp continuous_snd).continuousOn).mul c1)).pow 2)
    refine (contOn_param hle h0 hF).congr fun τ hτ => ?_
    simp only [shapeRhoSq, normRhoSq]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h0] at hx
    have hd : DifferentiableAt ℝ (fun y => wFun D.toSlowData α uC (τ, y)) x :=
      (wFun_slice_contDiffAt hU hτ (hsx hx) (n := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdc : DifferentiableAt ℝ S.chi x := hchi.differentiable (by norm_num) x
    have e : iteratedDeriv 1 (wTilde S fun y => wFun D.toSlowData α uC (τ, y)) x =
        deriv S.chi x * U1.dxk 0 (wFun D.toSlowData α uC) (τ, x) +
          S.chi x * U1.dxk 1 (wFun D.toSlowData α uC) (τ, x) := by
      rw [iteratedDeriv_one]
      show deriv (fun y => S.chi y * wFun D.toSlowData α uC (τ, y)) x = _
      have hm : HasDerivAt (fun y => S.chi y * wFun D.toSlowData α uC (τ, y))
          (deriv S.chi x * wFun D.toSlowData α uC (τ, x) +
            S.chi x * deriv (fun y => wFun D.toSlowData α uC (τ, y)) x) x :=
        hdc.hasDerivAt.mul hd.hasDerivAt
      rw [hm.deriv]
      simp only [U1.dxk, iteratedDeriv_zero, iteratedDeriv_one]
    simp only [e]
  exact ⟨hA.congr fun τ hτ => shapeRhoSq_eq_of_U1 htip hu hα hτ 0,
    hW1.congr fun τ hτ => shapeRhoSq_eq_of_U1 htip hu hα hτ 1⟩

/-- **Continuity of `qB1c` and of the `wD2` part of `qB2core` from the U-1 conclusion** (generic `BSData`).
Premises: `hU` = `U1Concl` (from `U1P.U1_holds` / `U1X_holds`); `htip` (shrinker table); `hu` = identification
of `B.u` with the U-1 chart on the rectangle (`U1Concl.u_chart` applied to the GS tip charts of `MemGS`);
`hα` = path identification (`extPath_of_le` for `bsOfMod`). -/
theorem contOn_tip_of_U1 (hU : U1Concl S D γ θtip Aa Ab Aβ t lam xi α τ₁ τ' W uC) (htip : SigmaTipBox S)
    (hu : ∀ p ∈ U1.rect τ₁ τ', B.u p = uC p) (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ) :
    ContinuousOn (qB1c S D.toSlowData B) (Icc τ₁ τ') ∧
      ContinuousOn (fun τ => supR (Icc (34.25 : ℝ) 60) fun x =>
        yOf x * |wD2 (B.w D.toSlowData τ) x| / 0.6) (Icc τ₁ τ') := by
  have ha : ContinuousOn (fun τ => |B.alpha τ|) (Icc τ₁ τ') :=
    (hU.path_smooth.2.2.2.continuousOn.congr hα).abs
  obtain ⟨hs0, hs1⟩ := shapeRhoSq_continuousOn_of_U1 hU htip hu hα
  have hsup := fun (c d : ℝ) (hcd : Icc c d ⊆ Icc (-XS) XS) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΦ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2.1 p.2.2.2) =>
    supR_tip_continuousOn (B := B) hU hu hα hcd Φ hΦ
  have hI : ∀ c d : ℝ, -60 ≤ c → d ≤ 60 → Icc c d ⊆ Icc (-XS) XS := fun c d hc hd =>
    Icc_subset_Icc (by unfold XS; exact hc) (by unfold XS; exact hd)
  refine ⟨?_, hsup 34.25 60 (hI _ _ (by norm_num) (by norm_num)) (fun x _ _ c => yOf x * |c| / 0.6)
    (by unfold yOf; fun_prop)⟩
  unfold qB1c
  refine contOn_max (ha.div_const _) (contOn_max ?_ (contOn_max ?_ (contOn_max ?_
    (contOn_max ?_ (contOn_max ?_ (contOn_max ?_ (contOn_max (ha.div_const _)
    (contOn_max (ha.div_const _) (contOn_max (hs0.div_const _)
      (contOn_max (hs1.div_const _) ?_))))))))))
  · exact hsup 10.25 16.25 (hI _ _ (by norm_num) (by norm_num)) (fun _ a b _ => max |a| |b| / 1e-3)
      (by fun_prop)
  · exact hsup 16.25 60 (hI _ _ (by norm_num) (by norm_num)) (fun _ _ b _ => |b| / 0.02) (by fun_prop)
  · exact hsup 0 34.25 (hI _ _ (by norm_num) (by norm_num)) (fun _ a _ _ => |a| / 0.02) (by fun_prop)
  · exact hsup 34.25 60 (hI _ _ (by norm_num) (by norm_num)) (fun _ a _ _ => |a| / (1 / 2)) (by fun_prop)
  · exact hsup 0 8 (hI _ _ (by norm_num) (by norm_num)) (fun _ a b _ => max |a| |b| / 1e-4) (by fun_prop)
  · exact hsup 16.25 31.25 (hI _ _ (by norm_num) (by norm_num)) (fun _ a b _ => max |a| |b| / 0.01)
      (by fun_prop)
  · have h1 := htip.1
    have h2 := htip.2
    exact hsup S.xChi0 S.xChi1 (hI _ _ (by unfold Shrinker.xChi0; linarith) (by unfold Shrinker.xChi1; linarith))
      (fun _ a b c => max |a| (max |b| |c|) / 0.02) (by fun_prop)

end tip

/-! ### Along the modulation path (`B = bsOfMod …`) -/

/-- A solution of the one-sided ODE is continuous on the closed window. -/
theorem path_continuousOn_of_sol {P : ℝ → P4} {F : P4 → P4} {τ₁ σ : ℝ}
    (hd : ∀ τ ∈ Icc τ₁ σ, HasDerivWithinAt P (F (P τ)) (Ici τ₁) τ) : ContinuousOn P (Icc τ₁ σ) :=
  fun τ hτ => (hd τ hτ).continuousWithinAt.mono Icc_subset_Ici_self

/-- **(F2) quantity is continuous**: `a, b = 𝒜₀, 𝒜₁(P)` with `𝒜` `C^∞` on `OMod` (`AMod_smooth`) and `P` continuous
(`hsol`). No U-1, no `MemReg`. -/
theorem qF2_continuousOn_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    ContinuousOn (qF2 (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend)) (Icc τ₁ σ) := by
  have hP : ContinuousOn P (Icc τ₁ σ) := path_continuousOn_of_sol fun τ hτ => (hsol τ hτ).2
  have hA : ∀ i : Fin 3, ContinuousOn (fun τ => AMod S D.toSlowData γ θtip (P τ) i) (Icc τ₁ σ) := fun i =>
    (AMod_smooth S D.toSlowData hγ hsym htip D.f3_cont i).continuousOn.comp hP fun τ hτ => (hsol τ hτ).1
  have ea : EqOn (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a
      (fun τ => AMod S D.toSlowData γ θtip (P τ) 0) (Icc τ₁ σ) := fun τ hτ => by
    show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 = _
    rw [extPath_of_le hτ.1]
  have eb : EqOn (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).b
      (fun τ => AMod S D.toSlowData γ θtip (P τ) 1) (Icc τ₁ σ) := fun τ hτ => by
    show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 1 = _
    rw [extPath_of_le hτ.1]
  unfold qF2
  exact contOn_max (((hA 0).congr ea).abs.div_const _) (((hA 1).congr eb).abs.div_const _)

/-- **B-M2 (spec signature, `hle` dropped): continuity on `[τ₁, σ]` of `bsQ .b1c`, `bsQ .f2` and the `wD2` part of
`qB2core`** for bootstrap data on the modulation path. Premises: see the module docstring (`hsol`: `modulation_bc`;
`hreg`: the GS half of the bootstrap member `Reg`). For `σ ≤ τ₁` the window is a point. -/
theorem contOn_tip_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousOn (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b1c) (Icc τ₁ σ) ∧
    ContinuousOn (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .f2) (Icc τ₁ σ) ∧
    ContinuousOn (fun τ => supR (Icc (34.25 : ℝ) 60) fun x =>
      yOf x * |wD2 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).w D.toSlowData τ) x| / 0.6)
      (Icc τ₁ σ) := by
  have hF2 := qF2_continuousOn_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P (u := u) (θ := θ) (hy := hy) (ϑ := ϑ)
    (ϑ₁ := ϑ₁) (θend := θend) hsol
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  rcases le_or_gt σ τ₁ with hle | hlt
  · have hs : (Icc τ₁ σ).Subsingleton := fun a ha b hb =>
      le_antisymm (ha.2.trans (hle.trans hb.1)) (hb.2.trans (hle.trans ha.1))
    exact ⟨hs.continuousOn _, hF2, hs.continuousOn _⟩
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hGS : ∀ τ ∈ Icc τ₁ σ, GSoAt S γ θtip ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := by
    intro τ hτ
    have hg := hreg τ hτ
    unfold MemGS at hg
    rw [hP τ hτ] at hg
    exact ⟨_, _, hg.1, hg.2.1, fun x hx => (hg.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hg.2.2.2 x hx).trans_lt (by norm_num)⟩
  obtain ⟨W, uC, hU⟩ := U1_holds S D.toSlowData5 I γ θtip hγ hsym htip (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ hlt hpath hGS
  have hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hg := hreg τ hτ
    unfold MemGS at hg
    rw [hP τ hτ] at hg
    exact hU.u_chart τ hτ (B.uAt τ) (fun x => B.θ (τ, x)) hg.1 hg.2.1
      (fun x hx => (hg.2.2.1 x hx).trans_lt (by norm_num)) x hx
  have hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = (P τ).2.2.2 := fun τ hτ => by
    show (B.P τ).alpha = _; rw [hP τ hτ]
  obtain ⟨h1, h2⟩ := contOn_tip_of_U1 hU htip hu hα
  exact ⟨h1, hF2, h2⟩

/-- **The left-sided form used by `cont_left`** (closing point `σ`, members on `[τ₁, σ)`, `Reg` on `[τ₁, σ]`):
continuity at `σ` within `[τ₁, σ)` of `bsQ .b1c`, `bsQ .f2` and the `wD2` part of `qB2core`. The `Reg` premise is
exactly the one of `cont_left_statement`; `hsol` is the modulation solution clause on `[τ₁, σ]`. -/
theorem contLeft_tip_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hle : τ₁ ≤ σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b1c)
      (Ico τ₁ σ) σ ∧
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .f2)
      (Ico τ₁ σ) σ ∧
    ContinuousWithinAt (fun τ => supR (Icc (34.25 : ℝ) 60) fun x =>
      yOf x * |wD2 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).w D.toSlowData τ) x| / 0.6)
      (Ico τ₁ σ) σ := by
  obtain ⟨h1, h2, h3⟩ := contOn_tip_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P hsol fun τ hτ => (hreg τ hτ).1
  have hσ : σ ∈ Icc τ₁ σ := ⟨hle, le_rfl⟩
  exact ⟨(h1 σ hσ).mono Ico_subset_Icc_self, (h2 σ hσ).mono Ico_subset_Icc_self,
    (h3 σ hσ).mono Ico_subset_Icc_self⟩

/-- **The right-sided form used by `cont_right`** (`τ₁ ≤ σ < ρ`, `Reg` on `[τ₁, ρ]`): continuity at `σ` within
`[σ, ∞)` of `bsQ .b1c`, `bsQ .f2` and the `wD2` part of `qB2core`. The `Reg` premise is exactly the one of
`cont_right_statement`; `hsol` is the modulation solution clause on `[τ₁, ρ]` (available for `ρ < τm`). -/
theorem contRight_tip_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ ρ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (h0 : τ₁ ≤ σ) (h1 : σ < ρ)
    (hsol : ∀ τ ∈ Icc τ₁ ρ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ ρ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .b1c)
      (Ici σ) σ ∧
    ContinuousWithinAt (bsQ S D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) .f2)
      (Ici σ) σ ∧
    ContinuousWithinAt (fun τ => supR (Icc (34.25 : ℝ) 60) fun x =>
      yOf x * |wD2 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).w D.toSlowData τ) x| / 0.6)
      (Ici σ) σ := by
  obtain ⟨c1, c2, c3⟩ := contOn_tip_bsOfMod S D I γ θtip hγ hsym htip τ₁ ρ P hsol fun τ hτ => (hreg τ hτ).1
  have hσ : σ ∈ Icc τ₁ ρ := ⟨h0, h1.le⟩
  have hn : Icc τ₁ ρ ∈ 𝓝[≥] σ := mem_of_superset (Icc_mem_nhdsGE h1) (Icc_subset_Icc_left h0)
  exact ⟨(c1 σ hσ).mono_of_mem_nhdsWithin hn, (c2 σ hσ).mono_of_mem_nhdsWithin hn,
    (c3 σ hσ).mono_of_mem_nhdsWithin hn⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.w_eq_dxk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms w_eq_dxk

/-- info: 'CWFlow.Hairclip.Glue.contOn_tip_of_U1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_tip_of_U1

/-- info: 'CWFlow.Hairclip.Glue.qF2_continuousOn_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qF2_continuousOn_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contOn_tip_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_tip_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contLeft_tip_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contLeft_tip_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contRight_tip_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contRight_tip_bsOfMod

end CWFlow.Hairclip.Glue
