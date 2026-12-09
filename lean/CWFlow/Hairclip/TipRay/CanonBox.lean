import CWFlow.Hairclip.TipRay.Canon
import CWFlow.Hairclip.TipRay.RampBoxFeed
import CWFlow.Hairclip.Traj.StateBoxes
import CWFlow.Hairclip.Flux3.Defs

/-!
# TipRay wave 3A (`TAKEOVER/R_W2A/REVIEW_W2A.md` §4.1, §4.2): box links `w` in `x` → `wj` at `σ`

* `rampBox_wj` (G1): the ramp box at the remainder jets `wj i σ = (wOf D α ū)⁽ⁱ⁾(σ − σ_tip)` from `Λ ≤ peak²`
  (`rampBox_of_Lam`), for `σ − σ_tip ∈ [16.249, 34.25]`;
* `coreBox_wj` (G2): the two-zone `CoreBox` on `σ ∈ [28, 60]`, `σ − σ_tip < 60`, from G1 (where
  `x = σ − σ_tip ≤ 34.25`, which includes `σ ∈ (32, 32.001)`, the trap of the review) and the members
  B1(c) `w60`, `d1`, B2′ `s1` (where `x > 34.25`; `y = x − yShift > 31`);
* `shellBox_of_be` (G3): the shell box from the flux one-time boxes (`EIBox` `|w| ≤ ½`, `Be0`, `s1F`);
* `wR_le_SA`, `rampSups_of_Lam` (F-1): the premise of `SA_rampBoxT_statement` for `B.w D τ`.

No sorry/admit/axiom/native_decide; no new fixed-number fact (only `norm_num` comparisons of existing literals).
Records `writeup/lean_wp/TAKEOVER/W3A/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip Step3 EIS

/-! ### G1: the ramp box at `wj` -/

/-- **G1.** `wj i σ` is `(wOf D α ū)⁽ⁱ⁾(σ + cs)` by definition, `cs = −σ_tip`. Range `σ − σ_tip ∈ [16.249, 34.25]`. -/
theorem rampBox_wj {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {α : ℝ} {ub : ℝ → ℝ}
    (hN : NumEIW S eiC) (hTE : SA.D1.TR.TipEncl S) (hr : EIReg D Bk (wOf D α ub))
    (hL : Lam S (wOf D α ub) ≤ SA.peak ^ 2) {σ : ℝ} (hσ : σ + -S.sigmaTip ∈ Icc (16.249 : ℝ) 34.25) :
    RampBox (wj D (-S.sigmaTip) α ub 0 σ) (wj D (-S.sigmaTip) α ub 1 σ) (wj D (-S.sigmaTip) α ub 2 σ) := by
  have h := rampBox_of_Lam hN (SA.D1.TR.tipEncl_bounds hTE) hr hL _ hσ
  simpa only [wj, iteratedDeriv_zero, iteratedDeriv_one] using h

/-! ### G2: the two-zone core box -/

/-- **G2.** The two-zone core box at `wj`. The members read `u` (`wD1`, `wD2` are derivatives within `[−60, 60]`);
at interior points they are the derivatives of the representative `wOf D α ū` (`Traj.deriv_eq_wD1_rep`,
`Traj.iteratedDeriv2_eq_wD2_rep`). Split on `x = σ − σ_tip ≤ 34.25`: G1 and `wR0 ≤ ½`, `wR1 ≤ 0.02`,
`wR2 ≤ 0.6/31` there; the members beyond (`y = x − yShift > 31`). -/
theorem coreBox_wj {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {α : ℝ} {u ub : ℝ → ℝ}
    (hN : NumEIW S eiC) (hTE : SA.D1.TR.TipEncl S) (heq : EqOn ub u (Icc (-XS) XS))
    (hr : EIReg D Bk (wOf D α ub)) (hL : Lam S (wOf D α ub) ≤ SA.peak ^ 2)
    (hw60 : ∀ x ∈ Icc (34.25 : ℝ) 60, |wOf D α u x| ≤ 1 / 2)
    (hd1 : ∀ x ∈ Icc (16.25 : ℝ) 60, |wD1 (wOf D α u) x| ≤ 0.02)
    (hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (wOf D α u) x| ≤ 0.6) :
    ∀ σ ∈ Icc (28 : ℝ) 60, σ + -S.sigmaTip < XS →
      CoreBox σ (wj D (-S.sigmaTip) α ub 0 σ) (wj D (-S.sigmaTip) α ub 1 σ) (wj D (-S.sigmaTip) α ub 2 σ) := by
  intro σ hσ hxs
  obtain ⟨h1, h2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have hXS : XS = 60 := rfl
  rw [hXS] at hxs
  refine ⟨fun hle => rampBox_wj hN hTE hr hL ⟨by linarith [hσ.1], by linarith⟩, fun hgt => ?_⟩
  by_cases hx34 : σ + -S.sigmaTip ≤ 34.25
  · obtain ⟨a, b, c⟩ := rampBox_wj hN hTE hr hL (σ := σ) ⟨by linarith [hσ.1], hx34⟩
    exact ⟨a.trans (by norm_num [wR0]), b.trans (by norm_num [wR1]), c.trans (by norm_num [wR2])⟩
  · replace hx34 := not_le.mp hx34
    set x := σ + -S.sigmaTip with hxdef
    have heq' : EqOn (wOf D α ub) (wOf D α u) (Icc (-XS) XS) := fun y hy => by
      simp only [wOf, heq hy]
    have hxI : x ∈ Icc (34.25 : ℝ) 60 := ⟨hx34.le, hxs.le⟩
    have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by linarith, hxs.le⟩
    have hxS : x ∈ Icc (-XS) XS := ⟨by rw [hXS]; linarith, by rw [hXS]; exact hxs.le⟩
    have e0 : wj D (-S.sigmaTip) α ub 0 σ = wOf D α u x := by
      simp only [wj, iteratedDeriv_zero]; exact heq' hxS
    have e1 : wj D (-S.sigmaTip) α ub 1 σ = wD1 (wOf D α u) x := by
      simp only [wj, iteratedDeriv_one]; exact Traj.deriv_eq_wD1_rep hr heq' hx0
    have e2 : wj D (-S.sigmaTip) α ub 2 σ = wD2 (wOf D α u) x := by
      simp only [wj]; exact Traj.iteratedDeriv2_eq_wD2_rep hr heq' hx0
    rw [e0, e1, e2]
    refine ⟨hw60 x hxI, hd1 x ⟨by linarith, hxs.le⟩, ?_⟩
    have hs := hs1 x hxI
    have hy : (31 : ℝ) ≤ yOf x := by
      simp only [yOf, yShift]; norm_num; linarith
    have ha := abs_nonneg (wD2 (wOf D α u) x)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 31)]
    nlinarith

/-! ### G3: the shell box -/

/-- **G3.** The shell box from the flux one-time boxes (`FluxPtHyp0.box` gives `|w| ≤ ½` on `[26, 60]`,
`FluxPtHyp0.be` gives `|w′| ≤ 0.0153`, `|w″| ≤ s1F = 0.6/54.75` on `[57, 60]`). -/
theorem shellBox_of_be {D : SlowData} {α : ℝ} {ub : ℝ → ℝ}
    (hw : ∀ x ∈ Icc (57 : ℝ) 60, |wOf D α ub x| ≤ 1 / 2)
    (hbe : ∀ x ∈ Icc xOR0 xOR1, |deriv (wOf D α ub) x| ≤ 0.0153 ∧
      |iteratedDeriv 2 (wOf D α ub) x| ≤ Flux3.s1F) :
    ∀ x ∈ Ico (57 : ℝ) 60, ShellBox (wOf D α ub x) (deriv (wOf D α ub) x) (iteratedDeriv 2 (wOf D α ub) x) := by
  intro x hx
  have hb := hbe x ⟨by unfold xOR0; exact hx.1, by unfold xOR1; exact hx.2.le⟩
  exact ⟨hw x ⟨hx.1, hx.2.le⟩, hb.1, hb.2⟩

/-! ### F-1: the ramp sups of `SA_rampBoxT_statement` -/

/-- The raw verifier doubles are below the 4-digit literals of `SA_rampBoxT_statement`
(`wR1/sI1 = 0.99963`, `28·wR2/M1ver = 0.99990`). -/
theorem wR_le_SA : wR1 ≤ SA.sI1 ∧ wR2 ≤ SA.M1ver / 28 := by
  constructor <;> norm_num [wR1, wR2, SA.sI1, SA.M1ver]

/-- The ramp range of the true reading lies in `[16.249, 34.25]` under `TipEncl`. -/
theorem rampX_mem {S : Shrinker} (hTE : SA.D1.TR.TipEncl S) {x : ℝ}
    (hx : x ∈ Icc (14 - SA.ws19 + -S.sigmaTip) (28 + SA.ws19 + -S.sigmaTip)) : x ∈ Icc (16.249 : ℝ) 34.25 := by
  obtain ⟨hlo, hhi⟩ := hTE
  have hw : SA.ws19 = 1 / 524288 := rfl
  rw [hw] at hx
  unfold SA.D1.TR.tipLo at hlo
  unfold SA.D1.TR.tipHi at hhi
  constructor
  · have := hx.1; norm_num at this hlo ⊢; linarith
  · have := hx.2; norm_num at this hhi ⊢; linarith

/-- `iteratedDeriv 2` at an interior point depends only on the function on `[−60, 60]`. -/
theorem iteratedDeriv2_congr_XS {w₁ w₂ : ℝ → ℝ} (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ}
    (hx : x ∈ Ioo (-XS) XS) : iteratedDeriv 2 w₁ x = iteratedDeriv 2 w₂ x := by
  have hd : deriv w₁ =ᶠ[𝓝 x] deriv w₂ := (ModM.eventuallyEq_of_eqOn_XS h hx).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact hd.deriv_eq

/-- **F-1 corollary**: the premise of `SA_rampBoxT_statement` (`TheoremT.lean:77–78`) for the data `B.w D τ`, given a
representative `ū` of `B.uAt τ` on `[−60, 60]` with `wOf D α ū` in `EIReg` and `Λ ≤ peak²`. -/
theorem rampSups_of_Lam {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {B : BSData} {τ : ℝ} {ub : ℝ → ℝ}
    (hN : NumEIW S eiC) (hTE : SA.D1.TR.TipEncl S) (heq : EqOn ub (B.uAt τ) (Icc (-XS) XS))
    (hr : EIReg D Bk (wOf D (B.alpha τ) ub)) (hL : Lam S (wOf D (B.alpha τ) ub) ≤ SA.peak ^ 2) :
    ∀ x ∈ Icc (14 - SA.ws19 + -S.sigmaTip) (28 + SA.ws19 + -S.sigmaTip),
      |deriv (B.w D τ) x| ≤ SA.sI1 ∧ |iteratedDeriv 2 (B.w D τ) x| ≤ SA.M1ver / 28 := by
  intro x hx
  have hxR := rampX_mem hTE hx
  have heq' : EqOn (wOf D (B.alpha τ) ub) (B.w D τ) (Icc (-XS) XS) := fun y hy => by
    simp only [BSData.w, wOf, heq hy]
  have hxo : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hxR.1], by unfold XS; linarith [hxR.2]⟩
  obtain ⟨-, b1, b2⟩ := rampBox_of_Lam hN (SA.D1.TR.tipEncl_bounds hTE) hr hL x hxR
  rw [← ModM.deriv_congr_XS heq' hxo, ← iteratedDeriv2_congr_XS heq' hxo]
  exact ⟨b1.trans wR_le_SA.1, b2.trans wR_le_SA.2⟩

/-- info: 'CWFlow.Hairclip.TipRay.rampBox_wj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampBox_wj

/-- info: 'CWFlow.Hairclip.TipRay.coreBox_wj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreBox_wj

/-- info: 'CWFlow.Hairclip.TipRay.shellBox_of_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shellBox_of_be

/-- info: 'CWFlow.Hairclip.TipRay.wR_le_SA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wR_le_SA

/-- info: 'CWFlow.Hairclip.TipRay.rampSups_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampSups_of_Lam

end CWFlow.Hairclip.TipRay
