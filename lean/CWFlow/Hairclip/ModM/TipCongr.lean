import CWFlow.Hairclip.ModM.FromHyp

/-!
# Unit M: congruence of the modulation quantities under `EqOn w₁ w₂ (Icc (-XS) XS)` (PROGRESS_LOG §44)

`ModM.wAt` is built on `U1.gsU`, a `Classical.choose`n tip chart that is only determined on `[−60, 60]`, while
`EIReg` asks for `C⁴` on `(−1, 61)`. The `hreg` premises of the `ModM` continuation statements are therefore stated
for a regular `w̄` agreeing with `wAt` on `Icc (-XS) XS` (`ContSetM.lean`, `ContSetComplete.lean`). This module
proves that every quantity those proofs compute from `w` reads `w` only on `[−60, 60]`:

* values and two-sided derivatives at points of `Ioo (-XS) XS` (`eventuallyEq_of_eqOn_XS`);
* `shapeRhoSq` (integrals over `[0, x_χ₁] ⊂ (−60, 60)`), `ipRho` with a left factor congruent on `(−60, 60)`;
* `Constraints`, `ValidityBox` (`wD1`/`wD2` are `derivWithin` on `Icc (-XS) XS`), `E0Box`, `JetBox16`, `EBox`;
* `wRHS1`, `wtTau` pointwise on `(−60, 60)`, hence `ipRho (wtTau …)` and `ModEq`.
-/

open Set MeasureTheory intervalIntegral Filter Topology

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

variable {S : Shrinker} {D : SlowData} {w₁ w₂ : ℝ → ℝ}

theorem eventuallyEq_of_eqOn_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    w₁ =ᶠ[𝓝 x] w₂ :=
  Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy => h (Ioo_subset_Icc_self hy)

theorem Icc_xChi1_sub_Ioo_XS (hlo : -2.25 ≤ S.sigmaTip) : Icc (0 : ℝ) S.xChi1 ⊆ Ioo (-XS) XS :=
  fun x hx => by
    have h2 : S.xChi1 = 32 - S.sigmaTip := rfl
    have a := hx.1
    have b := hx.2
    constructor <;> unfold XS <;> linarith

theorem Icc_xChi0_sub_Ioo_XS (hlo : -2.25 ≤ S.sigmaTip) : Icc (0 : ℝ) S.xChi0 ⊆ Ioo (-XS) XS :=
  fun x hx => Icc_xChi1_sub_Ioo_XS hlo ⟨hx.1, hx.2.trans (by unfold Shrinker.xChi0 Shrinker.xChi1; linarith)⟩

theorem wTilde_eqOn_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) :
    EqOn (wTilde S w₁) (wTilde S w₂) (Icc (-XS) XS) :=
  fun x hx => by simp only [wTilde, h hx]

/-- An integral over `[0, x_χ₁]` only sees the integrand on `(−60, 60)`. -/
theorem integral_xChi1_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (-XS) XS, f₁ x = f₂ x) :
    ∫ x in (0 : ℝ)..S.xChi1, f₁ x = ∫ x in (0 : ℝ)..S.xChi1, f₂ x :=
  intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le (E02S.xChi1_nonneg hhi)] at hx
    exact h x (Icc_xChi1_sub_Ioo_XS hlo hx)

theorem shapeRhoSq_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) (j : ℕ) : shapeRhoSq S w₁ j = shapeRhoSq S w₂ j := by
  unfold shapeRhoSq normRhoSq
  exact integral_xChi1_congr_XS hlo hhi fun x hx => by
    rw [(eventuallyEq_of_eqOn_XS (wTilde_eqOn_XS (S := S) h) hx).iteratedDeriv_eq j]

theorem ipRho_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {f₁ f₂ g : ℝ → ℝ}
    (h : ∀ x ∈ Ioo (-XS) XS, f₁ x = f₂ x) : ipRho S f₁ g = ipRho S f₂ g := by
  unfold ipRho
  exact integral_xChi1_congr_XS hlo hhi fun x hx => by rw [h x hx]

theorem constraints_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) (hc : Constraints S D w₂) : Constraints S D w₁ := by
  have e : ∀ g, ipRho S (wTilde S w₁) g = ipRho S (wTilde S w₂) g := fun _ =>
    ipRho_congr_XS hlo hhi fun _ hx => wTilde_eqOn_XS h (Ioo_subset_Icc_self hx)
  obtain ⟨h1, h2, h3⟩ := hc
  exact ⟨(e _).trans h1, (e _).trans h2, (e _).trans h3⟩

theorem wD1_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Icc (-XS) XS) :
    wD1 w₁ x = wD1 w₂ x :=
  derivWithin_congr h (h hx)

theorem wD2_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Icc (-XS) XS) :
    wD2 w₁ x = wD2 w₂ x :=
  iteratedDerivWithin_congr h hx

theorem deriv_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) :
    deriv w₁ x = deriv w₂ x :=
  (eventuallyEq_of_eqOn_XS h hx).deriv_eq

theorem validityBox_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) {α : ℝ} (hv : ValidityBox S α w₂) : ValidityBox S α w₁ where
  alpha := hv.alpha
  A := by rw [shapeRhoSq_congr_XS hlo hhi h 0]; exact hv.A
  W1 := by rw [shapeRhoSq_congr_XS hlo hhi h 1]; exact hv.W1
  strip := fun x hx => by
    have hx' : x ∈ Icc (-XS) XS := Ioo_subset_Icc_self (strip_mem hlo hhi hx).2.2.1
    rw [h hx', wD1_congr_XS h hx', wD2_congr_XS h hx']
    exact hv.strip x hx

theorem e0Box_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) {α : ℝ} (hb : E0Box α w₂) : E0Box α w₁ :=
  ⟨hb.1, fun x hx => by
    have hx' : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
    rw [h hx']; exact hb.2 x hx⟩

theorem jetBox16_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) (hb : JetBox16 w₂) : JetBox16 w₁ := fun x hx => by
  have hx' : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  rw [h (Ioo_subset_Icc_self hx'), deriv_congr_XS h hx']
  exact hb x hx

theorem eBox_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) {α : ℝ} (hb : EBox S α w₂) : EBox S α w₁ :=
  ⟨hb.1, fun x hx => by
    rw [h (Ioo_subset_Icc_self (Icc_xChi0_sub_Ioo_XS hlo hx))]; exact hb.2.1 x hx,
   fun x hx => by
    rw [h (Ioo_subset_Icc_self (strip_mem hlo hhi hx).2.2.1)]; exact hb.2.2 x hx⟩

/-- `wRHS1` at `x` depends only on the germ of `w` at `x`. -/
theorem wRHS1_congr_of_eventuallyEq {x : ℝ} (hw : w₁ =ᶠ[𝓝 x] w₂) (α a b β : ℝ) :
    wRHS1 S D α a b β w₁ x = wRHS1 S D α a b β w₂ x := by
  have hu : uOf D α w₁ =ᶠ[𝓝 x] uOf D α w₂ := hw.mono fun y hy => by simp only [uOf, hy]
  unfold wRHS1 LAt NAt MAt
  rw [hw.eq_of_nhds, hw.deriv_eq, hw.iteratedDeriv_eq 2, hw.iteratedDeriv_eq 3, hw.iteratedDeriv_eq 4,
    hu.eq_of_nhds, hu.deriv_eq]

theorem wtTau_congr_XS (h : EqOn w₁ w₂ (Icc (-XS) XS)) {x : ℝ} (hx : x ∈ Ioo (-XS) XS) (α a b β : ℝ) :
    wtTau S D α a b β w₁ x = wtTau S D α a b β w₂ x := by
  simp only [wtTau]
  rw [wRHS1_congr_of_eventuallyEq (eventuallyEq_of_eqOn_XS h hx) α a b β]

theorem ipRho_wtTau_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) (α a b β : ℝ) (g : ℝ → ℝ) :
    ipRho S (wtTau S D α a b β w₁) g = ipRho S (wtTau S D α a b β w₂) g :=
  ipRho_congr_XS hlo hhi fun _ hx => wtTau_congr_XS h hx α a b β

theorem modEq_congr_XS (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) {α a b β : ℝ} (hm : ModEq S D α a b β w₂) : ModEq S D α a b β w₁ := by
  obtain ⟨h1, h2, h3⟩ := hm
  exact ⟨(ipRho_wtTau_congr_XS hlo hhi h α a b β _).trans h1,
    (ipRho_wtTau_congr_XS hlo hhi h α a b β _).trans h2, (ipRho_wtTau_congr_XS hlo hhi h α a b β _).trans h3⟩

/-- info: 'CWFlow.Hairclip.ModM.shapeRhoSq_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shapeRhoSq_congr_XS

/-- info: 'CWFlow.Hairclip.ModM.validityBox_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validityBox_congr_XS

/-- info: 'CWFlow.Hairclip.ModM.modEq_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modEq_congr_XS

end CWFlow.Hairclip.ModM
