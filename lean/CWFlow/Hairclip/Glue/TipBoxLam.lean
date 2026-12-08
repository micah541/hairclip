import CWFlow.Hairclip.Glue.TipBoxNum
import CWFlow.Hairclip.Glue.TipChartExt
import CWFlow.Hairclip.E02S.ProofsSups
import CWFlow.Hairclip.E02S.B1c16
import CWFlow.Hairclip.Glue.ChartReg

/-!
# M4 `TipBoxLam` of `SCOPE_TIP_BOX.md`: the first-cell boxes on `[0, 34.25]` from `Λ ≤ 2.5·10⁻¹⁵`

For a remainder `w` of the regularity class (`EIReg D B w`, `E02Tip w`) with `Λ(w) ≤ 2.5·10⁻¹⁵` and
`|α| ≤ 1.5·10⁻⁴`, given the Sobolev constants `NumEIW S eiC` (existing fixed-number predicate, `EIS/NumW.lean`) and
`SigmaTipBox S`:

* `tipNorms_of_Lam`: `A ≤ 5e-8`, `W₁ ≤ 9e-7`, `B ≤ 1.5812e-5`, `V₀ ≤ 1.7678e-7`, `V₁ ≤ 2.4e-6`, `V₂ ≤ 3.2275e-5`
  (`A² ≤ Λ`, `εB² ≤ Λ`, `μV₀² ≤ Λ`, `με_I V₂² ≤ Λ` from the definition of `Λ`; `W₁`, `V₁` by
  `EI.interp_statement_proof` + M1 `tipNum_W1_le`/`tipNum_V1_le`);
* `tipBox_of_Lam`: `ValidityBox`, `ModM.CoreBoxes` (`E0Box`, `JetBox16`, `d1core`, `EBox`) and the B1(c) rows on
  `[0, 34.25]` (`ir`, `d1` on `[16.25, 34.25]`, `w34`, `tip`, `d2a`), from `EI.derivedSups_statement_proof`
  (`SupHyp w (supsV eiC N)`), `E02S.regSups` (`RegSupHyp`, regions `[0,1] … [12,16.25]`) and the M1 numerals
  `tipNum_supsV`, `tipNum_regions`.
* congruence of `VSq`, `Λ` under `EqOn w₁ w₂ (Icc (-XS) XS)` (`VSq_congr_XS`, `Lam_congr_XS`: completes M3; the
  integrands agree on `[10.25, 60)`, the point `60` is null);
* `tipBox_handOff`: the same boxes for the hand-off remainder `wOf D α₁ u` (transported from the M2 representative
  `w̄`), and `b1c_τ₁_bsCanon_partial`: the `[0, 34.25]`-rows of `MemB1c` for `bsCanon` at `τ₁`.

Not covered here (need the `[34.25, 60]` chart comparison, M5, certificate `ArmCoreS`): `B1cBox.d1` on
`[34.25, 60]`, `B1cBox.w60`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P EIS E02S

/-! ### Congruence of `VSq` and `Λ` (completes M3) -/

theorem VSq_congr_XS {w₁ w₂ : ℝ → ℝ} (h : EqOn w₁ w₂ (Icc (-XS) XS)) (j : ℕ) : VSq w₁ j = VSq w₂ j := by
  unfold VSq
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num [xIR0, xOR1]) fun x hx => ?_
  have hx' : x ∈ Ioo (-XS) XS := by
    have a := hx.1; have b := hx.2
    simp only [xIR0, xOR1] at a b
    constructor <;> unfold XS <;> linarith
  have hv : vOf w₁ =ᶠ[𝓝 x] vOf w₂ := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    simp only [vOf, ModM.deriv_congr_XS h hy]
  show wW x * iteratedDeriv j (vOf w₁) x ^ 2 = wW x * iteratedDeriv j (vOf w₂) x ^ 2
  rw [hv.iteratedDeriv_eq j]

theorem Lam_congr_XS {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {w₁ w₂ : ℝ → ℝ}
    (h : EqOn w₁ w₂ (Icc (-XS) XS)) : Lam S w₁ = Lam S w₂ := by
  unfold Lam energyE energyEI
  rw [ModM.shapeRhoSq_congr_XS hlo hhi h 0, ModM.shapeRhoSq_congr_XS hlo hhi h 2, VSq_congr_XS h 0,
    VSq_congr_XS h 2]

/-! ### The norms at `Λ ≤ 2.5·10⁻¹⁵` -/

/-- **The hand-off norm bounds from `Λ ≤ 2.5·10⁻¹⁵`.** -/
theorem tipNorms_of_Lam {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : SigmaTipBox S) (hr : EIReg D B w) (hL : Lam S w ≤ 2.5e-15) :
    (normsOf S w).A ≤ 5e-8 ∧ (normsOf S w).W1 ≤ 9e-7 ∧ (normsOf S w).B ≤ 1.5812e-5 ∧
      (normsOf S w).V0 ≤ 1.7678e-7 ∧ (normsOf S w).V1 ≤ 2.4e-6 ∧ (normsOf S w).V2 ≤ 3.2275e-5 := by
  have hσ : S.sigmaTip ≤ 32 := by linarith [htip.2]
  have hA2 := shapeRhoSq_zero_le_Lam S hσ w
  have hB2 := epsE_mul_shapeRhoSq_two_le_Lam S hσ w
  have hE0 := energyE_nonneg S hσ w
  have hv0 := VSq_nonneg w 0
  have hv2 := VSq_nonneg w 2
  have hLam : Lam S w = energyE S w + muL * (VSq w 0 + epsI * VSq w 2) := rfl
  have hA : (normsOf S w).A ≤ 5e-8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, (hA2.trans hL).trans (by norm_num)⟩
  have hB : (normsOf S w).B ≤ 1.5812e-5 := by
    have h1 := hB2.trans hL
    rw [epsE_eq] at h1
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hL' := hL
  rw [hLam] at hL'
  unfold muL epsI at hL'
  have hV0 : (normsOf S w).V0 ≤ 1.7678e-7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hV2 : (normsOf S w).V2 ≤ 3.2275e-5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  obtain ⟨hW, -, hV, -⟩ := EI.interp_statement_proof S D B eiC w hN hr htip.1 htip.2
  have hA0 : 0 ≤ (normsOf S w).A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ (normsOf S w).B := Real.sqrt_nonneg _
  have hV00 : 0 ≤ (normsOf S w).V0 := Real.sqrt_nonneg _
  have hV20 : 0 ≤ (normsOf S w).V2 := Real.sqrt_nonneg _
  exact ⟨hA, tipNum_W1_le _ hA hB hA0 hB0 hW, hB, hV0, tipNum_V1_le _ hV0 hV2 hV00 hV20 hV, hV2⟩

/-! ### The boxes -/

theorem region_cover {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16.25) :
    ∃ r : Fin 6, (x ≤ 8 → r.val < 4) ∧ x ∈ Icc (regLo r) (regHi r) := by
  have a := hx.1; have b := hx.2
  rcases le_or_gt x 1 with h1 | h1
  · refine ⟨0, fun _ => by decide, ?_⟩
    simp [regLo, regHi]; constructor <;> linarith
  rcases le_or_gt x 2 with h2 | h2
  · refine ⟨1, fun _ => by decide, ?_⟩
    simp [regLo, regHi]; constructor <;> linarith
  rcases le_or_gt x 4 with h3 | h3
  · refine ⟨2, fun _ => by decide, ?_⟩
    simp [regLo, regHi]; constructor <;> linarith
  rcases le_or_gt x 8 with h4 | h4
  · refine ⟨3, fun _ => by decide, ?_⟩
    simp [regLo, regHi]; constructor <;> linarith
  rcases le_or_gt x 12 with h5 | h5
  · refine ⟨4, fun h => absurd h (by linarith), ?_⟩
    simp [regLo, regHi]; constructor <;> linarith
  · refine ⟨5, fun h => absurd h (by linarith), ?_⟩
    simp [regLo, regHi]; constructor <;> linarith

theorem jet_of_region {w : ℝ → ℝ} {R : E02Sup} (hR : RegSupHyp w R) (r : Fin 6) {x : ℝ}
    (hx : x ∈ Icc (regLo r) (regHi r)) : |w x| ≤ R.rs r 0 ∧ |deriv w x| ≤ R.rs r 1 :=
  ⟨by simpa using hR.rs r 0 x hx, by simpa using hR.rs r 1 x hx⟩

/-- **The first-cell boxes on `[0, 34.25]` from `Λ ≤ 2.5·10⁻¹⁵`** (crude Sobolev route, valid at `τ₁` only, see
`SCOPE_TIP_BOX.md` §2.2(a)). Conjuncts: `ValidityBox`, `CoreBoxes`, B1(c) `ir`, `d1` on `[16.25, 34.25]`, `w34`,
`tip`, `d2a`. -/
theorem tipBox_of_Lam {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ} {α : ℝ}
    (hN : NumEIW S eiC) (htip : SigmaTipBox S) (hr : EIReg D B w) (ht : E02Tip w)
    (hL : Lam S w ≤ 2.5e-15) (hα : |α| ≤ 1.5e-4) :
    ValidityBox S α w ∧ ModM.CoreBoxes S α w ∧
      (∀ x ∈ Icc (10.25 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |wD1 w x| ≤ 1e-3) ∧
      (∀ x ∈ Icc (16.25 : ℝ) 34.25, |wD1 w x| ≤ 0.02) ∧
      (∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ 0.02) ∧
      (∀ x ∈ Icc (0 : ℝ) 8, |w x| ≤ 1e-4 ∧ |wD1 w x| ≤ 1e-4) ∧
      ((∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |wD1 w x| ≤ 0.01) ∧ |α| ≤ 1e-3) := by
  obtain ⟨hlo, hhi⟩ := htip
  have hσ : S.sigmaTip ≤ 32 := by linarith
  obtain ⟨hA, hW, hB, hV0, hV1, hV2⟩ := tipNorms_of_Lam hN ⟨hlo, hhi⟩ hr hL
  set N := normsOf S w with hNdef
  have hA0 : 0 ≤ N.A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ N.W1 := Real.sqrt_nonneg _
  have hB0 : 0 ≤ N.B := Real.sqrt_nonneg _
  have hV00 : 0 ≤ N.V0 := Real.sqrt_nonneg _
  have hV10 : 0 ≤ N.V1 := Real.sqrt_nonneg _
  have hV20 : 0 ≤ N.V2 := Real.sqrt_nonneg _
  have hsup := EI.derivedSups_statement_proof S D B eiC w hN hr hlo hhi
  have hreg := E02S.regSups S D B w hlo hhi hN hr ht
  obtain ⟨nS0r, nS1r, nsI1, nsI2, -, nS0s, nSall⟩ :=
    tipNum_supsV N hA0 hA hW0 hW hB0 hB hV00 hV0 hV10 hV1 hV20 hV2
  obtain ⟨rAll, rTip, -⟩ := tipNum_regions N hA0 hA hW0 hW hB0 hB
  -- pointwise facts
  have hI1 : ∀ x ∈ Icc (16.25 : ℝ) 34.25, x ∈ Icc xIR1 34.25 := fun x hx => by
    simp only [xIR1]; exact ⟨by linarith [hx.1], hx.2⟩
  have w34 : ∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ 6.1e-4 := fun x hx => (hsup.Sall34 x hx).trans nSall
  have d1 : ∀ x ∈ Icc (16.25 : ℝ) 34.25, |deriv w x| ≤ 1.44e-3 := fun x hx => by
    rw [← vOf_Z1 w ⟨hx.1, by linarith [hx.2]⟩]; exact (hsup.sI1r x (hI1 x hx)).trans nsI1
  have wD1e : ∀ x ∈ Icc (0 : ℝ) 34.25, wD1 w x = deriv w x := fun x hx => E02S.wD1_eq_deriv hx
  have jet16 : JetBox16 w := fun x hx => by
    obtain ⟨r, -, hxr⟩ := region_cover hx
    obtain ⟨j0, j1⟩ := jet_of_region hreg r hxr
    exact ⟨j0.trans ((rAll r 0 (by decide)).trans (by norm_num)),
      j1.trans ((rAll r 1 (by decide)).trans (by norm_num))⟩
  have tip : ∀ x ∈ Icc (0 : ℝ) 8, |w x| ≤ 1e-4 ∧ |wD1 w x| ≤ 1e-4 := fun x hx => by
    obtain ⟨r, hr8, hxr⟩ := region_cover ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨j0, j1⟩ := jet_of_region hreg r hxr
    rw [wD1e x ⟨hx.1, by linarith [hx.2]⟩]
    exact ⟨j0.trans ((rTip r 0 (hr8 hx.2) (by decide)).trans (by norm_num)),
      j1.trans ((rTip r 1 (hr8 hx.2) (by decide)).trans (by norm_num))⟩
  have hxc0 : S.xChi0 ≤ 34.25 := by unfold Shrinker.xChi0; linarith
  have hxc0' : 16.25 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have valid : ValidityBox S α w :=
    { alpha := by linarith
      A := (shapeRhoSq_zero_le_Lam S hσ w).trans (hL.trans (by norm_num))
      W1 := by
        have h0 : 0 ≤ shapeRhoSq S w 1 := normRhoSq_nonneg S hσ _
        have e : shapeRhoSq S w 1 = N.W1 ^ 2 := (Real.sq_sqrt h0).symm
        rw [e]; nlinarith
      strip := fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := ModM.strip_mem hlo hhi hx
        obtain ⟨j1, j2, -⟩ := ModM.strip_jets (w := w) h2
        refine ⟨(hsup.S0s x h1).trans (nS0s.trans (by norm_num)), ?_, ?_⟩
        · rw [wD1e x h4, ← j1]; exact (hsup.sI1r x h1).trans (nsI1.trans (by norm_num))
        · unfold wD2; rw [ModM.iteratedDerivWithin_Icc_int 2 h3, ← j2]
          exact (hsup.sI2r x h1).trans (nsI2.trans (by norm_num)) }
  refine ⟨valid, ⟨⟨by linarith, fun x hx => (w34 x hx).trans (by norm_num)⟩, jet16,
    fun x hx => (d1 x ⟨hx.1, hx.2.trans hxc0⟩).trans (by norm_num),
    ⟨by linarith, fun x hx => (w34 x ⟨hx.1, hx.2.trans hxc0⟩).trans (by norm_num),
      fun x hx => (w34 x (ModM.strip_mem hlo hhi hx).2.2.2).trans (by norm_num)⟩⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => (w34 x hx).trans (by norm_num), tip,
    ⟨fun x hx => ?_, by linarith⟩⟩
  · have hx' : x ∈ Icc xIR0 xIR1 := by simp only [xIR0, xIR1]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [wD1e x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact ⟨(hsup.S0r x hx').trans (nS0r.trans (by norm_num)), (hsup.S1r x hx').trans (nS1r.trans (by norm_num))⟩
  · rw [wD1e x ⟨by linarith [hx.1], hx.2⟩]; exact (d1 x hx).trans (by norm_num)
  · rw [wD1e x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact ⟨(hsup.S0s x (hI1 x ⟨hx.1, by linarith [hx.2]⟩)).trans (nS0s.trans (by norm_num)),
      (d1 x ⟨hx.1, by linarith [hx.2]⟩).trans (by norm_num)⟩

/-- The conclusion of `tipBox_of_Lam` as one proposition (an abbreviation of the conclusion, not a hypothesis). -/
def TipBoxes (S : Shrinker) (α : ℝ) (w : ℝ → ℝ) : Prop :=
  ValidityBox S α w ∧ ModM.CoreBoxes S α w ∧
    (∀ x ∈ Icc (10.25 : ℝ) 16.25, |w x| ≤ 1e-3 ∧ |wD1 w x| ≤ 1e-3) ∧
    (∀ x ∈ Icc (16.25 : ℝ) 34.25, |wD1 w x| ≤ 0.02) ∧
    (∀ x ∈ Icc (0 : ℝ) 34.25, |w x| ≤ 0.02) ∧
    (∀ x ∈ Icc (0 : ℝ) 8, |w x| ≤ 1e-4 ∧ |wD1 w x| ≤ 1e-4) ∧
    ((∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |wD1 w x| ≤ 0.01) ∧ |α| ≤ 1e-3)

theorem TipBoxes.congr_XS {S : Shrinker} {α : ℝ} {w₁ w₂ : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (h : EqOn w₁ w₂ (Icc (-XS) XS)) (hb : TipBoxes S α w₂) : TipBoxes S α w₁ := by
  obtain ⟨hV, hC, ir, d1, w34, tip, ⟨d2a, hα⟩⟩ := hb
  have hI : ∀ x : ℝ, 0 ≤ x → x ≤ 34.25 → x ∈ Icc (-XS) XS := fun x a b =>
    ⟨by unfold XS; linarith, by unfold XS; linarith⟩
  refine ⟨ModM.validityBox_congr_XS hlo hhi h hV, ModM.CoreBoxes.congr_XS hlo hhi h hC, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ⟨fun x hx => ?_, hα⟩⟩
  · have hx' := hI x (by linarith [hx.1]) (by linarith [hx.2])
    rw [h hx', ModM.wD1_congr_XS h hx']; exact ir x hx
  · have hx' := hI x (by linarith [hx.1]) hx.2
    rw [ModM.wD1_congr_XS h hx']; exact d1 x hx
  · rw [h (hI x hx.1 hx.2)]; exact w34 x hx
  · have hx' := hI x hx.1 (by linarith [hx.2])
    rw [h hx', ModM.wD1_congr_XS h hx']; exact tip x hx
  · have hx' := hI x (by linarith [hx.1]) (by linarith [hx.2])
    rw [h hx', ModM.wD1_congr_XS h hx']; exact d2a x hx

/-- **M4 at the hand-off**: the boxes on `[0, 34.25]` for the hand-off remainder `wOf D α₁ u`. Premises: flow
`IsCDF`, `SymAbout`; `HandOffWith` (`h1_Lam'`, `h1_alpha`, GS°), `t₁ ∈ I`; fixed numbers `NumEIW S eiC`,
`SigmaTipBox S`. -/
theorem tipBox_handOff (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {Q : P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D.toSlowData γ θtip (toFP Q) u θ h ϑ θend) (ht : Q.1 ∈ I) (hN : NumEIW S eiC)
    (htip : SigmaTipBox S) : TipBoxes S Q.2.2.2 (wOf D.toSlowData Q.2.2.2 u) := by
  obtain ⟨wb, hr, hT, -, hu⟩ := exists_regular_handOff S D hγ hsym H ht
  have hL : Lam S wb ≤ 2.5e-15 := by rw [Lam_congr_XS htip.1 htip.2 hu]; exact H.h1_Lam'
  have hα : |Q.2.2.2| ≤ 1.5e-4 := H.h1_alpha.trans (by norm_num [alpha1])
  exact TipBoxes.congr_XS htip.1 htip.2 hu.symm (tipBox_of_Lam hN htip hr hT hL hα)

/-- **The `[0, 34.25]` rows of `MemB1c` for `bsCanon` at `τ₁`** (all `B1cBox` fields except `d1` on
`[34.25, 60]` and `w60`), plus `CoreBoxes`. -/
theorem b1c_τ₁_bsCanon_partial (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hP : toFP (P τ₁) = P₁) (ht : P₁.t ∈ I)
    (hN : NumEIW S eiC) (htip : SigmaTipBox S) :
    TipBoxes S ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ₁)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ₁) := by
  have hI := handOffId_bsCanon (S := S) (D := D.toSlowData) (γ := γ) (θ₀ := θtip) (u := u) (θ := θ) (h := h)
    (ϑ := ϑ) (θend := θend) hP
  have e1 : (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ₁ = P₁.alpha := hI.alpha_eq
  have e2 : (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ₁ = wOf D.toSlowData P₁.alpha u := by
    unfold BSData.w
    rw [e1]
    congr 1
    funext x
    exact hI.2.1 x
  rw [e1, e2]
  subst hP
  exact tipBox_handOff S D hγ hsym H ht hN htip

/-- info: 'CWFlow.Hairclip.Glue.Lam_congr_XS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lam_congr_XS

/-- info: 'CWFlow.Hairclip.Glue.tipNorms_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipNorms_of_Lam

/-- info: 'CWFlow.Hairclip.Glue.tipBox_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipBox_of_Lam

/-- info: 'CWFlow.Hairclip.Glue.tipBox_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipBox_handOff

/-- info: 'CWFlow.Hairclip.Glue.b1c_τ₁_bsCanon_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b1c_τ₁_bsCanon_partial

end CWFlow.Hairclip.Glue
