import CWFlow.Hairclip.SAD1.NumD1Link
import CWFlow.Hairclip.Redux2.SliverFalse

/-!
# REDUX2: the repaired sliver premise
`NumSliver26` = `NumD1.NumSliver` with the shift bounded, `X0lo ≤ c ≤ 26`; `sliver_link26` has the conclusion of `NumD1.sliver_link`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.SA CWFlow.Hairclip.Step3.SA.D1 CWFlow.Hairclip.Step3.SA.D1.NumD1

structure NumSliver26 : Prop where
  /-- `F5/sliver_G/0`: G_0 = sup_{sigma in [14 - eR, 16.25 - X0lo]} |D^0(1/zeta) - delta_{0,0}|, D = y d/dx, zeta = S7((x-10.25)/6), any chart shift c >= X0lo = 2.2490776505 (f12_sliver_v38.sliver_G_dom, 64 v-cells; max with the pinned f12 G_needed)
  @cert file=s1spec/step3nl_v4c_d1export/out/d1_export.json key=fields/F5/sliver_G/0/raw raw=1.9538373523637306e-14 lit=1.9538373523638e-14 dir=up kind=c -/
  G0 : ∀ c : ℝ, X0lo ≤ c → c ≤ 26 → ∀ σ ∈ Icc (14 - eR) (16.25 - X0lo), |sDer 0 (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if 0 = 0 then 1 else 0)| ≤ 1.9538373523638e-14
  /-- `F5/sliver_G/1`: G_1 = sup_{sigma in [14 - eR, 16.25 - X0lo]} |D^1(1/zeta) - delta_{1,0}|, D = y d/dx, zeta = S7((x-10.25)/6), any chart shift c >= X0lo = 2.2490776505 (f12_sliver_v38.sliver_G_dom, 64 v-cells; max with the pinned f12 G_needed)
  @cert file=s1spec/step3nl_v4c_d1export/out/d1_export.json key=fields/F5/sliver_G/1/raw raw=1.1862371793418913e-09 lit=1.1862371793419e-9 dir=up kind=c -/
  G1 : ∀ c : ℝ, X0lo ≤ c → c ≤ 26 → ∀ σ ∈ Icc (14 - eR) (16.25 - X0lo), |sDer 1 (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if 1 = 0 then 1 else 0)| ≤ 1.1862371793419e-9
  /-- `F5/sliver_G/2`: G_2 = sup_{sigma in [14 - eR, 16.25 - X0lo]} |D^2(1/zeta) - delta_{2,0}|, D = y d/dx, zeta = S7((x-10.25)/6), any chart shift c >= X0lo = 2.2490776505 (f12_sliver_v38.sliver_G_dom, 64 v-cells; max with the pinned f12 G_needed)
  @cert file=s1spec/step3nl_v4c_d1export/out/d1_export.json key=fields/F5/sliver_G/2/raw raw=5.4012672378047415e-05 lit=5.4012672378048e-5 dir=up kind=c -/
  G2 : ∀ c : ℝ, X0lo ≤ c → c ≤ 26 → ∀ σ ∈ Icc (14 - eR) (16.25 - X0lo), |sDer 2 (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if 2 = 0 then 1 else 0)| ≤ 5.4012672378048e-5
  /-- `F5/sliver_G/3`: G_3 = sup_{sigma in [14 - eR, 16.25 - X0lo]} |D^3(1/zeta) - delta_{3,0}|, D = y d/dx, zeta = S7((x-10.25)/6), any chart shift c >= X0lo = 2.2490776505 (f12_sliver_v38.sliver_G_dom, 64 v-cells; max with the pinned f12 G_needed)
  @cert file=s1spec/step3nl_v4c_d1export/out/d1_export.json key=fields/F5/sliver_G/3/raw raw=1.639413430420633 lit=1.6394134304207e0 dir=up kind=c -/
  G3 : ∀ c : ℝ, X0lo ≤ c → c ≤ 26 → ∀ σ ∈ Icc (14 - eR) (16.25 - X0lo), |sDer 3 (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if 3 = 0 then 1 else 0)| ≤ 1.6394134304207e0

theorem sliver_link26 (h : NumSliver26) {c : ℝ} (hc0 : X0lo ≤ c) (hc1 : c ≤ 26) :
    ∀ i : ℕ, i ≤ 3 → ∀ σ ∈ Icc (14 - eR) (28 + ws19),
      |sDer i (fun σ' => (Step3.zeta (σ' + c))⁻¹) (Real.log σ) - (if i = 0 then 1 else 0)| ≤ Glit i := by
  intro i hi σ hσ
  have heR : eR ≤ 1 := by norm_num [eR]
  have hws : ws19 ≤ 1 := by norm_num [ws19]
  have hX : (2 : ℝ) ≤ X0lo := by norm_num [X0lo]
  by_cases hs : σ ≤ 16.25 - X0lo
  · have hm : σ ∈ Icc (14 - eR) (16.25 - X0lo) := ⟨hσ.1, hs⟩
    interval_cases i
    · simpa [Glit] using h.G0 c hc0 hc1 σ hm
    · simpa [Glit] using h.G1 c hc0 hc1 σ hm
    · simpa [Glit] using h.G2 c hc0 hc1 σ hm
    · simpa [Glit] using h.G3 c hc0 hc1 σ hm
  · replace hs := not_le.mp hs
    have hσ0 : 0 < σ := by linarith [hσ.1]
    rw [sDer_one_of_far i hσ0 (by linarith) (by linarith [hσ.2]), sub_self, abs_zero]
    interval_cases i <;> norm_num [Glit]

/-- The committed premise structure of `Cert3` (`hND1`) is therefore unsatisfiable. -/
theorem not_numD1 : ¬ NumD1.NumD1 := fun h => not_numSliver h.sliver

/-- info: 'CWFlow.Hairclip.Redux2.sliver_link26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sliver_link26
/-- info: 'CWFlow.Hairclip.Redux2.not_numD1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_numD1
end CWFlow.Hairclip.Redux2
