import CWFlow.Hairclip.HJW.Phi
import CWFlow.Hairclip.Cells.Table
import CWFlow.Hairclip.SA.Consts

/-!
# HJW (3/5): the numbers of the H-J-W route (option U, Lean-shaped)

`HJW_REPORT.md` item 8 (route `U_L1`); re-checked in exact rationals from the Lean sources by
`writeup/lean_wp/TAKEOVER/HJW_L/tools/lean_arith.py` (constants room ×1.3115, slopes room 1.6·10⁻⁵ … 2.2·10⁻⁵).

* `PhiL_aU_le`, `PhiL_aT_le`: the closed form `Φ` of `HJW/Phi.lean` at the two cell `α`'s is below the exported
  literals (`norm_num`; exact ratios `1 − 4.1·10⁻¹¹`, `1 − 1.6·10⁻¹⁰`).
* The `A15` table facts the time integration needs (kernel `decide` on the table's rationals): every march cell top
  `hi ≤ L_U`, `N + 2C′ ≤ L_U`, every `au ≤ α_U`, `κ²N ≤ a*²` (the HJW anchor `a*` = the table's `a*`),
  `N + 2C′ ≤ L_T` (anchor top), `Σ D_k = τ_M`.
* `XcH`, `XsH`: the window constants `θ∫NEGV ≤ X_c + X_s T` with
  `X_c = L_U/2 + τ_M(max(r₁ᵁ,0)L_U + Φ_U) + c_T N/ρ + 2C′/2`, `c_T = κ²Φ_T/a*²`, `X_s = c_T L_F + F₀`;
  `hjw_num`: `X/(θ n_m)` below `J_m(1 + κ_J)` and `s_m` (`m = 0, 2, 4`), and the `V₁` combination
  `C_{1W} I₀ + (λI₀ + I₂/λ)/2` (`λ = 202448/363003`) below `J₁(1 + κ_J)`, `s₁`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJW

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells

/-- `Φ(α_U)`, outward (10 digits up) of the exact value at `max(decimal, double, Lean literal)`.
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=optionU.Phi raw=8.399862487652332e-17 lit=8.399862488e-17 dir=up kind=c -/
def PhiU : ℝ := 8.399862488e-17

/-- `Φ(a*)`, outward (10 digits up).
@cert file=s1spec/step3nl_v4c_hjw/out/hjw_export.json key=tail.Phi_star raw=2.3985830356060885e-18 lit=2.398583036e-18 dir=up kind=c -/
def PhiT : ℝ := 2.398583036e-18

/-- **`Φ(α_U) ≤ Φ_U`** (the Lean closed form at the Lean literal `α_U`). -/
theorem PhiL_aU_le : PhiL (aU : ℝ) ≤ PhiU := by
  norm_num [PhiL, lA, lB, lD, lV0, lV2, lV4, cA, cD, cV1, cV0, cG2, gV0, fn, Fn, FnW, FnWd, FE2, np3, ABc, BTc,
    nA, nB, nD, nV0, nV2, nV4, k1, k2, k3, deltaH, thetaH, epsQ, muQ, epsIQ, aU, eiC, e02C, PhiU]

/-- **`Φ(a*) ≤ Φ_T`**. -/
theorem PhiL_aT_le : PhiL (aT : ℝ) ≤ PhiT := by
  norm_num [PhiL, lA, lB, lD, lV0, lV2, lV4, cA, cD, cV1, cV0, cG2, gV0, fn, Fn, FnW, FnWd, FE2, np3, ABc, BTc,
    nA, nB, nD, nV0, nV2, nV4, k1, k2, k3, deltaH, thetaH, epsQ, muQ, epsIQ, aT, eiC, e02C, PhiT]

/-! ### Table facts (`A15`) -/

theorem A15_hi_le_LU : ∀ s ∈ A15.table.steps, (s.cell.hi : ℝ) ≤ (LU : ℝ) := by
  have h : A15.table.steps.all (fun s => decide (s.cell.hi ≤ LU)) = true := by decide +kernel
  intro s hs
  have := List.all_eq_true.1 h s hs
  rw [decide_eq_true_eq] at this
  exact_mod_cast this

theorem A15_au_le_aU : ∀ s ∈ A15.table.steps, (s.au : ℝ) ≤ (aU : ℝ) := by
  have h : A15.table.steps.all (fun s => decide (s.au ≤ aU)) = true := by decide +kernel
  intro s hs
  have := List.all_eq_true.1 h s hs
  rw [decide_eq_true_eq] at this
  exact_mod_cast this

theorem A15_D_nonneg : ∀ s ∈ A15.table.steps, (0 : ℝ) ≤ (s.D : ℝ) := by
  have h : A15.table.steps.all (fun s => decide (0 ≤ s.D)) = true := by decide +kernel
  intro s hs
  have := List.all_eq_true.1 h s hs
  rw [decide_eq_true_eq] at this
  exact_mod_cast this

theorem A15_N_twoC_le_LU : (A15.table.tail.N : ℝ) + A15.table.twoC ≤ (LU : ℝ) := by
  have : A15.table.tail.N + A15.table.twoC ≤ LU := by decide +kernel
  exact_mod_cast this

theorem A15_N_twoC_le_LT : (A15.table.tail.N : ℝ) + A15.table.twoC ≤ (LT : ℝ) := by
  have : A15.table.tail.N + A15.table.twoC ≤ LT := by decide +kernel
  exact_mod_cast this

theorem A15_kappaN_le_aT : (A15.table.tail.kappa : ℝ) ^ 2 * A15.table.tail.N ≤ (aT : ℝ) ^ 2 := by
  have : A15.table.tail.kappa ^ 2 * A15.table.tail.N ≤ aT ^ 2 := by decide +kernel
  exact_mod_cast this

theorem A15_aT_le_aU : (aT : ℝ) ≤ (aU : ℝ) := by
  have : aT ≤ aU := by decide +kernel
  exact_mod_cast this

/-- `τ_M = Σ D_k` (the march length, exact). -/
def tauM : ℝ := 5.4813169402823865572482731067793793044984340667724609375

theorem A15_sumD : (A15.table.steps.map fun s => (s.D : ℝ)).sum = tauM := by
  have h : (A15.table.steps.map fun s => s.D).sum = 5.4813169402823865572482731067793793044984340667724609375 := by
    decide +kernel
  have e : (A15.table.steps.map fun s => (s.D : ℝ)) = (A15.table.steps.map fun s => s.D).map (fun q : ℚ => (q : ℝ)) := by
    rw [List.map_map]; rfl
  rw [e, ← Rat.cast_list_sum, h, tauM]
  norm_num

/-! ### The literal values of the `A15` tail data as reals -/

theorem A15_N_val : (A15.table.tail.N : ℝ) = 2.8075531294006589e-15 := by
  show ((2.8075531294006589e-15 : ℚ) : ℝ) = _; norm_num
theorem A15_rho_val : (A15.table.tail.rho : ℝ) = 2.67922474973354614758722e-3 := by
  show ((2.67922474973354614758722e-3 : ℚ) : ℝ) = _; norm_num
theorem A15_LF_val : (A15.table.tail.LF : ℝ) = 9.79531112594557606452761e-19 := by
  show ((9.79531112594557606452761e-19 : ℚ) : ℝ) = _; norm_num
theorem A15_kappa_val : (A15.table.tail.kappa : ℝ) = 6.95385251358487815108266e2 := by
  show ((6.95385251358487815108266e2 : ℚ) : ℝ) = _; norm_num
theorem A15_twoC_val : (A15.table.twoC : ℝ) = 5.304e-26 := by
  show ((5.304e-26 : ℚ) : ℝ) = _; norm_num
theorem A15_F0_val : (A15.table.F0 : ℝ) = (1 - 1 / 10 ^ 12) * (2 / 25 * (1.64e-20 + 3 / 100000 * 8e-20)) := by
  show (((1 - 1 / 10 ^ 12) * (muQ * (AEq.flux0 + epsIQ * AEq.flux2)) : ℚ) : ℝ) = _
  simp only [AEq.flux0, AEq.flux2, muQ, epsIQ]
  push_cast; norm_num

/-! ### The window constants -/

/-- March rate `C_M = max(r₁ᵁ, 0)L_U + Φ_U` (per unit `τ`). -/
def CM : ℝ := max (r1U : ℝ) 0 * (LU : ℝ) + PhiU
/-- Tail coefficient `c_T = κ²Φ_T/a*²` (`Φ(|α|) ≤ c_T ℓ` in the tail). -/
def cT : ℝ := (A15.table.tail.kappa : ℝ) ^ 2 * PhiT / (aT : ℝ) ^ 2
/-- **`X_c`**. -/
def XcH : ℝ := (LU : ℝ) / 2 + tauM * CM + cT * (A15.table.tail.N : ℝ) / (A15.table.tail.rho : ℝ)
  + (A15.table.twoC : ℝ) / 2
/-- **`X_s`**. -/
def XsH : ℝ := cT * (A15.table.tail.LF : ℝ) + (A15.table.F0 : ℝ)

/-- `n₀ = μ MU1`, `n₂ = μ(½ + ε_I MU2)`, `n₄ = μ ε_I/2`: `NEGV = n₀V₀² + n₂V₂² + n₄V₄²`. -/
def n0H : ℝ := (muQ : ℝ) * eiC.MU1
def n2H : ℝ := (muQ : ℝ) * (1 / 2 + (epsIQ : ℝ) * eiC.MU2)
def n4H : ℝ := (muQ : ℝ) * (epsIQ : ℝ) / 2

theorem NEGV_eq (N : EINorms) : NEGV N = n0H * N.V0 ^ 2 + n2H * N.V2 ^ 2 + n4H * N.V4 ^ 2 := by
  simp only [NEGV, n0H, n2H, n4H]; ring

/-- The AM–GM weight for `V₁` (`hjw_stage.py:240`). -/
def lamV : ℝ := 202448 / 363003

theorem cT_nonneg : 0 ≤ cT := by
  unfold cT PhiT; positivity

theorem CM_nonneg : 0 ≤ CM := by
  unfold CM PhiU
  have : (0 : ℝ) ≤ max (r1U : ℝ) 0 := le_max_right _ _
  have h2 : (0 : ℝ) ≤ (LU : ℝ) := by norm_num [LU]
  positivity

private theorem vals :
    XcH = (2.8180157518940013e-15 : ℝ) / 2 + 5.4813169402823865572482731067793793044984340667724609375 *
      (max (1.387143031e-2 : ℝ) 0 * 2.8180157518940013e-15 + 8.399862488e-17)
      + (6.95385251358487815108266e2 : ℝ) ^ 2 * 2.398583036e-18 / (3.6845925283608938e-5 : ℝ) ^ 2
        * 2.8075531294006589e-15 / 2.67922474973354614758722e-3 + 5.304e-26 / 2 ∧
    XsH = (6.95385251358487815108266e2 : ℝ) ^ 2 * 2.398583036e-18 / (3.6845925283608938e-5 : ℝ) ^ 2
        * 9.79531112594557606452761e-19 + (1 - 1 / 10 ^ 12) * (2 / 25 * (1.64e-20 + 3 / 100000 * 8e-20)) := by
  refine ⟨?_, ?_⟩
  · simp only [XcH, CM, cT, tauM, PhiU, PhiT, A15_N_val, A15_rho_val, A15_kappa_val, A15_twoC_val]
    norm_num [LU, r1U, aT]
  · simp only [XsH, cT, PhiT, A15_LF_val, A15_kappa_val, A15_F0_val]
    norm_num [aT]

/-- **The H-J-W numbers** (`m = 0, 2, 4`): `X_c ≤ θ n_m J_m(1 + κ_J)`, `X_s ≤ θ n_m s_m`. -/
theorem hjw_num024 :
    (XcH ≤ thetaH * n0H * (Step3.SA.J0 * (1 + Step3.SA.kappaJ)) ∧ XsH ≤ thetaH * n0H * Step3.SA.s0) ∧
    (XcH ≤ thetaH * n2H * (Step3.SA.J2 * (1 + Step3.SA.kappaJ)) ∧ XsH ≤ thetaH * n2H * Step3.SA.s2) ∧
    (XcH ≤ thetaH * n4H * (Step3.SA.J4 * (1 + Step3.SA.kappaJ)) ∧ XsH ≤ thetaH * n4H * Step3.SA.s4) := by
  obtain ⟨h1, h2⟩ := vals
  rw [h1, h2]
  norm_num [thetaH, n0H, n2H, n4H, Step3.SA.J0, Step3.SA.J2, Step3.SA.J4, Step3.SA.s0, Step3.SA.s2, Step3.SA.s4, Step3.SA.kappaJ, muQ, epsIQ, eiC]

/-- **The H-J-W numbers** (`m = 1`): `C_{1W} I₀ + (λI₀ + I₂/λ)/2 ≤ J₁(1 + κ_J)` at `I_m = X_c/(θ n_m)`, and the
same for `X_s` against `s₁`. -/
theorem hjw_num1 :
    Step3.SA.c1W * (XcH / (thetaH * n0H)) + (lamV * (XcH / (thetaH * n0H)) + XcH / (thetaH * n2H) / lamV) / 2
      ≤ Step3.SA.J1 * (1 + Step3.SA.kappaJ) ∧
    Step3.SA.c1W * (XsH / (thetaH * n0H)) + (lamV * (XsH / (thetaH * n0H)) + XsH / (thetaH * n2H) / lamV) / 2
      ≤ Step3.SA.s1 := by
  obtain ⟨h1, h2⟩ := vals
  rw [h1, h2]
  norm_num [thetaH, n0H, n2H, lamV, Step3.SA.J1, Step3.SA.s1, Step3.SA.kappaJ, Step3.SA.c1W, muQ, epsIQ, eiC]

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.HJW.PhiL_aU_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhiL_aU_le
/-- info: 'CWFlow.Hairclip.HJW.PhiL_aT_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhiL_aT_le
/-- info: 'CWFlow.Hairclip.HJW.A15_sumD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A15_sumD
/-- info: 'CWFlow.Hairclip.HJW.hjw_num024' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_num024
/-- info: 'CWFlow.Hairclip.HJW.hjw_num1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjw_num1
/-- info: 'CWFlow.Hairclip.HJW.A15_kappaN_le_aT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms A15_kappaN_le_aT

end CWFlow.Hairclip.HJW
