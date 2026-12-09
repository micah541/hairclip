import CWFlow.Hairclip.EI.SupsTier3
import CWFlow.Hairclip.Glue.TipBoxNum
import CWFlow.Hairclip.U1.Defs
import CWFlow.Hairclip.SA.Consts
import CWFlow.Hairclip.TipRay.RampBoxDefs
import CWFlow.Hairclip.TipRay.RampSupNum

/-!
# TipRay unit RB (`R_A5/DESIGN_A5.md` §3.4): the raw-double ramp box from `Λ ≤ peak²`

**`rampBox_of_Lam`**: for a remainder `w` of the `E_I` regularity class with `Λ(w) ≤ SA.peak²`, given the Sobolev
constants `NumEIW S eiC` and `SigmaTipBox S`, the ramp box `RampBox (w x) (w′ x) (w″ x)` (raw verifier doubles
`wR0, wR1, wR2`) holds on all of `x ∈ [16.249, 34.25]`, including the `x`-sliver `[16.249, 16.25)`.

Main-session decision: this is a *proof*; there is no `RampSupNum` premise and no `ζ`-premise `hζ`:
* the joint sup over shapes on the `Λ`-ellipse is bounded analytically in `RampSupNum.lean` (AM-GM tangent + Lagrange
  multiplier, exact rational witnesses; rooms `≈ 1.6·10⁻⁴`);
* `Λ = E + μE_I` gives both ellipses `A² + εB² ≤ peak²`, `μ(V₀² + ε_I V₂²) ≤ peak²` at once (`rb_ellipses`);
* the sups: `EI.derivedSups_statement_proof` (`SupHyp w (supsV eiC N)`), `EI.interp_statement_proof` (`W₁`, `V₁`);
  `K_ρ(16.25) ≤ 30300` (`Glue.tipNum_KR16_le`);
* the sliver: `|w|`, `|w′|` from the IR `ρ`-sups `S0r`, `S1r` (they cover `[10.25, 16.25]`); `|w″|` from
  `v′ = ζ′w′ + ζw″` with the `W`-Sobolev bound for `v′` *at the sliver point* (`W_sob_at`: the lemma behind `sI2r`
  holds wherever `1 ≤ K_W W(x)`, which on `[10.25, 16.25]` follows from `W` decreasing, `psi_eq_log`), and the explicit
  cutoff facts `1 − 10⁻¹² ≤ ζ ≤ 1`, `|ζ′| ≤ 10⁻⁹` on `[16.249, 34.25]` (`zeta_ramp_bounds`, from `smooth7`).
  The bound is `|w″| ≤ sI2` (never `sI2′`, DESIGN_A5 F-3).
Records `writeup/lean_wp/TAKEOVER/W2A/LOG_RB.md`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit CWFlow.Hairclip.EI

/-! ### The two ellipses -/

theorem rb_ellipses {S : Shrinker} (hσ : S.sigmaTip ≤ 32) {w : ℝ → ℝ} (hL : Lam S w ≤ SA.peak ^ 2) :
    (normsOf S w).A ^ 2 + 1 / 100000 * (normsOf S w).B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2 ∧
      2 / 25 * ((normsOf S w).V0 ^ 2 + 3 / 100000 * (normsOf S w).V2 ^ 2) ≤ (5.3085e-8 : ℝ) ^ 2 := by
  have eA : (normsOf S w).A ^ 2 = shapeRhoSq S w 0 := Real.sq_sqrt (normRhoSq_nonneg S hσ _)
  have eB : (normsOf S w).B ^ 2 = shapeRhoSq S w 2 := Real.sq_sqrt (normRhoSq_nonneg S hσ _)
  have e0 : (normsOf S w).V0 ^ 2 = VSq w 0 := Real.sq_sqrt (VSq_nonneg w 0)
  have e2 : (normsOf S w).V2 ^ 2 = VSq w 2 := Real.sq_sqrt (VSq_nonneg w 2)
  have hE := energyE_nonneg S hσ w
  have hEI := energyEI_nonneg w
  have hLam : Lam S w = (shapeRhoSq S w 0 + 1 / 100000 * shapeRhoSq S w 2) +
      2 / 25 * (VSq w 0 + 3 / 100000 * VSq w 2) := by
    simp only [Lam, energyE, energyEI, epsE, epsI, muL]
  have hp : SA.peak = 5.3085e-8 := rfl
  rw [eA, eB, e0, e2]
  rw [hLam, hp] at hL
  have h1 : 0 ≤ shapeRhoSq S w 0 + 1 / 100000 * shapeRhoSq S w 2 := by
    simpa [energyE, epsE] using hE
  have h2 : 0 ≤ VSq w 0 + 3 / 100000 * VSq w 2 := by simpa [energyEI, epsI] using hEI
  constructor <;> nlinarith

/-! ### `W`-Sobolev at a point where `1 ≤ K_W W(x)` -/

section sob

variable {D : SlowData} {B : Finset ℝ} {C : EIC} {w : ℝ → ℝ} (S : Shrinker)

/-- `EI.W_sob` at any `x ∈ [10.25, 60]` with `1 ≤ K_W W(x)` (same proof). -/
theorem W_sob_at (hN : NumEIW S C) (h : EIReg D B w) {j : ℕ} (hj : j < 3) {x : ℝ} (hx' : x ∈ Icc xIR0 xOR1)
    (hK : 1 ≤ C.KW * wW x) :
    |iteratedDeriv j (vOf w) x|
      ≤ √(wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w))
          * (C.KW * (C.PSI1W * wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w))
            + 2 * wl2 wW xIR0 xOR1 (iteratedDeriv (j + 1) (vOf w))))) := by
  have hv := reg_jet4_v h
  have hΨ : 0 ≤ C.PSI1W := (dpsi_nonneg (by norm_num [xIR0])).trans (hN.PSI1W xIR0 ⟨le_rfl, by norm_num [xIR0, xOR1]⟩)
  have hW1 := WJet2.toWJet1 (wJet4_wW xIR0 xOR1).toWJet2
  have hb : |iteratedDeriv j (vOf w) x|
      ≤ √(C.KW * (C.PSI1W * wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w)) ^ 2
        + 2 * (wl2 wW xIR0 xOR1 (iteratedDeriv j (vOf w)) * wl2 wW xIR0 xOR1 (iteratedDeriv (j + 1) (vOf w))))) := by
    interval_cases j
    · exact abs_le_right_K hW1 hv.c0 hv.c1 hv.d0 (v_jet_zero_right h (by norm_num)) hΨ hN.PSI1W hx' hK
    · exact abs_le_right_K hW1 hv.c1 hv.c2 hv.d1 (v_jet_zero_right h (by norm_num)) hΨ hN.PSI1W hx' hK
    · exact abs_le_right_K hW1 hv.c2 hv.c3 hv.d2 (v_jet_zero_right h (by norm_num)) hΨ hN.PSI1W hx' hK
  refine hb.trans (le_of_eq ?_)
  congr 1; ring

/-- `1 ≤ K_W W(x)` on `[10.25, 34.25]`: from `NumEIW.KW` on `[16.25, 34.25]`, and on `[10.25, 16.25]` because `W` is
decreasing there (`W = (1 + x²)⁻²`, `psi_eq_log`). -/
theorem one_le_KW_wW (hN : NumEIW S C) {x : ℝ} (hx : x ∈ Icc xIR0 34.25) : 1 ≤ C.KW * wW x := by
  rcases le_total x xIR1 with h1 | h1
  · have hK := hN.KW xIR1 ⟨le_rfl, by norm_num [xIR1]⟩
    have h0 : 0 ≤ x := by unfold xIR0 at hx; linarith [hx.1]
    have hps : psi x ≤ psi xIR1 := by
      rw [psi_eq_log h0 (by unfold xIR1 at h1; linarith), psi_eq_log (by norm_num [xIR1]) (by norm_num [xIR1])]
      have : 1 + x ^ 2 ≤ 1 + xIR1 ^ 2 := by nlinarith [show (0 : ℝ) ≤ xIR1 by norm_num [xIR1]]
      have := Real.log_le_log (by positivity) this
      linarith
    have hW : wW xIR1 ≤ wW x := by unfold wW; exact Real.exp_le_exp.mpr (by linarith)
    have hinv : (wW x)⁻¹ ≤ (wW xIR1)⁻¹ := inv_anti₀ (wW_pos _) hW
    exact one_le_of_inv_le (wW_pos x) (hinv.trans hK)
  · exact one_le_of_inv_le (wW_pos x) (hN.KW x ⟨h1, hx.2⟩)

end sob

/-! ### The cutoff on `[16.249, 34.25]` -/

theorem zeta_ramp_bounds {x : ℝ} (hx : x ∈ Icc (16.249 : ℝ) 34.25) :
    1 - 1e-12 ≤ zeta x ∧ zeta x ≤ 1 ∧ |zj 1 x| ≤ 1e-9 := by
  obtain ⟨h1, h2⟩ := hx
  set t := (x - xIR0) / 6 with ht
  have ht0 : 1 - 1 / 6000 ≤ t := by rw [ht]; unfold xIR0; linarith
  have e2 : smooth7 ((xOR1 - x) / 3) = 1 := smooth7_of_one_le (by unfold xOR1; linarith)
  have e3 : sm1 ((xOR1 - x) / 3) = 0 := sm1_of_one_le (by unfold xOR1; linarith)
  have hz : zeta x = smooth7 t := by unfold zeta; rw [e2, mul_one]
  have hd : zj 1 x = sm1 t / 6 := by
    show iteratedDeriv 1 zeta x = _
    rw [iteratedDeriv_one, (hasDerivAt_zeta x).deriv, e2, e3]; ring
  refine ⟨?_, by rw [hz]; exact smooth7_le_one t, ?_⟩
  · rw [hz]
    rcases le_total 1 t with h | h
    · rw [smooth7_of_one_le h]; norm_num
    · rw [smooth7_of_mem ⟨by linarith, h⟩]
      set s := 1 - t with hs
      have hs0 : 0 ≤ s := by rw [hs]; linarith
      have hs1 : s ≤ 1 / 6000 := by rw [hs]; linarith
      have e : smooth7Poly t = 1 - smooth7Poly s := by
        have := smooth7Poly_symm s
        rw [show 1 - s = t by rw [hs]; ring] at this
        exact this
      rw [e]
      have hp : smooth7Poly s ≤ 1e-12 := by
        unfold smooth7Poly
        have h4 : s ^ 4 ≤ (1 / 6000) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
        have hq : 35 - 84 * s + 70 * s ^ 2 - 20 * s ^ 3 ≤ 36 := by nlinarith
        have hq0 : 0 ≤ 35 - 84 * s + 70 * s ^ 2 - 20 * s ^ 3 := by nlinarith
        have := mul_le_mul h4 hq hq0 (by positivity)
        have h46 : (1 / 6000 : ℝ) ^ 4 * 36 ≤ 1e-12 := by norm_num
        linarith
      linarith
  · rw [hd]
    rcases le_total 1 t with h | h
    · rw [sm1_of_one_le h]; norm_num
    · have hc : LemmaO.clamp01 t = t := by
        unfold LemmaO.clamp01; rw [min_eq_left h, max_eq_right (by linarith)]
      have es : sm1 t = 140 * t ^ 3 * (1 - t) ^ 3 := by
        unfold sm1; rw [hc]; unfold s7p1; ring
      rw [es]
      set s := 1 - t with hs
      have hs0 : 0 ≤ s := by rw [hs]; linarith
      have hs1 : s ≤ 1 / 6000 := by rw [hs]; linarith
      have ht1 : t ≤ 1 := h
      have ht0' : 0 ≤ t := by linarith
      have h3 : s ^ 3 ≤ (1 / 6000) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
      have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0' ht1
      have hnn : 0 ≤ 140 * t ^ 3 * s ^ 3 / 6 := by positivity
      rw [abs_of_nonneg hnn]
      have := mul_le_mul ht3 h3 (by positivity) zero_le_one
      have h' : (1 : ℝ) * (1 / 6000) ^ 3 * 140 / 6 ≤ 1e-9 := by norm_num
      nlinarith

/-! ### The numeric bounds of the derived sups at the peak -/

section nums

variable {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {w : ℝ → ℝ}

theorem rb_sups (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w) (hL : Lam S w ≤ SA.peak ^ 2) :
    max (sset0 eiC (normsOf S w) eiC.K12) (sset0 eiC (normsOf S w) KR16) ≤ 1e-4 ∧
    max (sset1 eiC (normsOf S w) eiC.K12) (sset1 eiC (normsOf S w) KR16) ≤ 1e-3 ∧
    sI1V eiC (normsOf S w) ≤ 1.16045e-3 ∧ sI2V eiC (normsOf S w) ≤ 1.5458e-2 ∧
    S0sV eiC (normsOf S w) ≤ 1e-4 + 3139.22 * 1.8769e-7 := by
  obtain ⟨hlo, hhi⟩ := htip
  have hσ : S.sigmaTip ≤ 32 := by linarith
  obtain ⟨hE1, hE2⟩ := rb_ellipses hσ hL
  set N := normsOf S w with hNdef
  have hA0 : 0 ≤ N.A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ N.W1 := Real.sqrt_nonneg _
  have hB0 : 0 ≤ N.B := Real.sqrt_nonneg _
  have hV00 : 0 ≤ N.V0 := Real.sqrt_nonneg _
  have hV10 : 0 ≤ N.V1 := Real.sqrt_nonneg _
  have hV20 : 0 ≤ N.V2 := Real.sqrt_nonneg _
  obtain ⟨hW, -, hV, -⟩ := EI.interp_statement_proof S D Bk eiC w hN hr hlo hhi
  have hc1 : eiC.c1 = 0.5804000000000001 := rfl
  have hC1W : eiC.C1W = 0.8477000000000001 := rfl
  have hPHX : eiC.PHX = 1.0830000000000002 := rfl
  have hKW : eiC.KW = 2323000.0000000005 := rfl
  have hPSI : eiC.PSI1W = 1.3050000000000002 := rfl
  have hK12 : eiC.K12 = 992.4000000000001 := rfl
  have hWI : N.W1 ^ 2 ≤ N.A * N.B + 0.5804000000000001 * N.A ^ 2 := by
    have hq : 0 ≤ N.A * (N.B + eiC.c1 * N.A) := by rw [hc1]; positivity
    have := pow_le_pow_left₀ hW0 hW 2
    rw [Real.sq_sqrt hq, hc1] at this
    linarith
  have hVI : N.V1 ^ 2 ≤ N.V0 * N.V2 + 0.8477000000000001 * N.V0 ^ 2 := by
    have hq : 0 ≤ N.V0 * (N.V2 + eiC.C1W * N.V0) := by rw [hC1W]; positivity
    have := pow_le_pow_left₀ hV10 hV 2
    rw [Real.sq_sqrt hq, hC1W] at this
    linarith
  have hKR := Glue.tipNum_KR16_le
  have hKR0 := Glue.tipNum_KR16_nonneg
  have s0 : ∀ K : ℝ, 0 ≤ K → K ≤ 30300 → sset0 eiC N K ≤ 1e-4 := fun K h0 h1 => by
    unfold sset0; rw [hPHX]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sset0_num hA0 hW0 h0 h1 hWI hE1⟩
  have s1 : ∀ K : ℝ, 0 ≤ K → K ≤ 30300 → sset1 eiC N K ≤ 1e-3 := fun K h0 h1 => by
    unfold sset1; rw [hPHX]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sset1_num hA0 hW0 hB0 h0 h1 hWI hE1⟩
  refine ⟨max_le (s0 _ (by rw [hK12]; norm_num) (by rw [hK12]; norm_num)) (s0 _ hKR0 hKR),
    max_le (s1 _ (by rw [hK12]; norm_num) (by rw [hK12]; norm_num)) (s1 _ hKR0 hKR), ?_, ?_, ?_⟩
  · unfold sI1V; rw [hKW, hPSI]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sI1_num hV00 hV10 hVI hE2⟩
  · unfold sI2V; rw [hKW, hPSI]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sI2_num hV00 hV10 hV20 hVI hE2⟩
  · unfold S0sV
    have h0 := s0 _ hKR0 hKR
    have hsq : √(min eiC.PHI34 eiC.PHI34_c4) ≤ 3139.22 := by
      have hP : eiC.PHI34 = 9854657.569177369 := rfl
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, (min_le_left _ _).trans ?_⟩
      rw [hP]; norm_num
    have hv := V0_num hV00 hV20 hE2
    have := mul_le_mul hsq hv hV00 (by norm_num)
    linarith

end nums

/-! ### The ramp box -/

/-- **The raw-double boxes on `x ∈ [16.249, 34.25]` from `Λ ≤ peak²`** (unit RB). -/
theorem rampBox_of_Lam {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w) (hL : Lam S w ≤ SA.peak ^ 2) :
    ∀ x ∈ Icc (16.249 : ℝ) 34.25, RampBox (w x) (deriv w x) (iteratedDeriv 2 w x) := by
  intro x hx
  have hsup := EI.derivedSups_statement_proof S D Bk eiC w hN hr htip.1 htip.2
  obtain ⟨n0, n1, nI1, nI2, nS0s⟩ := rb_sups hN htip hr hL
  have hxR : x ∈ Icc xIR0 xOR1 := ⟨by unfold xIR0; linarith [hx.1], by unfold xOR1; linarith [hx.2]⟩
  -- `|w|` and `|w′|`
  have hw01 : |w x| ≤ wR0 ∧ |deriv w x| ≤ wR1 := by
    rcases le_total x xIR1 with h | h
    · have hI : x ∈ Icc xIR0 xIR1 := ⟨hxR.1, h⟩
      exact ⟨(hsup.S0r x hI).trans (n0.trans (by norm_num [wR0])),
        (hsup.S1r x hI).trans (n1.trans (by norm_num [wR1]))⟩
    · have hZ : x ∈ Icc xIR1 34.25 := ⟨h, hx.2⟩
      refine ⟨(hsup.S0s x hZ).trans (nS0s.trans (by norm_num [wR0])), ?_⟩
      rw [← vOf_Z1 w ⟨by unfold xIR1 at h; linarith, by linarith [hx.2]⟩]
      exact (hsup.sI1r x hZ).trans (nI1.trans (by norm_num [wR1]))
  refine ⟨hw01.1, hw01.2, ?_⟩
  -- `|w″|` from `v′ = ζ′w′ + ζw″`
  obtain ⟨hz0, hz1, hzd⟩ := zeta_ramp_bounds hx
  have hxo : x ∈ Ioo (-1 : ℝ) 61 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcd : ContDiffAt ℝ (3 + 1 : ℕ) w x := by exact_mod_cast reg_cd4 hr hxo
  have hdw : HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
    have hd := ((contDiffAt_deriv_of_succ hcd).differentiableAt (by norm_num)).hasDerivAt
    rwa [show iteratedDeriv 2 w = deriv (deriv w) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hv : HasDerivAt (vOf w) (zj 1 x * deriv w x + zeta x * iteratedDeriv 2 w x) x := by
    have hZ : HasDerivAt zeta (zj 1 x) x := by
      have h := hasDerivAt_zeta x
      have e : zj 1 x = deriv zeta x := by show iteratedDeriv 1 zeta x = _; rw [iteratedDeriv_one]
      rw [e, h.deriv]; exact h
    rw [vOf_eq]; exact hZ.mul hdw
  have hv' : |deriv (vOf w) x| ≤ 1.5458e-2 := by
    have hK := one_le_KW_wW S hN (x := x) ⟨hxR.1, hx.2⟩
    have hs := W_sob_at S hN hr (j := 1) (by norm_num) hxR hK
    have e1 : |deriv (vOf w) x| = |iteratedDeriv 1 (vOf w) x| := by simp
    rw [e1]
    exact hs.trans nI2
  rw [hv.deriv] at hv'
  have hw1 := hw01.2
  have hprod : |zj 1 x * deriv w x| ≤ 1e-9 * wR1 :=
    by rw [abs_mul]; exact mul_le_mul hzd hw1 (abs_nonneg _) (by norm_num)
  have hz : |zeta x * iteratedDeriv 2 w x| ≤ 1.5458e-2 + 1e-9 * wR1 := by
    have e : zeta x * iteratedDeriv 2 w x =
        (zj 1 x * deriv w x + zeta x * iteratedDeriv 2 w x) - zj 1 x * deriv w x := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ zeta x)] at hz
  have ha := abs_nonneg (iteratedDeriv 2 w x)
  have hfin : 1.5458e-2 + 1e-9 * wR1 ≤ wR2 * (1 - 1e-12) := by norm_num [wR1, wR2]
  nlinarith

/-- info: 'CWFlow.Hairclip.TipRay.rampBox_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampBox_of_Lam

end CWFlow.Hairclip.TipRay
