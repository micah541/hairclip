import Mathlib.Analysis.Complex.ExponentialBounds
import CWFlow.Hairclip.EIS.DerivedSups
import CWFlow.Hairclip.E02S.Defs
import CWFlow.Hairclip.ModM.Statement

/-!
# M1 `TipBoxNum` of `SCOPE_TIP_BOX.md`: the pure arithmetic of the tip-box at the hand-off norms

Given the hand-off norm bounds (from `Λ(τ₁) ≤ 2.5·10⁻¹⁵`: `A ≤ 5·10⁻⁸`, `B ≤ 1.5812·10⁻⁵`, `V₀ ≤ 1.7678·10⁻⁷`,
`V₂ ≤ 3.2275·10⁻⁵`, and the interpolation bounds `W₁ ≤ 9·10⁻⁷`, `V₁ ≤ 2.4·10⁻⁶`), the EXISTING derived-sup
formulas (`EIS.supsV`, `EIS.sset0/1`, `EIS.sI1V/sI2V/S0sV`, `E02S.sset`/`Kreg`) and the right-hand sides of
`modBoundsR2_statement` are bounded by explicit numerals, which are below every first-cell box.

No trajectory hypotheses; hypotheses are `0 ≤ N_i`, `N_i ≤ numeral` only (plus, for `W₁`, `V₁`, the two interpolation
lemmas `tipNum_W1_le`, `tipNum_V1_le` turning `EI.interp_statement` output into numerals).

Not covered (need `D₄`, `V₃`, `W₃`, not part of the hand-off norms): `S2r`, `supv2`, `w2tip`, `region j = 2`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip.EIS CWFlow.Hairclip.Step3

/-! ### `K_ρ(16.25)` -/

theorem tipNum_phi_le : phi 16.25 ≤ 10.3165 := by
  unfold phi
  have hx : (0 : ℝ) ≤ 1 + (16.25 : ℝ) ^ 2 := by positivity
  set y : ℝ := (1 + (16.25 : ℝ) ^ 2) ^ (2 / 3 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx _
  have hy3 : y ^ 3 = (1 + (16.25 : ℝ) ^ 2) ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have : y ≤ 41.266 := by
    by_contra h
    replace h := lt_of_not_ge h
    have h3 : (41.266 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    rw [hy3] at h3
    norm_num at h3
  linarith

theorem tipNum_exp_le : Real.exp 10.3165 ≤ 30300 := by
  have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 0.3165 ≤ 1.3724 := by
    have hb := Real.exp_bound (x := 0.3165) (by norm_num [abs_of_nonneg]) (n := 8) (by norm_num)
    have := (abs_le.mp hb).2
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg] at this
    linarith
  have h3 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h4 : Real.exp 1 ^ 10 ≤ 2.7182818286 ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h3 10
  have : (10.3165 : ℝ) = 10 + 0.3165 := by norm_num
  rw [this, Real.exp_add, h1]
  calc Real.exp 1 ^ 10 * Real.exp 0.3165 ≤ 2.7182818286 ^ 10 * 1.3724 :=
        mul_le_mul h4 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ 30300 := by norm_num

/-- **`K_ρ(16.25) = e^{φ(16.25)} ≤ 3.03·10⁴`** (true value `30208.0`). -/
theorem tipNum_KR16_le : KR16 ≤ 30300 := by
  unfold KR16
  exact (Real.exp_le_exp.mpr tipNum_phi_le).trans tipNum_exp_le

theorem tipNum_KR16_nonneg : 0 ≤ KR16 := Real.exp_nonneg _

/-! ### The interpolation bounds at the hand-off norms -/

theorem tipNum_W1_le (N : EINorms) (hA : N.A ≤ 5e-8) (hB : N.B ≤ 1.5812e-5)
    (hA0 : 0 ≤ N.A) (hB0 : 0 ≤ N.B)
    (hW : N.W1 ≤ Real.sqrt (N.A * (N.B + eiC.c1 * N.A))) : N.W1 ≤ 9e-7 := by
  refine hW.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
  have hc : eiC.c1 = 0.5804000000000001 := rfl
  rw [hc]
  nlinarith [mul_nonneg hA0 hB0]

theorem tipNum_V1_le (N : EINorms) (hV0 : N.V0 ≤ 1.7678e-7) (hV2 : N.V2 ≤ 3.2275e-5)
    (hV00 : 0 ≤ N.V0) (hV20 : 0 ≤ N.V2)
    (hV : N.V1 ≤ Real.sqrt (N.V0 * (N.V2 + eiC.C1W * N.V0))) : N.V1 ≤ 2.4e-6 := by
  refine hV.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
  have hc : eiC.C1W = 0.8477000000000001 := rfl
  rw [hc]
  nlinarith [mul_nonneg hV00 hV20]

/-! ### The sup formulas at the hand-off norms -/

section sups

variable (N : EINorms) (hA0 : 0 ≤ N.A) (hA : N.A ≤ 5e-8) (hW0 : 0 ≤ N.W1) (hW : N.W1 ≤ 9e-7)
  (hB0 : 0 ≤ N.B) (hB : N.B ≤ 1.5812e-5) (hV00 : 0 ≤ N.V0) (hV0 : N.V0 ≤ 1.7678e-7)
  (hV10 : 0 ≤ N.V1) (hV1 : N.V1 ≤ 2.4e-6) (hV20 : 0 ≤ N.V2) (hV2 : N.V2 ≤ 3.2275e-5)

include hA0 hA hW0 hW in
theorem tipNum_sset0 {K Kn y : ℝ} (hK : 0 ≤ K) (hKn : K ≤ Kn) (hy0 : 0 ≤ y)
    (hy : 5e-8 * (Kn * (eiC.PHX * 5e-8 + 2 * 9e-7)) ≤ y ^ 2) : sset0 eiC N K ≤ y := by
  unfold sset0
  refine Real.sqrt_le_iff.mpr ⟨hy0, le_trans ?_ hy⟩
  have hP : 0 ≤ eiC.PHX := by norm_num [eiC]
  have hKn0 : 0 ≤ Kn := hK.trans hKn
  calc N.A * (K * (eiC.PHX * N.A + 2 * N.W1)) ≤ 5e-8 * (Kn * (eiC.PHX * 5e-8 + 2 * 9e-7)) := by
        gcongr

include hW0 hW hB0 hB in
theorem tipNum_sset1 {K Kn y : ℝ} (hK : 0 ≤ K) (hKn : K ≤ Kn) (hy0 : 0 ≤ y)
    (hy : 9e-7 * (Kn * (eiC.PHX * 9e-7 + 2 * 1.5812e-5)) ≤ y ^ 2) : sset1 eiC N K ≤ y := by
  unfold sset1
  refine Real.sqrt_le_iff.mpr ⟨hy0, le_trans ?_ hy⟩
  have hP : 0 ≤ eiC.PHX := by norm_num [eiC]
  have hKn0 : 0 ≤ Kn := hK.trans hKn
  calc N.W1 * (K * (eiC.PHX * N.W1 + 2 * N.B)) ≤ 9e-7 * (Kn * (eiC.PHX * 9e-7 + 2 * 1.5812e-5)) := by
        gcongr

include hV00 hV0 hV10 hV1 in
theorem tipNum_sI1V : sI1V eiC N ≤ 1.44e-3 := by
  unfold sI1V
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans ?_ (by norm_num [eiC] : 1.7678e-7 *
    (eiC.KW * (eiC.PSI1W * 1.7678e-7 + 2 * 2.4e-6)) ≤ (1.44e-3) ^ 2)⟩
  have hK : 0 ≤ eiC.KW := by norm_num [eiC]
  have hP : 0 ≤ eiC.PSI1W := by norm_num [eiC]
  gcongr

include hV10 hV1 hV20 hV2 in
theorem tipNum_sI2V : sI2V eiC N ≤ 0.0195 := by
  unfold sI2V
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans ?_ (by norm_num [eiC] : 2.4e-6 *
    (eiC.KW * (eiC.PSI1W * 2.4e-6 + 2 * 3.2275e-5)) ≤ (0.0195) ^ 2)⟩
  have hK : 0 ≤ eiC.KW := by norm_num [eiC]
  have hP : 0 ≤ eiC.PSI1W := by norm_num [eiC]
  gcongr

include hA0 hA hW0 hW hV00 hV0 in
theorem tipNum_S0sV : S0sV eiC N ≤ 6.1e-4 := by
  unfold S0sV
  have h1 : sset0 eiC N KR16 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW tipNum_KR16_nonneg tipNum_KR16_le (by norm_num)
      (by norm_num [eiC])
  have h2 : Real.sqrt (min eiC.PHI34 eiC.PHI34_c4) * N.V0 ≤ 5.55e-4 := by
    have hs : Real.sqrt (min eiC.PHI34 eiC.PHI34_c4) ≤ 3139.3 := by
      refine (Real.sqrt_le_sqrt (min_le_left _ _)).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
      norm_num [eiC]
    calc Real.sqrt (min eiC.PHI34 eiC.PHI34_c4) * N.V0 ≤ 3139.3 * 1.7678e-7 :=
          mul_le_mul hs hV0 hV00 (by norm_num)
      _ ≤ 5.55e-4 := by norm_num
  linarith

include hA0 hA hW0 hW hB0 hB hV00 hV0 hV10 hV1 hV20 hV2 in
/-- **Every `supsV` entry that depends only on `A, W₁, B, V₀, V₁, V₂`** (so not `S2r`, `supv2`), at the hand-off
norms, against the first-cell boxes.
`S0r, sw16 ≤ 5.4e-5`, `S1r ≤ 9.5e-4` (box `10⁻³`, IR `w′`), `sI1r ≤ 1.44e-3` (box `0.02`, `d2a` `0.01`),
`sI2r ≤ 0.0195` (box `0.02`, strip `w″`), `S0s ≤ 6.1e-4`, `Sall34 ≤ 6.1e-4` (boxes `0.02`, `0.01`). -/
theorem tipNum_supsV :
    (supsV eiC N).S0r ≤ 5.4e-5 ∧ (supsV eiC N).S1r ≤ 9.5e-4 ∧
    (supsV eiC N).sI1r ≤ 1.44e-3 ∧ (supsV eiC N).sI2r ≤ 0.0195 ∧
    (supsV eiC N).sw16 ≤ 5.4e-5 ∧ (supsV eiC N).S0s ≤ 6.1e-4 ∧ (supsV eiC N).Sall34 ≤ 6.1e-4 := by
  have s0K12 : sset0 eiC N eiC.K12 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  have s0KR : sset0 eiC N KR16 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW tipNum_KR16_nonneg tipNum_KR16_le (by norm_num) (by norm_num [eiC])
  have s1K12 : sset1 eiC N eiC.K12 ≤ 9.5e-4 :=
    tipNum_sset1 N hW0 hW hB0 hB (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  have s1KR : sset1 eiC N KR16 ≤ 9.5e-4 :=
    tipNum_sset1 N hW0 hW hB0 hB tipNum_KR16_nonneg tipNum_KR16_le (by norm_num) (by norm_num [eiC])
  have S0s := tipNum_S0sV N hA0 hA hW0 hW hV00 hV0
  have s0a : sset0 eiC N eiC.KREG01 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  have s0b : sset0 eiC N eiC.KREG12 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  have s0c : sset0 eiC N eiC.KREG24 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  have s0d : sset0 eiC N eiC.KREG48 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  have s0e : sset0 eiC N eiC.KREG812 ≤ 5.4e-5 :=
    tipNum_sset0 N hA0 hA hW0 hW (by norm_num [eiC]) le_rfl (by norm_num) (by norm_num [eiC])
  refine ⟨?_, ?_, tipNum_sI1V N hV00 hV0 hV10 hV1, tipNum_sI2V N hV10 hV1 hV20 hV2, s0KR, ?_, ?_⟩
  · exact max_le s0K12 s0KR
  · exact max_le s1K12 s1KR
  · simpa [supsV] using S0s
  · simp only [supsV]
    refine max_le (max_le (max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
    all_goals linarith

theorem tipNum_Kreg_le (r : Fin 6) : 0 ≤ E02S.Kreg eiC r ∧ E02S.Kreg eiC r ≤ 30300 := by
  fin_cases r <;> simp [E02S.Kreg, eiC] <;>
    first | exact ⟨tipNum_KR16_nonneg, tipNum_KR16_le⟩ | norm_num

theorem tipNum_Kreg_tip (r : Fin 6) (hr : r.val < 4) : 0 ≤ E02S.Kreg eiC r ∧ E02S.Kreg eiC r ≤ 57 := by
  fin_cases r <;> simp [E02S.Kreg, eiC] at hr ⊢ <;> norm_num

include hA0 hA hW0 hW hB0 hB in
theorem tipNum_sset_gen {K Kn y : ℝ} (hK : 0 ≤ K) (hKn : K ≤ Kn) (hy0 : 0 ≤ y)
    (hy : 5e-8 * (Kn * (eiC.PHX * 5e-8 + 2 * 9e-7)) ≤ y ^ 2)
    (hy' : 9e-7 * (Kn * (eiC.PHX * 9e-7 + 2 * 1.5812e-5)) ≤ y ^ 2) (j : Fin 3) (hj : j.val ≤ 1) :
    E02S.sset eiC K N j ≤ y := by
  fin_cases j
  · exact tipNum_sset0 N hA0 hA hW0 hW hK hKn hy0 hy
  · exact tipNum_sset1 N hW0 hW hB0 hB hK hKn hy0 hy'
  · simp at hj

include hA0 hA hW0 hW hB0 hB in
/-- **Region sups `E02S.ssetSup` (`j = 0, 1`) at the hand-off norms**: all six near regions `≤ 9.5·10⁻⁴`
(`JetBox16`, box `10⁻³`); regions `[0,1],…,[4,8]` (`r < 4`, the tip box `[0,8]`) `≤ 4.1·10⁻⁵` (box `10⁻⁴`);
region `[8,12]` (`r = 4`) `≤ 1.8·10⁻⁴` (`jet16` on `[8, 10.25]`). -/
theorem tipNum_regions :
    (∀ (r : Fin 6) (j : Fin 3), j.val ≤ 1 → E02S.sset eiC (E02S.Kreg eiC r) N j ≤ 9.5e-4) ∧
    (∀ (r : Fin 6) (j : Fin 3), r.val < 4 → j.val ≤ 1 → E02S.sset eiC (E02S.Kreg eiC r) N j ≤ 4.1e-5) ∧
    (∀ (j : Fin 3), j.val ≤ 1 → E02S.sset eiC (E02S.Kreg eiC 4) N j ≤ 1.8e-4) := by
  refine ⟨fun r j hj => ?_, fun r j hr hj => ?_, fun j hj => ?_⟩
  · exact tipNum_sset_gen N hA0 hA hW0 hW hB0 hB (tipNum_Kreg_le r).1 (tipNum_Kreg_le r).2
      (by norm_num) (by norm_num [eiC]) (by norm_num [eiC]) j hj
  · exact tipNum_sset_gen N hA0 hA hW0 hW hB0 hB (tipNum_Kreg_tip r hr).1 (tipNum_Kreg_tip r hr).2
      (by norm_num) (by norm_num [eiC]) (by norm_num [eiC]) j hj
  · have h4 : E02S.Kreg eiC 4 = eiC.KREG812 := rfl
    rw [h4]
    exact tipNum_sset_gen (K := eiC.KREG812) (Kn := 992.5) N hA0 hA hW0 hW hB0 hB
      (by norm_num [eiC]) (by norm_num [eiC]) (by norm_num)
      (by norm_num [eiC]) (by norm_num [eiC]) j hj

end sups

/-! ### The right-hand sides of `modBoundsR2_statement` at the hand-off norms -/

/-- The reference norms (only `A, W₁, B, V₀, V₁, V₂` are used). -/
def tipN : EINorms where
  A := 5e-8
  W1 := 9e-7
  B := 1.5812e-5
  W3 := 0
  D4 := 0
  V0 := 1.7678e-7
  V1 := 2.4e-6
  V2 := 3.2275e-5
  V3 := 0
  V4 := 0

/-- **`modBoundsR2` right-hand side at the hand-off norms** (`|α| ≤ 1.5·10⁻⁴`, `al = |α|`):
`|β| ≲ 2.4·10⁻⁹`, `|(a,b)| ≤ 2.06·10⁻⁷ ≤ 10⁻⁶` (the `α`-, `Qs`-, `Fn`-parts and strip constants of
`ModM.modBoundsR2_statement`). -/
theorem tipNum_modR2 (N : EINorms) (al : ℝ) (hal0 : 0 ≤ al) (hal : al ≤ 1.5e-4)
    (hA0 : 0 ≤ N.A) (hA : N.A ≤ 5e-8) (hW0 : 0 ≤ N.W1) (hW : N.W1 ≤ 9e-7)
    (hB0 : 0 ≤ N.B) (hB : N.B ≤ 1.5812e-5) :
    (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * N.A + eiC.QB * Qs N
        + eiC.BETAF * Fn eiC al + ModM.modC.stripBR2 ≤ 2.4e-9 ∧
      (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A + eiC.QAB * Qs N
        + eiC.PHIAB * Fn eiC al + ModM.modC.stripABR2 ≤ 2.06e-7 := by
  have p1 : 0 ≤ eiC.BETA0 + eiC.BETA0_dlead := by norm_num [eiC]
  have p2 : 0 ≤ eiC.CAB0 + eiC.CAB0_dlead := by norm_num [eiC]
  have p3 : 0 ≤ eiC.BETA1 := by norm_num [eiC]
  have p4 : 0 ≤ eiC.MAB := by norm_num [eiC]
  have p5 : 0 ≤ eiC.QB := by norm_num [eiC]
  have p6 : 0 ≤ eiC.QAB := by norm_num [eiC]
  have p7 : 0 ≤ eiC.BETAF := by norm_num [eiC]
  have p8 : 0 ≤ eiC.PHIAB := by norm_num [eiC]
  have p9 : 0 ≤ eiC.FN0 := by norm_num [eiC]
  have p10 : 0 ≤ eiC.FN1 := by norm_num [eiC]
  have p11 : 0 ≤ eiC.C3 := by norm_num [eiC]
  have hF : Fn eiC al ≤ Fn eiC 1.5e-4 := by
    unfold Fn
    gcongr
  have hQ : Qs N ≤ Qs tipN := by
    unfold Qs
    have : N.A + N.W1 + N.B ≤ tipN.A + tipN.W1 + tipN.B := by
      simp only [tipN]; linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  have hFn0 : 0 ≤ Fn eiC al := by unfold Fn; positivity
  refine ⟨?_, ?_⟩
  · calc _ ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * 1.5e-4) * tipN.A + eiC.QB * Qs tipN
          + eiC.BETAF * Fn eiC 1.5e-4 + ModM.modC.stripBR2 := by
          have : (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * N.A
              ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * 1.5e-4) * tipN.A := by
            simp only [tipN]; gcongr
          have := mul_le_mul_of_nonneg_left hQ p5
          have := mul_le_mul_of_nonneg_left hF p7
          linarith
      _ ≤ 2.4e-9 := by norm_num [eiC, ModM.modC, tipN, Qs, Fn]
  · calc _ ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * 1.5e-4) * tipN.A + eiC.QAB * Qs tipN
          + eiC.PHIAB * Fn eiC 1.5e-4 + ModM.modC.stripABR2 := by
          have : (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A
              ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * 1.5e-4) * tipN.A := by
            simp only [tipN]; gcongr
          have := mul_le_mul_of_nonneg_left hQ p6
          have := mul_le_mul_of_nonneg_left hF p8
          linarith
      _ ≤ 2.06e-7 := by norm_num [eiC, ModM.modC, tipN, Qs, Fn]

/-- `|(a,b)| ≤ 2.06·10⁻⁷ ≤ 10⁻⁶`. -/
theorem tipNum_modR2_le_1e6 (N : EINorms) (al : ℝ) (hal0 : 0 ≤ al) (hal : al ≤ 1.5e-4)
    (hA0 : 0 ≤ N.A) (hA : N.A ≤ 5e-8) (hW0 : 0 ≤ N.W1) (hW : N.W1 ≤ 9e-7)
    (hB0 : 0 ≤ N.B) (hB : N.B ≤ 1.5812e-5) :
    (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A + eiC.QAB * Qs N
        + eiC.PHIAB * Fn eiC al + ModM.modC.stripABR2 ≤ 1e-6 :=
  ((tipNum_modR2 N al hal0 hal hA0 hA hW0 hW hB0 hB).2).trans (by norm_num)

/-- info: 'CWFlow.Hairclip.Glue.tipNum_KR16_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipNum_KR16_le

/-- info: 'CWFlow.Hairclip.Glue.tipNum_supsV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipNum_supsV

/-- info: 'CWFlow.Hairclip.Glue.tipNum_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipNum_regions

/-- info: 'CWFlow.Hairclip.Glue.tipNum_modR2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tipNum_modR2


end CWFlow.Hairclip.Glue
