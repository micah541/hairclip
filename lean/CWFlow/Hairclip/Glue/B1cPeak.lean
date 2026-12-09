import CWFlow.Hairclip.Glue.ModSharp
import CWFlow.Hairclip.Traj.StateBoxes

/-!
# A2: all twelve rows of `qB1c` at ratio `0.9` from `Λ ≤ peak²` (one state, representative form)

Track A2 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.3. Gate: `TAKEOVER/A2/gate/a2_gate.py` (exact rationals, all rows
pass). One time `τ`, generic `BSData`, a regular representative `w̄` of `w(τ)` (`EIReg`, `E02Tip`, `w̄ = w(τ)` on
`[−60, 60]`; at `τ₁` the hand-off representative, so rule R1 holds trivially), `Λ ≤ peak²`, `|α| ≤ α₁`, and the
BeBox-type derivative bound `|w′| ≤ 0.0153 + 1.1·10⁻⁵` on `[34.25, 60]` (`TipRay.be0_of_s0` at level `r = 1`, i.e.
from the members; see `B1cPeakCanon.lean`).

Row routes (gate ratios relative to the row bound × 0.9):
* `|α|/2.5·10⁻⁴`, `/10⁻³`, `/5·10⁻⁴`: `|α| ≤ α₁ = 1.5·10⁻⁴`;
* IR `[10.25, 16.25]`: A1 `ModSharp.b1c_ir_rep`;
* `|w′|` on `[16.25, 60]`: ramp box `wR1` for `x ≤ 34.25`, the `be0` bound beyond (`0.015311 ≤ 0.018`);
* `|w|` on `[0, 34.25]`: `Sall34` at the peak (`sset0 ≤ 10⁻⁴` for `K ≤ 30300`, `S0sV ≤ 10⁻⁴ + 3139.22·1.8769·10⁻⁷`);
* `|w|` on `[34.25, 60]`: `|w̄(34.25)| ≤ wR0` plus the mean value theorem with the `be0` bound (`0.39501 ≤ 0.45`);
* `[0, 8]`: region sups `E02S.regSups` (`K ≤ 57`) at the peak norm boxes `A ≤ peak`, `B ≤ 1.679·10⁻⁵`,
  `W₁ ≤ 9.5·10⁻⁷` (`peak_norms`): `≤ 9·10⁻⁵`;
* `[16.25, 31.25]` and the strip `[x_χ₀, x_χ₁] ⊂ [16.249, 34.25]`: the raw ramp box `TipRay.rampBox_of_Lam`
  (`wR2 = 0.015459 ≤ 0.018`);
* `shapeRhoSq 0, 1`: `A² ≤ Λ ≤ peak²`, `W₁² ≤ (9.5·10⁻⁷)²`.

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number premise.
Records `writeup/lean_wp/TAKEOVER/A2/`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Glue.B1cPeak

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.TipRay
  CWFlow.Hairclip.Glue CWFlow.Hairclip.Glue.ModSharp

/-! ### The norm boxes at the peak -/

/-- **Norm boxes on the `Λ`-ellipse**: `A ≤ 5.3085·10⁻⁸`, `B ≤ 1.679·10⁻⁵`, `W₁ ≤ 9.5·10⁻⁷`. -/
theorem peak_norms {A W1 B : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W1) (hB : 0 ≤ B)
    (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    A ≤ 5.3085e-8 ∧ B ≤ 1.679e-5 ∧ W1 ≤ 9.5e-7 := by
  have hA' : A ≤ 5.3085e-8 := by nlinarith [sq_nonneg B]
  have hB' : B ≤ 1.679e-5 := by nlinarith [sq_nonneg A]
  refine ⟨hA', hB', ?_⟩
  have hAB : A * B ≤ 5.3085e-8 * 1.679e-5 := mul_le_mul hA' hB' hB (by norm_num)
  have hA2 : A ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2 := pow_le_pow_left₀ hA hA' 2
  have hW2 : W1 ^ 2 ≤ (9.5e-7 : ℝ) ^ 2 := by nlinarith
  nlinarith

/-! ### Row `[0, 8]`: the region sups at `K ≤ 57` -/

theorem sset_tip_le {N : EINorms} {K : ℝ} (hA0 : 0 ≤ N.A) (hW0 : 0 ≤ N.W1) (hB0 : 0 ≤ N.B)
    (hA : N.A ≤ 5.3085e-8) (hB : N.B ≤ 1.679e-5) (hW : N.W1 ≤ 9.5e-7) (hK0 : 0 ≤ K) (hK : K ≤ 57)
    (j : Fin 3) (hj : j.val ≤ 1) : E02S.sset eiC K N j ≤ 9e-5 := by
  have hP : eiC.PHX = 1.0830000000000002 := rfl
  fin_cases j
  · show Real.sqrt (N.A * (K * (eiC.PHX * N.A + 2 * N.W1))) ≤ 9e-5
    rw [hP]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans ?_ (by norm_num :
      (5.3085e-8 : ℝ) * (57 * (1.0830000000000002 * 5.3085e-8 + 2 * 9.5e-7)) ≤ (9e-5) ^ 2)⟩
    gcongr
  · show Real.sqrt (N.W1 * (K * (eiC.PHX * N.W1 + 2 * N.B))) ≤ 9e-5
    rw [hP]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans ?_ (by norm_num :
      (9.5e-7 : ℝ) * (57 * (1.0830000000000002 * 9.5e-7 + 2 * 1.679e-5)) ≤ (9e-5) ^ 2)⟩
    gcongr
  · simp at hj

/-! ### The assembly from the twelve pointwise rows -/

section assemble

variable {S : Shrinker} {D : SlowData} {B : BSData} {τ : ℝ}

/-- **`qB1c ≤ 0.9` from the twelve rows at ratio `0.9`** (pure bookkeeping; the rows are produced below). -/
theorem qB1c_le_09_of_rows (hal : |B.alpha τ| ≤ alpha1)
    (hir : ∀ x ∈ Icc (10.25 : ℝ) 16.25, max |B.w D τ x| |wD1 (B.w D τ) x| / 1e-3 ≤ 0.9)
    (hd1 : ∀ x ∈ Icc (16.25 : ℝ) 60, |wD1 (B.w D τ) x| ≤ 0.018)
    (hw34 : ∀ x ∈ Icc (0 : ℝ) 34.25, |B.w D τ x| ≤ 0.018)
    (hw60 : ∀ x ∈ Icc (34.25 : ℝ) 60, |B.w D τ x| ≤ 0.45)
    (htp : ∀ x ∈ Icc (0 : ℝ) 8, |B.w D τ x| ≤ 9e-5 ∧ |wD1 (B.w D τ) x| ≤ 9e-5)
    (hd2a : ∀ x ∈ Icc (16.25 : ℝ) 31.25, |B.w D τ x| ≤ 0.009 ∧ |wD1 (B.w D τ) x| ≤ 0.009)
    (hs0 : shapeRhoSq S (B.w D τ) 0 ≤ 9e-7) (hs1 : shapeRhoSq S (B.w D τ) 1 ≤ 9e-7)
    (hst : ∀ x ∈ Icc S.xChi0 S.xChi1,
      |B.w D τ x| ≤ 0.018 ∧ |wD1 (B.w D τ) x| ≤ 0.018 ∧ |wD2 (B.w D τ) x| ≤ 0.018) :
    qB1c S D B τ ≤ 0.9 := by
  have hα1 : alpha1 = 3 / 20000 := rfl
  rw [hα1] at hal
  simp only [qB1c]
  refine max_le ?r1 (max_le ?r2 (max_le ?r3 (max_le ?r4 (max_le ?r5 (max_le ?r6 (max_le ?r7 (max_le ?r8
    (max_le ?r9 (max_le ?r10 (max_le ?r11 ?r12))))))))))
  case r1 => rw [div_le_iff₀ (by norm_num)]; linarith
  case r8 => rw [div_le_iff₀ (by norm_num)]; linarith
  case r9 => rw [div_le_iff₀ (by norm_num)]; linarith
  case r2 => exact (supR_le_iff (by norm_num) (by norm_num)).2 hir
  case r3 =>
    refine (supR_le_iff (by norm_num) (by norm_num)).2 fun x hx => ?_
    rw [div_le_iff₀ (by norm_num)]; linarith [hd1 x hx]
  case r4 =>
    refine (supR_le_iff (by norm_num) (by norm_num)).2 fun x hx => ?_
    rw [div_le_iff₀ (by norm_num)]; linarith [hw34 x hx]
  case r5 =>
    refine (supR_le_iff (by norm_num) (by norm_num)).2 fun x hx => ?_
    rw [div_le_iff₀ (by norm_num)]; linarith [hw60 x hx]
  case r6 =>
    refine (supR_le_iff (by norm_num) (by norm_num)).2 fun x hx => ?_
    rw [div_le_iff₀ (by norm_num)]
    exact (max_le (htp x hx).1 (htp x hx).2).trans (by norm_num)
  case r7 =>
    refine (supR_le_iff (by norm_num) (by norm_num)).2 fun x hx => ?_
    rw [div_le_iff₀ (by norm_num)]
    exact (max_le (hd2a x hx).1 (hd2a x hx).2).trans (by norm_num)
  case r10 => rw [div_le_iff₀ (by norm_num)]; linarith
  case r11 => rw [div_le_iff₀ (by norm_num)]; linarith
  case r12 =>
    refine (supR_le_iff (by norm_num) (by norm_num)).2 fun x hx => ?_
    rw [div_le_iff₀ (by norm_num)]
    obtain ⟨a, b, c⟩ := hst x hx
    exact (max_le a (max_le b c)).trans (by norm_num)

end assemble

/-! ### The rows at one state (representative form) -/

section state

variable {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {B : BSData} {τ : ℝ} {wb : ℝ → ℝ}

/-- The transfer identities from the representative to the data on `[0, 60]`. -/
theorem rep_eqs (hr : EIReg D Bk wb) (hw : EqOn wb (B.w D τ) (Icc (-XS) XS)) {x : ℝ} (a : 0 ≤ x) (b : x ≤ 60) :
    B.w D τ x = wb x ∧ wD1 (B.w D τ) x = deriv wb x ∧ wD2 (B.w D τ) x = iteratedDeriv 2 wb x :=
  ⟨(hw ⟨by unfold XS; linarith, by unfold XS; linarith⟩).symm, (Traj.deriv_eq_wD1_rep hr hw ⟨a, b⟩).symm,
    (Traj.iteratedDeriv2_eq_wD2_rep hr hw ⟨a, b⟩).symm⟩

/-- `Sall34 ≤ 6.9·10⁻⁴` on the `Λ`-ellipse. -/
theorem sall34_peak {N : EINorms} (hA0 : 0 ≤ N.A) (hW0 : 0 ≤ N.W1)
    (hWI : N.W1 ^ 2 ≤ N.A * N.B + 0.5804000000000001 * N.A ^ 2)
    (hE1 : N.A ^ 2 + 1 / 100000 * N.B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2)
    (hS0s : S0sV eiC N ≤ 1e-4 + 3139.22 * 1.8769e-7) : (supsV eiC N).Sall34 ≤ 6.9e-4 := by
  have hPHX : eiC.PHX = 1.0830000000000002 := rfl
  have s0K : ∀ K : ℝ, 0 ≤ K → K ≤ 30300 → sset0 eiC N K ≤ 1e-4 := fun K h0 h1 => by
    unfold sset0; rw [hPHX]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sset0_num hA0 hW0 h0 h1 hWI hE1⟩
  have k1 := s0K eiC.KREG01 (by norm_num [eiC]) (by norm_num [eiC])
  have k2 := s0K eiC.KREG12 (by norm_num [eiC]) (by norm_num [eiC])
  have k3 := s0K eiC.KREG24 (by norm_num [eiC]) (by norm_num [eiC])
  have k4 := s0K eiC.KREG48 (by norm_num [eiC]) (by norm_num [eiC])
  have k5 := s0K eiC.KREG812 (by norm_num [eiC]) (by norm_num [eiC])
  have k6 := s0K KR16 Glue.tipNum_KR16_nonneg Glue.tipNum_KR16_le
  simp only [supsV]
  refine max_le (max_le (max_le (max_le (max_le (max_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  all_goals linarith

/-- Row `|w|` on `[34.25, 60]`: `|w̄(34.25)| ≤ wR0` plus the mean value theorem. -/
theorem w60_row (hr : EIReg D Bk wb) (h0 : |wb 34.25| ≤ wR0)
    (hbe : ∀ x ∈ Icc (34.25 : ℝ) 60, |deriv wb x| ≤ 0.0153 + 1.1e-5) :
    ∀ x ∈ Icc (34.25 : ℝ) 60, |wb x| ≤ 0.45 := by
  intro x hx
  have hd : ∀ y ∈ Icc (34.25 : ℝ) 60, DifferentiableAt ℝ wb y := fun y hy =>
    (hr.w4.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hy.1], by linarith [hy.2]⟩)).differentiableAt
      (by norm_num)
  have hmvt := (convex_Icc (34.25 : ℝ) 60).norm_image_sub_le_of_norm_deriv_le hd
    (fun y hy => by rw [Real.norm_eq_abs]; exact hbe y hy) ⟨le_rfl, by norm_num⟩ hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x - 34.25)] at hmvt
  have hm : (0.0153 + 1.1e-5) * (x - 34.25) ≤ (0.0153 + 1.1e-5) * 25.75 :=
    mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by norm_num)
  have htri := abs_sub_abs_le_abs_sub (wb x) (wb 34.25)
  have : wR0 ≤ 7.4751e-4 := by norm_num [wR0]
  linarith

/-- **All twelve rows of `qB1c` at ratio `0.9`** at one time `τ` (representative form, any `τ`, in particular
`τ = τ₁`). Premises: `NumEIW`, `SigmaTipBox`; a regular representative `w̄` of `w(τ)` (`EIReg`, `E02Tip`,
`w̄ = w(τ)` on `[−60, 60]`); `Λ(τ) ≤ peak²`; `|α(τ)| ≤ α₁`; `|w′(τ)| ≤ 0.0153 + 1.1·10⁻⁵` on `[34.25, 60]`. -/
theorem qB1c_le_09_rep (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk wb) (ht : E02Tip wb)
    (hw : EqOn wb (B.w D τ) (Icc (-XS) XS)) (hpk : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2)
    (hal : |B.alpha τ| ≤ alpha1)
    (hbe : ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w D τ) x| ≤ 0.0153 + 1.1e-5) :
    qB1c S D B τ ≤ 0.9 := by
  obtain ⟨hlo, hhi⟩ := htip
  have hσ : S.sigmaTip ≤ 32 := by linarith
  have hL : Lam S wb ≤ SA.peak ^ 2 := (lam_rep ⟨hlo, hhi⟩ hw).trans_le hpk
  obtain ⟨hA0, hW0, hB0, hWI, hE1⟩ := ell_of_Lam hN ⟨hlo, hhi⟩ hr hL
  obtain ⟨nA, nB, nW⟩ := peak_norms hA0 hW0 hB0 hWI hE1
  have hsup := EI.derivedSups_statement_proof S D Bk eiC wb hN hr hlo hhi
  have hreg := E02S.regSups S D Bk wb hlo hhi hN hr ht
  have ramp := rampBox_of_Lam hN ⟨hlo, hhi⟩ hr hL
  obtain ⟨-, -, -, -, nS0s⟩ := rb_sups hN ⟨hlo, hhi⟩ hr hL
  have hSall := sall34_peak hA0 hW0 hWI hE1 nS0s
  have hbe' : ∀ x ∈ Icc (34.25 : ℝ) 60, |deriv wb x| ≤ 0.0153 + 1.1e-5 := fun x hx => by
    rw [← (rep_eqs (x := x) hr hw (by linarith [hx.1]) hx.2).2.1]; exact hbe x hx
  have eR0 : wR0 ≤ 0.009 := by norm_num [wR0]
  have eR1 : wR1 ≤ 0.009 := by norm_num [wR1]
  have eR2 : wR2 ≤ 0.018 := by norm_num [wR2]
  refine qB1c_le_09_of_rows hal (b1c_ir_rep hN ⟨hlo, hhi⟩ hr hw hpk) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [(rep_eqs (x := x) hr hw (by linarith [hx.1]) hx.2).2.1]
    rcases le_total x 34.25 with h | h
    · exact (ramp x ⟨by linarith [hx.1], h⟩).2.1.trans (by linarith)
    · exact (hbe' x ⟨h, hx.2⟩).trans (by norm_num)
  · intro x hx
    rw [(rep_eqs (x := x) hr hw hx.1 (by linarith [hx.2])).1]
    exact (hsup.Sall34 x hx).trans (hSall.trans (by norm_num))
  · intro x hx
    rw [(rep_eqs (x := x) hr hw (by linarith [hx.1]) hx.2).1]
    exact w60_row hr (ramp 34.25 ⟨by norm_num, le_rfl⟩).1 hbe' x hx
  · intro x hx
    obtain ⟨e0, e1, -⟩ := rep_eqs (x := x) hr hw hx.1 (by linarith [hx.2])
    rw [e0, e1]
    obtain ⟨r, hr8, hxr⟩ := region_cover ⟨hx.1, by linarith [hx.2]⟩
    obtain ⟨j0, j1⟩ := jet_of_region hreg r hxr
    obtain ⟨hK0, hK⟩ := tipNum_Kreg_tip r (hr8 hx.2)
    exact ⟨j0.trans (sset_tip_le hA0 hW0 hB0 nA nB nW hK0 hK 0 (by decide)),
      j1.trans (sset_tip_le hA0 hW0 hB0 nA nB nW hK0 hK 1 (by decide))⟩
  · intro x hx
    obtain ⟨e0, e1, -⟩ := rep_eqs (x := x) hr hw (by linarith [hx.1]) (by linarith [hx.2])
    rw [e0, e1]
    obtain ⟨a0, a1, -⟩ := ramp x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨a0.trans eR0, a1.trans eR1⟩
  · rw [ModM.shapeRhoSq_congr_XS hlo hhi hw.symm 0]
    have := (shapeRhoSq_zero_le_Lam S hσ wb).trans hL
    have hp : SA.peak = 5.3085e-8 := rfl
    rw [hp] at this
    linarith
  · rw [ModM.shapeRhoSq_congr_XS hlo hhi hw.symm 1]
    have h0 : 0 ≤ shapeRhoSq S wb 1 := normRhoSq_nonneg S hσ _
    have e : shapeRhoSq S wb 1 = (normsOf S wb).W1 ^ 2 := (Real.sq_sqrt h0).symm
    rw [e]
    have : (normsOf S wb).W1 ^ 2 ≤ (9.5e-7 : ℝ) ^ 2 := pow_le_pow_left₀ hW0 nW 2
    linarith
  · intro x hx
    have hx0 : 31.249 ≤ x := by have := hx.1; unfold Shrinker.xChi0 at this; linarith
    have hx1 : x ≤ 34.25 := by have := hx.2; unfold Shrinker.xChi1 at this; linarith
    obtain ⟨e0, e1, e2⟩ := rep_eqs (x := x) hr hw (by linarith) (by linarith)
    rw [e0, e1, e2]
    obtain ⟨a0, a1, a2⟩ := ramp x ⟨by linarith, hx1⟩
    exact ⟨a0.trans (by linarith), a1.trans (by linarith), a2.trans eR2⟩

end state

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.peak_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peak_norms

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.qB1c_le_09_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB1c_le_09_of_rows

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.qB1c_le_09_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qB1c_le_09_rep

end CWFlow.Hairclip.Glue.B1cPeak
