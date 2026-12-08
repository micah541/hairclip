import CWFlow.Hairclip.C1.Gamma0Data
import Mathlib.Tactic.NormNum

/-!
# Sonnet S3: kernel-checked sanity properties of the explicit `Γ₀` data

Only `decide +kernel` / `norm_num` (no `native_decide`, no `sorry`, no axioms).
-/

namespace CWFlow.Hairclip.Sonnet

open CWFlow.Hairclip.C1

theorem gamma0Modes_length : gamma0Modes.length = 3761 := by decide +kernel

theorem gamma0Modes_no_mode2 : gamma0Modes.all (fun t => t.1 != 2) = true := by decide +kernel

theorem gamma0Modes_pos_bounded :
    gamma0Modes.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 3762)) = true := by decide +kernel

/-- A zip-based check avoids the deep kernel recursion of `decide` on `List.IsChain`. -/
theorem isChain_of_zip_all {α : Type} (R : α → α → Prop) [DecidableRel R] :
    ∀ l : List α, (l.zip l.tail).all (fun p => decide (R p.1 p.2)) = true → List.IsChain R l
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, h => by
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at h
      refine List.IsChain.cons_cons h.1 (isChain_of_zip_all R (b :: t) ?_)
      simpa using h.2

theorem gamma0Modes_zip_strict :
    (gamma0Modes.zip gamma0Modes.tail).all (fun p => decide (p.1.1 < p.2.1)) = true := by
  decide +kernel

theorem gamma0Modes_pairwise_strict : List.IsChain (fun a b => a.1 < b.1) gamma0Modes :=
  isChain_of_zip_all (fun a b : ℕ × ℤ × ℤ => a.1 < b.1) gamma0Modes gamma0Modes_zip_strict

theorem L0_q_bounds : (10365 : ℚ) / 100 < L0_q ∧ L0_q < (10366 : ℚ) / 100 := by
  unfold L0_q; constructor <;> norm_num

theorem b2_bracket_ordered : b2_lo_q < b2_hi_q ∧ b2_hi_q - b2_lo_q < (1 : ℚ) / 10 ^ 21 := by
  unfold b2_lo_q b2_hi_q; constructor <;> norm_num

end CWFlow.Hairclip.Sonnet

/-- info: 'CWFlow.Hairclip.Sonnet.gamma0Modes_length' does not depend on any axioms -/
#guard_msgs in #print axioms CWFlow.Hairclip.Sonnet.gamma0Modes_length

/-- info: 'CWFlow.Hairclip.Sonnet.gamma0Modes_pairwise_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Sonnet.gamma0Modes_pairwise_strict

/-- info: 'CWFlow.Hairclip.Sonnet.L0_q_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Sonnet.L0_q_bounds

/-- info: 'CWFlow.Hairclip.Sonnet.b2_bracket_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.Sonnet.b2_bracket_ordered
