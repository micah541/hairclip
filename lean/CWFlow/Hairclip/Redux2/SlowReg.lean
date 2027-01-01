import CWFlow.Hairclip.Redux2.SlowSm
import CWFlow.Hairclip.Redux2.Cells
import CWFlow.Hairclip.ModM.NlPairFinal2

/-!
# REDUX2: `S5Reg` and the integrability facts `NumNlInt` for every `SlowData5` (no certificate)
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.U1 CWFlow.Hairclip.Redux CWFlow.Hairclip.ModM CWFlow.Hairclip.E02S

theorem isClosed_piece : ∀ J ∈ slowPieces, IsClosed J := fun J hJ => by
  rcases List.mem_append.1 hJ with h | h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
    exact isClosed_Icc
  · rw [List.mem_singleton.1 h]; exact isClosed_Ici

theorem piece_bound {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsClosed J)
    (h : ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J) (k : ℕ) (R : ℝ) :
    ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) R, J ∈ 𝓝 x → |iteratedDeriv k f x| ≤ M := by
  obtain ⟨O, g, hO, hJO, hg, he⟩ := h
  have hK : IsCompact (J ∩ Icc (0 : ℝ) R) := isCompact_Icc.inter_left hJ
  have hc : ContinuousOn (iteratedDeriv k g) (J ∩ Icc (0 : ℝ) R) := fun x hx =>
    (hasDerivAt_iter (hg.contDiffAt (hO.mem_nhds (hJO hx.1))) k).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun x hx hn => ?_⟩
  have e : f =ᶠ[𝓝 x] g := eventually_of_mem hn he
  rw [e.iteratedDeriv_eq k]
  exact hM x ⟨mem_of_mem_nhds hn, hx⟩

theorem pieces_bound {f : ℝ → ℝ} (hf : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J)
    (k : ℕ) (R : ℝ) : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) R, x ≠ 0 → (∀ b ∈ slowBreaksPos, x ≠ b) → |iteratedDeriv k f x| ≤ M := by
  have key : ∀ L : List (Set ℝ), (∀ J ∈ L, J ∈ slowPieces) →
      ∃ M : ℝ, ∀ J ∈ L, ∀ x ∈ Icc (0 : ℝ) R, J ∈ 𝓝 x → |iteratedDeriv k f x| ≤ M := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0, fun J hJ => absurd hJ (by simp)⟩
    | cons J L ih =>
      intro hL
      obtain ⟨M, hM⟩ := ih fun K hK => hL K (List.mem_cons_of_mem _ hK)
      have hJ := hL J (List.mem_cons_self ..)
      obtain ⟨N, hN⟩ := piece_bound (isClosed_piece J hJ) (hf J hJ) k R
      refine ⟨max N M, fun K hK x hx hn => ?_⟩
      rcases List.mem_cons.1 hK with rfl | hK
      · exact (hN x hx hn).trans (le_max_left _ _)
      · exact (hM K hK x hx hn).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := key slowPieces fun _ h => h
  refine ⟨M, fun x hx h0 hb => ?_⟩
  obtain ⟨J, hJ, hn⟩ := piece_nhds (lt_of_le_of_ne hx.1 (Ne.symm h0)) hb
  exact hM J hJ x hx hn

theorem s5Reg_of5 (S : Shrinker) (D : SlowData5) : S5Reg D.toSlowData (BU1 S) := by
  refine ⟨fun x _ hB => ⟨(slowSm_of5 S D x hB).1.of_le (by first | exact ENat.LEInfty.out | exact WithTop.coe_le_coe.2 le_top), (slowSm_of5 S D x hB).2.of_le (by first | exact ENat.LEInfty.out | exact WithTop.coe_le_coe.2 le_top)⟩, ?_⟩
  obtain ⟨M, hM⟩ := pieces_bound D.psi3_piece 5 60
  obtain ⟨N, hN⟩ := pieces_bound D.h2_piece 5 60
  refine ⟨max M N, fun x hx hB => ?_⟩
  have h1 : ∀ b ∈ slowBreaksPos, x ≠ b := fun b hb e => hB (e ▸ (mem_BU1 S hb).1)
  have h0 : x ≠ 0 := h1 0 (by simp [slowBreaksPos])
  exact ⟨(hM x hx h0 h1).trans (le_max_left _ _), (hN x hx h0 h1).trans (le_max_right _ _)⟩

/-- info: 'CWFlow.Hairclip.Redux2.s5Reg_of5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s5Reg_of5
end CWFlow.Hairclip.Redux2
