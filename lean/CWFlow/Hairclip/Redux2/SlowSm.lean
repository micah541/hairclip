import CWFlow.Hairclip.Redux.LamSmooth
import CWFlow.Hairclip.U1.Defs

/-!
# REDUX2: `SlowSm D (BU1 S)` for every `SlowData5` (no certificate)

Off the finite set `BU1 S` the slow functions are `C^∞`: on `x > 0` they equal a smooth function on a piece that is a neighbourhood of `x`; on `x < 0` they are even.
The case list was generated; the file is the source.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.U1 CWFlow.Hairclip.Redux

theorem piece_nhds {x : ℝ} (h0 : 0 < x) (hn : ∀ b ∈ slowBreaksPos, x ≠ b) : ∃ J ∈ slowPieces, J ∈ 𝓝 x := by
  have mp : ∀ p ∈ slowBreaksPos.zip slowBreaksPos.tail, Icc p.1 p.2 ∈ slowPieces := fun p hp =>
    List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  rcases lt_or_gt_of_ne (hn (1/2) (by simp [slowBreaksPos])) with h | h1
  · exact ⟨_, mp (0, 1/2) (by simp [slowBreaksPos]), Icc_mem_nhds h0 h⟩
  rcases lt_or_gt_of_ne (hn (1) (by simp [slowBreaksPos])) with h | h2
  · exact ⟨_, mp (1/2, 1) (by simp [slowBreaksPos]), Icc_mem_nhds h1 h⟩
  rcases lt_or_gt_of_ne (hn (3/2) (by simp [slowBreaksPos])) with h | h3
  · exact ⟨_, mp (1, 3/2) (by simp [slowBreaksPos]), Icc_mem_nhds h2 h⟩
  rcases lt_or_gt_of_ne (hn (2) (by simp [slowBreaksPos])) with h | h4
  · exact ⟨_, mp (3/2, 2) (by simp [slowBreaksPos]), Icc_mem_nhds h3 h⟩
  rcases lt_or_gt_of_ne (hn (5/2) (by simp [slowBreaksPos])) with h | h5
  · exact ⟨_, mp (2, 5/2) (by simp [slowBreaksPos]), Icc_mem_nhds h4 h⟩
  rcases lt_or_gt_of_ne (hn (3) (by simp [slowBreaksPos])) with h | h6
  · exact ⟨_, mp (5/2, 3) (by simp [slowBreaksPos]), Icc_mem_nhds h5 h⟩
  rcases lt_or_gt_of_ne (hn (7/2) (by simp [slowBreaksPos])) with h | h7
  · exact ⟨_, mp (3, 7/2) (by simp [slowBreaksPos]), Icc_mem_nhds h6 h⟩
  rcases lt_or_gt_of_ne (hn (4) (by simp [slowBreaksPos])) with h | h8
  · exact ⟨_, mp (7/2, 4) (by simp [slowBreaksPos]), Icc_mem_nhds h7 h⟩
  rcases lt_or_gt_of_ne (hn (5) (by simp [slowBreaksPos])) with h | h9
  · exact ⟨_, mp (4, 5) (by simp [slowBreaksPos]), Icc_mem_nhds h8 h⟩
  rcases lt_or_gt_of_ne (hn (6) (by simp [slowBreaksPos])) with h | h10
  · exact ⟨_, mp (5, 6) (by simp [slowBreaksPos]), Icc_mem_nhds h9 h⟩
  rcases lt_or_gt_of_ne (hn (7) (by simp [slowBreaksPos])) with h | h11
  · exact ⟨_, mp (6, 7) (by simp [slowBreaksPos]), Icc_mem_nhds h10 h⟩
  rcases lt_or_gt_of_ne (hn (8) (by simp [slowBreaksPos])) with h | h12
  · exact ⟨_, mp (7, 8) (by simp [slowBreaksPos]), Icc_mem_nhds h11 h⟩
  rcases lt_or_gt_of_ne (hn (10) (by simp [slowBreaksPos])) with h | h13
  · exact ⟨_, mp (8, 10) (by simp [slowBreaksPos]), Icc_mem_nhds h12 h⟩
  rcases lt_or_gt_of_ne (hn (12) (by simp [slowBreaksPos])) with h | h14
  · exact ⟨_, mp (10, 12) (by simp [slowBreaksPos]), Icc_mem_nhds h13 h⟩
  rcases lt_or_gt_of_ne (hn (14) (by simp [slowBreaksPos])) with h | h15
  · exact ⟨_, mp (12, 14) (by simp [slowBreaksPos]), Icc_mem_nhds h14 h⟩
  rcases lt_or_gt_of_ne (hn (17) (by simp [slowBreaksPos])) with h | h16
  · exact ⟨_, mp (14, 17) (by simp [slowBreaksPos]), Icc_mem_nhds h15 h⟩
  rcases lt_or_gt_of_ne (hn (20) (by simp [slowBreaksPos])) with h | h17
  · exact ⟨_, mp (17, 20) (by simp [slowBreaksPos]), Icc_mem_nhds h16 h⟩
  rcases lt_or_gt_of_ne (hn (23) (by simp [slowBreaksPos])) with h | h18
  · exact ⟨_, mp (20, 23) (by simp [slowBreaksPos]), Icc_mem_nhds h17 h⟩
  rcases lt_or_gt_of_ne (hn (26) (by simp [slowBreaksPos])) with h | h19
  · exact ⟨_, mp (23, 26) (by simp [slowBreaksPos]), Icc_mem_nhds h18 h⟩
  rcases lt_or_gt_of_ne (hn (28) (by simp [slowBreaksPos])) with h | h20
  · exact ⟨_, mp (26, 28) (by simp [slowBreaksPos]), Icc_mem_nhds h19 h⟩
  exact ⟨Ici 28, List.mem_append_right _ (List.mem_singleton.2 rfl), Ici_mem_nhds h20⟩

theorem smooth_of_piece {f : ℝ → ℝ} (hf : ∀ J ∈ slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧ EqOn f g J)
    (he : ∀ x, f (-x) = f x) {x : ℝ} (hx : x ≠ 0) (hp : ∀ b ∈ slowBreaksPos, x ≠ b) (hm : ∀ b ∈ slowBreaksPos, x ≠ -b) : ContDiffAt ℝ ∞ f x := by
  have pos : ∀ y : ℝ, 0 < y → (∀ b ∈ slowBreaksPos, y ≠ b) → ContDiffAt ℝ ∞ f y := fun y h0 hn => by
    obtain ⟨J, hJ, hy⟩ := piece_nhds h0 hn
    obtain ⟨O, g, hO, hJO, hg, e⟩ := hf J hJ
    exact (hg.contDiffAt (hO.mem_nhds (hJO (mem_of_mem_nhds hy)))).congr_of_eventuallyEq (eventually_of_mem hy e)
  rcases lt_or_gt_of_ne hx with h | h
  · have k := pos (-x) (by linarith) fun b hb e => hm b hb (by linarith)
    have e : f = fun y => f (-y) := funext fun y => (he y).symm
    rw [e]
    exact k.comp x contDiffAt_id.neg
  · exact pos x h hp

theorem mem_BU1 (S : Shrinker) {b : ℝ} (hb : b ∈ slowBreaksPos) : b ∈ BU1 S ∧ -b ∈ BU1 S := by
  have h : b ∈ BU1pos S := List.mem_append_left _ hb
  constructor <;> simp only [BU1, List.mem_toFinset, List.mem_append, List.mem_map]
  · exact Or.inl h
  · exact Or.inr ⟨b, h, rfl⟩

/-- **`SlowSm`** for the breakpoint set of the main theorem. -/
theorem slowSm_of5 (S : Shrinker) (D : SlowData5) : SlowSm D.toSlowData (BU1 S) := fun x hx => by
  have h1 : ∀ b ∈ slowBreaksPos, x ≠ b := fun b hb e => hx (e ▸ (mem_BU1 S hb).1)
  have h2 : ∀ b ∈ slowBreaksPos, x ≠ -b := fun b hb e => hx (e ▸ (mem_BU1 S hb).2)
  have h0 : x ≠ 0 := h1 0 (by simp [slowBreaksPos])
  exact ⟨smooth_of_piece D.psi3_piece D.psi3_even h0 h1 h2, smooth_of_piece D.h2_piece D.h2_even h0 h1 h2⟩

/-- info: 'CWFlow.Hairclip.Redux2.slowSm_of5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slowSm_of5
end CWFlow.Hairclip.Redux2
