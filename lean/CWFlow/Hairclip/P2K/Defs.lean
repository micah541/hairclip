import CWFlow.Hairclip.P2.Coer
import CWFlow.Hairclip.ThetaL.Defs
import CWFlow.Hairclip.P2K.Weight
import CWFlow.Hairclip.P2K.Pieces
import CWFlow.Hairclip.P2K.T00
import CWFlow.Hairclip.P2K.T01
import CWFlow.Hairclip.P2K.T02
import CWFlow.Hairclip.P2K.T03
import CWFlow.Hairclip.P2K.T04
import CWFlow.Hairclip.P2K.T05
import CWFlow.Hairclip.P2K.T06
import CWFlow.Hairclip.P2K.T07
import CWFlow.Hairclip.P2K.T08
import CWFlow.Hairclip.P2K.T09
import CWFlow.Hairclip.P2K.T10
import CWFlow.Hairclip.P2K.T11

/-!
# P2K: the finite certificate `CoerCert` for the coercivity of the level-0 energy (step 4, slabs 2–180)

The base is an abstract function: for the slab `i` and the slab coordinate `s ∈ [-1, 1]`, `k i s j x` is the `j`-th `x`-derivative of the
scaled curvature (reflected beyond the far tip), `c i s` the scale rate, `X i s` the end of the cut-off zone (`1.9 ℓ`).

`CoerCert k c X` says, for each of the listed time pieces and every `s` in it:
* `CellCert`: on each of the 70 cells `[n/2, (n+1)/2)` the explicit symmetric `4 × 4` matrix `P2.Nm` (weight `rW, phW, ph1W`; the jets of `k`;
  `Q = ∫k′²`; the piece's table; rate `3/50`, reserve `1/20`) is positive semidefinite;
* `OutCert`: `X > 35`, `c ≥ 1/4` and on `[35, X]` five scalar inequalities for the jets of `k`.
No function `v` and no integral over a test function occurs.  Theorem: `P2K/Main.lean`, `coer_P2`.
Certification: `writeup/lean_wp/TAKEOVER/P2KL/scripts/cert_lean.py` (arb), which reads the tables and pieces from the Lean files.
-/

open Matrix Real

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.ThetaL (RTab eIx)

/-- The table as rational numbers. -/
def tb (R : RawT) : RTab where
  Y n e := (((R.y.getD n []).getD e 0 : ℤ) : ℝ) / 2 ^ 30
  C n e j := ((((R.c.getD n []).getD e []).getD j 0 : ℤ) : ℝ) / 2 ^ 30

def tabs : List RawT := [T00, T01, T02, T03, T04, T05, T06, T07, T08, T09, T10, T11]

def tabR (n : ℕ) : RawT := tabs.getD n T00

/-- `(1 - t) A + t B`. -/
def mixT (t : ℝ) (A B : RTab) : RTab where
  Y n e := (1 - t) * A.Y n e + t * B.Y n e
  C n e j := (1 - t) * A.C n e j + t * B.C n e j

def W4 (T : RTab) (n : ℕ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => T.w n (eIx i j) x
def dW4 (T : RTab) (n : ℕ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => T.dw n (eIx i j) x

/-- The table of a piece. -/
def Piece.T (p : Piece) : RTab := mixT ((p.t : ℝ) / 64) (tb (tabR p.n)) (tb (tabR (p.n + 1)))
/-- The slope parameter of a piece. -/
def Piece.β (p : Piece) : ℝ := (p.be : ℝ) / 2 ^ 40

/-- `α`, from continuity of `M_GG` at `x = 35`. -/
def alOf (T : RTab) (β X : ℝ) : ℝ := 1 / T.Y 70 9 - 1 / 8 - β * (√X - √35)

/-- Matrix cells on `[0, 35)`. -/
def CellCert (k : ℕ → ℝ → ℝ) (c : ℝ) (T : RTab) : Prop :=
  ∀ n : ℕ, n < 70 → ∀ x : ℝ, (n : ℝ) / 2 ≤ x → x < ((n : ℝ) + 1) / 2 → ∀ s : Fin 4 → ℝ,
    0 ≤ s ⬝ᵥ (P2.Nm rW phW ph1W k c (3 / 50) (fun _ => 1 / 20) (W4 T n) (dW4 T n) x) *ᵥ s

/-- Scalar inequalities on `[35, X]`. -/
structure OutCert (k : ℕ → ℝ → ℝ) (c X : ℝ) (T : RTab) (β : ℝ) : Prop where
  hX : 35 < X
  hc : 1 / 4 ≤ c
  al : 0 ≤ alOf T β X
  k0 : ∀ x : ℝ, 35 ≤ x → x ≤ X → |k 0 x| ≤ 7 / 125
  k3 : ∀ x : ℝ, 35 ≤ x → x ≤ X → |x * k 3 x| ≤ 3 / 1000
  k02 : ∀ x : ℝ, 35 ≤ x → x ≤ X → |k 0 x * k 2 x| ≤ 1 / 100000
  Q : ∀ x : ℝ, 35 ≤ x → x ≤ X → P2.Qf k x ≤ 17 / 25
  g : ∀ x : ℝ, 35 ≤ x → x ≤ X → 137 / 20 * (x * k 0 x ^ 2) ≤ alOf T β X * √35 + β * x

/-- **The premise.** -/
def CoerCert (k : ℕ → ℝ → ℕ → ℝ → ℝ) (c X : ℕ → ℝ → ℝ) : Prop :=
  ∀ p ∈ pieces, ∀ s : ℝ, (p.a : ℝ) / 1024 ≤ s → s ≤ (p.b : ℝ) / 1024 →
    CellCert (k p.sl s) (c p.sl s) p.T ∧ OutCert (k p.sl s) (c p.sl s) (X p.sl s) p.T p.β

/-! ### Integer facts about the tables and the list of pieces -/

/-- Row `x = 35` is the start of the outer formula, and `M_bb(0) ≥ 0`. -/
def chkT (R : RawT) : Bool :=
  (R.y.getD 70 []).take 9 == [0, 64424509, -53687091, 0, 0, -10737418240, 0, 0, 0] && decide (0 < (R.y.getD 70 []).getD 9 0)
    && decide (0 ≤ (R.y.getD 0 []).getD 2 0)

theorem tabs_ok : tabs.all chkT = true := by decide +kernel

def chkP (p : Piece) : Bool := decide (p.t ≤ 64) && decide (0 < p.be)

theorem pieces_ok : pieces.all chkP = true := by decide +kernel

/-- The pieces of slab `i` start at `cur` and join up to `1024`; then slab `i + 1` starts at `-1024`; the last slab is `180`. -/
def chain : List Piece → ℕ → ℤ → Bool
  | [], i, _ => i == 181
  | p :: l, i, cur => p.sl == i && p.a == cur && (if p.b = 1024 then chain l (i + 1) (-1024) else chain l i p.b)

theorem chain_ok : chain pieces 2 (-1024) = true := by decide +kernel

theorem chain_cover (l : List Piece) : ∀ (i : ℕ) (cur : ℤ), chain l i cur = true → ∀ (j : ℕ) (s : ℝ), j ≤ 180 → s ≤ 1 →
    ((i < j ∧ -1 ≤ s) ∨ (j = i ∧ (cur : ℝ) / 1024 ≤ s)) → ∃ p ∈ l, p.sl = j ∧ (p.a : ℝ) / 1024 ≤ s ∧ s ≤ (p.b : ℝ) / 1024 := by
  induction l with
  | nil => intro i cur h j s hj _ h2; simp only [chain, beq_iff_eq] at h; omega
  | cons p l ih =>
    intro i cur h j s hj hs h2
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h3⟩, h4⟩ := h
    by_cases hin : j = i ∧ (cur : ℝ) / 1024 ≤ s ∧ s ≤ (p.b : ℝ) / 1024
    · exact ⟨p, List.mem_cons_self, by rw [h1, hin.1], by rw [h3]; exact hin.2.1, hin.2.2⟩
    · split_ifs at h4 with hb
      · have : ∃ q ∈ l, q.sl = j ∧ (q.a : ℝ) / 1024 ≤ s ∧ s ≤ (q.b : ℝ) / 1024 := by
          refine ih (i + 1) (-1024) h4 j s hj hs ?_
          rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rcases (show i + 1 < j ∨ j = i + 1 by omega) with a | a
            · exact Or.inl ⟨a, a2⟩
            · exact Or.inr ⟨a, by push_cast; linarith⟩
          · exact absurd ⟨a1, a2, by rw [hb]; push_cast; linarith⟩ hin
        obtain ⟨q, m, r⟩ := this
        exact ⟨q, List.mem_cons_of_mem _ m, r⟩
      · have : ∃ q ∈ l, q.sl = j ∧ (q.a : ℝ) / 1024 ≤ s ∧ s ≤ (q.b : ℝ) / 1024 := by
          refine ih i p.b h4 j s hj hs ?_
          rcases h2 with a | ⟨a1, a2⟩
          · exact Or.inl a
          · refine Or.inr ⟨a1, ?_⟩
            by_contra hh
            exact hin ⟨a1, a2, (not_le.1 hh).le⟩
        obtain ⟨q, m, r⟩ := this
        exact ⟨q, List.mem_cons_of_mem _ m, r⟩

/-- **The pieces cover `[-1, 1]` for each of the slabs `2, …, 180`.** -/
theorem pieces_cover {i : ℕ} (h2 : 2 ≤ i) (h1 : i ≤ 180) {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) :
    ∃ p ∈ pieces, p.sl = i ∧ (p.a : ℝ) / 1024 ≤ s ∧ s ≤ (p.b : ℝ) / 1024 := by
  refine chain_cover pieces 2 (-1024) chain_ok i s h1 hs' ?_
  rcases h2.lt_or_eq with h | h
  · exact Or.inl ⟨h, hs⟩
  · exact Or.inr ⟨h.symm, by push_cast; linarith⟩

/-- info: 'CWFlow.Hairclip.P2K.pieces_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pieces_cover

end CWFlow.Hairclip.P2K
