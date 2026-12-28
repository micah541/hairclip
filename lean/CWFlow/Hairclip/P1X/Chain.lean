import CWFlow.Hairclip.P1X.Time

/-!
# P1X: the chain of time pieces

`TAKEOVER/P1X/DESIGN.md` §6.  `Run`: finitely many time pieces `[t i, t (i+1)]`, each with its own centre `c i` (explicit functions) and
numbers `N i`.  All fields are about the centres and about numbers; no unknown solution occurs.  `run_bound`: every solution that starts
near the first centre stays near the centres as long as it exists.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1X

theorem Arith.shorten {ε : ℝ} {N : Nums} (h : Arith ε N) {b' : ℝ} (h1 : N.a ≤ b') (h2 : b' ≤ N.b) : Arith ε { N with b := b' } := by
  refine ⟨h1, h.ε0, h.μ0, h.r00, h.L0, h.Λ0, h.A00, h.Q00, h.s0, h.small, lt_of_le_of_lt ?_ h.growth, h.box, h.QΛ, h.Q01, h.QL, h.Qr, h.int⟩
  have m0 : 0 ≤ N.μ + ((N.T 0 + N.s 1) * N.s 1 + 2 * N.T 1 * N.s 0) ^ 2 / (2 * ε) :=
    add_nonneg h.μ0 (div_nonneg (sq_nonneg _) (by linarith [h.ε0]))
  have := h.A00; have := h.r00
  have h3 : 0 ≤ b' - N.a := sub_nonneg.2 h1
  dsimp only
  gcongr

/-- The certified run: centres `c i` with time derivatives `cs i`, numbers `N i`. -/
structure Run (ε : ℝ) (n : ℕ) (t : ℕ → ℝ) (c cs : ℕ → ℕ → ℝ → ℝ → ℝ) (N : ℕ → Nums) : Prop where
  t0 : t 0 = 0
  a : ∀ i < n, (N i).a = t i
  b : ∀ i < n, (N i).b = t (i + 1)
  arith : ∀ i < n, Arith ε (N i)
  cJ : ∀ i < n, JF (c i)
  csJ : ∀ i < n, JF (cs i)
  dc : ∀ i < n, ∀ j, ∀ σ ∈ Ioo (t i) (t (i + 1)), ∀ x, HasDerivAt (fun s => c i j s x) (cs i j σ x) σ
  T : ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), ∀ j < 5, ∀ x ∈ Icc 0 π, |kj (c i) j σ x| ≤ (N i).T j
  r0 : ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), nm (res (c i) (cs i) 0 σ) ≤ (N i).r0
  r3 : ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), nm (res (c i) (cs i) 3 σ) ≤ (N i).r3
  rate : ∀ i < n, ∀ σ ∈ Ioo (t i) (t (i + 1)), ∃ (m : ℕ) (g : ℕ → ℝ) (P dP : Fin 4 → Fin 4 → ℝ → ℝ),
    Rate (fun j => kj (c i) j σ) ε (N i).μ m g P dP
  jump0 : ∀ i, i + 1 < n → (N i).A1 + nm (fun x => c i 0 (t (i + 1)) x - c (i + 1) 0 (t (i + 1)) x) ≤ (N (i + 1)).A0
  jump5 : ∀ i, i + 1 < n → (N i).Q1 + nm (fun x => c i 5 (t (i + 1)) x - c (i + 1) 5 (t (i + 1)) x) ≤ (N (i + 1)).Q0

variable {ε : ℝ} {n : ℕ} {t : ℕ → ℝ} {c cs : ℕ → ℕ → ℝ → ℝ → ℝ} {N : ℕ → Nums} {u : ℕ → ℝ → ℝ → ℝ}

theorem Run.le (h : Run ε n t c cs N) {i : ℕ} (hi : i < n) : t i ≤ t (i + 1) := by
  have := (h.arith i hi).ab
  rwa [h.a i hi, h.b i hi] at this

theorem Run.nonneg (h : Run ε n t c cs N) : ∀ i ≤ n, 0 ≤ t i := by
  intro i
  induction i with
  | zero => intro _; exact h.t0.ge
  | succ i ih => intro hi; exact (ih (by omega)).trans (h.le (by omega))

/-- **Every solution on `[0, s]` stays near the centres.** -/
theorem run_bound (h : Run ε n t c cs N) {s : ℝ} (hu : JF u)
    (du : ∀ σ ∈ Ioo 0 s, ∀ x, HasDerivAt (fun s => u 0 s x) (Rj u 0 σ x) σ)
    (h0 : nm (fun x => u 0 0 x - c 0 0 0 x) ≤ (N 0).A0) (h5 : nm (fun x => u 5 0 x - c 0 5 0 x) ≤ (N 0).Q0) :
    ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), σ ≤ s →
      nm (fun x => u 0 σ x - c i 0 σ x) < (N i).A1 ∧ nm (fun x => u 5 σ x - c i 5 σ x) < (N i).Q1 := by
  have sl : ∀ {v : ℕ → ℝ → ℝ → ℝ}, JF v → ∀ j τ, Continuous (v j τ) := fun hv j τ => (hv.sj τ).cont j
  -- one piece
  have step : ∀ i < n, t i ≤ s → nm (fun x => u 0 (t i) x - c i 0 (t i) x) ≤ (N i).A0 → nm (fun x => u 5 (t i) x - c i 5 (t i) x) ≤ (N i).Q0 →
      ∀ σ ∈ Icc (t i) (t (i + 1)), σ ≤ s →
        nm (fun x => u 0 σ x - c i 0 σ x) < (N i).A1 ∧ nm (fun x => u 5 σ x - c i 5 σ x) < (N i).Q1 := by
    intro i hi his e0 e5 σ hσ hσs
    have ha := h.a i hi
    have hb := h.b i hi
    have hm : t i ≤ min (t (i + 1)) s := le_min (h.le hi) his
    set M : Nums := { N i with b := min (t (i + 1)) s } with hM
    have hA : Arith ε M := (h.arith i hi).shorten (by rw [ha]; exact hm) (by rw [hb]; exact min_le_left _ _)
    have k1 : Icc M.a M.b ⊆ Icc (t i) (t (i + 1)) := by
      intro τ hτ; simp only [hM, ha] at hτ; exact ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have k2 : Ioo M.a M.b ⊆ Ioo (t i) (t (i + 1)) := by
      intro τ hτ; simp only [hM, ha] at hτ; exact ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    have k3 : Ioo M.a M.b ⊆ Ioo 0 s := by
      intro τ hτ; simp only [hM, ha] at hτ; exact ⟨(h.nonneg i hi.le).trans_lt hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
    have hp : Piece ε M (kj (c i)) (fun j σ x => u j σ x - c i j σ x) (res (c i) (cs i)) :=
      piece_of hu (h.cJ i hi) (h.csJ i hi) (fun τ hτ => du τ (k3 hτ)) (fun j τ hτ => h.dc i hi j τ (k2 hτ))
        (fun τ hτ => h.T i hi τ (k1 hτ)) (fun τ hτ => h.r0 i hi τ (k1 hτ)) (fun τ hτ => h.r3 i hi τ (k1 hτ))
        (fun τ hτ => h.rate i hi τ (k2 hτ))
    have ha' : M.a = t i := ha
    exact piece hA hp (by rw [ha']; exact e0) (by rw [ha']; exact e5) σ ⟨by rw [ha']; exact hσ.1, le_min hσ.2 hσs⟩
  intro i
  induction i with
  | zero =>
    intro hi σ hσ hs
    have ht := h.t0
    exact step 0 hi (hσ.1.trans hs) (by rw [ht]; exact h0) (by rw [ht]; exact h5) σ hσ hs
  | succ i ih =>
    intro hi σ hσ hs
    have h1 : t (i + 1) ≤ s := hσ.1.trans hs
    obtain ⟨p, q⟩ := ih (by omega) (t (i + 1)) (right_mem_Icc.2 (h.le (by omega))) h1
    have tri : ∀ j, nm (fun x => u j (t (i + 1)) x - c (i + 1) j (t (i + 1)) x) ≤
        nm (fun x => u j (t (i + 1)) x - c i j (t (i + 1)) x) + nm (fun x => c i j (t (i + 1)) x - c (i + 1) j (t (i + 1)) x) := by
      intro j
      have e : (fun x => u j (t (i + 1)) x - c (i + 1) j (t (i + 1)) x) =
          fun x => (u j (t (i + 1)) x - c i j (t (i + 1)) x) + (c i j (t (i + 1)) x - c (i + 1) j (t (i + 1)) x) := by funext x; ring
      rw [e]
      exact nm_add ((sl hu j _).sub (sl (h.cJ i (by omega)) j _)) ((sl (h.cJ i (by omega)) j _).sub (sl (h.cJ (i + 1) hi) j _))
    refine step (i + 1) hi h1 ?_ ?_ σ hσ hs
    · exact (tri 0).trans (le_trans (by linarith) (h.jump0 i hi))
    · exact (tri 5).trans (le_trans (by linarith) (h.jump5 i hi))

/-- The same in sup norms. -/
theorem run_sup (h : Run ε n t c cs N) {s : ℝ} (hu : JF u)
    (du : ∀ σ ∈ Ioo 0 s, ∀ x, HasDerivAt (fun s => u 0 s x) (Rj u 0 σ x) σ)
    (h0 : nm (fun x => u 0 0 x - c 0 0 0 x) ≤ (N 0).A0) (h5 : nm (fun x => u 5 0 x - c 0 5 0 x) ≤ (N 0).Q0) :
    ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), σ ≤ s → ∀ j < 5, ∀ x ∈ Icc 0 π, |u j σ x - c i j σ x| ≤ (N i).s j := by
  intro i hi σ hσ hs
  obtain ⟨p, q⟩ := run_bound h hu du h0 h5 i hi σ hσ hs
  have hA := h.arith i hi
  have hz : SJ fun j x => u j σ x - c i j σ x := fun j x => (hu.sj σ j x).sub ((h.cJ i hi).sj σ j x)
  have hE : PEnd fun j x => u j σ x - c i j σ x := fun m => by
    have h1 := hu.pe σ m
    have h2 := (h.cJ i hi).pe σ m
    simp only at h1 h2 ⊢
    rw [h1.1, h1.2, h2.1, h2.2]; simp
  exact sup_of_norms hz hE hA.Λ0 p.le (q.le.trans hA.QΛ) hA.s0 hA.box

/-- The `L²` norms of the derivatives. -/
theorem run_nm (h : Run ε n t c cs N) {s : ℝ} (hu : JF u)
    (du : ∀ σ ∈ Ioo 0 s, ∀ x, HasDerivAt (fun s => u 0 s x) (Rj u 0 σ x) σ)
    (h0 : nm (fun x => u 0 0 x - c 0 0 0 x) ≤ (N 0).A0) (h5 : nm (fun x => u 5 0 x - c 0 5 0 x) ≤ (N 0).Q0) :
    ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), σ ≤ s → ∀ j ≤ 5, nm (fun x => u j σ x - c i j σ x) ≤ (N i).Λ ^ j * (N i).A1 := by
  intro i hi σ hσ hs
  obtain ⟨p, q⟩ := run_bound h hu du h0 h5 i hi σ hσ hs
  have hA := h.arith i hi
  have hz : SJ fun j x => u j σ x - c i j σ x := fun j x => (hu.sj σ j x).sub ((h.cJ i hi).sj σ j x)
  have hE : PEnd fun j x => u j σ x - c i j σ x := fun m => by
    have h1 := hu.pe σ m
    have h2 := (h.cJ i hi).pe σ m
    simp only at h1 h2 ⊢
    rw [h1.1, h1.2, h2.1, h2.2]; simp
  exact interp hz hE hA.Λ0 p.le (q.le.trans hA.QΛ)

/-- info: 'CWFlow.Hairclip.P1X.run_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_sup

end CWFlow.Hairclip.P1X
