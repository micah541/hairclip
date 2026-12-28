import CWFlow.Hairclip.P1F.Trap
import CWFlow.Hairclip.P1F.RateF

/-!
# P1F 7: the early-phase premise as finite inequalities, data of `P1X.P1Cert`

`P1CertF`: there are finite arrays (integer coefficients of the centres, rational times, numbers `Nums`, nodal data of the Riccati functions) such that finitely many
inequalities between explicit finite sums hold.  No derivative, integral, supremum or function of a continuous variable occurs in the clauses.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P1F
open P1X Cert4Split

/-- Coefficients cut at `M`. -/
def ext (M : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ := if n ≤ M then a n else 0

theorem SS_ext {M M' : ℕ} (h : M ≤ M') (a : ℕ → ℝ) (j : ℕ) (x : ℝ) : SS M a j x = SS M' (ext M a) j x := by
  rw [← SS_mono h fun n hn => by unfold ext; rw [if_neg (not_le.2 hn)]]
  unfold SS ext
  exact Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Icc.1 hn).2]

theorem SS_diff (M M' : ℕ) (a b : ℕ → ℝ) (j : ℕ) (x : ℝ) : SS M a j x - SS M' b j x = SS (M + M') (fun n => ext M a n - ext M' b n) j x := by
  rw [SS_ext (Nat.le_add_right M M') a, SS_ext (Nat.le_add_left M' M) b, SS_sub]

/-- `L²` norm of the `j`-th derivative of a difference of two sine series. -/
def dl2 (M M' : ℕ) (a b : ℕ → ℝ) (j : ℕ) : ℝ := √(π / 2 * ∑ n ∈ Finset.Icc 1 (M + M'), (ext M a n - ext M' b n) ^ 2 * (n : ℝ) ^ (2 * j))
/-- `ℓ¹` norm. -/
def dl1 (M M' : ℕ) (a b : ℕ → ℝ) (j : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 (M + M'), |ext M a n - ext M' b n| * (n : ℝ) ^ j

theorem nm_diff (M M' : ℕ) (a b : ℕ → ℝ) (j : ℕ) : nm (fun x => SS M a j x - SS M' b j x) = dl2 M M' a b j := by
  rw [show (fun x => SS M a j x - SS M' b j x) = SS (M + M') (fun n => ext M a n - ext M' b n) j from funext fun x => SS_diff M M' a b j x, nm_SS]; rfl

/-- **The arrays.** -/
structure DataF where
  /-- number of time pieces, their end points, their slabs -/
  n : ℕ
  t : ℕ → ℚ
  S : ℕ → Slab
  N : ℕ → Nums
  /-- number of time nodes for the residual -/
  Nd : ℕ → ℕ
  β : ℚ
  e : ℚ
  w : ℕ → ℝ
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  /-- nodes and strip of the rectangle rule -/
  Nq : ℕ
  τ : ℚ
  /-- time cells of the rate certificate -/
  sp : ℕ → ℕ
  R : ℕ → ℕ → RD

namespace DataF
variable (D : DataF)

/-- Coefficients of the centre at the start and at the end of a piece. -/
def cA (i : ℕ) (n : ℕ) : ℝ := (D.S i).cn n ((D.S i).tau (D.t i))
def cB (i : ℕ) (n : ℕ) : ℝ := (D.S i).cn n ((D.S i).tau (D.t (i + 1)))
/-- Half length of a time cell of the rate certificate, in `s`. -/
def dl (i : ℕ) : ℝ := ((D.S i).tau (D.t (i + 1)) - (D.S i).tau (D.t i)) / (2 * D.sp i)
/-- Its centre. -/
def sm (i r : ℕ) : ℝ := (D.S i).tau (D.t i) + (2 * r + 1) * D.dl i
/-- Nodes of the rectangle rule. -/
def nq (j : ℕ) : ℝ := π / D.Nq + 2 * π * j / D.Nq
/-- The residual at a time node. -/
def rs (i ν j : ℕ) : ℝ := π / 2 * ((D.Nd i : ℝ) / (D.Nd i - 3 * (D.S i).K : ℕ)) *
  ∑ m ∈ Finset.Icc 1 ((D.S i).M + ((D.S i).M + (D.S i).M)), (D.S i).rh m (cos (ν * π / D.Nd i)) ^ 2 * (m : ℝ) ^ (2 * j)

/-- **The finite clauses.** -/
structure OK : Prop where
  n_pos : 0 < D.n
  t0 : D.t 0 = 0
  tn : D.t D.n = sigma96_q
  a : ∀ i < D.n, (D.N i).a = D.t i
  b : ∀ i < D.n, (D.N i).b = D.t (i + 1)
  arith : ∀ i < D.n, Arith (1 / 1024) (D.N i)
  h_pos : ∀ i < D.n, 0 < (D.S i).h
  inS : ∀ i < D.n, (D.S i).s0 ≤ D.t i ∧ D.t (i + 1) ≤ (D.S i).s0 + (D.S i).h
  T : ∀ i < D.n, ∀ j < 5, (D.S i).l1T j ≤ (D.N i).T j
  Nd : ∀ i < D.n, 3 * (D.S i).K < D.Nd i
  r30 : ∀ i < D.n, 0 ≤ (D.N i).r3
  r0 : ∀ i < D.n, ∀ ν ≤ D.Nd i, D.rs i ν 0 ≤ (D.N i).r0 ^ 2
  r3 : ∀ i < D.n, ∀ ν ≤ D.Nd i, D.rs i ν 3 ≤ (D.N i).r3 ^ 2
  sp : ∀ i < D.n, 0 < D.sp i
  rate : ∀ i < D.n, ∀ r < D.sp i, (D.R i r).OK (D.S i) (D.sm i r) (D.dl i) (D.N i).μ
  jump0 : ∀ i, i + 1 < D.n → (D.N i).A1 + dl2 (D.S i).M (D.S (i + 1)).M (D.cB i) (D.cA (i + 1)) 0 ≤ (D.N (i + 1)).A0
  jump5 : ∀ i, i + 1 < D.n → (D.N i).Q1 + dl2 (D.S i).M (D.S (i + 1)).M (D.cB i) (D.cA (i + 1)) 5 ≤ (D.N (i + 1)).Q0
  β_mem : C1.b2_lo_q ≤ D.β ∧ D.β ≤ C1.b2_hi_q
  Nq : 0 < D.Nq
  τ : 0 ≤ D.τ
  close : |π / D.Nq * ∑ j ∈ Finset.range D.Nq, cos (C1.phi0 D.β (D.nq j))| + rerr D.β D.τ D.Nq ≤ D.e
  slope : 3 / 2 + rerr D.β D.τ D.Nq ≤ π / D.Nq * ∑ j ∈ Finset.range D.Nq, (sin (C1.phi0 D.β (D.nq j)) * sin (2 * D.nq j))
  start0 : dl2 7800 (D.S 0).M (gc D.β) (D.cA 0) 0 + 2 * D.e ≤ (D.N 0).A0
  start5 : dl2 7800 (D.S 0).M (gc D.β) (D.cA 0) 5 + 64 * D.e ≤ (D.N 0).Q0
  w2 : ∀ i < D.n, √(π / 2 * ∑ k ∈ Finset.range ((D.S i).K + 1), ∑ l ∈ Finset.range ((D.S i).K + 1), |(D.S i).Gr k l|) ≤ D.w i
  mean : ∀ i < D.n, (D.S i).mean (D.t i) (D.t (i + 1)) ∈ Icc (D.lo i) (D.hi i)
  len_lo : (L96_lo_q : ℝ) ≤ (C1.L0_q : ℝ) * exp (-∑ i ∈ Finset.range D.n, (D.hi i + dm (D.N i) (D.w i) * (D.t (i + 1) - D.t i)))
  len_hi : (C1.L0_q : ℝ) * exp (-∑ i ∈ Finset.range D.n, (D.lo i - dm (D.N i) (D.w i) * (D.t (i + 1) - D.t i))) ≤ (L96_hi_q : ℝ)
  last : ∀ j : Fin 5, dl1 (D.S (D.n - 1)).M 2800 (D.cB (D.n - 1)) (lc modes96) j + (D.N (D.n - 1)).s j ≤ (e96 j : ℝ)

end DataF

/-- **The early-phase premise: finite arrays with finitely many inequalities.** -/
def P1CertF : Prop := ∃ D : DataF, D.OK

theorem modes96_range : ∀ p ∈ modes96, p.1 ∈ Finset.Icc 1 2800 := by
  have h : (modes96.all fun p => decide (1 ≤ p.1) && decide (p.1 ≤ 2800)) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact Finset.mem_Icc.2 this

/-- A point of a piece lies in one of its `N` time cells. -/
theorem time_cell {α γ s : ℝ} {N : ℕ} (hN : 0 < N) (h : α < γ) (hs : s ∈ Icc α γ) :
    ∃ r < N, ∃ u, |u| ≤ 1 ∧ s = α + (2 * r + 1) * ((γ - α) / (2 * N)) + (γ - α) / (2 * N) * u := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set d := (γ - α) / (2 * N) with hd
  have d0 : 0 < d := div_pos (by linarith) (by positivity)
  have e : 2 * N * d = γ - α := by rw [hd]; field_simp
  set y := (s - α) / (2 * d) with hy
  have y0 : 0 ≤ y := div_nonneg (by linarith [hs.1]) (by positivity)
  have ye : 2 * d * y = s - α := by rw [hy]; field_simp
  have yN : y ≤ N := by
    rw [hy, div_le_iff₀ (by positivity)]; nlinarith [hs.2]
  rcases lt_or_ge ⌊y⌋₊ N with h1 | h1
  · refine ⟨⌊y⌋₊, h1, 2 * y - 2 * ⌊y⌋₊ - 1, ?_, ?_⟩
    · have a := Nat.floor_le y0; have b := Nat.lt_floor_add_one y
      rw [abs_le]; constructor <;> linarith
    · linear_combination -ye
  · have a := Nat.floor_le y0
    have b : (N : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h1
    have yN' : y = N := le_antisymm yN (b.trans a)
    refine ⟨N - 1, by omega, 1, by simp, ?_⟩
    have : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
    rw [this]; rw [yN'] at ye; linear_combination -ye

theorem data_of_F {D : DataF} (h : D.OK) :
    P1Data D.n (fun i => (D.t i : ℝ)) (fun i => (D.S i).c) (fun i => (D.S i).cs) D.N D.β D.e D.w D.lo D.hi := by
  have hin : ∀ i < D.n, ∀ σ ∈ Icc (D.t i : ℝ) (D.t (i + 1)), (D.S i).tau σ ∈ Icc (-1 : ℝ) 1 := fun i hi σ hσ => by
    have a : ((D.S i).s0 : ℝ) ≤ D.t i := by exact_mod_cast (h.inS i hi).1
    have b : (D.t (i + 1) : ℝ) ≤ (D.S i).s0 + (D.S i).h := by exact_mod_cast (h.inS i hi).2
    exact (D.S i).tau_mem (h.h_pos i hi) (a.trans hσ.1) (hσ.2.trans b)
  have hπ : (fun j => D.nq j) = fun j : ℕ => π / D.Nq + 2 * π * j / D.Nq := rfl
  have τ0 : (0 : ℝ) ≤ D.τ := by exact_mod_cast h.τ
  have st : ∀ j, nm (fun x => iteratedDeriv j (C1.th0 D.β) x - (D.S 0).c j 0 x) = dl2 7800 (D.S 0).M (gc D.β) (D.cA 0) j := fun j => by
    rw [iter_SS (th0_SS D.β) j]
    have e : (D.S 0).c j 0 = SS (D.S 0).M (D.cA 0) j := by
      funext x; unfold Slab.c DataF.cA; rw [h.t0]; push_cast; rfl
    rw [e]; exact nm_diff _ _ _ _ _
  have jp : ∀ i j, nm (fun x => (D.S i).c j (D.t (i + 1)) x - (D.S (i + 1)).c j (D.t (i + 1)) x) = dl2 (D.S i).M (D.S (i + 1)).M (D.cB i) (D.cA (i + 1)) j := fun i j =>
    nm_diff _ _ _ _ _
  refine
    { run :=
        { t0 := by rw [h.t0]; simp
          a := h.a
          b := h.b
          arith := h.arith
          cJ := fun i _ => (D.S i).c_JF
          csJ := fun i _ => (D.S i).cs_JF
          dc := fun i _ j σ _ x => (D.S i).dc j σ x
          T := fun i hi σ hσ j hj x _ => ((D.S i).kj_abs j (hin i hi σ hσ) x).trans (h.T i hi j hj)
          r0 := fun i hi σ hσ => (D.S i).nm_res (h.Nd i hi) (by norm_num) (h.arith i hi).r00 (h.r0 i hi) (hin i hi σ hσ)
          r3 := fun i hi σ hσ => (D.S i).nm_res (h.Nd i hi) (by norm_num) (h.r30 i hi) (h.r3 i hi) (hin i hi σ hσ)
          rate := fun i hi σ hσ => ?_
          jump0 := fun i hi => by rw [jp]; exact h.jump0 i hi
          jump5 := fun i hi => by rw [jp]; exact h.jump5 i hi }
      n_pos := h.n_pos
      tn := by rw [h.tn]
      β_mem := ⟨by exact_mod_cast h.β_mem.1, by exact_mod_cast h.β_mem.2⟩
      close := ?_
      slope := ?_
      start0 := by have := st 0; rw [iteratedDeriv_zero] at this; rw [this]; exact h.start0
      start5 := by rw [st 5]; exact h.start5
      w2 := fun i hi σ hσ => ((D.S i).nm_k1 (hin i hi σ hσ)).trans (h.w2 i hi)
      mean := fun i hi => by rw [(D.S i).mean_eq (h.h_pos i hi)]; exact h.mean i hi
      len_lo := h.len_lo
      len_hi := h.len_hi
      last := fun j x _ => ?_ }
  · have hh : (0 : ℝ) < (D.S i).h := by exact_mod_cast h.h_pos i hi
    have lt : (D.S i).tau (D.t i) < (D.S i).tau (D.t (i + 1)) := by
      have : (D.t i : ℝ) < D.t (i + 1) := hσ.1.trans hσ.2
      unfold Slab.tau; gcongr
    have hs : (D.S i).tau σ ∈ Icc ((D.S i).tau (D.t i)) ((D.S i).tau (D.t (i + 1))) := by
      have a := hσ.1.le; have b := hσ.2.le
      unfold Slab.tau; constructor <;> gcongr
    obtain ⟨r, hr, u, hu, e⟩ := time_cell (h.sp i hi) lt hs
    obtain ⟨P, dP, hR⟩ := (h.rate i hi r hr).rate hu (σ := σ) e
    exact ⟨_, _, P, dP, hR⟩
  · have a := closure_rule (β := D.β) τ0 h.Nq (π / D.Nq)
    have b := h.close
    unfold DataF.nq at b
    have c := abs_sub_abs_le_abs_sub (C1.closureInt D.β) (π / D.Nq * ∑ j ∈ Finset.range D.Nq, cos (C1.phi0 D.β (π / D.Nq + 2 * π * j / D.Nq)))
    rw [abs_sub_comm] at c
    linarith
  · have a := slope_rule (β := D.β) τ0 h.Nq (π / D.Nq)
    have b := h.slope
    unfold DataF.nq at b
    linarith [(abs_le.1 a).2]
  · have e1 : iteratedDeriv (j : ℕ) thbar96 = SS 2800 (lc modes96) j := iter_SS (sinSum_SS modes96_range) j
    have e2 : D.n - 1 + 1 = D.n := Nat.sub_add_cancel h.n_pos
    have e3 : (D.S (D.n - 1)).c j (D.t D.n) x = SS (D.S (D.n - 1)).M (D.cB (D.n - 1)) j x := by unfold Slab.c DataF.cB; rw [e2]
    rw [e1, e3, SS_diff]
    exact (add_le_add (SS_abs _ _ _ _) le_rfl).trans (h.last j)

/-- **`P1CertF` gives the data of `P1X.P1Cert`** (`P1X.P1Cert` is defined in `Main/Final.lean`; `p1Cert_of_F` is in `P1F/Main.lean`). -/
theorem p1Data_of_F (h : P1CertF) : ∃ (n : ℕ) (t : ℕ → ℝ) (c cs : ℕ → ℕ → ℝ → ℝ → ℝ) (N : ℕ → Nums) (β e : ℝ) (w lo hi : ℕ → ℝ),
    P1Data n t c cs N β e w lo hi := by
  obtain ⟨D, hD⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, _, _, data_of_F hD⟩

/-- info: 'CWFlow.Hairclip.P1F.p1Data_of_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1Data_of_F

end CWFlow.Hairclip.P1F
