import CWFlow.Hairclip.SDDef.Herm
import CWFlow.Hairclip.SDDef.Glue

/-!
# SDDEF unit Spline: the generic construction of `c4fun.py` (`class C4`)

Records: `s1spec/writeup/lean_wp/TAKEOVER/SDDEF/`.
Data: `N` pieces with breakpoints `br 0 < br 1 < ⋯ < br N`, raw pieces `P e` (smooth on `ℝ`), and a far-field
extension `E` (smooth on `(aE, ∞)`, `aE < br N`). Exactly as in `C4.__init__`:

* `Hl 0 = (0, −P₀′(br 0), 0, −P₀‴(br 0), 0)` (imposes `u′(0) = u‴(0) = 0`);
* `Hl e d = P_{e−1}^{(d)}(br e) − P_e^{(d)}(br e)` for `e ≥ 1` (raw jets of both neighbours);
* `Hr (N−1) d = E^{(d)}(br N) − P_{N−1}^{(d)}(br N)`, all other `Hr = 0`;
* piece `e` is `Q e = P e + corr (Hl e) (Hr e) (br e) (br (e+1) − br e)`;
* `spl 0` is `Q e` on `[br e, br (e+1)]` and `E` on `[br N, ∞)`.

`spl_contDiff`: `spl 0 ∈ C⁴(ℝ)`; `spl_eq_Q`, `spl_eq_E`: the piece equalities; `spl_d1`, `spl_d3`: `u′ = u‴ = 0` at
`br 0`. All of this holds for any coefficients: the matching is the Hermite basis identities.
-/

open Set Finset Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.SDDef

variable (N : ℕ) (br : ℕ → ℝ) (P : ℕ → ℝ → ℝ) (E : ℝ → ℝ)

/-- Left jet corrections (`C4.Hl`). -/
def Hl (e d : ℕ) : ℝ :=
  if e = 0 then (if d = 1 ∨ d = 3 then -iteratedDeriv d (P 0) (br 0) else 0)
  else iteratedDeriv d (P (e - 1)) (br e) - iteratedDeriv d (P e) (br e)

/-- Right jet corrections (`C4.Hr`: only the last piece, matching the extension at `br N`). -/
def Hr (e d : ℕ) : ℝ :=
  if e + 1 = N then iteratedDeriv d E (br N) - iteratedDeriv d (P e) (br N) else 0

/-- The corrected piece `e` (`C4.piece_jets` = raw + correction). -/
def Q (e : ℕ) (x : ℝ) : ℝ := P e x + corr (Hl br P e) (Hr N br P E e) (br e) (br (e + 1) - br e) x

/-- The function from piece `e` onwards. -/
def spl (e : ℕ) : ℝ → ℝ :=
  if h : e < N then glue (br (e + 1)) (Q N br P E e) (spl (e + 1)) else E
termination_by N - e

theorem spl_lt {e : ℕ} (h : e < N) : spl N br P E e = glue (br (e + 1)) (Q N br P E e) (spl N br P E (e + 1)) := by
  rw [spl, dif_pos h]

theorem spl_N : spl N br P E N = E := by
  rw [spl, dif_neg (lt_irrefl N)]

variable {N br P E}
variable {aE : ℝ} (hP : ∀ e, ContDiff ℝ ∞ (P e)) (hE : ContDiffOn ℝ ∞ E (Ioi aE)) (haE : aE < br N)
  (hbr : ∀ e < N, br e < br (e + 1))
/-- `n ≤ ∞` for natural `n`. -/
theorem nat_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n

include hP

omit hP in
theorem Q_eq (e : ℕ) : Q N br P E e = P e + corr (Hl br P e) (Hr N br P E e) (br e) (br (e + 1) - br e) := rfl

theorem contDiff_Q (e : ℕ) : ContDiff ℝ ∞ (Q N br P E e) := by
  rw [Q_eq]; exact (hP e).add (contDiff_corr _ _ _ _)

theorem Q_jet (e k : ℕ) (x : ℝ) : iteratedDeriv k (Q N br P E e) x =
    iteratedDeriv k (P e) x + iteratedDeriv k (corr (Hl br P e) (Hr N br P E e) (br e) (br (e + 1) - br e)) x := by
  rw [Q_eq]
  exact iteratedDeriv_add (((hP e).of_le (nat_le_infty _)).contDiffAt)
    (((contDiff_corr _ _ _ _).of_le (nat_le_infty _)).contDiffAt)

include hbr

theorem Q_jet_left {e : ℕ} (he : e < N) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (Q N br P E e) (br e) = iteratedDeriv k (P e) (br e) + Hl br P e k := by
  rw [Q_jet hP, corr_jet_left _ _ _ (sub_ne_zero.2 (hbr e he).ne') hk]

theorem Q_jet_right {e : ℕ} (he : e < N) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (Q N br P E e) (br (e + 1)) = iteratedDeriv k (P e) (br (e + 1)) + Hr N br P E e k := by
  rw [Q_jet hP]
  have := corr_jet_right (Hl br P e) (Hr N br P E e) (br e) (sub_ne_zero.2 (hbr e he).ne') hk
  rw [add_sub_cancel] at this
  rw [this]

theorem match_inner {e : ℕ} (he : e + 1 < N) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (Q N br P E e) (br (e + 1)) = iteratedDeriv k (Q N br P E (e + 1)) (br (e + 1)) := by
  rw [Q_jet_right hP hbr (by omega) hk, Q_jet_left hP hbr he hk]
  simp only [Hr, Hl, show e + 1 ≠ N by omega, if_false, Nat.add_one_ne_zero, Nat.add_sub_cancel]
  ring

theorem match_last {e : ℕ} (he : e + 1 = N) {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (Q N br P E e) (br N) = iteratedDeriv k E (br N) := by
  have := Q_jet_right (E := E) hP hbr (show e < N by omega) hk
  rw [he] at this
  rw [this]
  simp only [Hr, he, if_true]
  ring

omit hP in
theorem br_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : br i ≤ br j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (hbr j (by omega)).le

include hE haE

/-- The induction claim for `spl e`, `e ≤ N`. -/
theorem spl_claim : ∀ m e, e + m = N →
    (e < N → ContDiff ℝ 4 (spl N br P E e)) ∧
    (e < N → ∀ x ≤ br (e + 1), spl N br P E e x = Q N br P E e x) ∧
    (∀ j, e ≤ j → j < N → ∀ x ∈ Icc (br j) (br (j + 1)), spl N br P E e x = Q N br P E j x) ∧
    (∀ x, br N ≤ x → spl N br P E e x = E x)
  | 0, e, h => by
    simp only [Nat.add_zero] at h
    subst h
    refine ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun j h1 h2 => absurd h2 (by omega), ?_⟩
    intro x _; rw [spl_N]
  | m + 1, e, h => by
    have he : e < N := by omega
    obtain ⟨ihA, ihB, ihC, ihD⟩ := spl_claim m (e + 1) (by omega)
    rw [spl_lt N br P E he]
    -- jets of the right part at `br (e+1)`
    have hjet : ∀ k < 5, iteratedDeriv k (Q N br P E e) (br (e + 1)) = iteratedDeriv k (spl N br P E (e + 1)) (br (e + 1)) := by
      intro k hk
      by_cases hN : e + 1 = N
      · subst hN
        rw [spl_N]
        exact match_last hP hbr rfl hk
      · have hlt : e + 1 < N := by omega
        rw [match_inner hP hbr hlt hk]
        refine (Filter.EventuallyEq.iteratedDeriv_eq k ?_).symm
        filter_upwards [Iio_mem_nhds (hbr (e + 1) hlt)] with y hy using ihB hlt y (le_of_lt hy)
    have h0 : Q N br P E e (br (e + 1)) = spl N br P E (e + 1) (br (e + 1)) := by
      simpa using hjet 0 (by norm_num)
    refine ⟨fun _ => ?_, fun _ x hx => glue_of_le hx, ?_, ?_⟩
    · by_cases hN : e + 1 = N
      · refine contDiff_glue (a := aE) (by rw [hN]; exact haE) 4 _ _ ((contDiff_Q hP e).of_le (nat_le_infty _)) ?_
          (fun k hk => hjet k (by omega))
        rw [hN, spl_N]; exact hE.of_le (nat_le_infty _)
      · refine contDiff_glue (a := br (e + 1) - 1) (by linarith) 4 _ _ ((contDiff_Q hP e).of_le (nat_le_infty _))
          (ihA (by omega)).contDiffOn (fun k hk => hjet k (by omega))
    · intro j hj1 hj2 x hx
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · exact glue_of_le hx.2
      · rw [glue_of_ge h0 ((br_mono hbr (show e + 1 ≤ j by omega) hj2.le).trans hx.1)]
        exact ihC j (by omega) hj2 x hx
    · intro x hx
      rw [glue_of_ge h0 ((br_mono hbr (show e + 1 ≤ N by omega) le_rfl).trans hx)]
      exact ihD x hx

variable (hN : 0 < N)
include hN

theorem spl_contDiff : ContDiff ℝ 4 (spl N br P E 0) :=
  (spl_claim hP hE haE hbr N 0 (by omega)).1 hN

omit hN in
theorem spl_eq_Q {j : ℕ} (hj : j < N) : EqOn (spl N br P E 0) (Q N br P E j) (Icc (br j) (br (j + 1))) :=
  fun x hx => (spl_claim hP hE haE hbr N 0 (by omega)).2.2.1 j (Nat.zero_le j) hj x hx

omit hN in
theorem spl_eq_E : EqOn (spl N br P E 0) E (Ici (br N)) :=
  fun x hx => (spl_claim hP hE haE hbr N 0 (by omega)).2.2.2 x hx

theorem spl_jet0 {k : ℕ} (hk : k < 5) :
    iteratedDeriv k (spl N br P E 0) (br 0) = iteratedDeriv k (P 0) (br 0) + Hl br P 0 k := by
  rw [← Q_jet_left hP hbr hN hk]
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [Iio_mem_nhds (hbr 0 hN)] with y hy using
    (spl_claim hP hE haE hbr N 0 (by omega)).2.1 hN y (le_of_lt hy)

theorem spl_d1 : iteratedDeriv 1 (spl N br P E 0) (br 0) = 0 := by
  rw [spl_jet0 hP hE haE hbr hN (by norm_num)]; simp [Hl]

theorem spl_d3 : iteratedDeriv 3 (spl N br P E 0) (br 0) = 0 := by
  rw [spl_jet0 hP hE haE hbr hN (by norm_num)]; simp [Hl]

/-- info: 'CWFlow.Hairclip.SDDef.spl_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spl_contDiff
/-- info: 'CWFlow.Hairclip.SDDef.spl_eq_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spl_eq_Q
/-- info: 'CWFlow.Hairclip.SDDef.spl_eq_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spl_eq_E
/-- info: 'CWFlow.Hairclip.SDDef.spl_d1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spl_d1
/-- info: 'CWFlow.Hairclip.SDDef.spl_d3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spl_d3

end CWFlow.Hairclip.SDDef
