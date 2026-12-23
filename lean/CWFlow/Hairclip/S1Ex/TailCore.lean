import CWFlow.Hairclip.S1Ex.TailAlg
import CWFlow.Hairclip.S1Ex.Sys

/-!
# S1Ex, far field (3): the enclosure `Tube` is invariant backward from any `σ = L`

Records: `s1spec/writeup/lean_wp/TAKEOVER/S1EX_T/LOG.md` §1–2. The independent variable is `μ`, `σ = 4μ³`.
`barrier` is a first-exit lemma; `core` applies it to `V`, `±A`, `±(q − σ)`. No constant depends on the start `m1`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex.Tail

/-- **First exit, backward.** Finitely many functions, all negative at `b`; at a point where all are `≤ 0`, those which
vanish are strictly increasing. Then all are negative on `[a, b]`. -/
theorem barrier {ι : Type*} [Finite ι] {φ : ι → ℝ → ℝ} {a b : ℝ} (hc : ∀ i, ContinuousOn (φ i) (Icc a b))
    (hb : ∀ i, φ i b < 0)
    (hd : ∀ t ∈ Icc a b, (∀ j, φ j t ≤ 0) → ∀ i, φ i t = 0 → ∃ d, 0 < d ∧ HasDerivWithinAt (φ i) d (Icc a b) t) :
    ∀ t ∈ Icc a b, ∀ i, φ i t < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t1, ht1, i1, hi1⟩ := hcon
  have hcl : IsClosed (⋃ i, (Icc a b ∩ φ i ⁻¹' Ici 0)) :=
    isClosed_iUnion_of_finite fun i => (hc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hK : IsCompact (⋃ i, (Icc a b ∩ φ i ⁻¹' Ici 0)) :=
    isCompact_Icc.of_isClosed_subset hcl (iUnion_subset fun i => inter_subset_left)
  obtain ⟨t, ht, hmax⟩ := hK.exists_isGreatest ⟨t1, mem_iUnion.2 ⟨i1, ht1, hi1⟩⟩
  obtain ⟨i, htI, hi⟩ := mem_iUnion.1 ht
  have hi : 0 ≤ φ i t := hi
  have htb : t < b := by
    refine lt_of_le_of_ne htI.2 fun h => ?_
    rw [h] at hi; exact absurd (hb i) (not_lt.2 hi)
  have hneg : ∀ s ∈ Ioc t b, ∀ j, φ j s < 0 := fun s hs j => by
    by_contra h
    exact absurd (hmax (mem_iUnion.2 ⟨j, ⟨htI.1.trans hs.1.le, hs.2⟩, not_lt.1 h⟩)) (not_le.2 hs.1)
  have hN : Icc a b ∈ 𝓝[>] t := mem_of_superset (Ioc_mem_nhdsGT htb) fun s hs => ⟨htI.1.trans hs.1.le, hs.2⟩
  have hev : ∀ᶠ s in 𝓝[>] t, s ∈ Ioc t b := Ioc_mem_nhdsGT htb
  have hle : ∀ j, φ j t ≤ 0 := fun j =>
    le_of_tendsto ((hc j t htI).mono_of_mem_nhdsWithin hN) (hev.mono fun s hs => (hneg s hs j).le)
  obtain ⟨d, hd0, hder⟩ := hd t htI hle i (le_antisymm (hle i) hi)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hder.mono_of_mem_nhdsWithin hN)
  obtain ⟨s, hs1, hs2⟩ := ((hs.eventually (lt_mem_nhds hd0)).and hev).exists
  rw [slope_def_field, le_antisymm (hle i) hi, sub_zero] at hs1
  have := hneg s hs2 i
  have h3 := div_neg_of_neg_of_pos this (sub_pos.2 hs2.1)
  linarith

/-! ### The scaled variables -/

/-- `t = 1/(3μ⁴)` -/
def tt (μ : ℝ) : ℝ := 1 / (3 * μ ^ 4)
/-- `ρ = (μ₀/μ)¹⁶` -/
def rh (μ : ℝ) : ℝ := (15 / 8 / μ) ^ 16
/-- `e^{−(s−s₀)}` -/
def en (μ : ℝ) : ℝ := Real.exp (-(3 * μ ^ 4 - 3 * (15 / 8) ^ 4))
/-- `e^{s−s₀}` -/
def ex (μ : ℝ) : ℝ := Real.exp (3 * μ ^ 4 - 3 * (15 / 8) ^ 4)

theorem ex_en (μ : ℝ) : ex μ * en μ = 1 := by rw [ex, en, ← Real.exp_add]; simp
theorem en_pos (μ : ℝ) : 0 < en μ := Real.exp_pos _
theorem ex_pos (μ : ℝ) : 0 < ex μ := Real.exp_pos _

/-- `η₀, η₁, η₂` -/
def N0 (μ : ℝ) (u : E4) : ℝ := ex μ * μ * u 0 / (15 / 8)
def N1 (μ : ℝ) (u : E4) : ℝ := ex μ * u 1 / (15 / 8)
def N2 (μ : ℝ) (u : E4) : ℝ := ex μ * u 2 / (4 * μ * (15 / 8))
/-- `d = η − ε Y` -/
def D0 (ε μ : ℝ) (u : E4) : ℝ := N0 μ u - ε * ev a0 (tt μ)
def D1 (ε μ : ℝ) (u : E4) : ℝ := N1 μ u - ε * ev a1 (tt μ)
def D2 (ε μ : ℝ) (u : E4) : ℝ := N2 μ u - ε * ev a2 (tt μ)

theorem hasDerivAt_ex (μ : ℝ) : HasDerivAt ex (12 * μ ^ 3 * ex μ) μ := by
  have h := (((hasDerivAt_pow 4 μ).const_mul 3).sub_const (3 * (15 / 8 : ℝ) ^ 4)).exp
  refine h.congr_deriv ?_
  rw [ex]; push_cast; ring

theorem hasDerivAt_en2 (μ : ℝ) : HasDerivAt (fun μ => en μ ^ 2) (-(24 * μ ^ 3) * en μ ^ 2) μ := by
  have h := (((hasDerivAt_pow 4 μ).const_mul 3).sub_const (3 * (15 / 8 : ℝ) ^ 4)).neg.exp.pow 2
  refine h.congr_deriv ?_
  simp only [en, Pi.neg_apply]; push_cast; ring

theorem hasDerivAt_tt {μ : ℝ} (hμ : 0 < μ) : HasDerivAt tt (-(12 * μ ^ 3 * tt μ ^ 2)) μ := by
  have h := ((hasDerivAt_pow 4 μ).const_mul 3).inv (by positivity)
  have e : tt = (fun y : ℝ => 3 * y ^ 4)⁻¹ := by funext y; simp [tt]
  rw [e]
  refine h.congr_deriv ?_
  show _ = -(12 * μ ^ 3 * (3 * μ ^ 4)⁻¹ ^ 2)
  push_cast; field_simp; norm_num

theorem hasDerivAt_rh {μ : ℝ} (hμ : 0 < μ) : HasDerivAt rh (-(16 * rh μ / μ)) μ := by
  have h := ((hasDerivAt_inv hμ.ne').const_mul (15 / 8 : ℝ)).pow 16
  have e : rh = (fun y : ℝ => 15 / 8 * y⁻¹) ^ 16 := by funext y; simp [rh, div_eq_mul_inv]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]; push_cast; field_simp

theorem hasDerivAt_Y (l : List ℚ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun μ => ev l (tt μ)) (-(12 * μ ^ 3 * tt μ ^ 2) * dv l (tt μ)) μ :=
  ((hasDerivAt_ev l (tt μ)).comp μ (hasDerivAt_tt hμ)).congr_deriv (by ring)

section deriv
variable {w : ℝ → E4} {S : Set ℝ} {μ : ℝ} (hμ : 0 < μ) (ε : ℝ)
include hμ

theorem tt_eq : tt μ * μ ^ 4 * 3 = 1 := by rw [tt]; field_simp

theorem D0_der (h : HasDerivWithinAt (fun μ => w μ 0) (12 * μ ^ 2 * w μ 1) S μ) :
    HasDerivWithinAt (fun μ => D0 ε μ (w μ)) (12 * μ ^ 3 * (D0 ε μ (w μ) + D1 ε μ (w μ) + tt μ * D0 ε μ (w μ) / 4 +
      ε * ((r0 : ℚ) * tt μ ^ 23))) S μ := by
  have h1 := (((((hasDerivAt_ex μ).mul (hasDerivAt_id μ)).hasDerivWithinAt (s := S)).mul h).div_const (15 / 8)).sub
    (((hasDerivAt_Y a0 hμ).const_mul ε).hasDerivWithinAt (s := S))
  refine h1.congr_deriv ?_
  rw [← anz0]
  have ht := tt_eq hμ
  simp only [D0, D1, N0, N1, id, Pi.mul_apply]
  field_simp
  linear_combination (-(32 * w μ 0 * ex μ)) * ht

theorem D1_der (h : HasDerivWithinAt (fun μ => w μ 1) (12 * μ ^ 2 * (w μ 2 / 4)) S μ) :
    HasDerivWithinAt (fun μ => D1 ε μ (w μ)) (12 * μ ^ 3 * (D1 ε μ (w μ) + D2 ε μ (w μ) +
      ε * ((r1 : ℚ) * tt μ ^ 23))) S μ := by
  have h1 := ((((hasDerivAt_ex μ).hasDerivWithinAt (s := S)).mul h).div_const (15 / 8)).sub
    (((hasDerivAt_Y a1 hμ).const_mul ε).hasDerivWithinAt (s := S))
  refine h1.congr_deriv ?_
  rw [← anz1]
  simp only [D1, D2, N1, N2]
  field_simp
  ring

theorem D2_der (h : HasDerivWithinAt (fun μ => w μ 2) (12 * μ ^ 2 * -(w μ 0 * w μ 3)) S μ) :
    HasDerivWithinAt (fun μ => D2 ε μ (w μ)) (12 * μ ^ 3 * (D2 ε μ (w μ) - D0 ε μ (w μ) - tt μ * D2 ε μ (w μ) / 4 -
      (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3) + ε * ((r2 : ℚ) * tt μ ^ 23))) S μ := by
  have hi : HasDerivAt (fun y : ℝ => (4 * y * (15 / 8))⁻¹) (-(1 / (4 * (15 / 8) * μ ^ 2))) μ := by
    have := (((hasDerivAt_id μ).const_mul 4).mul_const (15 / 8 : ℝ)).inv (by simp only [id]; positivity)
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  have h1 := ((((hasDerivAt_ex μ).hasDerivWithinAt (s := S)).mul h).mul (hi.hasDerivWithinAt (s := S))).sub
    (((hasDerivAt_Y a2 hμ).const_mul ε).hasDerivWithinAt (s := S))
  have h2 := h1.congr_deriv (g' := 12 * μ ^ 3 * (D2 ε μ (w μ) - D0 ε μ (w μ) - tt μ * D2 ε μ (w μ) / 4 -
      (w μ 3 - 4 * μ ^ 3) * N0 μ (w μ) / (4 * μ ^ 3) + ε * ((r2 : ℚ) * tt μ ^ 23))) (by
    rw [← anz2]
    have ht := tt_eq hμ
    simp only [D0, D2, N0, N2, Pi.mul_apply]
    field_simp
    linear_combination (32 * w μ 2 * ex μ) * ht)
  exact h2

theorem R_der (h : HasDerivWithinAt (fun μ => w μ 3) (12 * μ ^ 2 * (1 + w μ 0 * w μ 2)) S μ) :
    HasDerivWithinAt (fun μ => w μ 3 - 4 * μ ^ 3)
      (48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2) S μ := by
  have h1 := h.sub (((hasDerivAt_pow 3 μ).const_mul 4).hasDerivWithinAt (s := S))
  refine h1.congr_deriv ?_
  have he := ex_en μ
  have e2 : N0 μ (w μ) * N2 μ (w μ) * en μ ^ 2 = w μ 0 * w μ 2 / (4 * (15 / 8) ^ 2) := by
    have : N0 μ (w μ) * N2 μ (w μ) * en μ ^ 2 = (ex μ * en μ) ^ 2 * (w μ 0 * w μ 2 / (4 * (15 / 8) ^ 2)) := by
      rw [N0, N2]; field_simp
    rw [this, he]; ring
  have e3 : 48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ)) * en μ ^ 2 =
      48 * μ ^ 2 * (15 / 8) ^ 2 * (N0 μ (w μ) * N2 μ (w μ) * en μ ^ 2) := by ring
  rw [e3, e2]; push_cast; ring

end deriv

end CWFlow.Hairclip.S1Ex.Tail

/-- info: 'CWFlow.Hairclip.S1Ex.Tail.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.barrier
