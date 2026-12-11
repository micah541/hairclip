import CWFlow.Hairclip.BSMembers

/-!
# ZG (part 3): (F1) open, the generic reduction

`memF1_eventually_of_window`: member (F1) holds on a right neighbourhood of `σ` given
* (F1) at `σ` itself (a member of `BS(σ)`; handles windows ending `≤ σ`),
* the window bound **without the factor 2** on `[τ₁, σ]` (Theorem A (b), `k = 1, 2`),
* `C0_k > 0`, `C1_k ≥ 0`,
* integrability of the window integrand `g_k(τ') = ∫_{ln 28}^{ln 350} ε ω (∂ₛ^{k+2} v_A(τ'))² ds` on `[τ₁, ρ]` and an
  upper bound `g_k ≤ M` on `[σ, ρ]` (local boundedness; from U-1(d) continuity in the application).

Windows that reach into `(σ, τ]`, `τ < σ + δ`, cost at most `M δ ≤ C0_k`, absorbed by the factor 2.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.ZG

open CWFlow.Hairclip Step3

/-- The (F1) window integrand at time `τ'` (inner integral of `MemF1`). -/
def gF1 (B : BSData) (k : ℕ) (τ' : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 350, Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ') s ^ 2

theorem gF1_nonneg (B : BSData) (k : ℕ) (τ' : ℝ) : 0 ≤ gF1 B k τ' := by
  unfold gF1
  refine intervalIntegral.integral_nonneg (Real.log_le_log (by norm_num) (by norm_num)) fun s _ => ?_
  have := Real.exp_pos s
  positivity

/-- `∫_a^b g ≤ M (b − a)` for `g ≤ M` on `[a, b]`, `g` integrable there. -/
theorem integral_le_of_le {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hi : IntervalIntegrable g volume a b)
    (hM : ∀ x ∈ Icc a b, g x ≤ M) : ∫ x in a..b, g x ≤ M * (b - a) := by
  have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hM
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- **(F1) open, generic reduction.** -/
theorem memF1_eventually_of_window {B : BSData} {K : BSConsts} {σ ρ : ℝ} (hσρ : σ < ρ) (hτ₁ : B.τ₁ ≤ σ)
    (hC0 : ∀ k : ℕ, k = 1 ∨ k = 2 → 0 < K.C0 k) (hC1 : ∀ k : ℕ, k = 1 ∨ k = 2 → 0 ≤ K.C1 k)
    (hF1σ : MemF1 B K σ)
    (hwin : ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      ∫ τ' in τa..(τa + T), gF1 B k τ' ≤ K.C0 k + K.C1 k * T)
    (hint : ∀ k : ℕ, k = 1 ∨ k = 2 → IntervalIntegrable (gF1 B k) volume B.τ₁ ρ)
    {M : ℝ} (hM : ∀ k : ℕ, k = 1 ∨ k = 2 → ∀ τ' ∈ Icc σ ρ, gF1 B k τ' ≤ M) :
    ∀ᶠ τ in 𝓝[≥] σ, MemF1 B K τ := by
  set c : ℝ := min (K.C0 1) (K.C0 2) with hc
  have hcpos : 0 < c := lt_min (hC0 1 (Or.inl rfl)) (hC0 2 (Or.inr rfl))
  have hck : ∀ k : ℕ, k = 1 ∨ k = 2 → c ≤ K.C0 k := by
    rintro k (rfl | rfl)
    · exact min_le_left _ _
    · exact min_le_right _ _
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set δ : ℝ := min (ρ - σ) (c / (M' + 1)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos hcpos (by linarith))
  have hδρ : δ ≤ ρ - σ := min_le_left _ _
  have hδc : M' * δ ≤ c := by
    have h1 : δ ≤ c / (M' + 1) := min_le_right _ _
    have h2 : (M' + 1) * δ ≤ c := by rwa [le_div_iff₀ (by linarith), mul_comm] at h1
    nlinarith
  filter_upwards [Ico_mem_nhdsGE (show σ < σ + δ by linarith)] with τ hτ
  intro k hk τa T h1 hT h2
  -- integrability on any sub-interval of `[τ₁, ρ]`
  have hsub : ∀ a b, B.τ₁ ≤ a → a ≤ b → b ≤ ρ → IntervalIntegrable (gF1 B k) volume a b := fun a b ha hab hb =>
    (hint k hk).mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb)
  have hbd : ∀ a b, σ ≤ a → a ≤ b → b ≤ τ → ∫ x in a..b, gF1 B k x ≤ c := by
    intro a b ha hab hb
    have hbρ : b ≤ ρ := by linarith [hτ.2]
    have := integral_le_of_le hab (hsub a b (hτ₁.trans ha) hab hbρ)
      (M := M') (fun x hx => (hM k hk x ⟨ha.trans hx.1, hx.2.trans hbρ⟩).trans (le_max_left M 0))
    have hlen : b - a ≤ δ := by linarith [hτ.2]
    calc ∫ x in a..b, gF1 B k x ≤ M' * (b - a) := this
      _ ≤ M' * δ := mul_le_mul_of_nonneg_left hlen hM'0
      _ ≤ c := hδc
  have hC1T : 0 ≤ K.C1 k * T := mul_nonneg (hC1 k hk) hT
  show ∫ τ' in τa..(τa + T), gF1 B k τ' ≤ 2 * (K.C0 k + K.C1 k * T)
  rcases le_or_gt (τa + T) σ with hle | hgt
  · exact hF1σ k hk τa T h1 hT hle
  rcases le_or_gt τa σ with hle' | hgt'
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hsub τa σ h1 hle' hσρ.le)
      (hsub σ (τa + T) hτ₁ hgt.le (by linarith [hτ.2]))
    have hA := hwin k hk τa (σ - τa) h1 (by linarith) (by linarith)
    rw [show τa + (σ - τa) = σ by ring] at hA
    have hB := hbd σ (τa + T) le_rfl hgt.le h2
    have hC1' : K.C1 k * (σ - τa) ≤ K.C1 k * T := mul_le_mul_of_nonneg_left (by linarith) (hC1 k hk)
    rw [← hsplit]
    linarith [hck k hk]
  · have hB := hbd τa (τa + T) hgt'.le (by linarith) h2
    linarith [hck k hk, hC0 k hk]

/-- info: 'CWFlow.Hairclip.Zone3V2.ZG.memF1_eventually_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memF1_eventually_of_window

end CWFlow.Hairclip.Zone3V2.ZG
