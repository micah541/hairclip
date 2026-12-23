import CWFlow.Hairclip.S1Ex.Facts
import CWFlow.Hairclip.S1Ex.Build
import CWFlow.Hairclip.SAD1.ChartTrue
import CWFlow.Hairclip.M1Tip

/-!
# S1Ex: `exists_S1_of_tail`

From the far-field hypothesis `TailHyp 𝒞` (interface file `Sys.lean`) to a `Shrinker` with explicit bounds, `S1Facts`.
The functions of the profile are read in the CAPD arclength `σ = x + σ_tip`: `prof S σ = (k, m, p, q)(σ − σ_tip)`.
-/

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- `(k, m, p, q)` of a shrinker at the CAPD arclength `σ`. -/
def prof (S : Shrinker) (σ : ℝ) : E4 :=
  ![S.k (σ - S.sigmaTip), S.m (σ - S.sigmaTip), S.p (σ - S.sigmaTip), S.q (σ - S.sigmaTip)]

/-- **What is known about the constructed shrinker.** -/
structure S1Facts (𝒞 : Set (ℝ × ℝ × E4)) (S : Shrinker) : Prop where
  /-- the certified enclosure of the tip used by the main theorem -/
  tipEncl : Step3.SA.D1.TR.TipEncl S
  /-- the tip data used by the main theorem -/
  tipS : Hairclip.Num.TipS S
  sig : |S.sigmaTip + 2.249077651121065| ≤ 4e-13
  k0 : |S.k 0 - 1.539820637871967| ≤ 2e-13
  p0 : |S.p 0 + 2.500806276619851| ≤ 2e-12
  m0 : S.m 0 = 0
  q0 : S.q 0 = 0
  /-- (Sys) in the arclength `σ`, on `[σ_tip, ∞)` -/
  ode : ∀ σ ∈ Ici S.sigmaTip, HasDerivWithinAt (prof S) (F (prof S σ)) (Ici S.sigmaTip) σ
  /-- the piecewise polynomial tube on `[σ_tip, Sx]` -/
  tube : ∀ (n : ℕ) (x : Piece), PM[n]? = some x → ∀ σ, S.sigmaTip ≤ σ →
    σ ∈ Icc (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4) →
    ∀ j, |prof S σ j - Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j| ≤ vR Data.Ew4 j
  /-- the tail, `σ ≥ Sx = 3375/128` -/
  hk : ∀ σ, Sx ≤ σ → |prof S σ 0| ≤ 1.57e-17 * Real.exp (-(σ - Sx))
  hm : ∀ σ, Sx ≤ σ → |prof S σ 1| ≤ 2.94e-17 * Real.exp (-(σ - Sx))
  hp : ∀ σ, Sx ≤ σ → |prof S σ 2| ≤ 2.21e-16 * Real.exp (-(σ - Sx))
  hq : ∀ σ, Sx ≤ σ → |prof S σ 3 - σ| ≤ 9.3e-34 * Real.exp (-(σ - Sx))
  /-- further closed information of the tail unit -/
  mem : ∃ ε ∈ Icc em ep, ∀ σ, Sx ≤ σ → (ε, σ, prof S σ) ∈ 𝒞
  /-- bounds for all `σ ≥ 8` -/
  p8 : ∀ σ, 8 ≤ σ → |prof S σ 2| ≤ 1.01e-3
  kp8 : ∀ σ, 8 ≤ σ → |prof S σ 0 * prof S σ 2| ≤ 1e-3
  q8 : ∀ σ, 8 ≤ σ → 7.9999 ≤ prof S σ 3

variable {𝒞 : Set (ℝ × ℝ × E4)} {ε s : ℝ} {u : ℝ → E4}

/-- The solution, in the arclength from the tip. -/
theorem FinSol.tipSol (h : FinSol 𝒞 ε s u) : TipSol (fun x => u (x + s)) s := by
  have hm : MapsTo (fun x : ℝ => x + s) (Ici 0) (Ici s) := fun x hx => by
    have hx' : (0 : ℝ) ≤ x := hx
    show s ≤ x + s
    linarith
  have hs := h.s_mem
  have hSx : Sx = 3375 / 128 := rfl
  -- one constant for both parts
  have dec : ∀ (f : ℝ → ℝ) (c : ℝ), 0 ≤ c → (∀ σ, s ≤ σ → σ ≤ Sx → |f σ| ≤ 200) →
      (∀ σ, Sx ≤ σ → |f σ| ≤ c * Real.exp (-(σ - Sx))) →
      ∃ C, ∀ x ∈ Ici (0 : ℝ), |f (x + s)| ≤ C * Real.exp (-x) := by
    intro f c hc h1 h2
    refine ⟨(200 + c) * Real.exp (Sx - s), fun x hx => ?_⟩
    have hx' : (0 : ℝ) ≤ x := hx
    have e : (200 + c) * Real.exp (Sx - s) * Real.exp (-x) = (200 + c) * Real.exp (-(x + s - Sx)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    rcases le_total (x + s) Sx with hh | hh
    · have : (1 : ℝ) ≤ Real.exp (-(x + s - Sx)) := Real.one_le_exp (by linarith)
      have := h1 (x + s) (by linarith) hh
      nlinarith
    · have := h2 (x + s) hh
      have := Real.exp_pos (-(x + s - Sx))
      nlinarith
  refine ⟨fun x hx => ?_, by simpa using h.m0, by simpa using h.q0, ?_, ?_⟩
  · have h' : HasDerivWithinAt (fun x : ℝ => x + s) 1 (Ici 0) x := by
      simpa using ((hasDerivAt_id x).add_const s).hasDerivWithinAt
    have := HasDerivWithinAt.scomp x (h.ode (x + s) (hm hx)) h' hm
    rw [one_smul] at this
    exact this
  · exact dec (fun σ => u σ 0) 1.57e-17 (by norm_num) (fun σ a c => (h.bdd a c 0).trans (by norm_num)) h.hk
  · refine dec (fun σ => u σ 3 - σ) 9.3e-34 (by norm_num) (fun σ a c => ?_) h.hq
    have h1 := abs_le.1 (h.bdd a c 3)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- The distance of the tip from the origin is `|p(0)|`. -/
theorem D_eq (S : Shrinker) : S.D = |S.p 0| := by
  have him : (S.Γ 0).im = 0 := by
    have := congrArg Complex.im (S.sym 0)
    rw [neg_zero, Complex.conj_im] at this
    linarith
  have hp : S.p 0 = (S.Γ 0).re := by rw [Shrinker.p, S.nu_zero, Complex.inner]; simp
  have hc : S.Γ 0 = ((S.Γ 0).re : ℂ) := by apply Complex.ext <;> simp [him]
  rw [Shrinker.D, hp, hc, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

/-- The shrinker of one solution on `[s, ∞)`. -/
theorem FinSol.shrinker (h : FinSol 𝒞 ε s u) : ∃ S : Shrinker, S1Facts 𝒞 S := by
  obtain ⟨S, hst, hS⟩ := exists_shrinker h.tipSol
  have hs := h.s_mem
  have hP : ∀ σ, s ≤ σ → prof S σ = u σ := fun σ hσ => by
    obtain ⟨a, b, c, d⟩ := hS (σ - s) (by linarith)
    rw [sub_add_cancel] at a b c d
    rw [prof, hst]
    exact ext4 a b c d
  obtain ⟨a0, b0, c0, d0⟩ := hS 0 le_rfl
  rw [zero_add] at a0 b0 c0 d0
  have hSx : Sx = 3375 / 128 := rfl
  have hk0 : |S.k 0 - 1.539820637871967| ≤ 2e-13 := by rw [a0]; exact h.k0
  have hp0 : |S.p 0 + 2.500806276619851| ≤ 2e-12 := by rw [c0]; exact h.p0
  have hX : S.X0 = 8 - s := by rw [Shrinker.X0, hst]
  have hturn : S.turning S.X0 = ∫ σ in s..8, u σ 0 := by
    rw [Shrinker.turning, hX]
    have e1 : ∫ x in (0 : ℝ)..(8 - s), S.k x = ∫ x in (0 : ℝ)..(8 - s), u (x + s) 0 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      exact (hS x hx.1).1
    rw [e1, intervalIntegral.integral_comp_add_right (fun σ => u σ 0) s, zero_add, sub_add_cancel]
  have f8 : ∀ σ, 8 ≤ σ → s ≤ σ := fun σ hσ => by linarith
  have fS : ∀ σ, Sx ≤ σ → s ≤ σ := fun σ hσ => by linarith
  refine ⟨S, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [hst]; exact h.hs, hk0, hp0, by rw [b0]; exact h.m0,
    by rw [d0]; exact h.q0, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ε, h.hε, ?_⟩, ?_, ?_, ?_⟩
  · unfold Step3.SA.D1.TR.TipEncl Step3.SA.D1.TR.tipLo Step3.SA.D1.TR.tipHi
    rw [hst]
    constructor <;> norm_num <;> linarith [hs.1, hs.2]
  · rw [hturn]; exact h.turning.trans (le_abs_self _)
  · rw [hX]; linarith [hs.1]
  · rw [hX]; linarith [hs.2]
  · linarith [(abs_le.1 hk0).1]
  · rw [D_eq, abs_le]; constructor <;> linarith [(abs_le.1 hp0).1, (abs_le.1 hp0).2]
  · rw [hst]
    intro σ hσ
    rw [hP σ hσ]
    exact (h.ode σ hσ).congr (fun t ht => hP t ht) (hP σ hσ)
  · intro n x hx σ hσ hσn j
    rw [hst] at hσ
    rw [hP σ hσ]; exact h.tube n x hx σ hσ hσn j
  · intro σ hσ; rw [hP σ (fS σ hσ)]; exact h.hk σ hσ
  · intro σ hσ; rw [hP σ (fS σ hσ)]; exact h.hm σ hσ
  · intro σ hσ; rw [hP σ (fS σ hσ)]; exact h.hp σ hσ
  · intro σ hσ; rw [hP σ (fS σ hσ)]; exact h.hq σ hσ
  · intro σ hσ; rw [hP σ (fS σ hσ)]; exact h.mem σ hσ
  · intro σ hσ; rw [hP σ (f8 σ hσ)]; exact (h.far8 hσ).2.1
  · intro σ hσ
    rw [hP σ (f8 σ hσ), abs_mul]
    obtain ⟨a, b, -⟩ := h.far8 hσ
    calc |u σ 0| * |u σ 2| ≤ 2.1e-4 * 1.01e-3 := by gcongr
      _ ≤ 1e-3 := by norm_num
  · intro σ hσ
    rw [hP σ (f8 σ hσ)]
    have := (abs_le.1 (h.far8 hσ).2.2).1
    linarith

/-- **Existence of the self-similar shrinker `S₁`, given the far field.** -/
theorem exists_S1_of_tail (hT : TailHyp 𝒞) : ∃ S : Shrinker, S1Facts 𝒞 S := by
  obtain ⟨ε, s, u, h⟩ := exists_FinSol hT
  exact h.shrinker

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.exists_S1_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.exists_S1_of_tail
