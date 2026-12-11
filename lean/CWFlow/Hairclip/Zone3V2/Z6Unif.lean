import CWFlow.Hairclip.Zone3V2.Z6Jets

/-!
# Z6 (B4 open), part 2: uniform continuity of the graph jets in `(axis, t, u)`

Unit Z6P. The jets `F_k(e, L, (t, u))` of `Z6Jets` with the denominator `Re a₁` clipped below at `c > 0`
(`Gk`, equal to `Fk` where `Re a₁ ≥ c`) are continuous on `ℂ × (I × ℝ)` and `2π`-periodic in `u`; hence
uniformly continuous on `{|e| = 1} × [a, b] × ℝ` for `[a, b] ⊆ I` (`unif_periodic`).
-/

open Set Real Filter Topology Metric
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z6

open CWFlow.Curve CWFlow.Hairclip

/-- `Re a₁` clipped below at `c`. -/
def Dc (γ : ℝ × ℝ → ℂ) (c : ℝ) (e : ℂ) (q : ℝ × ℝ) : ℝ := max (A1 γ q * conj e).re c

/-- The clipped jets. -/
def Gk (γ : ℝ × ℝ → ℂ) (e : ℂ) (L c : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 1 => fun q => (A1 γ q * conj e).im / Dc γ c e q
  | 2 => fun q => L * ((A2 γ q * conj e).im * (A1 γ q * conj e).re -
      (A1 γ q * conj e).im * (A2 γ q * conj e).re) / Dc γ c e q ^ 3
  | 3 => fun q => L ^ 2 * (((A3 γ q * conj e).im * (A1 γ q * conj e).re -
      (A1 γ q * conj e).im * (A3 γ q * conj e).re) * (A1 γ q * conj e).re -
      3 * ((A2 γ q * conj e).im * (A1 γ q * conj e).re - (A1 γ q * conj e).im * (A2 γ q * conj e).re) *
        (A2 γ q * conj e).re) / Dc γ c e q ^ 5
  | _ => fun _ => 0

theorem Gk_eq {γ : ℝ × ℝ → ℂ} {e : ℂ} {L c : ℝ} {q : ℝ × ℝ} (h : c ≤ (A1 γ q * conj e).re) (k : ℕ)
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) : Gk γ e L c k q = Fk γ e L k q := by
  have hD : Dc γ c e q = (A1 γ q * conj e).re := max_eq_left h
  interval_cases k <;> simp only [Gk, Fk, F1, F2, F3, hD]

section cont

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

theorem A1_cd (hγ : IsCDF I γ) : ContDiffOn ℝ ∞ (A1 γ) (I ×ˢ univ) := contDiffOn_G1 hγ.isOpen hγ.smooth
theorem A2_cd (hγ : IsCDF I γ) : ContDiffOn ℝ ∞ (A2 γ) (I ×ˢ univ) :=
  contDiffOn_pθ (isOpen_U hγ.isOpen) (A1_cd hγ)
theorem A3_cd (hγ : IsCDF I γ) : ContDiffOn ℝ ∞ (A3 γ) (I ×ˢ univ) :=
  contDiffOn_pθ (isOpen_U hγ.isOpen) (A2_cd hγ)

theorem A1_per (hγ : IsCDF I γ) (t u : ℝ) : A1 γ (t, u + 2 * π) = A1 γ (t, u) :=
  Glue.pθ_periodic_c hγ.periodic t u
theorem A2_per (hγ : IsCDF I γ) (t u : ℝ) : A2 γ (t, u + 2 * π) = A2 γ (t, u) :=
  Glue.pθ_periodic_c (A1_per hγ) t u
theorem A3_per (hγ : IsCDF I γ) (t u : ℝ) : A3 γ (t, u + 2 * π) = A3 γ (t, u) :=
  Glue.pθ_periodic_c (A2_per hγ) t u

/-- `(e, q) ↦ A q ē` is continuous on `ℂ × (I × ℝ)`. -/
theorem cont_aE {A : ℝ × ℝ → ℂ} (hA : ContinuousOn A (I ×ˢ univ)) :
    ContinuousOn (fun p : ℂ × (ℝ × ℝ) => A p.2 * conj p.1) (univ ×ˢ (I ×ˢ univ)) :=
  (hA.comp continuous_snd.continuousOn fun _ hp => hp.2).mul
    (Complex.continuous_conj.comp continuous_fst).continuousOn

theorem cont_Gk (hγ : IsCDF I γ) (L : ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ContinuousOn (fun p : ℂ × (ℝ × ℝ) => Gk γ p.1 L c k p.2) (univ ×ˢ (I ×ˢ univ)) := by
  have a1 := cont_aE (A1_cd hγ).continuousOn
  have a2 := cont_aE (A2_cd hγ).continuousOn
  have a3 := cont_aE (A3_cd hγ).continuousOn
  have r1 := Complex.continuous_re.comp_continuousOn a1
  have i1 := Complex.continuous_im.comp_continuousOn a1
  have r2 := Complex.continuous_re.comp_continuousOn a2
  have i2 := Complex.continuous_im.comp_continuousOn a2
  have r3 := Complex.continuous_re.comp_continuousOn a3
  have i3 := Complex.continuous_im.comp_continuousOn a3
  have hD : ContinuousOn (fun p : ℂ × (ℝ × ℝ) => Dc γ c p.1 p.2) (univ ×ˢ (I ×ˢ univ)) :=
    continuous_max.comp_continuousOn (r1.prodMk continuousOn_const)
  have hD0 : ∀ p : ℂ × (ℝ × ℝ), Dc γ c p.1 p.2 ≠ 0 := fun p =>
    (lt_of_lt_of_le hc (le_max_right _ _)).ne'
  match k with
  | 0 => exact continuousOn_const
  | 1 => exact i1.div hD fun p _ => hD0 p
  | 2 => exact ((continuousOn_const.mul ((i2.mul r1).sub (i1.mul r2))).div (hD.pow 3)) fun p _ =>
      pow_ne_zero 3 (hD0 p)
  | 3 => exact ((continuousOn_const.mul ((((i3.mul r1).sub (i1.mul r3)).mul r1).sub
      ((continuousOn_const.mul ((i2.mul r1).sub (i1.mul r2))).mul r2))).div (hD.pow 5)) fun p _ =>
      pow_ne_zero 5 (hD0 p)
  | _ + 4 => exact continuousOn_const

theorem Gk_per (hγ : IsCDF I γ) (L c : ℝ) (k : ℕ) (e : ℂ) (t u : ℝ) :
    Gk γ e L c k (t, u + 2 * π) = Gk γ e L c k (t, u) := by
  match k with
  | 0 => rfl
  | 1 => simp only [Gk, Dc, A1_per hγ]
  | 2 => simp only [Gk, Dc, A1_per hγ, A2_per hγ]
  | 3 => simp only [Gk, Dc, A1_per hγ, A2_per hγ, A3_per hγ]
  | _ + 4 => rfl

end cont

/-- **Uniform continuity on `{|e| = 1} × [a, b] × ℝ`** of a function continuous on `ℂ × (I × ℝ)`, `2π`-periodic
in `u`. -/
theorem unif_periodic {E : Type*} [PseudoMetricSpace E] {I : Set ℝ} {f : ℂ × (ℝ × ℝ) → E}
    (hf : ContinuousOn f (univ ×ˢ (I ×ˢ univ))) (hper : ∀ e t u, f (e, (t, u + 2 * π)) = f (e, (t, u)))
    {a b : ℝ} (hsub : Icc a b ⊆ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∀ e : ℂ, ‖e‖ = 1 → ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ∀ u u' : ℝ,
      |s - s'| ≤ ρ → |u - u'| ≤ ρ → dist (f (e, (s, u))) (f (e, (s', u'))) < ε := by
  set K : Set (ℂ × (ℝ × ℝ)) := sphere 0 1 ×ˢ (Icc a b ×ˢ Icc (-(2 * π)) (4 * π)) with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).prod (isCompact_Icc.prod isCompact_Icc)
  have hKs : K ⊆ univ ×ˢ (I ×ˢ univ) := fun p hp => ⟨trivial, hsub hp.2.1, trivial⟩
  have hu := hKc.uniformContinuousOn_of_continuous (hf.mono hKs)
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, ?_⟩
  intro e he s hs s' hs' u u' hss hu'
  have hpi := Real.two_le_pi
  set n : ℤ := ⌊u / (2 * π)⌋ with hn
  have h2π : 0 < 2 * π := by positivity
  have hfl1 : (n : ℝ) ≤ u / (2 * π) := Int.floor_le _
  have hfl2 : u / (2 * π) < n + 1 := Int.lt_floor_add_one _
  have hv0 : 0 ≤ u - n * (2 * π) := by
    have := (le_div_iff₀ h2π).1 hfl1; linarith
  have hv1 : u - n * (2 * π) < 2 * π := by
    have := (div_lt_iff₀ h2π).1 hfl2; nlinarith
  have hper' : ∀ e t (n : ℤ) w, f (e, (t, w - n * (2 * π))) = f (e, (t, w)) := by
    intro e t n w
    have hP : Function.Periodic (fun w => f (e, (t, w))) (2 * π) := fun w => hper e t w
    exact hP.sub_int_mul_eq n
  rw [← hper' e s n u, ← hper' e s' n u']
  have hρ1 : min (δ / 2) 1 ≤ 1 := min_le_right _ _
  have hρδ : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu'
  apply hδf
  · refine ⟨mem_sphere_zero_iff_norm.2 he, hs, ?_, ?_⟩ <;> linarith
  · refine ⟨mem_sphere_zero_iff_norm.2 he, hs', ?_, ?_⟩ <;> linarith
  · rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
    have e1 : |u - n * (2 * π) - (u' - n * (2 * π))| = |u - u'| := by ring_nf
    rw [e1]
    have : max |s - s'| |u - u'| < δ := max_lt (by linarith) (by linarith)
    exact max_lt hδ this

end CWFlow.Hairclip.Zone3V2.Z6
