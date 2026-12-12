import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# M6b, part 1: the Abel / layer-cake inequality for an arbitrary nonincreasing weight

`lemmaU_v44.tex` Corollary `cor:abel` (`LU:195`): if `x ≥ 0` has windows `∫_a^{a+T} x ≤ C₀ + C₁T` and `M ≥ 0` is
nonincreasing, then `∫_a^b M x ≤ M(a) C₀ + C₁ ∫_a^b M`.

`Toolkit2.layer_cake` proves this for absolutely continuous `M` by integration by parts; the sweep majorant of
Lemma U is a step function (plus an exponential tail), so here the inequality is proved for **every** antitone `M` by
Tonelli (layer cake `M(t) = ∫_0^{M(a)} 1[λ < M(t)] dλ`; the level sets of an antitone `M` are initial segments).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.ConvAbel

/-- The level set `S_λ = {t ∈ (a, b] : λ < M t}`. -/
def lvl (M : ℝ → ℝ) (a b lam : ℝ) : Set ℝ := {t | t ∈ Ioc a b ∧ lam < M t}

theorem lvl_meas {M : ℝ → ℝ} (hM : Measurable M) (a b lam : ℝ) : MeasurableSet (lvl M a b lam) :=
  measurableSet_Ioc.inter (measurableSet_lt measurable_const hM)

/-- The level sets of an antitone function are initial segments of `(a, b]`: `S_λ ⊆ (a, a + |S_λ|]`. -/
theorem lvl_subset {M : ℝ → ℝ} (hM : Antitone M) (a b lam : ℝ) :
    lvl M a b lam ⊆ Ioc a (a + (volume (lvl M a b lam)).toReal) := by
  intro t ht
  have hfin : volume (lvl M a b lam) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (fun s hs => hs.1) : volume (lvl M a b lam) ≤ volume (Ioc a b))
  have hsub : Ioc a t ⊆ lvl M a b lam := fun s hs =>
    ⟨⟨hs.1, hs.2.trans ht.1.2⟩, lt_of_lt_of_le ht.2 (hM hs.2)⟩
  have h1 : volume (Ioc a t) ≤ volume (lvl M a b lam) := measure_mono hsub
  have h2 : t - a ≤ (volume (lvl M a b lam)).toReal := by
    have := ENNReal.toReal_mono hfin h1
    simpa [Real.volume_Ioc, ht.1.1.le] using this
  exact ⟨ht.1.1, by linarith⟩

/-- Layer-cake swap: for `g` integrable on `(a, b]` and `M` antitone, `M ≥ 0`:
`∫_{(a,b]} M g = ∫_{λ ∈ (0, M a]} ∫_{S_λ} g`, and the inner integral is integrable in `λ`. -/
theorem layer_swap {M g : ℝ → ℝ} (hM : Antitone M) (hM0 : ∀ t, 0 ≤ M t) {a b : ℝ} (_hab : a ≤ b)
    (hgi : IntegrableOn g (Ioc a b)) :
    (∫ t in Ioc a b, M t * g t) = ∫ lam in Ioc 0 (M a), ∫ t in lvl M a b lam, g t ∂volume ∧
      IntegrableOn (fun lam => ∫ t in lvl M a b lam, g t ∂volume) (Ioc 0 (M a)) := by
  have hMm : Measurable M := hM.measurable
  set μ : Measure ℝ := volume.restrict (Ioc a b) with hμ
  set ν : Measure ℝ := volume.restrict (Ioc 0 (M a)) with hν
  have : IsFiniteMeasure ν := ⟨by simp [hν]⟩
  let F : ℝ × ℝ → ℝ := fun p => if p.2 < M p.1 then g p.1 else 0
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 < M p.1} :=
    measurableSet_lt measurable_snd (hMm.comp measurable_fst)
  have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (μ.prod ν) := hgi.1.comp_fst
  have hFmeas : AEStronglyMeasurable F (μ.prod ν) := by
    refine (hgm.indicator hs).congr (Filter.Eventually.of_forall fun p => ?_)
    simp [F, Set.indicator]
  have hFint : Integrable F (μ.prod ν) := by
    have hdom : Integrable (fun p : ℝ × ℝ => g p.1) (μ.prod ν) := by
      refine (integrable_prod_iff hgm).2 ⟨Filter.Eventually.of_forall fun x => integrable_const (g x), ?_⟩
      simpa [MeasureTheory.integral_const] using hgi.norm.const_mul (ν.real univ)
    refine hdom.mono hFmeas (Filter.Eventually.of_forall fun p => ?_)
    by_cases h : p.2 < M p.1 <;> simp [F, h, Real.norm_eq_abs]
  have hswap : (∫ t, ∫ lam, F (t, lam) ∂ν ∂μ) = ∫ lam, ∫ t, F (t, lam) ∂μ ∂ν :=
    (integral_prod F hFint).symm.trans (integral_prod_symm F hFint)
  -- left side
  have hL : ∀ t ∈ Ioc a b, ∫ lam, F (t, lam) ∂ν = M t * g t := by
    intro t ht
    have hMt : M t ≤ M a := hM ht.1.le
    have : (fun lam => F (t, lam)) = (Iio (M t)).indicator (fun _ => g t) := by
      funext lam; simp [F, Set.indicator]
    rw [this, hν, MeasureTheory.integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio (M t) ∩ Ioc 0 (M a) = Ioo 0 (M t) := by
      ext l; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hMt⟩
    rw [hset, setIntegral_const]
    simp [hM0 t]
  have hR : ∀ lam, ∫ t, F (t, lam) ∂μ = ∫ t in lvl M a b lam, g t ∂volume := by
    intro lam
    have : (fun t => F (t, lam)) = {t | lam < M t}.indicator g := by
      funext t; simp [F, Set.indicator]
    rw [this, hμ, setIntegral_indicator (measurableSet_lt measurable_const hMm)]
    rfl
  have e1 : ∫ t, ∫ lam, F (t, lam) ∂ν ∂μ = ∫ t in Ioc a b, M t * g t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => hL t ht
  refine ⟨?_, ?_⟩
  · rw [← e1, hswap]; simp_rw [hR]
  · exact hFint.integral_prod_right.congr (Filter.Eventually.of_forall fun lam => hR lam)

/-- `∫_{S_λ} 1 = |S_λ|` and the integrability of `λ ↦ |S_λ|`. -/
theorem lvl_vol_int {M : ℝ → ℝ} (hM : Antitone M) (hM0 : ∀ t, 0 ≤ M t) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioc a b, M t) = ∫ lam in Ioc 0 (M a), (volume (lvl M a b lam)).toReal ∧
      IntegrableOn (fun lam => (volume (lvl M a b lam)).toReal) (Ioc 0 (M a)) := by
  have hMi : IntegrableOn M (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hM.intervalIntegrable)
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) := integrableOn_const (by simp)
  obtain ⟨e, hi⟩ := layer_swap hM hM0 hab h1
  have hv : ∀ lam, (∫ t in lvl M a b lam, (1 : ℝ) ∂volume) = (volume (lvl M a b lam)).toReal := by
    intro lam; rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
  simp only [mul_one, hv] at e hi
  exact ⟨e, hi⟩

/-- **Abel / layer cake for an arbitrary antitone weight** (`LU:195`). -/
theorem abel_antitone {x M : ℝ → ℝ} (hM : Antitone M) (hM0 : ∀ t, 0 ≤ M t) {a b C0 C1 : ℝ} (hab : a ≤ b)
    (hx0 : ∀ t ∈ Ioc a b, 0 ≤ x t) (hxi : IntegrableOn x (Ioc a b))
    (hwin : ∀ T ∈ Icc 0 (b - a), (∫ t in a..(a + T), x t) ≤ C0 + C1 * T) :
    (∫ t in a..b, M t * x t) ≤ M a * C0 + C1 * ∫ t in a..b, M t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  obtain ⟨e, hi⟩ := layer_swap hM hM0 hab hxi
  obtain ⟨ev, hvi⟩ := lvl_vol_int hM hM0 hab
  have hMm : Measurable M := hM.measurable
  have hbd : ∀ lam, ∫ t in lvl M a b lam, x t ∂volume ≤ C0 + C1 * (volume (lvl M a b lam)).toReal := by
    intro lam
    set v := (volume (lvl M a b lam)).toReal with hv
    have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
    have hvle : v ≤ b - a := by
      have hle : volume (lvl M a b lam) ≤ volume (Ioc a b) := measure_mono (fun s hs => hs.1)
      have htr := ENNReal.toReal_mono (by simp) hle
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)] at htr
      exact htr
    have hsub := lvl_subset hM a b lam
    have hsub2 : Ioc a (a + v) ⊆ Ioc a b := Ioc_subset_Ioc_right (by linarith)
    calc ∫ t in lvl M a b lam, x t ∂volume ≤ ∫ t in Ioc a (a + v), x t ∂volume := by
          refine setIntegral_mono_set (hxi.mono_set hsub2) ?_ (Filter.Eventually.of_forall hsub)
          exact (ae_restrict_iff' measurableSet_Ioc).2
            (Filter.Eventually.of_forall fun t ht => hx0 t (hsub2 ht))
      _ = ∫ t in a..(a + v), x t := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ ≤ C0 + C1 * v := hwin v ⟨hv0, hvle⟩
  have hc0 : IntegrableOn (fun _ : ℝ => C0) (Ioc 0 (M a)) := integrableOn_const (by simp)
  have hint2 : IntegrableOn (fun lam => C0 + C1 * (volume (lvl M a b lam)).toReal) (Ioc 0 (M a)) :=
    hc0.add (hvi.const_mul C1)
  have step : (∫ lam in Ioc 0 (M a), ∫ t in lvl M a b lam, x t ∂volume)
      ≤ ∫ lam in Ioc 0 (M a), (C0 + C1 * (volume (lvl M a b lam)).toReal) :=
    integral_mono hi hint2 hbd
  have hc : (∫ lam in Ioc 0 (M a), (C0 + C1 * (volume (lvl M a b lam)).toReal))
      = M a * C0 + C1 * ∫ lam in Ioc 0 (M a), (volume (lvl M a b lam)).toReal := by
    rw [MeasureTheory.integral_add hc0 (hvi.const_mul C1), MeasureTheory.integral_const_mul]
    simp [hM0 a, mul_comm]
  rw [e, ev]
  exact step.trans (hc.le)

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvAbel.abel_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abel_antitone

end CWFlow.Hairclip.Step3.LemmaU.ConvAbel
