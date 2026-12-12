import CWFlow.Hairclip.LemmaU.PULaunch2
import CWFlow.Hairclip.LemmaU.PUEnergyId
import CWFlow.Hairclip.LemmaU.PUOuterPt
import CWFlow.Hairclip.LemmaU.PUOuterTime
import CWFlow.Hairclip.LemmaU.PUBridge
import CWFlow.Hairclip.LemmaO.Partials
import CWFlow.Hairclip.LemmaU.UBox

/-!
# Lemma U, unit M8b (Unit 2): Regularity (`UReg`), `OuterTimeHyp`, `OuterPtHyp` (`PUReg`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M8B/`. New file; nothing existing is edited.

1. Parametric continuity of fixed-limit (`continuousOn_integral_of_continuousOn`) and moving-upper-limit
   (`continuousOn_integral_moving`) interval integrals.
2. Closed-endpoint joint continuity of `(t, s) ↦ zU B k t s` on `{(t, s) | t ∈ [τ₁, σ], s ∈ [ln 28, supTop t]}`
   using closed shifted rectangles with `LemmaO.Partials` (`contDiffOn_pdx_iterate`,
   `iteratedDerivWithin_eq_pdx_iterate`) from `smooth_input`.
3. Continuity and nonnegativity of `EU`, `Zo`, all 8 concrete densities (`dInfl`, `dRamp`, `dRs`, `dS33`, `dT223`,
   `dCoup`, `dAbs`, `dDamp`), `oPU`, and `phiPU`.
4. Exports `uReg_of_inputs`, `uReg_of_uInputs`, `outerTimeHyp_of_inputs`, `outerTimeHyp_of_uInputs`,
   `outerPtHyp_of_inputs`.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.Reg

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair WJ

/-! ### Parametric continuity of interval integrals -/

section ParamInt

/-- Fixed-interval parametric continuity from joint continuity on the closed product rectangle. -/
theorem continuousOn_integral_of_continuousOn {F : ℝ × ℝ → ℝ} {tLo tHi sLo sHi : ℝ} (hs : sLo ≤ sHi)
    (hF : ContinuousOn F (Icc tLo tHi ×ˢ Icc sLo sHi)) :
    ContinuousOn (fun t => ∫ s in sLo..sHi, F (t, s)) (Icc tLo tHi) := by
  rw [Metric.continuousOn_iff]
  intro t0 ht0 ε hε
  set L : ℝ := sHi - sLo + 1 with hLdef
  have hL : 0 < L := by linarith
  have hunif : UniformContinuousOn F (Icc tLo tHi ×ˢ Icc sLo sHi) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / L) (div_pos hε hL)
  refine ⟨δ, hδ, fun t ht hdist => ?_⟩
  have hFt : ContinuousOn (fun s => F (t, s)) (Icc sLo sHi) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs' => ⟨ht, hs'⟩
  have hFt0 : ContinuousOn (fun s => F (t0, s)) (Icc sLo sHi) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs' => ⟨ht0, hs'⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hFt.intervalIntegrable_of_Icc hs)
    (hFt0.intervalIntegrable_of_Icc hs)]
  have hbd : ∀ s ∈ uIoc sLo sHi, ‖F (t, s) - F (t0, s)‖ ≤ ε / L := by
    intro s hs'
    rw [uIoc_of_le hs] at hs'
    have hsI : s ∈ Icc sLo sHi := ⟨hs'.1.le, hs'.2⟩
    have hd : dist (t, s) (t0, s) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdist hδ
    have hm := hδF (t, s) ⟨ht, hsI⟩ (t0, s) ⟨ht0, hsI⟩ hd
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact hm.le
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := sLo) (b := sHi) hbd
  rw [Real.norm_eq_abs] at hnorm
  have habs : |sHi - sLo| = sHi - sLo := abs_of_nonneg (sub_nonneg.2 hs)
  rw [habs] at hnorm
  have hlt : ε / L * (sHi - sLo) < ε := by
    rw [hLdef, div_mul_eq_mul_div, div_lt_iff₀ hL]
    nlinarith
  exact hnorm.trans_lt hlt

/-- Change of variables from `[0, 1]` to `[a, b]` when `a < b`. -/
private theorem integral_affine_unit (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    ∫ u in (0 : ℝ)..1, (b - a) * f (a + (b - a) * u) = ∫ s in a..b, f s := by
  have hc : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [intervalIntegral.integral_const_mul]
  have h1 : (∫ u in (0 : ℝ)..1, f (a + (b - a) * u))
      = ∫ u in (0 : ℝ)..1, (fun x => f (a + x)) ((b - a) * u) := rfl
  rw [h1, intervalIntegral.integral_comp_mul_left (fun x => f (a + x)) hc, mul_zero, mul_one, smul_eq_mul]
  have h2 : (∫ x in (0 : ℝ)..(b - a), f (a + x)) = ∫ s in a..b, f s := by
    have := intervalIntegral.integral_comp_add_left f a (a := 0) (b := b - a)
    rw [add_zero, add_sub_cancel] at this
    exact this
  rw [h2, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Moving upper-limit parametric continuity on `Icc tLo tHi`, when `a < b t` everywhere on `Icc tLo tHi`. -/
theorem continuousOn_integral_moving {F : ℝ × ℝ → ℝ} {tLo tHi a : ℝ} {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc tLo tHi)) (hab : ∀ t ∈ Icc tLo tHi, a < b t)
    (hF : ContinuousOn F {q : ℝ × ℝ | q.1 ∈ Icc tLo tHi ∧ q.2 ∈ Icc a (b q.1)}) :
    ContinuousOn (fun t => ∫ s in a..b t, F (t, s)) (Icc tLo tHi) := by
  let G : ℝ × ℝ → ℝ := fun q => (b q.1 - a) * F (q.1, a + (b q.1 - a) * q.2)
  have hG : ContinuousOn G (Icc tLo tHi ×ˢ Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun q : ℝ × ℝ => (q.1, a + (b q.1 - a) * q.2)) (Icc tLo tHi ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_fst.prodMk (continuousOn_const.add ((hb.comp continuousOn_fst fun _ h => h.1).sub
        continuousOn_const |>.mul continuousOn_snd))
    have hF' : ContinuousOn (fun q : ℝ × ℝ => F (q.1, a + (b q.1 - a) * q.2))
        (Icc tLo tHi ×ˢ Icc (0 : ℝ) 1) := by
      refine hF.comp hmap fun q hq => ⟨hq.1, ?_, ?_⟩
      · have h0 := (sub_pos.2 (hab q.1 hq.1)).le
        nlinarith [hq.2.1]
      · have h0 := (sub_pos.2 (hab q.1 hq.1)).le
        nlinarith [hq.2.2]
    exact ((hb.comp continuousOn_fst fun _ h => h.1).sub continuousOn_const).mul hF'
  have hI := continuousOn_integral_of_continuousOn zero_le_one hG
  exact hI.congr fun t ht => (integral_affine_unit (fun s => F (t, s)) (hab t ht)).symm

end ParamInt

/-! ### Closed-endpoint joint continuity of `zU` on the support region -/

section JointCont

/-- The support region `{(t, s) | t ∈ [τ₁, σ], s ∈ [ln 28, supTop(t)]}`. -/
def SuppRgn (B : BSData) (σ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ Icc B.τ₁ σ ∧ q.2 ∈ Icc (Real.log 28) (supTop B q.1)}

private theorem iteratedDerivWithin_Icc_eq {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∀ k : ℕ, ∀ s ∈ Ioo a b, iteratedDerivWithin k f (Icc a b) s = iteratedDeriv k f s
  | 0, s, _ => by simp
  | k + 1, s, hs => by
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hev : iteratedDerivWithin k f (Icc a b) =ᶠ[𝓝 s] iteratedDeriv k f :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun y hy =>
        iteratedDerivWithin_Icc_eq hab f k y hy
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact hev.deriv_eq

private theorem continuousOn_U1s {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) :
    ContinuousOn (fun q : ℝ × ℝ => U1s B q.1 q.2) (Icc B.τ₁ σ ×ˢ univ) := by
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hσ⟩
  have hlam : ContinuousOn (fun q : ℝ × ℝ => B.lam q.1) (Icc B.τ₁ σ ×ˢ univ) :=
    (lam_continuousOn hF).comp continuousOn_fst fun _ h => h.1
  have hlog : ContinuousOn (fun q : ℝ × ℝ => Real.log (B.lam q.1)) (Icc B.τ₁ σ ×ˢ univ) :=
    hlam.log fun q hq => (hpos q.1 hq.1).ne'
  have hc : ContinuousOn (fun q : ℝ × ℝ => U1amp B q.1 * Real.exp (pExp * q.2)) (Icc B.τ₁ σ ×ˢ univ) := by
    unfold U1amp
    exact ((continuousOn_const.mul ((hlog.sub continuousOn_const).const_smul pExp).rexp)).mul
      (by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (pExp * q.2)).continuousOn
  refine hc.congr fun q hq => ?_
  show U1s B q.1 q.2 = _
  rw [U1s_eq h1 (hpos q.1 hq.1)]

private theorem supTop_continuousOn {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) :
    ContinuousOn (supTop B) (Icc B.τ₁ σ) := by
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hσ⟩
  unfold supTop
  exact (continuousOn_const.div (lam_continuousOn hF) fun t ht => (hpos t ht).ne').log
    fun t ht => (div_pos (mul_pos (by norm_num) h1) (hpos t ht)).ne'

/-- Joint continuity of `(t, s) ↦ zU B k t s` on the closed moving support `SuppRgn B σ`. -/
theorem zU_joint_continuousOn {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ) (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => zU B k q.1 q.2) (SuppRgn B σ) := by
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hσ⟩
  rcases eq_or_lt_of_le hσ with hτeq | hτlt
  · have hτI : B.τ₁ ∈ Icc B.τ₁ σ := ⟨le_rfl, hσ⟩
    have hsub : SuppRgn B σ ⊆ {q : ℝ × ℝ | q.1 = B.τ₁ ∧ q.2 ∈ Ioo (Real.log 14) (Real.log (B.Ymax B.τ₁))} := by
      rintro q ⟨hq1, hq2⟩
      have hqt : q.1 = B.τ₁ := le_antisymm (by linarith [hq1.2, hτeq]) hq1.1
      refine ⟨hqt, lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hq2.1, ?_⟩
      rw [PUE.logYmax_eq h1 (hpos B.τ₁ hτI), ← hqt]
      linarith [hq2.2, PUE.dTop_pos]
    have hslice := PUE.continuousOn_zU hpos hsm k hτI
    have hc : ContinuousOn (fun q : ℝ × ℝ => zU B k B.τ₁ q.2) (SuppRgn B σ) :=
      hslice.comp continuousOn_snd fun q hq => (hsub hq).2
    exact hc.congr fun q hq => by rw [(hsub hq).1]
  · intro q₀ hq₀
    set t₀ := q₀.1
    set s₀ := q₀.2
    have ht₀ : t₀ ∈ Icc B.τ₁ σ := hq₀.1
    have hs₀ : s₀ ∈ Icc (Real.log 28) (supTop B t₀) := hq₀.2
    set a := Real.log 14
    set b := supTop B t₀ + PUE.dTop
    have ha28 : a < Real.log 28 := Real.log_lt_log (by norm_num) (by norm_num)
    have hab : a < b := by linarith [PUE.dTop_pos, hs₀.1, hs₀.2]
    have hTc := Metric.continuousWithinAt_iff.1
      ((supTop_continuousOn hσ hpos hF) t₀ ht₀) PUE.dTop PUE.dTop_pos
    obtain ⟨δ, hδ, hTδ⟩ := hTc
    set δ₂ := δ / 2
    have hδ₂ : 0 < δ₂ := half_pos hδ
    have hδ₂def : δ₂ = δ / 2 := rfl
    set tLo := max B.τ₁ (t₀ - δ₂)
    set tHi := min σ (t₀ + δ₂)
    have htLo_t₀ : tLo ≤ t₀ := max_le ht₀.1 (by linarith)
    have ht₀_tHi : t₀ ≤ tHi := le_min ht₀.2 (by linarith)
    have htLo_tHi : tLo < tHi :=
      lt_min (max_lt hτlt (by linarith [ht₀.2])) (max_lt (by linarith [ht₀.1]) (by linarith))
    set t₁ := tHi - tLo
    have ht₁ : 0 < t₁ := sub_pos.2 htLo_tHi
    have hsubT : Icc tLo tHi ⊆ Icc B.τ₁ σ := fun t ht =>
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hTbd : ∀ t ∈ Icc tLo tHi, |supTop B t - supTop B t₀| < PUE.dTop := by
      intro t ht
      have hd : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1' : t₀ - δ₂ ≤ t := (le_max_right _ _).trans ht.1
        have h2' : t ≤ t₀ + δ₂ := ht.2.trans (min_le_right _ _)
        constructor <;> linarith
      simpa only [Real.dist_eq] using hTδ (hsubT ht) hd
    have hrectSub : ∀ p ∈ LemmaO.rect t₁ a b, (tLo + p.1, p.2) ∈ RgnU B σ := by
      rintro ⟨τ', s'⟩ ⟨hτ', hs'⟩
      have ht : tLo + τ' ∈ Icc tLo tHi := ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
      refine ⟨hsubT ht, hs'.1, hs'.2.trans ?_⟩
      have hTd := (abs_lt.1 (hTbd _ ht)).1
      rw [PUE.logYmax_eq h1 (hpos _ (hsubT ht))]
      linarith [PUE.dTop_pos]
    let u : ℝ × ℝ → ℝ := fun p => Fq B (tLo + p.1, p.2)
    have hu : ContDiffOn ℝ ∞ u (LemmaO.rect t₁ a b) := by
      have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (tLo + p.1, p.2)) :=
        (contDiff_const.add contDiff_fst).prodMk contDiff_snd
      exact hsm.comp hmap.contDiffOn hrectSub
    have hpdx := (LemmaO.contDiffOn_pdx_iterate hu ht₁ hab k).continuousOn
    let G : ℝ × ℝ → ℝ := fun q => (LemmaO.pdx t₁ a b)^[k] u (q.1 - tLo, q.2) - pExp ^ k * U1s B q.1 q.2
    have hS' : ContinuousOn G (Icc tLo tHi ×ˢ Icc a b) := by
      have hshift : ContinuousOn (fun q : ℝ × ℝ => (q.1 - tLo, q.2)) (Icc tLo tHi ×ˢ Icc a b) :=
        (continuousOn_fst.sub continuousOn_const).prodMk continuousOn_snd
      have h1' : ContinuousOn (fun q : ℝ × ℝ => (LemmaO.pdx t₁ a b)^[k] u (q.1 - tLo, q.2))
          (Icc tLo tHi ×ˢ Icc a b) :=
        hpdx.comp hshift fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      have h2' : ContinuousOn (fun q : ℝ × ℝ => pExp ^ k * U1s B q.1 q.2) (Icc tLo tHi ×ˢ Icc a b) :=
        continuousOn_const.mul ((continuousOn_U1s hσ hpos hF).mono fun q hq => ⟨hsubT hq.1, trivial⟩)
      exact h1'.sub h2'
    have hq₀S' : q₀ ∈ Icc tLo tHi ×ˢ Icc a b := ⟨⟨htLo_t₀, ht₀_tHi⟩, ⟨ha28.le.trans hs₀.1, by linarith [hs₀.2, PUE.dTop_pos]⟩⟩
    have hmemN : Icc tLo tHi ×ˢ Icc a b ∈ 𝓝[SuppRgn B σ] q₀ := by
      have hO : Metric.ball t₀ δ₂ ×ˢ univ ∈ 𝓝 q₀ :=
        (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hδ₂, trivial⟩
      filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with q hqO hqR
      have hdq : |q.1 - t₀| < δ₂ := by
        have h := hqO.1
        rw [Metric.mem_ball, Real.dist_eq] at h
        exact h
      have hqt : q.1 ∈ Icc tLo tHi :=
        ⟨max_le hqR.1.1 (by linarith [(abs_lt.1 hdq).1]), le_min hqR.1.2 (by linarith [(abs_lt.1 hdq).2])⟩
      have hTd := (abs_lt.1 (hTbd q.1 hqt)).2
      exact ⟨hqt, ha28.le.trans hqR.2.1, hqR.2.2.trans (by linarith)⟩
    have hGwa : ContinuousWithinAt G (SuppRgn B σ) q₀ :=
      (hS' q₀ hq₀S').mono_of_mem_nhdsWithin hmemN
    have hev : (fun q : ℝ × ℝ => zU B k q.1 q.2) =ᶠ[𝓝[SuppRgn B σ] q₀] G := by
      filter_upwards [hmemN, self_mem_nhdsWithin] with q hqS hqR
      have hqt : q.1 ∈ Icc tLo tHi := hqS.1
      have hTd := (abs_lt.1 (hTbd q.1 hqt)).2
      have hq2Ioo : q.2 ∈ Ioo a b := ⟨lt_of_lt_of_le ha28 hqR.2.1, hqR.2.2.trans_lt (by linarith)⟩
      have htI := hsubT hqt
      have hFslice : ContDiffOn ℝ ∞ (fun y => Fq B (q.1, y)) (Icc a b) :=
        (fexp_contDiffOn hsm htI).mono fun y hy =>
          ⟨hy.1, hy.2.trans (by rw [PUE.logYmax_eq h1 (hpos q.1 htI)]; linarith [(abs_lt.1 (hTbd q.1 hqt)).1, PUE.dTop_pos])⟩
      have hc1 : ContDiffAt ℝ k (fun y => Fq B (q.1, y)) q.2 :=
        (hFslice.contDiffAt (Icc_mem_nhds hq2Ioo.1 hq2Ioo.2)).of_le (by exact_mod_cast le_top)
      have hc2 : ContDiffAt ℝ k (U1s B q.1) q.2 :=
        ((U1s_contDiff h1 (hpos q.1 htI)).contDiffAt).of_le (by exact_mod_cast le_top)
      have hsubz : zU B k q.1 q.2 = iteratedDeriv k (fun y => Fq B (q.1, y)) q.2 - pExp ^ k * U1s B q.1 q.2 := by
        show iteratedDeriv k (fun y => B.v q.1 (Real.exp y)) q.2 = _
        have e : (fun y => B.v q.1 (Real.exp y)) = (fun y => Fq B (q.1, y)) - U1s B q.1 := by
          funext y; rfl
        rw [e, iteratedDeriv_sub hc1 hc2, iteratedDeriv_U1s h1 (hpos q.1 htI)]
      have heq : iteratedDeriv k (fun y => Fq B (q.1, y)) q.2 = (LemmaO.pdx t₁ a b)^[k] u (q.1 - tLo, q.2) := by
        rw [← iteratedDerivWithin_Icc_eq hab _ k q.2 hq2Ioo]
        have hslice : (fun y => Fq B (q.1, y)) = fun y => u (q.1 - tLo, y) := by
          funext y; simp only [u, add_sub_cancel]
        rw [hslice]
        exact LemmaO.iteratedDerivWithin_eq_pdx_iterate hu ht₁ hab
          ⟨by linarith [hqt.1], by linarith [hqt.2]⟩ k q.2 hqS.2
      dsimp only [G]
      rw [hsubz, heq]
    exact hGwa.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hq₀)

end JointCont

/-! ### Weight continuity and the 8 densities + `EU` + `Zo` + `oPU` -/

section Densities

private theorem continuousOn_etaSqExp : Continuous fun s : ℝ => etaU (Real.exp s) ^ 2 :=
  PUE.continuous_etaU_exp.pow 2

private theorem continuousOn_deriv_etaSqExp :
    Continuous fun s : ℝ => deriv (fun s' => etaU (Real.exp s') ^ 2) s := by
  have e : (fun s => deriv (fun s' => etaU (Real.exp s') ^ 2) s)
      = fun s => 2 * etaU (Real.exp s) * (LemmaO.sstep1 ((s - Real.log 28) / Real.log 2) * (1 / Real.log 2)) :=
    funext fun s => (hasDerivAt_etaSqExp s).deriv
  rw [e]
  have hs1 : Continuous fun s : ℝ => LemmaO.sstep1 ((s - Real.log 28) / Real.log 2) :=
    LemmaO.continuous_sstep1.comp (by fun_prop)
  exact (continuous_const.mul PUE.continuous_etaU_exp).mul (hs1.mul continuous_const)

private theorem deriv_etaSqExp_nonneg (s : ℝ) : 0 ≤ deriv (fun s' => etaU (Real.exp s') ^ 2) s := by
  rw [(hasDerivAt_etaSqExp s).deriv]
  have h1 : 0 ≤ etaU (Real.exp s) := by
    rw [WJ.etaU_exp]; exact LemmaO.sstep_nonneg _
  have h2 : 0 ≤ LemmaO.sstep1 ((s - Real.log 28) / Real.log 2) := LemmaO.sstep1_nonneg _
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

private theorem continuousOn_chiU_joint {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) :
    ContinuousOn (fun q : ℝ × ℝ => chiU B.lam1 (B.lam q.1 * Real.exp q.2)) (Icc B.τ₁ σ ×ˢ univ) := by
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hσ⟩
  have hlam : ContinuousOn (fun q : ℝ × ℝ => B.lam q.1) (Icc B.τ₁ σ ×ˢ univ) :=
    (lam_continuousOn hF).comp continuousOn_fst fun _ h => h.1
  have harg : ContinuousOn (fun q : ℝ × ℝ => (B.lam q.1 * Real.exp q.2) / (rChi * B.lam1)) (Icc B.τ₁ σ ×ˢ univ) :=
    (hlam.mul (Real.continuous_exp.comp continuous_snd).continuousOn).div_const _
  have hlog : ContinuousOn (fun q : ℝ × ℝ => Real.log ((B.lam q.1 * Real.exp q.2) / (rChi * B.lam1)))
      (Icc B.τ₁ σ ×ˢ univ) :=
    harg.log fun q hq => (div_pos (mul_pos (hpos q.1 hq.1) (Real.exp_pos _)) (mul_pos (by norm_num [rChi]) h1)).ne'
  unfold chiU
  exact continuousOn_const.sub (LemmaO.contDiff_sstep.continuous.comp_continuousOn (hlog.div_const _))

private theorem continuousOn_WU_joint {B : BSData} {σ ρ : ℝ} (hpos : lamPos_input B σ) (hF : frame_input B σ)
    (hρ : 0 < ρ) :
    ContinuousOn (fun q : ℝ × ℝ => WU (q.2 - Real.log (ρ / B.lam q.1))) (Icc B.τ₁ σ ×ˢ univ) := by
  have hlam : ContinuousOn (fun q : ℝ × ℝ => B.lam q.1) (Icc B.τ₁ σ ×ˢ univ) :=
    (lam_continuousOn hF).comp continuousOn_fst fun _ h => h.1
  have hlog : ContinuousOn (fun q : ℝ × ℝ => Real.log (ρ / B.lam q.1)) (Icc B.τ₁ σ ×ˢ univ) :=
    (continuousOn_const.div hlam fun q hq => (hpos q.1 hq.1).ne').log fun q hq =>
      (div_pos hρ (hpos q.1 hq.1)).ne'
  have hWc : Continuous WU := by
    unfold WU; exact Continuous.inv₀ (by fun_prop) fun s => (by positivity)
  exact hWc.comp_continuousOn (continuousOn_snd.sub hlog)

private theorem continuousOn_thPhi_joint {B : BSData} {σ ρ : ℝ} (hpos : lamPos_input B σ) (hF : frame_input B σ)
    (hρ : 0 < ρ) :
    ContinuousOn (fun q : ℝ × ℝ => thPhi B ρ q.1 q.2) (Icc B.τ₁ σ ×ˢ univ) := by
  have hD : Continuous DU := by unfold DU; fun_prop
  have hp : Continuous phiU := by unfold phiU; fun_prop
  unfold thPhi
  exact ((continuousOn_WU_joint hpos hF hρ).mul (hD.comp continuous_snd).continuousOn).mul
    (hp.comp continuous_snd).continuousOn

private theorem continuousOn_PsiU_joint {B : BSData} {σ ρ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hρ : 0 < ρ) :
    ContinuousOn (fun q : ℝ × ℝ => PsiU B.lam1 (B.lam q.1) ρ q.2) (Icc B.τ₁ σ ×ˢ univ) := by
  have hD : Continuous DU := by unfold DU; fun_prop
  have hp : Continuous phiU := by unfold phiU; fun_prop
  show ContinuousOn (fun q : ℝ × ℝ => etaU (Real.exp q.2) ^ 2 * chiU B.lam1 (B.lam q.1 * Real.exp q.2) ^ 2
      * WU (q.2 - Real.log (ρ / B.lam q.1)) * DU q.2 * phiU q.2) (Icc B.τ₁ σ ×ˢ univ)
  exact (((((continuousOn_etaSqExp.comp continuous_snd).continuousOn).mul
    ((continuousOn_chiU_joint hσ hpos hF).pow 2)).mul
    (continuousOn_WU_joint hpos hF hρ)).mul (hD.comp continuous_snd).continuousOn).mul
    (hp.comp continuous_snd).continuousOn

private theorem inner_subset_SuppRgn {B : BSData} {σ τρ : ℝ} (hσ : τρ ≤ σ) (hτρ : B.τ₁ ≤ τρ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) :
    Icc τρ σ ×ˢ Icc (Real.log 28) (Real.log 56) ⊆ SuppRgn B σ := by
  rintro ⟨t, s⟩ ⟨ht, hs⟩
  have htI : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans ht.1, ht.2⟩
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hτρ.trans hσ⟩
  have hl := hpos t htI
  have hle := lam_le_lam1 hF hpos hab htI
  refine ⟨htI, hs.1, hs.2.trans (Real.log_le_log (by norm_num) ?_)⟩
  rw [le_div_iff₀ hl]; nlinarith

private theorem moving_subset_SuppRgn {B : BSData} {τρ σ : ℝ} (hτρ : B.τ₁ ≤ τρ) :
    {q : ℝ × ℝ | q.1 ∈ Icc τρ σ ∧ q.2 ∈ Icc (Real.log 28) (supTop B q.1)} ⊆ SuppRgn B σ :=
  fun _ hq => ⟨⟨hτρ.trans hq.1.1, hq.1.2⟩, hq.2⟩

private theorem thPhi_nonneg {B : BSData} {ρ t s : ℝ} : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
private theorem epsU_nonneg (s : ℝ) : 0 ≤ epsU s := (Real.exp_pos _).le

private theorem supTop_eq_outLo_add {B : BSData} (h1 : 0 < B.lam1) {t : ℝ} (hl : 0 < B.lam t) :
    supTop B t = outLo B t + ell1 := by
  unfold supTop outLo ell1
  have : 379.5 * B.lam1 / B.lam t = (253 * B.lam1 / B.lam t) * (3 / 2) := by ring
  rw [this, Real.log_mul (by positivity) (by norm_num)]

/-- Continuity of `Zo B k` on the whole interval `[τ₁, σ]`. -/
theorem Zo_continuousOn {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) (hsm : smooth_input B σ)
    (k : ℕ) : ContinuousOn (Zo B k) (Icc B.τ₁ σ) := by
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hσ⟩
  have hout : ContinuousOn (outLo B) (Icc B.τ₁ σ) := by
    unfold outLo
    exact (continuousOn_const.div (lam_continuousOn hF) fun t ht => (hpos t ht).ne').log
      fun t ht => (div_pos (mul_pos (by norm_num) h1) (hpos t ht)).ne'
  have hz := zU_joint_continuousOn hσ hpos hF hsm k
  have hmap : ContinuousOn (fun q : ℝ × ℝ => (q.1, q.2 + outLo B q.1)) (Icc B.τ₁ σ ×ˢ Icc 0 ell1) :=
    continuousOn_fst.prodMk (continuousOn_snd.add (hout.comp continuousOn_fst fun _ h => h.1))
  have hF' : ContinuousOn (fun q : ℝ × ℝ => zU B k q.1 (q.2 + outLo B q.1) ^ 2)
      (Icc B.τ₁ σ ×ˢ Icc 0 ell1) := by
    have hz' : ContinuousOn (fun q : ℝ × ℝ => zU B k q.1 (q.2 + outLo B q.1))
        (Icc B.τ₁ σ ×ˢ Icc 0 ell1) := by
      refine hz.comp hmap fun q hq => ⟨hq.1, ?_, ?_⟩
      · have hle := lam_le_lam1 hF hpos hab hq.1
        have hl := hpos q.1 hq.1
        have h28 : Real.log 28 ≤ outLo B q.1 := by
          unfold outLo; exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)
        linarith [hq.2.1]
      · rw [supTop_eq_outLo_add h1 (hpos q.1 hq.1)]
        linarith [hq.2.2]
    exact hz'.pow 2
  have hI := continuousOn_integral_of_continuousOn ell1_pos.le hF'
  refine hI.congr fun t ht => ?_
  show ∫ s in outLo B t..supTop B t, zU B k t s ^ 2 = ∫ s in (0 : ℝ)..ell1, zU B k t (s + outLo B t) ^ 2
  have := intervalIntegral.integral_comp_add_right (fun s => zU B k t s ^ 2) (outLo B t) (a := 0) (b := ell1)
  simp only [zero_add] at this
  rw [supTop_eq_outLo_add h1 (hpos t ht), add_comm (outLo B t) ell1, ← this]

private theorem kTO_nonneg : 0 ≤ kTO := by
  unfold kTO SA.abar chipO
  have := ell1_pos
  positivity

private theorem oPU_continuousOn {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) (hsm : smooth_input B σ)
    (j : ℕ) : ContinuousOn (oPU B j) (Icc B.τ₁ σ) := by
  have hcZ : ∀ k, ContinuousOn (Zo B k) (Icc B.τ₁ σ) := fun k => Zo_continuousOn hσ hpos hF hab hsm k
  have hclam : ContinuousOn B.lam (Icc B.τ₁ σ) := lam_continuousOn hF
  have hceps : ContinuousOn (epsE B) (Icc B.τ₁ σ) := by
    unfold epsE; exact (hclam.div_const _).pow 4
  have hcsob : ContinuousOn (sobT B) (Icc B.τ₁ σ) := by
    unfold sobT
    exact ((hcZ 2).div_const _ |>.add ((continuousOn_const.mul ((hcZ 2).sqrt)).mul ((hcZ 3).sqrt))).sqrt
  have hcM : ContinuousOn (fun t => bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t))) (Icc B.τ₁ σ) := by
    unfold bracketM
    exact (((((continuousOn_const.mul (hcZ 0)).add (continuousOn_const.mul (hcZ 1))).add
      (continuousOn_const.mul (hcZ 2))).add (continuousOn_const.mul (hcZ 3))).add
      (continuousOn_const.mul ((hcZ 2).mul hcsob))).add
      (continuousOn_const.mul (((hcZ 2).sqrt.mul hcsob).mul (hcZ 3).sqrt))
  unfold oPU
  exact (((hceps.mul continuousOn_const).mul hcM).mul continuousOn_const).add
    ((continuousOn_const.mul (hclam.div_const _)).mul continuousOn_const |>.mul (hcZ j))

private theorem oPU_nonneg {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ)
    (hQ : QLink QHair) (hO : QLinkOuter QoHair) (j : ℕ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) :
    0 ≤ oPU B j t := by
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hσ⟩
  have hl := hpos t ht
  have hZ : ∀ k, 0 ≤ Zo B k t := fun k => Zo_nonneg h1 hl k
  have hc : ∀ i, 0 ≤ cfO j i := cfO_nonneg hQ hO j
  have hM : 0 ≤ bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) := by
    unfold bracketM
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (hc 0) (hZ 0)) (mul_nonneg (hc 1) (hZ 1))) (mul_nonneg (hc 2) (hZ 2)))
      (mul_nonneg (hc 3) (hZ 3)))
      (mul_nonneg (hc 4) (mul_nonneg (hZ 2) (sobT_nonneg t))))
      (mul_nonneg (hc 5) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sobT_nonneg t)) (Real.sqrt_nonneg _)))
  have hD : 0 ≤ DPO := (by linarith [DPO_ge_one] : (0 : ℝ) ≤ DPO)
  unfold oPU
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (epsE_nonneg t) hD) hM) hD)
    (mul_nonneg (mul_nonneg (mul_nonneg kTO_nonneg (div_nonneg hl.le h1.le)) hD) (hZ j))

end Densities

/-! ### Main exported producers: `UReg`, `OuterTimeHyp`, `OuterPtHyp` -/

section Exports

/-- **`UReg` from trajectory inputs** (`M8b` Unit 2). -/
theorem uReg_of_inputs {B : BSData} {σ ρ τρ cθ : ℝ}
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) (hsm : smooth_input B σ)
    (hsl : SlopeOn B σ cθ) (hQ : QLink QHair) (hO : QLinkOuter QoHair)
    (hτρ : B.τ₁ ≤ τρ) (hσ : τρ ≤ σ) (hρ : 0 < ρ) (P : PUConsts) :
    UReg B ρ τρ σ (PUE.edSide P B ρ cθ (oPU B) (phiPU B ρ)) := by
  have hτ1σ : B.τ₁ ≤ σ := hτρ.trans hσ
  have h1 := PUE.lam1_pos hpos ⟨le_rfl, hτ1σ⟩
  have hSubT : Icc τρ σ ⊆ Icc B.τ₁ σ := Icc_subset_Icc hτρ le_rfl
  have hz : ∀ k, ContinuousOn (fun q : ℝ × ℝ => zU B k q.1 q.2) (SuppRgn B σ) :=
    fun k => zU_joint_continuousOn hτ1σ hpos hF hsm k
  have hPsi : ContinuousOn (fun q : ℝ × ℝ => PsiU B.lam1 (B.lam q.1) ρ q.2) (Icc B.τ₁ σ ×ˢ univ) :=
    continuousOn_PsiU_joint hτ1σ hpos hF hρ
  have hth : ContinuousOn (fun q : ℝ × ℝ => thPhi B ρ q.1 q.2) (Icc B.τ₁ σ ×ˢ univ) :=
    continuousOn_thPhi_joint hpos hF hρ
  have hchi : ContinuousOn (fun q : ℝ × ℝ => chiU B.lam1 (B.lam q.1 * Real.exp q.2)) (Icc B.τ₁ σ ×ˢ univ) :=
    continuousOn_chiU_joint hτ1σ hpos hF
  have hW : ContinuousOn (fun q : ℝ × ℝ => WU (q.2 - Real.log (ρ / B.lam q.1))) (Icc B.τ₁ σ ×ˢ univ) :=
    continuousOn_WU_joint hpos hF hρ
  have hsubIn : Icc τρ σ ×ˢ Icc (Real.log 28) (Real.log 56) ⊆ SuppRgn B σ :=
    inner_subset_SuppRgn hσ hτρ hpos hF hab
  have hsubInW : Icc τρ σ ×ˢ Icc (Real.log 28) (Real.log 56) ⊆ Icc B.τ₁ σ ×ˢ univ :=
    fun q hq => ⟨hSubT hq.1, trivial⟩
  have hsubMov : ∀ {q : ℝ × ℝ}, q.1 ∈ Icc τρ σ ∧ q.2 ∈ Icc (Real.log 28) (supTop B q.1) → q ∈ SuppRgn B σ :=
    fun hq => moving_subset_SuppRgn hτρ hq
  have hsubMovW : ∀ {q : ℝ × ℝ}, q.1 ∈ Icc τρ σ ∧ q.2 ∈ Icc (Real.log 28) (supTop B q.1) → q ∈ Icc B.τ₁ σ ×ˢ univ :=
    fun hq => ⟨hSubT hq.1, trivial⟩
  have hb : ContinuousOn (supTop B) (Icc τρ σ) := (supTop_continuousOn hτ1σ hpos hF).mono hSubT
  have hlt : ∀ t ∈ Icc τρ σ, Real.log 28 < supTop B t := fun t ht =>
    WJ.log28_lt_3795 h1 (hpos t (hSubT ht)) (lam_le_lam1 hF hpos hab (hSubT ht))
  have h2856 : Real.log 28 ≤ Real.log 56 := Real.log_le_log (by norm_num) (by norm_num)
  have hcEps : Continuous epsU := by unfold epsU; fun_prop
  have hcDU : Continuous DU := by unfold DU; fun_prop
  have hcPhi : Continuous phiU := by unfold phiU; fun_prop
  refine
    { le := hσ
      E_cont := fun j _ => continuousOn_integral_moving hb hlt
        ((hPsi.mono fun _ h => hsubMovW h).mul (((hz j).mono fun _ h => hsubMov h).pow 2))
      E_deriv := PUE.E_deriv_EdSide hpos hF hsm hab hsl hρ P hτρ (oPU B) (phiPU B ρ)
      E_nonneg := PUE.EU_nonneg hpos hF hab hτρ
      infl_cont := fun j _ => continuousOn_integral_of_continuousOn h2856
        ((((continuousOn_deriv_etaSqExp.comp continuous_snd).continuousOn).mul
          (hth.mono hsubInW)).mul (((hz j).mono hsubIn).pow 2))
      ramp_cont := fun k _ => continuousOn_integral_of_continuousOn h2856
        ((((hcEps.comp continuous_snd).continuousOn).mul (hth.mono hsubInW)).mul
          (((hz k).mono hsubIn).pow 2))
      rs_cont := continuousOn_integral_of_continuousOn h2856
        (((((((hcEps.comp continuous_snd).continuousOn).mul
          (((continuous_const.max ((continuous_const.mul hcDU).sub continuous_const)).comp
            continuous_snd).continuousOn)).mul
          ((continuousOn_etaSqExp.comp continuous_snd).continuousOn)).mul
          (hW.mono hsubInW)).mul (hcPhi.comp continuous_snd).continuousOn).mul
          (((hz 2).mono hsubIn).pow 2))
      s33_cont := continuousOn_integral_of_continuousOn h2856
        ((((hcEps.comp continuous_snd).continuousOn).mul (hth.mono hsubInW)).mul
          ((((hz 2).mono hsubIn).abs).pow 3))
      t223_cont := continuousOn_integral_of_continuousOn h2856
        ((((hcEps.comp continuous_snd).continuousOn).mul (hth.mono hsubInW)).mul
          ((((hz 2).mono hsubIn).pow 2).mul ((hz 3).mono hsubIn).abs))
      coup_cont := fun k _ => continuousOn_integral_moving hb hlt
        ((((hcEps.comp continuous_snd).continuousOn).mul (hPsi.mono fun _ h => hsubMovW h)).mul
          (((hz k).mono fun _ h => hsubMov h).pow 2))
      abs_cont := fun k _ => continuousOn_integral_moving hb hlt
        (((((Real.continuous_exp.comp continuous_snd.neg).continuousOn).mul
          (hPsi.mono fun _ h => hsubMovW h)).mul (((hz k).mono fun _ h => hsubMov h).pow 2)))
      damp_cont := fun k _ => continuousOn_integral_moving hb hlt
        (((((((hcEps.comp continuous_snd).continuousOn).mul
          ((continuousOn_etaSqExp.comp continuous_snd).continuousOn)).mul
          ((hchi.mono fun _ h => hsubMovW h).pow 2)).mul (hW.mono fun _ h => hsubMovW h)).mul
          (hcPhi.comp continuous_snd).continuousOn).mul (((hz k).mono fun _ h => hsubMov h).pow 2))
      o_cont := fun j _ => (oPU_continuousOn hτ1σ hpos hF hab hsm j).mono hSubT
      phi_cont := fun j _ => phiPU_cont hF ρ j hτρ
      infl_nonneg := fun j _ t _ => intervalIntegral.integral_nonneg h2856 fun s _ =>
        mul_nonneg (mul_nonneg (deriv_etaSqExp_nonneg s) thPhi_nonneg) (sq_nonneg _)
      ramp_nonneg := fun k _ t _ => intervalIntegral.integral_nonneg h2856 fun s _ =>
        mul_nonneg (mul_nonneg (epsU_nonneg s) thPhi_nonneg) (sq_nonneg _)
      rs_nonneg := fun t _ => intervalIntegral.integral_nonneg h2856 fun s _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (epsU_nonneg s) (le_max_left _ _))
          (sq_nonneg _)) (WU_pos _).le) (phiU_pos s).le) (sq_nonneg _)
      s33_nonneg := fun t _ => intervalIntegral.integral_nonneg h2856 fun s _ =>
        mul_nonneg (mul_nonneg (epsU_nonneg s) thPhi_nonneg) (pow_nonneg (abs_nonneg _) 3)
      t223_nonneg := fun t _ => intervalIntegral.integral_nonneg h2856 fun s _ =>
        mul_nonneg (mul_nonneg (epsU_nonneg s) thPhi_nonneg) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      coup_nonneg := fun k _ t ht => intervalIntegral.integral_nonneg (hlt t ht).le fun s _ =>
        mul_nonneg (mul_nonneg (epsU_nonneg s) (PsiU_nonneg _ _ _ _)) (sq_nonneg _)
      abs_nonneg := fun k _ t ht => intervalIntegral.integral_nonneg (hlt t ht).le fun s _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (PsiU_nonneg _ _ _ _)) (sq_nonneg _)
      damp_nonneg := fun k _ t ht => intervalIntegral.integral_nonneg (hlt t ht).le fun s _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (epsU_nonneg s) (sq_nonneg _)) (sq_nonneg _))
          (WU_pos _).le) (phiU_pos s).le) (sq_nonneg _)
      o_nonneg := fun j _ t ht => oPU_nonneg hτ1σ hpos hF hab hQ hO j (hSubT ht)
      phi_nonneg := fun j hj t ht => phiPU_nonneg hpos hρ hj hτρ ht }

/-- **`UReg` from `UInputs`**. -/
theorem uReg_of_uInputs {B : BSData} {K : BSConsts} {σ ρ τρ cθ : ℝ}
    (hIn : UInputs B K σ) (hsl : SlopeOn B σ cθ) (hQ : QLink QHair) (hO : QLinkOuter QoHair)
    (hτρ : B.τ₁ ≤ τρ) (hσ : τρ ≤ σ) (hρ : 0 < ρ) (P : PUConsts) :
    UReg B ρ τρ σ (PUE.edSide P B ρ cθ (oPU B) (phiPU B ρ)) := by
  obtain ⟨-, -, -, -, hpos, hF, hab, -, hsm, -⟩ := hIn
  exact uReg_of_inputs hpos hF hab hsm hsl hQ hO hτρ hσ hρ P

/-- **`OuterTimeHyp` from trajectory inputs** (`M7` time regularity `Zcont`, `Z3int` + Spec inputs). -/
theorem outerTimeHyp_of_inputs {B : BSData} {σ τρ : ℝ}
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) (hsm : smooth_input B σ)
    (hN : rampNorms_input B σ) (hτρ : B.τ₁ ≤ τρ) (hσ : τρ ≤ σ) :
    OuterTimeHyp B τρ σ := by
  have hτ1σ : B.τ₁ ≤ σ := hτρ.trans hσ
  have hZ : ∀ k, ContinuousOn (Zo B k) (Icc B.τ₁ σ) := fun k => Zo_continuousOn hτ1σ hpos hF hab hsm k
  refine
    { h1 := PUE.lam1_pos hpos ⟨le_rfl, hτ1σ⟩
      frame := hF
      pos := hpos
      ab := hab
      norms := hN
      t1_le := hτρ
      le := hσ
      Zcont := fun k _ => (hZ k).mono (Icc_subset_Icc hτρ le_rfl)
      Z3int := (((lam_continuousOn hF).pow 4).mul (hZ 3)).intervalIntegrable_of_Icc hτ1σ }

/-- **`OuterTimeHyp` from `UInputs`**. -/
theorem outerTimeHyp_of_uInputs {B : BSData} {K : BSConsts} {σ τρ : ℝ}
    (hIn : UInputs B K σ) (hτρ : B.τ₁ ≤ τρ) (hσ : τρ ≤ σ) :
    OuterTimeHyp B τρ σ := by
  obtain ⟨-, -, -, -, hpos, hF, hab, -, hsm, -, -, -, hN⟩ := hIn
  exact outerTimeHyp_of_inputs hpos hF hab hsm hN hτρ hσ

/-- **`OuterPtHyp` from `UInputs`, `QLink QHair`, and `Launched`** (`M7` pointwise box + regularity). -/
theorem outerPtHyp_of_inputs {B : BSData} {K : BSConsts} {σ ρ t : ℝ}
    (hIn : UInputs B K σ) (hQ : QLink QHair) (ht : t ∈ Icc B.τ₁ σ)
    (hL : Launched B.lam1 B.lam B.τ₁ t ρ) : OuterPtHyp B ρ t := by
  have hIn' := hIn
  obtain ⟨h1, -, -, -, hpos, hF, hab, -, hsm, -⟩ := hIn'
  obtain ⟨hρ, hρ253, -, hle, -⟩ := L2.launched_facts hF hpos hab ht hL
  have hl := hpos t ht
  refine ⟨h1, hl, hle, hρ, hρ253, ?_, ?_⟩
  · intro s hs
    have hsI : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
      refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, ?_⟩
      rw [PUE.logYmax_eq h1 hl]
      linarith [hs.2, PUE.dTop_pos]
    exact ((PUE.vsl_contDiffOn hpos hsm ht).contDiffAt (isOpen_Ioo.mem_nhds hsI)).of_le
      (WithTop.coe_le_coe.2 le_top)
  · intro s hs
    have hr0 : rChi * B.lam1 ≤ B.lam t * Real.exp s := by
      have hex := Real.exp_le_exp.2 hs.1
      rw [outLo, Real.exp_log (div_pos (mul_pos (by norm_num) h1) hl), div_le_iff₀ hl] at hex
      unfold rChi; linarith
    have hr : B.lam t * Real.exp s ≤ 379.5 * B.lam1 := by
      have hex := Real.exp_le_exp.2 hs.2
      rw [supTop, Real.exp_log (div_pos (mul_pos (by norm_num) h1) hl), le_div_iff₀' hl] at hex
      exact hex
    refine ⟨?_, ?_⟩
    · have hb := (uBox_zone3 hIn ht hr0 hr).2.2.1
      simpa only [zU, sDer_zero] using hb.trans (by norm_num [bzP])
    · have hz := uBox_zone3_Z1R hQ hIn ht hr0 hr
      simpa only [zU, Real.log_exp] using hz.trans (by norm_num [z1P])

end Exports

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Reg.uReg_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uReg_of_inputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Reg.outerTimeHyp_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerTimeHyp_of_inputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Reg.outerPtHyp_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerPtHyp_of_inputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Reg.uReg_of_uInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uReg_of_uInputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Reg.outerTimeHyp_of_uInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outerTimeHyp_of_uInputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.Reg.zU_joint_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zU_joint_continuousOn

end CWFlow.Hairclip.Step3.LemmaU.PU.Reg
