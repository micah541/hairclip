import CWFlow.Hairclip.Flux2.Consts
import CWFlow.Hairclip.Flux2.U1cKGuarded
import CWFlow.Hairclip.EIS.Hyp
import CWFlow.Hairclip.EIS.Const
import CWFlow.Hairclip.Cells.Statement
import CWFlow.Hairclip.Cells.Table

/-!
# M2 (Flux2): outer-ramp Flux Lemma v2 (`flux2_I3p_holds`, `trajHyp_flux_fields`)

Formalises Lemma `F:lem:flux` (a)–(d) of `flux2_lemma_v44.tex`:
* `Flux2Arith`: closed rational arithmetic on `Flux2Consts` against `EIS.eiC` and `Cells.AEq.twoC`,
  discharged at `flux2Consts_hair` by `norm_num` (`flux2Arith_hair`);
* `NumFlux2`: the pointwise `K₀^OR`, `K₂^OR` bounds and window `N₃², N₄², s₂²` bounds from `flux2_cert.json`
  and `flux2_data.json`;
* `flux2_I3p_holds`: derives `EIS.I3p eiC (Icc τ₁ τ') K0 K2 φ FC.s FC.Cp FC.Sp` via the `(λ₁, λ₂)` AM–GM split
  and Cauchy–Schwarz/Minkowski window integration;
* `trajHyp_flux_fields`: delivers the seven flux fields (`φ_nonneg`, `φ_int`, `flux_win`, `s_pos`, `Sp_le`,
  `Cp_nonneg`, `Cp_le : 2 * FC.Cp ≤ (Cells.AEq.twoC : ℝ)`) of `Cells.TrajHyp`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

namespace CWFlow.Hairclip.Flux2

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.U1P CWFlow.Hairclip.Cells

/-- Standing outer-ramp hypotheses on `[τ₁, τ']` for the Flux2 bounds. -/
structure Flux2Standing (S : Shrinker) (D : Step3.SlowData) (τ₁ τ' : ℝ)
    (α a b : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  hle : τ₁ ≤ τ'
  box : ∀ τ ∈ Icc τ₁ τ', EIS.EIBox S (α τ) (w τ)
  ab : ∀ τ ∈ Icc τ₁ τ', |a τ| ≤ 1e-6 ∧ |b τ| ≤ 1e-6
  n_cont : ∀ l ≤ 4, ContinuousOn (fun τ => U1P.NOR (w τ) l) (Icc τ₁ τ')
  s2_cont : ContinuousOn (fun τ => U1P.s2OR (w τ)) (Icc τ₁ τ')

/-- Certified analytic bounds of Flux lemma v2 (`flux2_lemma_v44.tex` Lemmas `F:lem:data` & `F:lem:flux`(a),(b)). -/
structure NumFlux2 (S : Shrinker) (D : Step3.SlowData) (FC : Flux2Consts) : Prop where
  k0_le : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ τ ∈ Icc τ₁ τ', EIS.K0OR S D (α τ) (a τ) (b τ) (w τ) ≤ FC.K0bar
  k2_le : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ τ ∈ Icc τ₁ τ', |EIS.K2OR S D (α τ) (a τ) (b τ) (w τ)| ≤
      (FC.Dpt + (U1P.NOR (w τ) 4 + FC.a3 * U1P.NOR (w τ) 3)) *
        (FC.Xpt + (FC.x3 * U1P.NOR (w τ) 3 + FC.d110 * FC.N2bar * U1P.s2OR (w τ)))
  win_N3 : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.NOR (w u) 3 ^ 2 ≤ FC.n3c + FC.n3s * (τ - σ)
  win_N4 : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.NOR (w u) 4 ^ 2 ≤ FC.n4c + FC.n4s * (τ - σ)
  win_s2 : ∀ {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ},
    Flux2Standing S D τ₁ τ' α a b w →
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.s2OR (w u) ^ 2 ≤ FC.sig2c + FC.sig2s * (τ - σ)

/-- Closed rational arithmetic check for `Flux2Consts` against `EIS.eiC` and `Cells.AEq.twoC`. -/
def Flux2Arith (FC : Flux2Consts) : Prop :=
  0 < FC.lam1 ∧ 0 < FC.lam2 ∧ 0 ≤ FC.Dpt ∧ 0 ≤ FC.Xpt ∧
  FC.Dpt * FC.Xpt + FC.lam1 / 2 * FC.Dpt ^ 2 + FC.lam2 / 2 * FC.Xpt ^ 2 ≤ FC.K2pt ∧
  (2 * (1 / (2 * FC.lam1) + 1 / 2) * FC.x3 ^ 2 + 2 * (1 / (2 * FC.lam2) + 1 / 2) * FC.a3 ^ 2) * FC.n3c
      + 2 * (1 / (2 * FC.lam1) + 1 / 2) * (FC.d110 * FC.N2bar) ^ 2 * FC.sig2c
      + 2 * (1 / (2 * FC.lam2) + 1 / 2) * FC.n4c ≤ FC.Cpp ∧
  (2 * (1 / (2 * FC.lam1) + 1 / 2) * FC.x3 ^ 2 + 2 * (1 / (2 * FC.lam2) + 1 / 2) * FC.a3 ^ 2) * FC.n3s
      + 2 * (1 / (2 * FC.lam1) + 1 / 2) * (FC.d110 * FC.N2bar) ^ 2 * FC.sig2s
      + 2 * (1 / (2 * FC.lam2) + 1 / 2) * FC.n4s ≤ FC.Spp ∧
  muL * epsI * FC.Cpp ≤ FC.Cp ∧
  muL * epsI * FC.Spp ≤ FC.Sp ∧
  0 < FC.s ∧ FC.Sp ≤ FC.s ∧ 0 ≤ FC.Cp ∧
  2 * FC.Cp ≤ (Cells.AEq.twoC : ℝ) ∧
  FC.s ≤ muL * (EIS.eiC.FLUX0 + epsI * EIS.eiC.FLUX2) - muL * FC.K0bar - muL * epsI * FC.K2pt

/-- Closed arithmetic holds at `flux2Consts_hair` (`norm_num`). -/
theorem flux2Arith_hair : Flux2Arith flux2Consts_hair := by
  unfold Flux2Arith flux2Consts_hair
  simp only [muL, epsI, EIS.eiC]
  norm_num [HairLit.N0bar, HairLit.N1bar, HairLit.N2bar, HairLit.W57, HairLit.d110, HairLit.x3,
    HairLit.a3, HairLit.n3c, HairLit.n3s, HairLit.n4c, HairLit.n4s, HairLit.sig2c, HairLit.sig2s,
    HairLit.K0bar, HairLit.Dpt, HairLit.Xpt, HairLit.K2pt, HairLit.Cpp, HairLit.Spp, HairLit.slackS,
    HairLit.Cp, HairLit.Sp, Cells.AEq.twoC]

section Lemmas

private lemma am_gm_weighted {a b lam : ℝ} (hlam : 0 < lam) :
    a * b ≤ lam / 2 * a ^ 2 + 1 / (2 * lam) * b ^ 2 := by
  have hsq : 0 ≤ (lam * a - b) ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by linarith)
  have hid : lam / 2 * a ^ 2 + 1 / (2 * lam) * b ^ 2 - a * b = (lam * a - b) ^ 2 / (2 * lam) := by
    field_simp; ring
  linarith

private lemma sq_add_le_two {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- `Flux2Standing` from `U1cConcl` + `EIBox` + `MemF2`. -/
theorem flux2Standing_of_U1c {S : Shrinker} {D : Step3.SlowData} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {uC : ℝ × ℝ → ℝ} (hle : τ₁ ≤ τ')
    (hc : U1P.U1cConcl D α τ₁ τ' uC)
    (hbox : ∀ τ ∈ Icc τ₁ τ', EIS.EIBox S (α τ) (U1P.wSl D α uC τ))
    (hab : ∀ τ ∈ Icc τ₁ τ', |a τ| ≤ 1e-6 ∧ |b τ| ≤ 1e-6) :
    Flux2Standing S D τ₁ τ' α a b (U1P.wSl D α uC) where
  hle := hle
  box := hbox
  ab := hab
  n_cont l _ := hc.N_cont l
  s2_cont := hc.s2_cont

/-- `phi2 FC.toPhi2C (w τ)` is continuous on `[τ₁, τ']`. -/
theorem phi2_continuousOn {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hs : Flux2Standing S D τ₁ τ' α a b w) :
    ContinuousOn (fun τ => U1P.phi2 FC.toPhi2C (w τ)) (Icc τ₁ τ') := by
  unfold U1P.phi2 Flux2Consts.toPhi2C
  have c3 := hs.n_cont 3 (by norm_num)
  have c4 := hs.n_cont 4 (by norm_num)
  have cs := hs.s2_cont
  fun_prop

/-- `phi2 FC.toPhi2C (w τ)` is nonnegative when `0 < FC.lam1` and `0 < FC.lam2`. -/
theorem phi2_nonneg_of {FC : Flux2Consts} (h1 : 0 < FC.lam1) (h2 : 0 < FC.lam2) (w : ℝ → ℝ) :
    0 ≤ U1P.phi2 FC.toPhi2C w := by
  unfold U1P.phi2 Flux2Consts.toPhi2C
  have e1 : 0 ≤ 1 / (2 * FC.lam1) + 1 / 2 := by positivity
  have e2 : 0 ≤ 1 / (2 * FC.lam2) + 1 / 2 := by positivity
  exact add_nonneg (mul_nonneg e1 (sq_nonneg _)) (mul_nonneg e2 (sq_nonneg _))

/-- Pointwise `(λ₁, λ₂)` split (`flux2_lemma_v44.tex:109–110`):
`|K₂^OR| ≤ K₂^pt + φ₂(τ)`. -/
theorem abs_k2_le_split {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hN : NumFlux2 S D FC) (hA : Flux2Arith FC)
    (hs : Flux2Standing S D τ₁ τ' α a b w) {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ') :
    |EIS.K2OR S D (α τ) (a τ) (b τ) (w τ)| ≤ FC.K2pt + U1P.phi2 FC.toPhi2C (w τ) := by
  obtain ⟨hl1, hl2, _, _, hK2pt, -⟩ := hA
  have hk2 := hN.k2_le hs τ hτ
  set Dint := U1P.NOR (w τ) 4 + FC.a3 * U1P.NOR (w τ) 3
  set Xint := FC.x3 * U1P.NOR (w τ) 3 + FC.d110 * FC.N2bar * U1P.s2OR (w τ)
  have h1 : FC.Dpt * Xint ≤ FC.lam1 / 2 * FC.Dpt ^ 2 + 1 / (2 * FC.lam1) * Xint ^ 2 :=
    am_gm_weighted hl1
  have h2 : Dint * FC.Xpt ≤ FC.lam2 / 2 * FC.Xpt ^ 2 + 1 / (2 * FC.lam2) * Dint ^ 2 := by
    rw [mul_comm]; exact am_gm_weighted hl2
  have h3 : Dint * Xint ≤ 1 / 2 * Dint ^ 2 + 1 / 2 * Xint ^ 2 := by
    nlinarith [sq_nonneg (Dint - Xint)]
  have hexp : (FC.Dpt + Dint) * (FC.Xpt + Xint)
      = FC.Dpt * FC.Xpt + FC.Dpt * Xint + Dint * FC.Xpt + Dint * Xint := by ring
  have hphi : U1P.phi2 FC.toPhi2C (w τ) =
      (1 / (2 * FC.lam1) + 1 / 2) * Xint ^ 2 + (1 / (2 * FC.lam2) + 1 / 2) * Dint ^ 2 := rfl
  linarith

/-- Window bound on `φ₂` (`flux2_lemma_v44.tex:111`):
`∫_σ^τ φ₂ ≤ C″ + S″ (τ − σ)`. -/
theorem phi2_win_le {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts} {τ₁ τ' : ℝ}
    {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hN : NumFlux2 S D FC) (hA : Flux2Arith FC)
    (hs : Flux2Standing S D τ₁ τ' α a b w) {σ τ : ℝ} (h1 : τ₁ ≤ σ) (h2 : σ ≤ τ) (h3 : τ ≤ τ') :
    ∫ u in σ..τ, U1P.phi2 FC.toPhi2C (w u) ≤ FC.Cpp + FC.Spp * (τ - σ) := by
  obtain ⟨hl1, hl2, _, _, _, hCpp, hSpp, -⟩ := hA
  set c1 : ℝ := 1 / (2 * FC.lam1) + 1 / 2
  set c2 : ℝ := 1 / (2 * FC.lam2) + 1 / 2
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h3
  have cN3 : ContinuousOn (fun u => U1P.NOR (w u) 3 ^ 2) (Icc σ τ) :=
    ((hs.n_cont 3 (by norm_num)).mono hsub).pow 2
  have cN4 : ContinuousOn (fun u => U1P.NOR (w u) 4 ^ 2) (Icc σ τ) :=
    ((hs.n_cont 4 (by norm_num)).mono hsub).pow 2
  have cs2 : ContinuousOn (fun u => U1P.s2OR (w u) ^ 2) (Icc σ τ) :=
    (hs.s2_cont.mono hsub).pow 2
  have cphi : ContinuousOn (fun u => U1P.phi2 FC.toPhi2C (w u)) (Icc σ τ) :=
    (phi2_continuousOn hs).mono hsub
  have iN3 : IntervalIntegrable (fun u => U1P.NOR (w u) 3 ^ 2) volume σ τ :=
    cN3.intervalIntegrable_of_Icc h2
  have iN4 : IntervalIntegrable (fun u => U1P.NOR (w u) 4 ^ 2) volume σ τ :=
    cN4.intervalIntegrable_of_Icc h2
  have is2 : IntervalIntegrable (fun u => U1P.s2OR (w u) ^ 2) volume σ τ :=
    cs2.intervalIntegrable_of_Icc h2
  have iphi : IntervalIntegrable (fun u => U1P.phi2 FC.toPhi2C (w u)) volume σ τ :=
    cphi.intervalIntegrable_of_Icc h2
  set kN3 : ℝ := 2 * c1 * FC.x3 ^ 2 + 2 * c2 * FC.a3 ^ 2
  set ks2 : ℝ := 2 * c1 * (FC.d110 * FC.N2bar) ^ 2
  set kN4 : ℝ := 2 * c2
  have hpt : ∀ u ∈ Icc σ τ, U1P.phi2 FC.toPhi2C (w u) ≤
      kN3 * U1P.NOR (w u) 3 ^ 2 + ks2 * U1P.s2OR (w u) ^ 2 + kN4 * U1P.NOR (w u) 4 ^ 2 := by
    intro u _
    have q1 : (FC.x3 * U1P.NOR (w u) 3 + FC.d110 * FC.N2bar * U1P.s2OR (w u)) ^ 2 ≤
        2 * (FC.x3 ^ 2 * U1P.NOR (w u) 3 ^ 2) + 2 * ((FC.d110 * FC.N2bar) ^ 2 * U1P.s2OR (w u) ^ 2) := by
      have := sq_add_le_two (a := FC.x3 * U1P.NOR (w u) 3) (b := FC.d110 * FC.N2bar * U1P.s2OR (w u))
      linarith [show (FC.x3 * U1P.NOR (w u) 3) ^ 2 = FC.x3 ^ 2 * U1P.NOR (w u) 3 ^ 2 by ring,
        show (FC.d110 * FC.N2bar * U1P.s2OR (w u)) ^ 2 = (FC.d110 * FC.N2bar) ^ 2 * U1P.s2OR (w u) ^ 2 by ring]
    have q2 : (U1P.NOR (w u) 4 + FC.a3 * U1P.NOR (w u) 3) ^ 2 ≤
        2 * U1P.NOR (w u) 4 ^ 2 + 2 * (FC.a3 ^ 2 * U1P.NOR (w u) 3 ^ 2) := by
      have := sq_add_le_two (a := U1P.NOR (w u) 4) (b := FC.a3 * U1P.NOR (w u) 3)
      linarith [show (FC.a3 * U1P.NOR (w u) 3) ^ 2 = FC.a3 ^ 2 * U1P.NOR (w u) 3 ^ 2 by ring]
    have m1 := mul_le_mul_of_nonneg_left q1 hc1
    have m2 := mul_le_mul_of_nonneg_left q2 hc2
    show c1 * (FC.x3 * U1P.NOR (w u) 3 + FC.d110 * FC.N2bar * U1P.s2OR (w u)) ^ 2 +
        c2 * (U1P.NOR (w u) 4 + FC.a3 * U1P.NOR (w u) 3) ^ 2 ≤ _
    linarith [show kN3 * U1P.NOR (w u) 3 ^ 2 + ks2 * U1P.s2OR (w u) ^ 2 + kN4 * U1P.NOR (w u) 4 ^ 2 =
        c1 * (2 * (FC.x3 ^ 2 * U1P.NOR (w u) 3 ^ 2) + 2 * ((FC.d110 * FC.N2bar) ^ 2 * U1P.s2OR (w u) ^ 2))
          + c2 * (2 * U1P.NOR (w u) 4 ^ 2 + 2 * (FC.a3 ^ 2 * U1P.NOR (w u) 3 ^ 2)) by simp only [kN3, ks2, kN4]; ring]
  have irhs : IntervalIntegrable
      (fun u => kN3 * U1P.NOR (w u) 3 ^ 2 + ks2 * U1P.s2OR (w u) ^ 2 + kN4 * U1P.NOR (w u) 4 ^ 2)
      volume σ τ :=
    ((iN3.const_mul kN3).add (is2.const_mul ks2)).add (iN4.const_mul kN4)
  have hmono := intervalIntegral.integral_mono_on h2 iphi irhs hpt
  rw [intervalIntegral.integral_add ((iN3.const_mul kN3).add (is2.const_mul ks2)) (iN4.const_mul kN4),
    intervalIntegral.integral_add (iN3.const_mul kN3) (is2.const_mul ks2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hkN3 : 0 ≤ kN3 := by positivity
  have hks2 : 0 ≤ ks2 := by positivity
  have hkN4 : 0 ≤ kN4 := by positivity
  have bN3 := mul_le_mul_of_nonneg_left (hN.win_N3 hs σ τ h1 h2 h3) hkN3
  have bs2 := mul_le_mul_of_nonneg_left (hN.win_s2 hs σ τ h1 h2 h3) hks2
  have bN4 := mul_le_mul_of_nonneg_left (hN.win_N4 hs σ τ h1 h2 h3) hkN4
  have hτσ : 0 ≤ τ - σ := sub_nonneg.2 h2
  have hcomb : kN3 * (FC.n3c + FC.n3s * (τ - σ)) + ks2 * (FC.sig2c + FC.sig2s * (τ - σ))
      + kN4 * (FC.n4c + FC.n4s * (τ - σ)) ≤ FC.Cpp + FC.Spp * (τ - σ) := by
    have e : kN3 * (FC.n3c + FC.n3s * (τ - σ)) + ks2 * (FC.sig2c + FC.sig2s * (τ - σ))
        + kN4 * (FC.n4c + FC.n4s * (τ - σ))
        = (kN3 * FC.n3c + ks2 * FC.sig2c + kN4 * FC.n4c)
          + (kN3 * FC.n3s + ks2 * FC.sig2s + kN4 * FC.n4s) * (τ - σ) := by ring
    rw [e]
    exact add_le_add hCpp (mul_le_mul_of_nonneg_right hSpp hτσ)
  linarith

end Lemmas

/-- **Main Flux Lemma v2 theorem (`I3'`):** under `NumFlux2 S D FC`, `Flux2Arith FC`, and `Flux2Standing`,
the combined outer-ramp hypothesis `EIS.I3p EIS.eiC (Icc τ₁ τ') K0 K2 φ FC.s FC.Cp FC.Sp` holds with
`φ τ := muL * epsI * U1P.phi2 FC.toPhi2C (w τ)`. -/
theorem flux2_I3p_holds {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts}
    {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hN : NumFlux2 S D FC) (hA : Flux2Arith FC) (hs : Flux2Standing S D τ₁ τ' α a b w) :
    EIS.I3p EIS.eiC (Icc τ₁ τ')
      (fun τ => EIS.K0OR S D (α τ) (a τ) (b τ) (w τ))
      (fun τ => EIS.K2OR S D (α τ) (a τ) (b τ) (w τ))
      (fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (w τ))
      FC.s FC.Cp FC.Sp := by
  have ⟨hl1, hl2, _, _, _, _, _, hCp, hSp, hspos, hSple, hCpnn, hCple, hs_ineq⟩ := hA
  have hmu : 0 ≤ muL := by norm_num [muL]
  have heps : 0 ≤ epsI := by norm_num [epsI]
  have hmue : 0 ≤ muL * epsI := mul_nonneg hmu heps
  refine ⟨hspos, hSple, fun τ _ => mul_nonneg hmue (phi2_nonneg_of hl1 hl2 (w τ)), ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hk0 := mul_le_mul_of_nonneg_left (hN.k0_le hs τ hτ) hmu
    have hk2 := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_k2_le_split hN hA hs hτ)) hmue
    have e1 : muL * FC.K0bar + muL * epsI * (FC.K2pt + U1P.phi2 FC.toPhi2C (w τ))
        = (muL * FC.K0bar + muL * epsI * FC.K2pt)
          + (muL * epsI * U1P.phi2 FC.toPhi2C (w τ)) := by ring
    linarith
  · intro σ hσ τ hτ hστ
    have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc hσ.1 hτ.2
    have cphi : ContinuousOn (fun u => muL * epsI * U1P.phi2 FC.toPhi2C (w u)) (Icc σ τ) :=
      continuousOn_const.mul ((phi2_continuousOn hs).mono hsub)
    have iphi : IntervalIntegrable (fun u => muL * epsI * U1P.phi2 FC.toPhi2C (w u)) volume σ τ :=
      cphi.intervalIntegrable_of_Icc (μ := volume) hστ
    refine ⟨iphi, ?_⟩
    rw [intervalIntegral.integral_const_mul]
    have hwin := mul_le_mul_of_nonneg_left (phi2_win_le hN hA hs hσ.1 hστ hτ.2) hmue
    have hτσ : 0 ≤ τ - σ := sub_nonneg.2 hστ
    have hlin : muL * epsI * (FC.Cpp + FC.Spp * (τ - σ)) ≤ FC.Cp + FC.Sp * (τ - σ) := by
      have e : muL * epsI * (FC.Cpp + FC.Spp * (τ - σ))
          = muL * epsI * FC.Cpp + (muL * epsI * FC.Spp) * (τ - σ) := by ring
      rw [e]
      exact add_le_add hCp (mul_le_mul_of_nonneg_right hSp hτσ)
    exact hwin.trans hlin

/-- **Cells trajectory flux fields (`TrajHyp` flux bundle):** delivers `φ_nonneg`, `φ_int`, `flux_win`,
`s_pos`, `Sp_le`, `Cp_nonneg`, and `Cp_le : 2 * FC.Cp ≤ (Cells.AEq.twoC : ℝ)` on `[τ₁, τ']`. -/
theorem trajHyp_flux_fields {S : Shrinker} {D : Step3.SlowData} {FC : Flux2Consts}
    {τ₁ τ' : ℝ} {α a b : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hN : NumFlux2 S D FC) (hA : Flux2Arith FC) (hs : Flux2Standing S D τ₁ τ' α a b w) :
    let φ : ℝ → ℝ := fun τ => muL * epsI * U1P.phi2 FC.toPhi2C (w τ)
    (∀ τ ∈ Icc τ₁ τ', 0 ≤ φ τ) ∧
    IntervalIntegrable φ volume τ₁ τ' ∧
    (∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → (∫ u in σ..τ, φ u) ≤ FC.Cp + FC.Sp * (τ - σ)) ∧
    0 < FC.s ∧
    FC.Sp ≤ FC.s ∧
    0 ≤ FC.Cp ∧
    2 * FC.Cp ≤ (Cells.AEq.twoC : ℝ) := by
  intro φ
  have hi3 := flux2_I3p_holds hN hA hs
  obtain ⟨hspos, hSple, hnn, -, hwin⟩ := hi3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hCpnn, hCple, _⟩ := hA
  have hφ_int : IntervalIntegrable φ volume τ₁ τ' :=
    (hwin τ₁ ⟨le_rfl, hs.hle⟩ τ' ⟨hs.hle, le_rfl⟩ hs.hle).1
  refine ⟨hnn, hφ_int, fun σ τ h1 h2 h3 => ?_, hspos, hSple, hCpnn, hCple⟩
  exact (hwin σ ⟨h1, h2.trans h3⟩ τ ⟨h1.trans h2, h3⟩ h2).2

/-- info: 'CWFlow.Hairclip.Flux2.flux2Arith_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux2Arith_hair
/-- info: 'CWFlow.Hairclip.Flux2.flux2_I3p_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flux2_I3p_holds
/-- info: 'CWFlow.Hairclip.Flux2.trajHyp_flux_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajHyp_flux_fields

end CWFlow.Hairclip.Flux2
