import CWFlow.Hairclip.Glue.LemmaNCore
import CWFlow.Hairclip.Glue.A3Seg

/-!
# Lemma N for `bsCanon`: `SAHypT.outer` at the padded `N2supR2`, modulo the zone-III part (D5a)

`SAHypT.outer` (`SAD1/HypT.lean:48`) at the outer data `SA.N2supR2` (`SA/ConstsR2.lean`; the value A3/A4 use,
`saHypT_bsCanon`, `hairK_leafR2`): `∀ τ ∈ [τ₁, σ], ∀ k, ∫_O (z^A_k)² ≤ N2supR2 k`, for every `σ < τ_mod` under `BS(σ)`
(incl. `σ = τ₁`: nothing below uses a U-1 window chart; `Glue.smooth_input_bsOfMod` covers `σ = τ₁`).

Lemma N (`LU:392–399`; `LN.lemmaN_at`) splits `O` at `r = r_χλ₁`. The zone-III part `s ∈ [cIII, ln 700]` is the
**explicit premise** `hZ3` with the exact budget `nIIIneed k := N2supR2 k − innerN BhLit k` (D5a, Z2/Z3 of `LU:396`:
`∫(z^A_k)² ≤ n^III_k`). At the unpadded `N2supR` (a 17-digit outward rounding of Lemma N itself) the certified `n^III`
was below the budget by only `9.4e-19 / 2.4e-19 / 4.5e-18` (abs; `TAKEOVER/LN/LN_REPORT.md`). With the N2PAD padding
(`≈4.1e-7` relative) the room is `2.905e-8 / 1.381e-7 / 2.121e-6` (abs; gate `TAKEOVER/N2PAD/gate/n2pad_gate.py`,
rows `G5.k`). `nIIIneed_nonneg` shows the premise is not vacuous-by-sign.

No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/LN/`, `TAKEOVER/N2PAD/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.LN

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj Glue.A3

/-- The re-tuned `B̂` literals (`hairK.Bh`, `LemmaU.B3bcStrict` `hBh`). -/
def BhLit : ℕ → ℝ
  | 0 => 4.92217e-6
  | 1 => 5.64998e-4
  | _ => 0.370787

/-- **The zone-III budget of Lemma N at `N2supR2`**: `N2supR2 k − 2(√(2B̂_k/W(0)) + p^k c_δU 700^p √ℓ₁)²`
(`= 0.0714437695114328… / 0.3270637312032902… / 3.0444130630658200…`, gate rows `G5.k` of `TAKEOVER/N2PAD`;
the certified `n^III` is below by `2.905e-8 / 1.381e-7 / 2.121e-6`). -/
def nIIIneed (k : Fin 3) : ℝ := SA.N2supR2 k - innerN BhLit k

theorem BhLit_pos (k : ℕ) : 0 < BhLit k := by
  rcases k with _ | _ | k <;> norm_num [BhLit]

/-! ### `nIIIneed ≥ 0` (crude) -/

theorem rpow700_le : (700 : ℝ) ^ pExp ≤ 861 := by
  have := LemmaU.rpow_pExp_le (t := 700) (T := 700) (c := 1.23) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  linarith

theorem ell1_le_one : ell1 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  unfold ell1; linarith

theorem dUterm_le {k : ℕ} (hk : k ≤ 2) : dUterm k ≤ 2e-5 := by
  unfold dUterm
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have hpk : pExp ^ k ≤ pExp ^ 2 := pow_le_pow_right₀ (by norm_num [pExp]) hk
  have hs : √ell1 ≤ 1 := Real.sqrt_le_one.2 ell1_le_one
  have hc := LemmaU.cdU_le
  have hc0 := cdU_pos.le
  have h7 := rpow700_le
  have h70 : 0 ≤ (700 : ℝ) ^ pExp := Real.rpow_nonneg (by norm_num) _
  have hs0 : 0 ≤ √ell1 := Real.sqrt_nonneg _
  calc pExp ^ k * CWFlow.Hairclip.Step3.LemmaU.cdU * (700 : ℝ) ^ pExp * √ell1 ≤ pExp ^ 2 * 1.46343e-8 * 861 * 1 := by gcongr
    _ ≤ 2e-5 := by norm_num [pExp]

theorem sqrt_le_of_sq {x r : ℝ} (hr : 0 ≤ r) (h : x ≤ r ^ 2) : √x ≤ r := by
  rw [Real.sqrt_le_left hr]; exact h

theorem nIIIneed_nonneg (k : Fin 3) : 0 ≤ nIIIneed k := by
  have hw := wminU_le_wExU
  have hw0 : (0 : ℝ) < CWFlow.Hairclip.Step3.LemmaU.wminU := by unfold CWFlow.Hairclip.Step3.LemmaU.wminU; norm_num
  have hwp := wExU_pos
  have key : ∀ (b r N : ℝ), 0 ≤ b → 0 ≤ r → 2 * b / CWFlow.Hairclip.Step3.LemmaU.wminU ≤ r ^ 2 → ∀ j : ℕ, j ≤ 2 →
      2 * (r + 2e-5) ^ 2 ≤ N → 2 * (√(2 * b / wExU) + dUterm j) ^ 2 ≤ N := by
    intro b r N hb hr hbr j hj hN
    have h1 : 2 * b / wExU ≤ 2 * b / CWFlow.Hairclip.Step3.LemmaU.wminU := div_le_div_of_nonneg_left (by linarith) hw0 hw
    have h2 : √(2 * b / wExU) ≤ r := sqrt_le_of_sq hr (h1.trans hbr)
    have h3 := dUterm_le hj
    have h4 := (dUterm_pos j).le
    have h5 := Real.sqrt_nonneg (2 * b / wExU)
    nlinarith
  unfold nIIIneed innerN
  fin_cases k
  · have := key (BhLit 0) 0.004 SA.N2_0R2 (by norm_num [BhLit]) (by norm_num)
      (by norm_num [BhLit, CWFlow.Hairclip.Step3.LemmaU.wminU]) 0 (by norm_num) (by norm_num [SA.N2_0R2])
    simp only [SA.N2supR2, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
  · have := key (BhLit 1) 0.04 SA.N2_1R2 (by norm_num [BhLit]) (by norm_num)
      (by norm_num [BhLit, CWFlow.Hairclip.Step3.LemmaU.wminU]) 1 (by norm_num) (by norm_num [SA.N2_1R2])
    simp only [SA.N2supR2, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]; push_cast; linarith
  · have := key (BhLit 2) 1.005 SA.N2_2R2 (by norm_num [BhLit]) (by norm_num)
      (by norm_num [BhLit, CWFlow.Hairclip.Step3.LemmaU.wminU]) 2 (by norm_num) (by norm_num [SA.N2_2R2])
    simp only [SA.N2supR2, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linarith

/-! ### `bsCanon` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`SAHypT.outer` for `bsCanon` at `N2supR2`** (Lemma N, `LU:392–399`), every `σ < τ_mod` incl. `σ = τ₁`, under
`BS(σ)`, modulo the zone-III part `hZ3` (D5a) with the exact budget `nIIIneed`. Premises as `A3.sAGaps_of_Z3`
(flow, shrinker/certificate structures, hand-off) plus `B̂ ≤ BhLit` (`hBh`, as A3 `improve_b3bc_bsCanon`). -/
theorem outer_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S) (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hZ3 : ∀ τ ∈ Icc τ₁ σ, ∀ k : Fin 3,
      ∫ s in cIII (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ..Real.log 700,
        sDer k ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).vA τ) s ^ 2 ≤ nIIIneed k) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ, ∀ k : Fin 3,
      SA.outerL2 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).vA τ) k ≤ SA.N2supR2 k := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  intro τ hτ k
  have hsw := hsol_window (D := D) hτm hsol hσ
  have hSR := saReg_bsCanon hτm hsol hN hγ hsym htip hle hσ hBS
  have hF : LemmaU.frame_input B σ := fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hsw τ hτ).2
  have hpos : LemmaU.lamPos_input B σ := fun τ hτ => lam_pos_win hτm hsol hσ hτ
  have hab : LemmaU.modAB_input B σ := ab_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS
  have hαm : LemmaU.alphaMod_input B σ := ⟨hSR.alpha_smooth, alphaLe_bsCanon hAB hBS,
    alphaMod_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS⟩
  have hsm : LemmaU.smooth_input B σ :=
    smooth_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hle hsw
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
  have h1 : 0 < B.lam1 := lam1_pos_win hτm hsol hσ hle
  have hl : 0 < B.lam τ := lam_pos_win hτm hsol hσ hτ
  have hlel : B.lam τ ≤ B.lam1 := lam_le_win hτm hsol hσ hBS hτ
  obtain ⟨hv, hint⟩ := LemmaU.regularity_of_smooth hsm hτ h1 hl hlel
  have hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * BhLit j := by
    intro ρ hρ j hj
    have h3 := (hBS τ hτ).2.2.1.2 ρ hρ j hj
    have hj' : K.Bh j ≤ BhLit j := by
      obtain ⟨b0, b1, b2⟩ := hBh
      interval_cases j <;> simpa [BhLit] using (by assumption)
    linarith
  have hk : (k : ℕ) ≤ 2 := by omega
  have hres := lemmaN_at (Bh := BhLit) (nIII := nIIIneed k) hk hF hpos hab hαm hτ hv hint hE
    (BhLit_pos k) (hZ3 τ hτ k) (by
      have : innerN BhLit k + nIIIneed k = SA.N2supR2 k := by unfold nIIIneed; ring
      rw [this]
      fin_cases k <;> norm_num [SA.N2supR2, SA.N2_0R2, SA.N2_1R2, SA.N2_2R2])
  have e : innerN BhLit k + nIIIneed k = SA.N2supR2 k := by unfold nIIIneed; ring
  rw [e] at hres
  exact hres

end canon

/-- info: 'CWFlow.Hairclip.Glue.LN.nIIIneed_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nIIIneed_nonneg

/-- info: 'CWFlow.Hairclip.Glue.LN.outer_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outer_bsCanon

end CWFlow.Hairclip.Glue.LN
