import CWFlow.Hairclip.Glue.FrameOfMod
import CWFlow.Hairclip.U1P.Join
import CWFlow.Hairclip.U1P.Chart
import CWFlow.Hairclip.GSUnique

/-!
# G6b: the hand-off data are the bootstrap data at `τ₁`

`GAPS.md`, gap G6 (item G6b). `Step3.HandOffWith S D γ θ₀ P₁ u θ h ϑ θend` (`HandOff.lean:163`) is the Cert4-side
hand-off: a frame `P₁` at `t₁` and chart witnesses `u, θ` (tip chart), `h, ϑ` (ray chart on `[14, 700]`), `θend`.
`BSData` (`BSMembers.lean:48`) carries the same objects as functions of `τ`.

## 1. The identification (`HandOffId`)
`B.P B.τ₁ = P₁` (hence `B.t1 = t₁`, `B.lam1 = λ₁`, `B.alpha B.τ₁ = α₁`), the chart functions at `τ₁` are the hand-off
witnesses (`B.u (τ₁, ·) = u`, `B.θ (τ₁, ·) = θ`, `B.h (τ₁, ·) = h`, `B.ϑ (τ₁, ·) = ϑ`), and the Lemma O centre data
are those of (H5): `B.ϑ₁ = ϑ`, `B.θend = θend`. For `B = bsOfMod …` the first equation is `toFP (P τ₁) = P₁`
(`modulation_bc` gives `P τ₁ = Q₁`); the chart parameters are **chosen** by `spliceAt`: the hand-off witness at
`τ = τ₁`, an arbitrary later chart family (`U, Θ, Hy, Th`, to be supplied by U-1 / GS-4) for `τ ≠ τ₁`
(`bsOfHandOff`, `handOffId_bsOfHandOff`). The canonical (GS°) chart `gsU` of U-1 agrees with `u` on `[−60, 60]`
(`gsU_eq_of_handOff`, from `tipChart_unique`), so the choice at `τ₁` is forced on the chart range.

## 2. Proved from `HandOffWith` under `HandOffId`
`lam1Pos_input`, `alpha1_input`, `handoffH2_input`, `handoffH3_input`, (H5) for `B` (premise of `init_late_of`),
B4 at `τ₁`, `init_late_statement` (modulo `0 ≤ C0_k` and the launch bound), `MemGS` at `τ₁`, `MemG` at `τ₁`
except the slope bound, hence `init_reg_statement` from `|f(τ₁)| ≤ ½` on `[14, 700]`; that bound is reduced to
`sup_{[14,700]} |f − U₁| ≤ 0.2` (`slope_half_of_sup`). The (A) energies of B2′ at `τ₁` from (H2), (H2f), (K6)
and integrability (`memB2_energy_τ₁`); the `α`-parts of B1(c).

## 3. `modulation_bc` premises
`cMod P₁ = 0` follows (`cMod_handOff`: (H1) constraints + uniqueness of the tip chart + `SigmaTipBox`).
`P₁ ∈ OMod` follows **given** `t₁ ∈ I` (flow side) and `det m(P₁) ≠ 0` (`mem_OMod_of_handOff`); the latter is not
a `HandOffWith` field (see PROGRESS_LOG §18).
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### 1. The identification -/

/-- **The identification of `B` at `τ₁` with a hand-off witness** (pointwise on the chart functions). -/
def HandOffId (B : BSData) (P₁ : FramePt) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) : Prop :=
  B.P B.τ₁ = P₁ ∧ (∀ x, B.u (B.τ₁, x) = u x) ∧ (∀ x, B.θ (B.τ₁, x) = θ x) ∧
    (∀ y, B.h (B.τ₁, y) = h y) ∧ (∀ y, B.ϑ (B.τ₁, y) = ϑ y) ∧ B.ϑ₁ = ϑ ∧ B.θend = θend

open Classical in
/-- The chart function equal to the hand-off witness `f₁` at `τ = τ₁` and to the family `F` elsewhere. -/
def spliceAt (τ₁ : ℝ) (f₁ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := if p.1 = τ₁ then f₁ p.2 else F p

theorem spliceAt_τ₁ (τ₁ : ℝ) (f₁ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) : spliceAt τ₁ f₁ F (τ₁, x) = f₁ x := by
  simp [spliceAt]

theorem spliceAt_of_ne {τ₁ τ : ℝ} (h : τ ≠ τ₁) (f₁ : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    spliceAt τ₁ f₁ F (τ, x) = F (τ, x) := by
  simp [spliceAt, h]

/-- **The choice of `bsOfMod`'s chart parameters**: hand-off witnesses at `τ₁`, the family `U, Θ, Hy, Th` after;
Lemma O centre data `ϑ₁ := ϑ`, `θend` of (H5). -/
def bsOfHandOff (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ) (P : ℝ → P4)
    (U Θ Hy Th : ℝ × ℝ → ℝ) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) : BSData :=
  bsOfMod S D γ θtip τ₁ P (spliceAt τ₁ u U) (spliceAt τ₁ θ Θ) (spliceAt τ₁ h Hy) (spliceAt τ₁ ϑ Th) ϑ θend

theorem handOffId_bsOfHandOff {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4}
    {U Θ Hy Th : ℝ × ℝ → ℝ} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) :
    HandOffId (bsOfHandOff S D γ θtip τ₁ P U Θ Hy Th u θ h ϑ θend) P₁ u θ h ϑ θend :=
  ⟨bsOfMod_P_τ₁.trans hP, spliceAt_τ₁ τ₁ u U, spliceAt_τ₁ τ₁ θ Θ, spliceAt_τ₁ τ₁ h Hy, spliceAt_τ₁ τ₁ ϑ Th,
    rfl, rfl⟩

section handoff

variable {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The canonical (GS°) chart of U-1 at the hand-off frame is the hand-off chart** on `[−60, 60]`. -/
theorem gsU_eq_of_handOff (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) {x : ℝ} (hx : x ∈ Icc (-XS) XS) :
    gsU S γ θ₀ P₁ x = u x := by
  obtain ⟨θ', hc', h0', -, -⟩ := gsU_spec (H.gsAt.gso)
  exact ((tipChart_unique S _ XS u θ _ θ' H.charts.tip hc' (by rw [H.charts.tip0, h0'])
    (fun x hx => (H.gs_ku x hx).trans_lt (by norm_num))) x hx).2.symm

/-! ### 3. The premises of `modulation_bc` -/

/-- **`c_j(P₁) = 0`** from (H1) (`h1_constr`), the uniqueness of the tip chart, and `SigmaTipBox` (the support
`[0, 32 − σ_tip]` of `χ` lies in `[−60, 60]`). -/
theorem cMod_handOff {Q₁ : P4} (htip : SigmaTipBox S) (H : HandOffWith S D γ θ₀ (toFP Q₁) u θ h ϑ θend)
    (j : Fin 3) : cMod S D γ θ₀ j Q₁ = 0 := by
  have h0 : (0 : ℝ) ≤ S.xChi1 := by have := htip.2; unfold Shrinker.xChi1; linarith
  have heq : cMod S D γ θ₀ j Q₁ = ipRho S (wTilde S (wOf D Q₁.2.2.2 u)) (fMod S D j) := by
    unfold cMod ipRho
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h0] at hx
    have hxI : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by
      have h1 := htip.1; have h3 := hx.2; unfold Shrinker.xChi1 at h3; unfold XS; linarith⟩
    simp only [wTilde, wOf, gsU_eq_of_handOff H hxI]
  rw [heq]
  have hc := H.h1_constr
  unfold Constraints at hc
  fin_cases j
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2

/-- **`P₁ ∈ 𝒪`** from the hand-off, given `t₁ ∈ I` (flow side) and `det m(P₁) ≠ 0` (NOT a hand-off field). -/
theorem mem_OMod_of_handOff {Q₁ : P4} {I : Set ℝ} (H : HandOffWith S D γ θ₀ (toFP Q₁) u θ h ϑ θend)
    (ht : Q₁.1 ∈ I) (hdet : (mMod S D γ θ₀ Q₁).det ≠ 0) : Q₁ ∈ OMod S D I γ θ₀ :=
  ⟨⟨ht, H.lam_pos, H.gsAt.gso⟩, hdet⟩

end handoff

/-- **The modulation path started at the hand-off frame, with the identification.** From the flow premises of
`modulation_bc`, the hand-off, `t₁ ∈ I` and `det m(Q₁) ≠ 0`: the path `P` with `P τ₁ = Q₁`, the data
`B = bsOfHandOff …` satisfy `HandOffId`, FrameLaw and `λ > 0` on `J = modDom τ₁ (durOf τ₁ τm)`. -/
theorem exists_bsOfHandOff (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tend : EReal) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ)
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θ₀) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (Q₁ : P4) {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (H : HandOffWith S D.toSlowData γ θ₀ (toFP Q₁) u θ h ϑ θend)
    (ht : Q₁.1 ∈ Iend t₀ Tend) (hdet : (mMod S D.toSlowData γ θ₀ Q₁).det ≠ 0) (U Θ Hy Th : ℝ × ℝ → ℝ) :
    ∃ (τm : EReal) (P : ℝ → P4), (τ₁ : EReal) < τm ∧ P τ₁ = Q₁ ∧
      HandOffId (bsOfHandOff S D.toSlowData γ θ₀ τ₁ P U Θ Hy Th u θ h ϑ θend) (toFP Q₁) u θ h ϑ θend ∧
      ∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
        FrameLaw (bsOfHandOff S D.toSlowData γ θ₀ τ₁ P U Θ Hy Th u θ h ϑ θend) τ ∧
        0 < (bsOfHandOff S D.toSlowData γ θ₀ τ₁ P U Θ Hy Th u θ h ϑ θend).lam τ := by
  obtain ⟨τm, P, hlt, hP1, -, hJ, -⟩ := exists_bsOfMod S D t₀ Tend γ θ₀ hγ hsym htip τ₁ Q₁
    (mem_OMod_of_handOff H ht hdet) (cMod_handOff htip H) (spliceAt τ₁ u U) (spliceAt τ₁ θ Θ)
    (spliceAt τ₁ h Hy) (spliceAt τ₁ ϑ Th) ϑ θend
  exact ⟨τm, P, hlt, hP1, handOffId_bsOfHandOff (by rw [hP1]), fun τ hτ => ⟨(hJ τ hτ).1, (hJ τ hτ).2.1⟩⟩

/-! ### 2. Consequences of the identification -/

section consequences

variable {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts} {P₁ : FramePt}
  {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

theorem HandOffId.lam1_eq (hI : HandOffId B P₁ u θ h ϑ θend) : B.lam1 = P₁.lam := by
  unfold BSData.lam1; rw [hI.1]

theorem HandOffId.t1_eq (hI : HandOffId B P₁ u θ h ϑ θend) : B.t1 = P₁.t := by
  unfold BSData.t1; rw [hI.1]

theorem HandOffId.alpha_eq (hI : HandOffId B P₁ u θ h ϑ θend) : B.alpha B.τ₁ = P₁.alpha := by
  unfold BSData.alpha; rw [hI.1]

variable (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
include hI H

theorem lam1_pos_of_handOff : 0 < B.lam1 := hI.lam1_eq ▸ H.lam_pos

theorem Ymax_τ₁_of_handOff : B.Ymax B.τ₁ = 700 := by
  show 700 * B.lam1 / B.lam1 = 700
  exact Gat_handoff_range (lam1_pos_of_handOff hI H)

theorem f_τ₁_of_handOff : B.f B.τ₁ = slopeOf 700 h := by
  simp only [BSData.f, Ymax_τ₁_of_handOff hI H, hI.2.2.2.1]

/-- At `τ₁`, `v = v_A = f − U(α₁, ·)` is the hand-off variable of (H2), (H2f), (H3). -/
theorem vA_τ₁_of_handOff : B.vA B.τ₁ = fun y => slopeOf 700 h y - Uprof P₁.alpha y := by
  funext y; simp only [BSData.vA, f_τ₁_of_handOff hI H, hI.alpha_eq]

theorem v_τ₁_of_handOff : B.v B.τ₁ = fun y => slopeOf 700 h y - Uprof P₁.alpha y := by
  rw [B.v_τ₁ (lam1_pos_of_handOff hI H).ne', vA_τ₁_of_handOff hI H]

/-- **Lemma U input `lam1Pos_input`.** -/
theorem lam1Pos_input_of_handOff : Step3.LemmaU.lam1Pos_input B := lam1_pos_of_handOff hI H

/-- **Lemma U input `alpha1_input`.** -/
theorem alpha1_input_of_handOff : Step3.LemmaU.alpha1_input B := by
  unfold Step3.LemmaU.alpha1_input; rw [hI.alpha_eq]; exact H.h1_alpha

/-- **Lemma U input `handoffH2_input`.** -/
theorem handoffH2_input_of_handOff : Step3.LemmaU.handoffH2_input B := by
  intro j hj; rw [v_τ₁_of_handOff hI H]; exact H.h2 j hj

/-- **Lemma U input `handoffH3_input`.** -/
theorem handoffH3_input_of_handOff : Step3.LemmaU.handoffH3_input B := by
  intro yw hyw j hj; rw [v_τ₁_of_handOff hI H]; exact H.h3 yw hyw j (by omega)

/-- **(H5) for `B`**: the premise `h5` of `init_late_of` / `memB4_τ₁_of_H5`. -/
theorem h5_of_handOff : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend := by
  rw [hI.t1_eq, hI.lam1_eq, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2]; exact H.h5

theorem memB4_τ₁_of_handOff : MemB4 γ B B.τ₁ := memB4_τ₁_of_H5 (h5_of_handOff hI H)

/-- **`init_late`** from the hand-off, `0 ≤ C0_k` (numbers) and the launch bound at `τ₁` (G2). -/
theorem init_late_of_handOff (hC0 : 0 ≤ K.C0 1 ∧ 0 ≤ K.C0 2)
    (hU : ∀ ρ ∈ Icc (56 * B.lam1) (rChi * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ 2 * K.Bh j) : init_late_statement γ B K :=
  init_late_of hC0 hU (h5_of_handOff hI H)

/-- **`init_late`** from `launch_statement` (G2), `NumU`, `smooth_input` at `τ₁` (U-1) and `0 ≤ C0_k`. -/
theorem init_late_of_handOff_launch {NumU : Prop} (hL : Step3.LemmaU.launch_statement NumU B K) (hNum : NumU)
    (hsm : Step3.LemmaU.smooth_input B B.τ₁) (hC0 : 0 ≤ K.C0 1 ∧ 0 ≤ K.C0 2) : init_late_statement γ B K :=
  Step3.LemmaU.init_late_of_launch hL hNum (lam1Pos_input_of_handOff hI H) hsm
    (handoffH2_input_of_handOff hI H) (handoffH3_input_of_handOff hI H) hC0 (h5_of_handOff hI H)

/-- **Member GS at `τ₁`** (the hand-off (GS)). -/
theorem memGS_τ₁_of_handOff : MemGS S γ θ₀ B B.τ₁ := by
  have e1 : B.uAt B.τ₁ = u := funext hI.2.1
  have e2 : (fun x => B.θ (B.τ₁, x)) = θ := funext hI.2.2.1
  unfold MemGS; rw [hI.1, e1, e2]; exact H.gsOf

/-- **Member G at `τ₁`**, given the slope bound `|f(τ₁)| ≤ ½` on `[14, 700]` (OPEN, see `slope_half_of_sup`). -/
theorem memG_τ₁_of_handOff (hf : ∀ y ∈ Icc yG0 700, |slopeOf 700 h y| ≤ 1 / 2) : MemG S γ θ₀ B B.τ₁ := by
  have hY := Ymax_τ₁_of_handOff hI H
  have e1 : B.uAt B.τ₁ = u := funext hI.2.1
  have e2 : (fun x => B.θ (B.τ₁, x)) = θ := funext hI.2.2.1
  have e3 : (fun y => B.h (B.τ₁, y)) = h := funext hI.2.2.2.1
  have e4 : (fun y => B.ϑ (B.τ₁, y)) = ϑ := funext hI.2.2.2.2.1
  refine ⟨?_, fun y hy => ?_, ?_⟩
  · rw [hI.1, hY, e1, e2, e3, e4]; exact H.charts
  · rw [f_τ₁_of_handOff hI H]; exact hf y (hY ▸ hy)
  · rw [hI.1, hI.t1_eq, hI.lam1_eq, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2]; exact H.oMembersAt

/-- **`init_reg`** from the hand-off and the slope bound at `τ₁`. -/
theorem init_reg_of_handOff (hf : ∀ y ∈ Icc yG0 700, |slopeOf 700 h y| ≤ 1 / 2) :
    init_reg_statement S γ θ₀ B :=
  ⟨memGS_τ₁_of_handOff hI H, memG_τ₁_of_handOff hI H hf⟩

/-- The `α`-parts of B1(c) at `τ₁` (`|α| ≤ 2.5·10⁻⁴`, `≤ 10⁻³`, `≤ 5·10⁻⁴`). -/
theorem b1c_alpha_τ₁_of_handOff :
    |B.alpha B.τ₁| ≤ 2.5e-4 ∧ |B.alpha B.τ₁| ≤ 1e-3 ∧ |B.alpha B.τ₁| ≤ 5e-4 := by
  rw [hI.alpha_eq]
  have := H.h1_alpha; unfold alpha1 at this
  exact ⟨by linarith, by linarith, by linarith⟩

end consequences

/-! ### Reductions: the slope bound and the B2′ energies at `τ₁` -/

/-- `|U(α, y)| ≤ 0.275` for `|α| ≤ α₁`, `y ∈ (0, 700]`. -/
theorem abs_Uprof_le {α y : ℝ} (hα : |α| ≤ alpha1) (hy0 : 0 < y) (hy : y ≤ 700) : |Uprof α y| ≤ 0.275 := by
  have hp : y ^ pExp ≤ 700 * 2 := by
    have h1 : y ^ pExp ≤ (700 : ℝ) ^ pExp := Real.rpow_le_rpow hy0.le hy (by norm_num [pExp])
    have h2 : (700 : ℝ) ^ pExp = 700 * (700 : ℝ) ^ (123 / 5000 : ℝ) := by
      rw [show pExp = 1 + 123 / 5000 by norm_num [pExp], Real.rpow_add (by norm_num), Real.rpow_one]
    have h3 : (700 : ℝ) ^ (123 / 5000 : ℝ) ≤ (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (700 : ℝ) ^ ((40 : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ 40) ^ ((40 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)] at h4
    nlinarith
  have hpos : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0.le _
  unfold Uprof
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num [cU] : (0 : ℝ) < cU), abs_of_nonneg hpos]
  unfold alpha1 at hα
  have : |α| * y ^ pExp ≤ 3 / 20000 * (700 * 2) := mul_le_mul hα hp hpos (by norm_num)
  norm_num [cU] at this ⊢
  nlinarith

/-- **The slope bound of G at `τ₁` reduced** to `sup_{[14,700]} |f − U(α₁, ·)| ≤ 0.2` (a Sobolev consequence of
(H2), (H2f) once `f(τ₁)` is `C¹` in `s`; OPEN). -/
theorem slope_half_of_sup {α : ℝ} {h : ℝ → ℝ} (hα : |α| ≤ alpha1)
    (hv : ∀ y ∈ Icc yG0 700, |slopeOf 700 h y - Uprof α y| ≤ 0.2) :
    ∀ y ∈ Icc yG0 700, |slopeOf 700 h y| ≤ 1 / 2 := by
  intro y hy
  have hU := abs_Uprof_le hα (by have := hy.1; unfold yG0 at this; linarith) hy.2
  have := hv y hy
  calc |slopeOf 700 h y| = |(slopeOf 700 h y - Uprof α y) + Uprof α y| := by ring_nf
    _ ≤ |slopeOf 700 h y - Uprof α y| + |Uprof α y| := abs_add_le _ _
    _ ≤ 1 / 2 := by linarith

/-- `E^A_j ≤ H_{2,j} + H^f_{2,j}`-form: the (A) energy is below the two shell energies (`η_A ≤ 1`), given
integrability of the shell integrand on `[ln 14, ln 700]`. -/
theorem energyA_le_shells {v : ℝ → ℝ} {j : ℕ}
    (hint : IntervalIntegrable (fun s => 28 / Real.exp s * sDer j v s ^ 2) volume (Real.log 14) (Real.log 700)) :
    energyA v j ≤ shellE v j 14 60 + shellE v j 60 700 := by
  have h1 : Real.log 14 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hadd : shellE v j 14 60 + shellE v j 60 700 =
      ∫ s in Real.log 14..Real.log 700, 28 / Real.exp s * sDer j v s ^ 2 := by
    unfold shellE
    refine intervalIntegral.integral_add_adjacent_intervals (hint.mono_set ?_) (hint.mono_set ?_)
    · rw [uIcc_of_le h1, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc_right h2
    · rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc_left h1
  rw [hadd]
  unfold energyA
  rw [intervalIntegral.integral_of_le (h1.trans h2), intervalIntegral.integral_of_le (h1.trans h2)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun s => ?_)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (h1.trans h2)).1 hint) (Eventually.of_forall fun s => ?_)
  · show (0 : ℝ) ≤ 28 / Real.exp s * etaA (Real.exp s) ^ 2 * sDer j v s ^ 2
    positivity
  · show 28 / Real.exp s * etaA (Real.exp s) ^ 2 * sDer j v s ^ 2 ≤ 28 / Real.exp s * sDer j v s ^ 2
    have hA : etaA (Real.exp s) ^ 2 ≤ 1 := by
      have := etaA_nonneg (Real.exp s); have := etaA_le_one (Real.exp s); nlinarith
    have hp : 0 ≤ 28 / Real.exp s * sDer j v s ^ 2 := by positivity
    nlinarith

/-- **The energy part of B2′ at `τ₁`** from (H2), (H2f), the (K6) numbers `H₂ + H₂^f ≤ 2Ê^A` and integrability of
`(28/y)(∂_s^j v)²` on `[ln 14, ln 700]` (regularity at `τ₁`, OPEN: U-1 / `smooth_input` at `τ₁`). -/
theorem memB2_energy_τ₁ {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}
    (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j)
    (hint : ∀ j < 3, IntervalIntegrable (fun s => 28 / Real.exp s *
      sDer j (fun y => slopeOf 700 h y - Uprof P₁.alpha y) s ^ 2) volume (Real.log 14) (Real.log 700)) :
    ∀ j < 3, energyA (B.vA B.τ₁) j ≤ 2 * K.Eh j := by
  intro j hj
  rw [vA_τ₁_of_handOff hI H]
  linarith [energyA_le_shells (hint j hj), H.h2 j hj, H.h2f j hj, hK6 j hj]

/-- info: 'CWFlow.Hairclip.Glue.cMod_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cMod_handOff

/-- info: 'CWFlow.Hairclip.Glue.exists_bsOfHandOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_bsOfHandOff

/-- info: 'CWFlow.Hairclip.Glue.handoffH2_input_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handoffH2_input_of_handOff

/-- info: 'CWFlow.Hairclip.Glue.handoffH3_input_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handoffH3_input_of_handOff

/-- info: 'CWFlow.Hairclip.Glue.init_late_of_handOff_launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_late_of_handOff_launch

/-- info: 'CWFlow.Hairclip.Glue.init_reg_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_reg_of_handOff

/-- info: 'CWFlow.Hairclip.Glue.slope_half_of_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slope_half_of_sup

/-- info: 'CWFlow.Hairclip.Glue.memB2_energy_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB2_energy_τ₁

end CWFlow.Hairclip.Glue
