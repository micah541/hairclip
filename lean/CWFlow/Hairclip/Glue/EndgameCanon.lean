import CWFlow.Hairclip.Glue.ModSolInst
import CWFlow.Hairclip.Glue.BootstrapCanon2
import CWFlow.Hairclip.Zone3.Assemble
import CWFlow.Hairclip.Glue.FlowIend

/-!
# G5b: bootstrap members ⇒ the modulation path stays in `ModM.BmodM`; light Step-3 endgame for the hand-off data

**STATUS: COMPILED 2026-12-07 (`PROGRESS_LOG.md` §50).** Repairs at first compile: added the missing import
`CWFlow.Hairclip.Glue.FlowIend` (for `flowIend_of_maxCDF`); `zero_le _` → `zero_le` (implicit argument in this
Mathlib). No statement changed. No sorry/admit/axiom/native_decide; every main theorem has a
`#guard_msgs in #print axioms` guard.

`PROGRESS_LOG.md` §50. Closes gap G5b (`GAPS.md`) for the canonical bootstrap data `bsCanon` and wires the light part
of the Step-3 endgame for the hand-off data.

## G5b (`mem_BmodM_of_mem`, `path_BmodM_bsCanon`)

At a time `τ ≥ τ₁` with `P τ ∈ 𝒪` and `c_j(P τ) = 0` (the `modulation_bc` clause) and the bootstrap members
`Step3.Mem … τ`, the point `P τ` lies in `ModM.BmodM S D I γ θtip Λ̄` with `Λ̄ = (5.3085·10⁻⁸)²`
(`ModSolInst.mem_BmodM_of_sol` reduces this to four facts, all from members at the SAME `τ`):

* (GS) at `toFP (P τ)`: member GS (`B.P τ = toFP (P τ)`, `bsOfMod_P_of_le`);
* `ValidityBox` of `wAt (P τ)`: B1(c) `.valid`, moved from the member chart to `gsU` by `eq_gsU` +
  `ModM.validityBox_congr_XS`;
* `Λ(wAt (P τ)) ≤ Λ̄`: B1(b) `Λ ≤ L̄(τ) + 2C′` + the barrier peak `LbarPeakK` (`Lam_congr_XS`);
* `CoreBoxes` of `wAt (P τ)`. **The `B1cBox16` issue (GAPS G5) is resolved here, not assumed:** `CoreBoxes` needs
  `JetBox16` (`|w|, |w′| ≤ 10⁻³` on `[0, 16.25]`) and `EBox` (`|w| ≤ 10⁻²` on `[0, x_χ₀]`), while `B1cBox` has no
  `w′` row and only `|w| ≤ 0.02` on `[8, 10.25]`. The missing rows are DERIVED from members: the M2 regular
  representative `w̄ = w` on `[−60, 60]` (`exists_regular_wAt`, at `tlx P(τ) ∈ 𝒪_GS` from `P τ ∈ 𝒪`) has
  `Λ(w̄) ≤ (5.3085e-8)²`; the region-`[8, 12]` Sobolev sup of the M4 route (`E02S.regSups`, `tipNum_regions`: `≤ 1.8e-4`
  at `Λ ≤ 2.5e-15`) applied to `0.94·w̄` (`Λ ≤ 0.8836·(5.3085e-8)² ≤ 2.5e-15`) gives `|w̄|, |w̄′| ≤ 1.8e-4/0.94 ≤ 2e-4`
  on `[8, 12]` (`jet812_of_peak`). (GS2Boot's `jet16_of_peak` gives only `1.07e-3 > 1e-3` and is NOT enough here.)

Numbers: `Λ̄ = (5.3085e-8)² ≈ 2.818e-15`, `B̄ = 1.7e-5`: `ε_E B̄² = 2.89e-15 ≥ Λ̄` (`bmodM_bar`).

## Endgame wiring (`endgameInputs_handOff`, `endgame_handOff`)

`exists_modSol_bsCanon` (§49) produces `τm`, `P`, `hP`, `hτm`, `hsol`, `c_j = 0`, `hin`, and `P2cEnd` conditional on
G5b; `bsCanon_members'` (§48) gives the members on `modDom τ₁ (durOf τ₁ τm)` from the four OPEN bootstrap premises
`hO`, `hL`, `h_improve`, `h_late_open` — which mention the produced `τm`, `P`, so they appear as antecedents INSIDE
the existential conclusion (verbatim as in `bootstrapHyp_bsCanon'`), never as premises. G5b (this module) then gives
`P2cEnd`. `endgame_handOff` feeds everything to `Zone3.m1Inputs_of_BS` (= `M1.endgame_of_BS` with `M1Inputs`
assembled by `Zone3.buildM1Inputs_of_BS`); `M1Inputs.gs2` is `regOpenGS2_bsCanon_table` (members ⇒ `BS σ`), `frame`,
`lam_pos` are `frameLaw_bsOfMod`, `lam_pos_bsOfMod`. The two `Zone3M1Hyp` fields with NO producer in the tree,
`far_cover` and `energy`, are likewise antecedents inside the conclusion (verbatim field statements). `far_cover`
has three disjuncts (ray arm, mirror arm `conj` on the ray graph, `|κ_phys| ≤ Kfar`); the mirror disjunct was added
in PROGRESS_LOG §51 (without it the antecedent is unsatisfiable).
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S

/-! ### The `[8, 12]` jet at the barrier peak -/

/-- **`|w|, |w′| ≤ 2·10⁻⁴` on `[8, 12]` at the bootstrap barrier peak** `Λ(w) ≤ (5.3085·10⁻⁸)²`: the region-4
(`[8, 12]`) bound `≤ 1.8·10⁻⁴` of `tipNum_regions` (at `Λ ≤ 2.5·10⁻¹⁵`, via `E02S.regSups`, `tipNorms_of_Lam`)
applied to `0.94·w`. Premises: the existing fixed-number predicates `NumEIW S eiC`, `SigmaTipBox S`; regularity of
`w`. -/
theorem jet812_of_peak {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : SigmaTipBox S) (hr : EIReg D B w) (ht : E02Tip w)
    (hL : Lam S w ≤ (5.3085e-8 : ℝ) ^ 2) :
    ∀ x ∈ Icc (8 : ℝ) 12, |w x| ≤ 2e-4 ∧ |deriv w x| ≤ 2e-4 := by
  have hL' : Lam S (fun x => (0.94 : ℝ) * w x) ≤ 2.5e-15 := by
    rw [Lam_cmul]
    calc (0.94 : ℝ) ^ 2 * Lam S w ≤ (0.94 : ℝ) ^ 2 * (5.3085e-8 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2.5e-15 := by norm_num
  have hr' := eiReg_cmul hr (0.94 : ℝ)
  have ht' := e02Tip_cmul ht (0.94 : ℝ)
  obtain ⟨hA, hW, hB, -⟩ := tipNorms_of_Lam hN htip hr' hL'
  have hA0 : 0 ≤ (normsOf S (fun x => (0.94 : ℝ) * w x)).A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ (normsOf S (fun x => (0.94 : ℝ) * w x)).W1 := Real.sqrt_nonneg _
  have hB0 : 0 ≤ (normsOf S (fun x => (0.94 : ℝ) * w x)).B := Real.sqrt_nonneg _
  have hreg := E02S.regSups S D B _ htip.1 htip.2 hN hr' ht'
  obtain ⟨-, -, r4⟩ := tipNum_regions _ hA0 hA hW0 hW hB0 hB
  intro x hx
  have hx4 : x ∈ Icc (regLo 4) (regHi 4) := by
    simp [regLo, regHi]; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨j0, j1⟩ := jet_of_region hreg 4 hx4
  have h0 := j0.trans (r4 0 (by decide))
  have h1 := j1.trans (r4 1 (by decide))
  simp only [deriv_const_mul_field', abs_mul] at h0 h1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.94)] at h0 h1
  constructor <;> linarith [abs_nonneg (w x), abs_nonneg (deriv w x)]

/-! ### G5b at one time -/

/-- **G5b at one time: members at `τ` ⇒ `P τ ∈ ModM.BmodM … (5.3085e-8)²`** for `B = bsCanon …`. Premises:
fixed numbers `NumEIW S eiC`, `SigmaTipBox S` (existing), `LbarPeakK K τ₁` (§47); flow `IsCDF`, `SymAbout` on `I`;
the `modulation_bc` clause at `τ` (`P τ ∈ 𝒪`, `c_j(P τ) = 0`; `exists_modSol_handOff`); the members `Step3.Mem` at
`τ` (used: GS, B1(c), B1(b)). Route: module docstring. -/
theorem mem_BmodM_of_mem (S : Shrinker) (hNE : NumEIW S eiC) (htip : SigmaTipBox S) (D : SlowData6)
    {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    {τ₁ : ℝ} {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {K : BSConsts} (hK : LbarPeakK K τ₁)
    {τ : ℝ} (hτ : τ₁ ≤ τ) (hO : P τ ∈ OMod S D.toSlowData I γ θtip)
    (hc : ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0)
    (hM : Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ) :
    P τ ∈ ModM.BmodM S D.toSlowData I γ θtip ((5.3085e-8 : ℝ) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := htip
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hGS : GSOf S ((B.P τ).curve γ) θtip (1 / 2) 1 (B.uAt τ) (fun x => B.θ (τ, x)) := hM.1.1
  have hb : B1cBox S (B.alpha τ) (wOf D.toSlowData (B.alpha τ) (B.uAt τ)) := hM.2.1.1
  have hLam : Lam S (wOf D.toSlowData (B.alpha τ) (B.uAt τ)) ≤ K.Lbar τ + K.twoC := hM.2.2.2.2
  have hBP : B.P τ = toFP (P τ) := bsOfMod_P_of_le hτ
  have ha : B.alpha τ = (P τ).2.2.2 := by
    show (B.P τ).alpha = _; rw [hBP]; rfl
  rw [ha] at hb hLam
  have hQ : tlx (P τ) ∈ OGS S I γ θtip := hO.1
  obtain ⟨wb, hr, hT, hEq⟩ := exists_regular_wAt S D.toSlowData5 hγ hsym hQ
  have hGSo : GSoAt S γ θtip (B.P τ) :=
    ⟨_, _, hGS.1, hGS.2.1, fun x hx => (hGS.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hGS.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hU := eq_gsU hGSo hGS.1 hGS.2.1
  have hWA : EqOn (ModM.wAt S D.toSlowData γ θtip (P τ)) (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ))
      (Icc (-XS) XS) := by
    intro x hx
    show wOf D.toSlowData (P τ).2.2.2 (gsU S γ θtip (toFP (P τ))) x =
      wOf D.toSlowData (P τ).2.2.2 (B.uAt τ) x
    simp only [wOf]
    rw [hU x hx, hBP]
  have hEq' : EqOn wb (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ)) (Icc (-XS) XS) :=
    fun x hx => (hEq hx).trans (hWA hx)
  have hLwb : Lam S wb ≤ (5.3085e-8 : ℝ) ^ 2 := by
    rw [Lam_congr_XS hlo hhi hEq']; exact hLam.trans (hK τ hτ)
  have hj := jet812_of_peak hNE ⟨hlo, hhi⟩ hr hT hLwb
  have hj0 : ∀ x ∈ Icc (8 : ℝ) 12, |wOf D.toSlowData (P τ).2.2.2 (B.uAt τ) x| ≤ 2e-4 ∧
      |deriv (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ)) x| ≤ 2e-4 := by
    intro x hx
    have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
    have hxo : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
    rw [← hEq' hxs, ← ModM.deriv_congr_XS hEq' hxo]
    exact hj x hx
  have hxc0 : S.xChi0 ≤ 31.25 := by unfold Shrinker.xChi0; linarith
  have hxc0' : 16.25 ≤ S.xChi0 := by unfold Shrinker.xChi0; linarith
  have hxc1 : S.xChi1 ≤ 34.25 := by unfold Shrinker.xChi1; linarith
  have hd : ∀ x ∈ Icc (0 : ℝ) 34.25, wD1 (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ)) x =
      deriv (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ)) x := fun x hx => E02S.wD1_eq_deriv hx
  have hcb : ModM.CoreBoxes S (P τ).2.2.2 (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ)) := by
    refine ⟨⟨hb.alpha, hb.w34⟩, fun x hx => ?_, fun x hx => ?_, ⟨hb.d2a.2, fun x hx => ?_, fun x hx => ?_⟩⟩
    · rcases le_or_gt x 8 with h8 | h8
      · have h' := hb.tip x ⟨hx.1, h8⟩
        rw [hd x ⟨hx.1, by linarith⟩] at h'
        exact ⟨h'.1.trans (by norm_num), h'.2.trans (by norm_num)⟩
      rcases le_or_gt x 12 with h12 | h12
      · have h' := hj0 x ⟨h8.le, h12⟩
        exact ⟨h'.1.trans (by norm_num), h'.2.trans (by norm_num)⟩
      · have h' := hb.ir x ⟨by linarith, hx.2⟩
        rw [hd x ⟨by linarith, by linarith [hx.2]⟩] at h'
        exact h'
    · have h' := hb.d1 x ⟨hx.1, by linarith [hx.2]⟩
      rwa [hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩] at h'
    · rcases le_or_gt x 8 with h8 | h8
      · exact (hb.tip x ⟨hx.1, h8⟩).1.trans (by norm_num)
      rcases le_or_gt x 12 with h12 | h12
      · exact (hj0 x ⟨h8.le, h12⟩).1.trans (by norm_num)
      rcases le_or_gt x 16.25 with h16 | h16
      · exact (hb.ir x ⟨by linarith, h16⟩).1.trans (by norm_num)
      · exact (hb.d2a.1 x ⟨h16.le, by linarith [hx.2]⟩).1
    · exact hb.w34 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine mem_BmodM_of_sol hO hc ⟨?_, ?_, ?_⟩ (ModM.CoreBoxes.congr_XS hlo hhi hWA hcb)
  · show GSat S γ θtip (toFP (P τ))
    rw [← hBP]; exact hGS.gsWith
  · exact ModM.validityBox_congr_XS hlo hhi hWA hb.valid
  · show Lam S (ModM.wAt S D.toSlowData γ θtip (P τ)) ≤ _
    rw [Lam_congr_XS hlo hhi hWA]; exact hLam.trans (hK τ hτ)

/-- The numbers of G5b: `Λ̄ = (5.3085·10⁻⁸)²`, `B̄ = 1.7·10⁻⁵` satisfy the premises `0 ≤ B̄`, `Λ̄ ≤ ε_E B̄²` of
`ModM.contSet_BmodM_Iend` / `exists_modSol_bsCanon`. -/
theorem bmodM_bar : (0 : ℝ) ≤ 1.7e-5 ∧ (5.3085e-8 : ℝ) ^ 2 ≤ epsE * (1.7e-5 : ℝ) ^ 2 :=
  ⟨by norm_num, by rw [epsE_eq]; norm_num⟩

/-- **G5b CLOSED (path form): members on `[τ₁, τm)` ⇒ the modulation path stays in `ModM.BmodM … (5.3085e-8)²`** for
`B = bsCanon …`. Premises: as `mem_BmodM_of_mem`, with the `modulation_bc` clause (`hτm`, `hsol`, `c_j = 0`;
conjuncts of `exists_modSol_handOff`) and the members on `modDom τ₁ (durOf τ₁ τm)` (conclusion of
`bsCanon_members'`). -/
theorem path_BmodM_bsCanon (S : Shrinker) (hNE : NumEIW S eiC) (htip : SigmaTipBox S) (D : SlowData6)
    {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    {τ₁ : ℝ} {τm : EReal} {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ} {K : BSConsts} (hK : LbarPeakK K τ₁)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hc : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm → ∀ j : Fin 3, cMod S D.toSlowData γ θtip j (P τ) = 0)
    (hMem : ∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
      Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ) :
    ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), P τ ∈ ModM.BmodM S D.toSlowData I γ θtip ((5.3085e-8 : ℝ) ^ 2) := by
  intro τ hτ
  have h12 := (mem_modDom_durOf hτm τ).1 hτ
  exact mem_BmodM_of_mem S hNE htip D hγ hsym hK h12.1 (hsol τ h12.1 h12.2).1 (hc τ h12.1 h12.2)
    (hMem τ hτ)

/-! ### The endgame inputs for the hand-off data -/

/-- **Step-3 endgame inputs for the hand-off data.** Premises: those of `bootstrapHyp_bsCanon'` with `I = Iend t₀ ↑Tmax`
MINUS `hP`, `hτm`, `hsol` (produced by `exists_modSol_bsCanon`) and minus `htip` (= `hMod.tip`), plus `0 ≤ t₀`.
Conclusion: a modulation path `P` from the hand-off frame with maximal time `τm`, its solution clause, `hin`, and —
conditional on the four OPEN bootstrap premises `hO`, `hL`, `h_improve`, `h_late_open` (verbatim, for the produced
`τm`, `P`) — the members on `modDom τ₁ (durOf τ₁ τm)`, the path in `BmodM … (5.3085e-8)²` (G5b) and `P2cEnd`.
Provenance: `exists_modSol_bsCanon`, `bsCanon_members'`, `path_BmodM_bsCanon`, `bmodM_bar`. -/
theorem endgameInputs_handOff
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (T : Cells.Table) (totS : Cells.Rhs) {P₁ : FramePt}
    {NumU : Prop}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (hEh : ∀ j : Fin 3, 0 < K₀.Eh j) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K₀.Eh j)
    (hC0 : 0 ≤ K₀.C0 1 ∧ 0 ≤ K₀.C0 2) (hDP : SA.DProfFacts D.toSlowData)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS) (hNum : NumU)
    (hCore : ArmCoreS S) (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (hLP : LbarPeak T)
    (hγ : IsCDF (Iend t₀ (Tmax : EReal)) γ) (hsym : SymAbout (Iend t₀ (Tmax : EReal)) γ θtip)
    (ht₀ : 0 ≤ t₀)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (ht : P₁.t ∈ Iend t₀ (Tmax : EReal)) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
        ENNReal.ofReal (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ) < Tmax) ∧
      (Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
          (toWithTop τm) T totS →
        LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) →
        improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) (toWithTop τm) →
        late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) (toWithTop τm) →
        (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
          Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
            (Cells.bsConsts T τ₁ K₀) τ) ∧
        (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
          P τ ∈ ModM.BmodM S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ((5.3085e-8 : ℝ) ^ 2)) ∧
        P2cEnd τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)) Tmax) := by
  obtain ⟨τm, P, hP, hlt, hsol, hc, hin, hP2c⟩ :=
    exists_modSol_bsCanon S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend hγ hsym hMod hNE H ht ht₀
  refine ⟨τm, P, hP, hlt, hsol, hin, fun hO hL hI hLO => ?_⟩
  have hMem := bsCanon_members' S D (Iend t₀ (Tmax : EReal)) γ θtip τ₁ τm P u θ h ϑ θend K₀ T totS
    hN hMod.tip hA hR hγ hsym H hP ht hlt hsol hEh hK6 hC0 hDP hT hC hJ hNum hCore hNE hMod hGC hGP hLP
    hO hL hI hLO
  have hB := path_BmodM_bsCanon S hNE hMod.tip D hγ hsym (lbarPeakK_bsConsts hLP τ₁ K₀) hlt hsol hc hMem
  exact ⟨hMem, hB, hP2c _ 1.7e-5 bmodM_bar.1 bmodM_bar.2 hB⟩

/-! ### The M1 endgame for the hand-off data -/

/-- **The M1 endgame (`T_f = T_max`, rate, energy) for the hand-off data**, light interface. Premises: the
fixed-number premises of `endgameInputs_handOff`; flow `MaxCDF Tmax γ`, symmetry on every `Ioo 0 T`, `0 ≤ t₀ < t₁`,
`ofReal t₁ < Tmax` (→ `IsCDF`/`SymAbout` on `Iend t₀ ↑Tmax` and `t₁ ∈ I` by `flowIend_of_maxCDF`); hand-off
`HandOffWith`, `λ₁ ≤ 6.75·10⁻⁵` (premise `hl1` of `M1.endgame_of_BS`); endgame constants `≥ 0`.
Conclusion: a modulation path from the hand-off frame such that — conditional on the four OPEN bootstrap premises
(`hO`, `hL`, `h_improve`, `h_late_open`, verbatim) and the two OPEN `Zone3M1Hyp` fields `far_cover`, `energy`
(verbatim, NO producer in the tree) — the conclusion of `M1.endgame_of_BS` holds for `B = bsCanon …`,
`Dm = durOf τ₁ τm` (`physEnd = T_max = T < ∞` inside `EndgameConclusionL`, `T − t₁ ≤ 2.1·10⁻¹⁷`, curvature rate,
bending energy). Provenance: `endgameInputs_handOff`, `frameLaw_bsOfMod`, `lam_pos_bsOfMod`,
`regOpenGS2_bsCanon_table` (`M1Inputs.gs2`), `Zone3.m1Inputs_of_BS` (= `M1.endgame_of_BS` ∘
`Zone3.buildM1Inputs_of_BS`). -/
theorem endgame_handOff
    (S : Shrinker) (D : SlowData6) (t₀ : ℝ) (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) (θtip τ₁ : ℝ)
    (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K₀ : BSConsts) (T : Cells.Table) (totS : Cells.Rhs) {P₁ : FramePt}
    {NumU : Prop} {Etip Crest Cray Kfar L₁ : ℝ}
    (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (hEh : ∀ j : Fin 3, 0 < K₀.Eh j) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K₀.Eh j)
    (hC0 : 0 ≤ K₀.C0 1 ∧ 0 ≤ K₀.C0 2) (hDP : SA.DProfFacts D.toSlowData)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS) (hNum : NumU)
    (hCore : ArmCoreS S) (hNE : NumEIW S eiC) (hMod : ModM.ModNum S D.toSlowData (BU1 S))
    (hGC : GS2Cells S D.toSlowData) (hGP : GS2Sups S D.toSlowData) (hLP : LbarPeak T)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hCy : 0 ≤ Cray) (hKf : 0 ≤ Kfar)
    (hγM : MaxCDF Tmax γ)
    (hsymT : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < Tmax → U1.SymAbout (Ioo 0 T') γ θtip)
    (ht₀ : 0 ≤ t₀) (h01 : t₀ < P₁.t) (h1 : ENNReal.ofReal P₁.t < Tmax)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) (hl1 : P₁.lam ≤ 6.75e-5) :
    ∃ (τm : EReal) (P : ℝ → P4), toFP (P τ₁) = P₁ ∧ (τ₁ : EReal) < τm ∧
      (∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
        P τ ∈ OMod S D.toSlowData (Iend t₀ (Tmax : EReal)) γ θtip ∧
          HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 = P₁.t ∧
      (Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
          (toWithTop τm) T totS →
        LemmaU.launch_statement NumU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) →
        improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) (toWithTop τm) →
        late_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
          (Cells.bsConsts T τ₁ K₀) (toWithTop τm) →
        (∀ τ ∈ modDom τ₁ (durOf τ₁ τm), ∀ θ' : ℝ,
          130 ≤ ‖((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ θ'‖ →
          (∃ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ),
            ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ θ' =
                S.rayPt y ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).h (τ, y)) ∧
              |curv (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ) θ'| ≤ Cray / y) ∨
          (∃ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ),
            (starRingEnd ℂ) (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ θ') =
                S.rayPt y ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).h (τ, y)) ∧
              |curv (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).curve γ) θ'| ≤ Cray / y) ∨
          |curv (fun θ'' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).t, θ'')) θ'| ≤
            Kfar) →
        (∀ τ ∈ modDom τ₁ (durOf τ₁ τm),
          EnergyRegions (fun θ' => γ (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).t, θ'))
            ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ) Etip Crest Kfar L₁) →
        ∃ (T' : ℝ) (pstar : ℂ),
          EndgameConclusionL Tmax
              (physEnd τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))) γ
              (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1
              (lamP τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))
                (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam)
              (pP τ₁ (durOf τ₁ τm) (tOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend))
                (xiOf (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)))
              (hairclipConsts Cray Kfar) T' pstar ∧
            T' - (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).t1 ≤ 2.1e-17) := by
  have hpos : 0 < Tmax := lt_of_le_of_lt zero_le h1
  obtain ⟨hγ, hsym, hI⟩ := flowIend_of_maxCDF hγM hpos hsymT ht₀ (Tend := (Tmax : EReal)) rfl
  have ht : P₁.t ∈ Iend t₀ (Tmax : EReal) := hI P₁.t h01 h1
  obtain ⟨τm, P, hP, hlt, hsol, hin, hrest⟩ :=
    endgameInputs_handOff S D t₀ Tmax γ θtip τ₁ u θ h ϑ θend K₀ T totS hN hA hR hEh hK6 hC0 hDP hT hC hJ
      hNum hCore hNE hMod hGC hGP hLP hγ hsym ht₀ H ht
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hBP1 : B.P τ₁ = P₁ := (bsOfMod_P_of_le le_rfl).trans hP
  have ht1 : B.t1 = P₁.t := by show (B.P τ₁).t = _; rw [hBP1]
  refine ⟨τm, P, hP, hlt, hsol, ht1, fun hO hL hIm hLO hfar hen => ?_⟩
  obtain ⟨hMem, -, hP2c⟩ := hrest hO hL hIm hLO
  have hDm := durOf_pos hlt
  have hgs2 : ∀ τ ∈ modDom τ₁ (durOf τ₁ τm), GSWith S ((B.P τ).curve γ) θtip XS 5.40e-4 0.0410 := by
    intro τ hτ
    have h12 := (mem_modDom_durOf_iff_withTop hlt τ).1 hτ
    exact regOpenGS2_bsCanon_table S hNE hMod.tip D hGC hGP _ γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K₀ T hLP hlt
      hsol τ h12.1 h12.2 fun s hs => hMem s (Icc_sub_modDom hDm hτ hs)
  have hZ : Zone3.Zone3M1Hyp S γ θtip B (durOf τ₁ τm) Etip Crest Cray Kfar L₁ := ⟨hgs2, hfar, hen⟩
  have ht1p : 0 < B.t1 := by
    rw [ht1]; exact lt_of_le_of_lt ht₀ ((mem_Iend_coe_ennreal_iff ht₀).1 ht).1
  have hl1' : B.lam1 ≤ 6.75e-5 := by show (B.P τ₁).lam ≤ _; rw [hBP1]; exact hl1
  obtain ⟨T', pstar, hEnd, hT', -⟩ := Zone3.m1Inputs_of_BS hN hγM hDm (lam_pos_bsOfMod hlt hsol)
    (frameLaw_bsOfMod hlt hsol) hMem hZ hin hP2c ht1p hl1' hE hCr hCy hKf
  exact ⟨T', pstar, hEnd, hT'⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.jet812_of_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jet812_of_peak

/-- info: 'CWFlow.Hairclip.Glue.mem_BmodM_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_BmodM_of_mem

/-- info: 'CWFlow.Hairclip.Glue.path_BmodM_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_BmodM_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.endgameInputs_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgameInputs_handOff

/-- info: 'CWFlow.Hairclip.Glue.endgame_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endgame_handOff

end CWFlow.Hairclip.Glue
