import CWFlow.Hairclip.Glue.B1cPeakCanon
import CWFlow.Hairclip.Glue.ModSharpCanon
import CWFlow.Hairclip.Traj.ModState
import CWFlow.Hairclip.Glue.HairConstsW2

/-!
# A2: `ModHyp2` (the `modBoundsR2_2` premise) at the regular representative, at every `τ ∈ [τ₁, σ]` (incl. `τ₁`)

Track A2 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.2–2.3; closes the limit noted in `A1_REPORT.md` ("producing the
`modBoundsR2_2` conclusion at `τ₁` is not part of A1"). No U-1 window chart (`U1ConclX`) is used, so `σ = τ₁` works.

* `jet810_of_peak`: `Jet810` (`|w|, |w′| ≤ 10⁻³` on `[8, 10.25]`) from `Λ ≤ peak²` at a regular representative
  (region sups `[8, 12]`, `K = KREG812 ≤ 992.5`, peak norm boxes; `≤ 2·10⁻⁴`, gate `A2/gate` rows `J810`);
* `modHyp2_rep`: at `τ ≥ τ₁` on the modulation path, with `MemOthers` and `Jet810` at `τ`: a regular representative
  `w̄ = wAt(P τ) = w(τ)` on `[−60, 60]` and `ModM.ModHyp2 … (P τ).α (𝒜₀, −𝒜₁, 𝒜₂)(P τ) w̄` (the field list of
  `Traj.modHyp2_wSl`, with `exists_regular_wAt` in place of the window slice);
* `modSharp_at`: `|𝒜₂(P τ)| ≤ β̄`, `|a(τ)|, |b(τ)| ≤ ā` at `τ` (`modBoundsR2_2_holds` + A1 `modSharp_of_R2`), with
  `MemOthers`, `Λ ≤ peak²`, `|α| ≤ α₁` at `τ` only (`Jet810` derived);
* `modSharp_bs_at`, `improve_f2_bsCanon`: the same under `BS(σ)` with the numeric premises on `K`, hence the `.f2`
  index of `improve_statement` on `[τ₁, σ]` for every `σ` (incl. `σ = τ₁`);
* `improve_b1c_bsCanon_A15`, `improve_f2_bsCanon_A15`: the production constants `K = bsConsts A15 τ₁ K₀`
  (`lbarPeak_A15`, `abar_A15_le_alpha1`).

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number premise.
Records `writeup/lean_wp/TAKEOVER/A2/`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue.B1cPeak

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

/-! ### `Jet810` at the peak -/

theorem sset_812_le {N : EINorms} {K : ℝ} (hA0 : 0 ≤ N.A) (hW0 : 0 ≤ N.W1) (hB0 : 0 ≤ N.B)
    (hA : N.A ≤ 5.3085e-8) (hB : N.B ≤ 1.679e-5) (hW : N.W1 ≤ 9.5e-7) (hK0 : 0 ≤ K) (hK : K ≤ 992.5)
    (j : Fin 3) (hj : j.val ≤ 1) : E02S.sset eiC K N j ≤ 2e-4 := by
  have hP : eiC.PHX = 1.0830000000000002 := rfl
  fin_cases j
  · show Real.sqrt (N.A * (K * (eiC.PHX * N.A + 2 * N.W1))) ≤ 2e-4
    rw [hP]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans ?_ (by norm_num :
      (5.3085e-8 : ℝ) * (992.5 * (1.0830000000000002 * 5.3085e-8 + 2 * 9.5e-7)) ≤ (2e-4) ^ 2)⟩
    gcongr
  · show Real.sqrt (N.W1 * (K * (eiC.PHX * N.W1 + 2 * N.B))) ≤ 2e-4
    rw [hP]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans ?_ (by norm_num :
      (9.5e-7 : ℝ) * (992.5 * (1.0830000000000002 * 9.5e-7 + 2 * 1.679e-5)) ≤ (2e-4) ^ 2)⟩
    gcongr
  · simp at hj

/-- **`Jet810` from `Λ ≤ peak²`** at a regular representative `w̄` of `w` (`[8, 10.25] ⊂` region `[8, 12]`). -/
theorem jet810_of_peak {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {wb w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk wb) (ht : E02Tip wb)
    (hw : EqOn wb w (Icc (-XS) XS)) (hL : Lam S wb ≤ SA.peak ^ 2) : Jet810 w := by
  obtain ⟨hA0, hW0, hB0, hWI, hE1⟩ := ModSharp.ell_of_Lam hN htip hr hL
  obtain ⟨nA, nB, nW⟩ := peak_norms hA0 hW0 hB0 hWI hE1
  have hreg := E02S.regSups S D Bk wb htip.1 htip.2 hN hr ht
  have hK : E02S.Kreg eiC 4 = eiC.KREG812 := rfl
  have hK0 : (0 : ℝ) ≤ eiC.KREG812 := by norm_num [eiC]
  have hK1 : eiC.KREG812 ≤ 992.5 := by norm_num [eiC]
  intro x hx
  have hxr : x ∈ Icc (regLo 4) (regHi 4) := by
    have e1 : regLo 4 = 8 := by simp [regLo]
    have e2 : regHi 4 = 12 := by simp [regHi]
    rw [e1, e2]; exact ⟨hx.1, by linarith [hx.2]⟩
  obtain ⟨j0, j1⟩ := jet_of_region hreg 4 hxr
  have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  rw [← hw hxs, ← ModM.wD1_congr_XS hw hxs, E02S.wD1_eq_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have b0 : E02S.sset eiC (E02S.Kreg eiC 4) (normsOf S wb) 0 ≤ 2e-4 := by
    rw [hK]; exact sset_812_le hA0 hW0 hB0 nA nB nW hK0 hK1 0 (by decide)
  have b1 : E02S.sset eiC (E02S.Kreg eiC 4) (normsOf S wb) 1 ≤ 2e-4 := by
    rw [hK]; exact sset_812_le hA0 hW0 hB0 nA nB nW hK0 hK1 1 (by decide)
  exact ⟨(j0.trans b0).trans (by norm_num), (j1.trans b1).trans (by norm_num)⟩

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **`ModHyp2` at a regular representative** of `w(τ)`, at any `τ ≥ τ₁` on the modulation path (in particular at
`τ₁`, where `w̄` is the hand-off representative). Premises: those of `Traj.modHyp2_wSl` without the window chart
(`hU`, `hu`, `hα`): flow, `SigmaTipBox`, solution clause, fixed numbers `hE02`, `hSpec`, `hMH`, hand-off
`hP`, `H`; state `MemOthers` and `Jet810` at `τ`. -/
theorem modHyp2_rep (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {τ : ℝ} (hτ : τ₁ ≤ τ) (hτm' : (τ : EReal) < τm) {K : BSConsts}
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ)) :
    ∃ wb : ℝ → ℝ, EIReg D.toSlowData (BU1 S) wb ∧ E02Tip wb ∧
      EqOn wb ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) (Icc (-XS) XS) ∧
      ModM.ModHyp2 S D.toSlowData ModM.modC eiC e02C (BU1 S) Bf (P τ).2.2.2 (AMod S D.toSlowData γ θtip (P τ) 0)
        (-(AMod S D.toSlowData γ θtip (P τ) 1)) (AMod S D.toSlowData γ θtip (P τ) 2) wb := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hO := (hsol τ hτ hτm').1
  obtain ⟨wb, hr, hT, hEqA⟩ := exists_regular_wAt S D.toSlowData5 hγ hsym hO.1
  have hG : GSOf S ((B.P τ).curve γ) θtip (1 / 2) 1 (B.uAt τ) (fun x => B.θ (τ, x)) := hM.1.1
  have hBP : B.P τ = toFP (P τ) := bsOfMod_P_of_le hτ
  have ha : B.alpha τ = (P τ).2.2.2 := by
    show (B.P τ).alpha = _; rw [hBP]; rfl
  have hGSo : GSoAt S γ θtip (B.P τ) :=
    ⟨_, _, hG.1, hG.2.1, fun x hx => (hG.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hG.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hU := eq_gsU hGSo hG.1 hG.2.1
  have hEqB : EqOn wb (B.w D.toSlowData τ) (Icc (-XS) XS) := by
    intro x hx
    rw [hEqA hx]
    show wOf D.toSlowData (P τ).2.2.2 (gsU S γ θtip (toFP (P τ))) x =
      wOf D.toSlowData (B.alpha τ) (B.uAt τ) x
    rw [ha]
    simp only [wOf]
    rw [hU x hx, hBP]
  have hc := cMod_zero_path hγ hsym htip hsol hP H hτ hτm'
  have hcons := ModM.constraints_congr_XS htip.1 htip.2 hEqA (constraints_wAt_of_cMod hc)
  have hm := ModM.bridgeM_holds S D.toSlowData I γ θtip (BU1 S) (P τ) hγ hsym htip D.f3_cont hO ⟨wb, hr, hEqA⟩
  have hmod := ModM.modEq_congr_XS htip.1 htip.2 hEqA hm
  have hSB := stateBoxes_of_mem htip.1 htip.2 hM hj hr hEqB
  rw [ha] at hSB
  obtain ⟨hEI, h0, -, hJ, -, -, hEB⟩ := hSB
  refine ⟨wb, hr, hT, hEqB, ?_⟩
  exact
    { arith := ModM.modArith_hair, num := hMH.num, spec := hSpec, e0t := hE02.t, e0n := hE02.n,
      nl0 := hMH.nl0, f3r := hMH.f3r, tipLo := htip.1, tipHi := htip.2, reg := hr,
      tip := hT, f3c := hMH.f3c, cons := hcons, modEq := hmod, valid := hEI.Bf, e0box := h0, jet16 := hJ,
      agmin := e02Arith_hair.2.2.2.2.2.2.1, ebox := hEB, numT := hMH.numT,
      d1core := fun x hx => hEI.Bc x ⟨by unfold xIR1; linarith [hx.1],
        hx.2.trans ((ModM.xChi0_le htip.1).trans (by unfold xOR1; norm_num))⟩ }

/-- **Sharp modulation sups at one `τ ≥ τ₁`** (incl. `τ₁`) without a window chart: `|𝒜₂(P τ)| ≤ β̄`,
`|a(τ)|, |b(τ)| ≤ ā`. State premises at `τ` only: `MemOthers`, `Λ ≤ peak²`, `|α| ≤ α₁` (`Jet810` is derived). -/
theorem modSharp_at (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {τ : ℝ} (hτ : τ₁ ≤ τ) (hτm' : (τ : EReal) < τm) {K : BSConsts}
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hpk : LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2)
    (hal : |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1) :
    |AMod S D.toSlowData γ θtip (P τ) 2| ≤ SA.betabar ∧
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ| ≤ SA.abar ∧
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).b τ| ≤ SA.abar := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  obtain ⟨Bk, wb0, hr0, hT0, hEq0⟩ := hrep_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ (hsol τ hτ hτm').1 hM.1.1
  have hL0 : Lam S wb0 ≤ SA.peak ^ 2 := (ModSharp.lam_rep htip hEq0).trans_le hpk
  have hj : Jet810 (B.w D.toSlowData τ) := jet810_of_peak hNE htip hr0 hT0 hEq0 hL0
  obtain ⟨wb, hr, -, hEq, hMH2⟩ := modHyp2_rep hγ hsym htip hsol hE02 hSpec hMH hP H hτ hτm' hM hj
  have hBP : B.P τ = toFP (P τ) := bsOfMod_P_of_le hτ
  have ha : B.alpha τ = (P τ).2.2.2 := by
    show (B.P τ).alpha = _; rw [hBP]; rfl
  have hal' : |(P τ).2.2.2| ≤ alpha1 := by rw [← ha]; exact hal
  have h25 : |(P τ).2.2.2| ≤ 2.5e-4 := hal'.trans (by norm_num [alpha1])
  have hR2 := ModM.modBoundsR2_2_holds S D.toSlowData (BU1 S) Bf _ _ _ _ _ hMH2 h25
  have hL : Lam S wb ≤ SA.peak ^ 2 := (ModSharp.lam_rep htip hEq).trans_le hpk
  obtain ⟨hb, ha', hb'⟩ := ModSharp.modSharp_of_R2 hNE htip hr hL hal' hR2
  obtain ⟨ea, eb⟩ := ModSharp.bsCanon_ab_of_le (S := S) (D := D) (γ := γ) (θtip := θtip) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hτ
  refine ⟨hb, ?_, ?_⟩
  · rw [ea]; exact ha'
  · rw [eb, ← abs_neg]; exact hb'

/-- **`modSharp_at` under `BS(σ)`**, at every `τ ∈ [τ₁, σ]` (incl. `σ = τ₁`), with the numeric premises on `K`. -/
theorem modSharp_bs_at (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    |AMod S D.toSlowData γ θtip (P τ) 2| ≤ SA.betabar ∧
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ| ≤ SA.abar ∧
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).b τ| ≤ SA.abar := by
  have hM : Step3.Mem S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ := hBS τ hτ
  obtain ⟨hReg, hSc, hLt, hB1a, hB1b⟩ := hM
  have hσ' : (σ : EReal) < τm := (coe_lt_toWithTop_iff hτm σ).1 hσ
  have hτm' : (τ : EReal) < τm := lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hτ.2) hσ'
  have hp : SA.peak = 5.3085e-8 := rfl
  refine modSharp_at hγ hsym htip hsol hNE hE02 hSpec hMH hP H hτ.1 hτm' ⟨hReg, hSc, hLt⟩ ?_
    (hB1a.trans (hAB τ hτ.1))
  rw [hp]; exact hB1b.trans (hLP τ hτ.1)

/-- **Improve's `.f2` member for `bsCanon`** (the `.f2` index of `improve_statement`; `qF2 ≤ 0.5`), every `σ`
including `σ = τ₁` (no window chart). -/
theorem improve_f2_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .f2 τ ≤ bsC' K .f2 :=
  fun _ hσ hBS _ hτ =>
    ModSharp.qF2_le_of_ab (modSharp_bs_at hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hLP hAB hσ hBS hτ).2

/-! ### The production constants `K = bsConsts A15 τ₁ K₀` -/

/-- `.b1c` of `improve_statement` at the production constants. -/
theorem improve_b1c_bsCanon_A15 (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (K₀ : BSConsts) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b1c τ ≤
          bsC' (Cells.bsConsts Cells.A15.table τ₁ K₀) .b1c :=
  improve_b1c_bsCanon hγ hsym htip hNE hN hR hCo hτm hsol (lbarPeakK_bsConsts lbarPeak_A15 τ₁ K₀)
    (fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ)

/-- `.f2` of `improve_statement` at the production constants. -/
theorem improve_f2_bsCanon_A15 (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (K₀ : BSConsts) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
        (Cells.bsConsts Cells.A15.table τ₁ K₀) σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .f2 τ ≤
          bsC' (Cells.bsConsts Cells.A15.table τ₁ K₀) .f2 :=
  improve_f2_bsCanon hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H (lbarPeakK_bsConsts lbarPeak_A15 τ₁ K₀)
    (fun τ hτ => abar_A15_le_alpha1 τ₁ τ hτ)

end canon

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.jet810_of_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jet810_of_peak

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.modHyp2_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modHyp2_rep

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.modSharp_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modSharp_at

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.modSharp_bs_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modSharp_bs_at

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.improve_f2_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_f2_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.improve_b1c_bsCanon_A15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b1c_bsCanon_A15

/-- info: 'CWFlow.Hairclip.Glue.B1cPeak.improve_f2_bsCanon_A15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_f2_bsCanon_A15

end CWFlow.Hairclip.Glue.B1cPeak
