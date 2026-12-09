import CWFlow.Hairclip.FluxM.Producer
import CWFlow.Hairclip.Traj.TrajCanon
import CWFlow.Hairclip.Traj.BeBoxInduction
import CWFlow.Hairclip.U1P.U1DGlue
import CWFlow.Hairclip.Flux3.ArithR

/-!
# W3B (6): `FluxCanon` — the flux interface `Traj.FluxObligation` at `bsCanon`, `hairK`, `hairFlux`

DESIGN1 §4.3 F7. On a window `[τ₁, σ]` with `MemOthers ∧ Jet810 ∧ Be0` and a U-1 chart `(W, uC)` identified with
`bsCanon`:

1. the one-time boxes `FluxPtHyp0` (`ptHyp0_window`): `EIBox` and the `s₁` row from `stateBoxes_of_mem`, the `s₀`
   row from `Be0` (`deriv_eq_wD1_rep`), `|a|, |b| ≤ 10⁻⁶` from (F2) and the path identification, `EIReg` from
   `U1ConclX`;
2. the shell data (W3A `shellChart_bsCanon`; `700 ≤ Ymax` from (F2), `ymax_ge_700_window_bsOfMod`);
3. `SAReg` (`sa_smooth_of_modulation`, `sa_alpha_smooth_of_U1Concl`);
4. `FluxMData` (`fluxMData_of_shell` at `hairWit`, `mDataArith_hair`, `dataArith_hairR`), `FluxWinReg` (`U1c_holds`);
5. `FluxTraj` (`Flux3.fluxTraj_of_MData`, `arith_hairR`).

New fixed-number premises: `ChartNum S D`, `ShellProfNum S D`, `FluxShellNumW S D (BU1 S)`, and the tip enclosure
`TipEncl S` (it replaces `SigmaTipBox`). No sorry/admit/axiom/native_decide.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.FluxM

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Flux3 Traj

/-! ### The data constants depend only on `Eh`, `C0`, `C1` -/

theorem MDataWit.ok_congr {K K' : BSConsts} (h : ∀ k, K.Eh k = K'.Eh k) {r : MDataWit} (hr : r.ok K) :
    r.ok K' :=
  ⟨fun k => by have := hr.zq k; simpa only [QE, h] using this, hr.rD, hr.rS, hr.rP2, hr.rP3, hr.rP4, hr.rP2sq,
    hr.isq⟩

theorem MDataArith.congr {K K' : BSConsts} (h0 : ∀ k, K.C0 k = K'.C0 k) (h1 : ∀ k, K.C1 k = K'.C1 k)
    {FC : Flux2.Flux2Consts} {r : MDataWit} (hA : MDataArith K FC r) : MDataArith K' FC r := by
  have e3a : L3a K' = L3a K := by funext i; simp only [L3a, h0]
  have e3b : L3b K' r = L3b K r := by funext i; simp only [L3b, h1]
  have e4a : L4a K' FC = L4a K FC := by funext i; simp only [L4a, h0]
  have e4b : L4b K' FC r = L4b K FC r := by funext i; simp only [L4b, h1]
  exact ⟨hA.M0, hA.M1, hA.M2, by rw [e3a]; exact hA.m3c, by rw [e3b]; exact hA.m3s, by rw [e4a]; exact hA.m4c,
    by rw [e4b]; exact hA.m4s⟩

theorem hairWit_ok_bs (τ₁ : ℝ) : hairWit.ok (Cells.bsConsts Cells.A15.table τ₁ hairK) :=
  MDataWit.ok_congr (K := hairK) (K' := Cells.bsConsts Cells.A15.table τ₁ hairK) (fun _ => rfl) hairWit_ok

theorem mDataArith_hair_bs (τ₁ : ℝ) :
    MDataArith (Cells.bsConsts Cells.A15.table τ₁ hairK) hairFlux hairWit :=
  MDataArith.congr (K := hairK) (K' := Cells.bsConsts Cells.A15.table τ₁ hairK) (FC := hairFlux) (fun _ => rfl) (fun _ => rfl) mDataArith_hair

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **The one-time boxes of the flux unit** at every time of a window, for any `(a, b)` with `|a|, |b| ≤ 10⁻⁶`. -/
theorem ptHyp0_window {K : BSConsts} {σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ} (hTE : SA.D1.TR.TipEncl S)
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hαe : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    (hwin : ∀ τ ∈ Icc τ₁ σ, Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      K τ ∧ Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) ∧
      Be0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) {a b : ℝ} (ha : |a| ≤ 1e-6) (hb : |b| ≤ 1e-6) :
    FluxPtHyp0 S D.toSlowData (BU1 S) ((P τ).2.2.2) a b (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
  obtain ⟨c1, c2⟩ := SA.D1.TR.tipEncl_bounds hTE
  have hR : EIReg D.toSlowData (BU1 S) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) :=
    eiReg_of_U1ConclX hU hτ
  have hEq := wSl_eqOn (D := D.toSlowData) hu hαe hτ
  have hSB := stateBoxes_of_mem c1 c2 (hwin τ hτ).1 (hwin τ hτ).2.1 hR hEq
  rw [hαe τ hτ] at hSB
  have hBe : BeBox eiC (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
    intro x hx
    have hx0 : x ∈ Icc (0 : ℝ) 60 := ⟨by linarith [hx.1], hx.2⟩
    refine ⟨?_, hSB.2.2.2.2.2.1 x hx⟩
    rw [deriv_eq_wD1_rep hR hEq hx0]
    exact (hwin τ hτ).2.2 x hx
  exact ⟨hSB.1, ⟨ha, hb⟩, be_of_BeBox hBe, hR⟩

/-- **`FluxObligation` for `bsCanon`** at `hairK` (through `Cells.bsConsts A15`) and `hairFlux`. -/
theorem fluxObligation_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S)
    (hCN : TipRay.ChartNum S D.toSlowData) (hSP : ShellProfNum S D.toSlowData5)
    (hSW : FluxShellNumW S D.toSlowData (BU1 S)) :
    FluxObligation S D γ θtip τ₁ P (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts Cells.A15.table τ₁ hairK) (toWithTop τm) hairFlux := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have htip : SigmaTipBox S := SA.D1.TR.tipEncl_bounds hTE
  intro σ hlt hσ hwin W uC hU hu
  have hGS : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip B τ := fun τ hτ => (hwin τ hτ).1.1.1
  obtain ⟨-, -, -, -, hαe, hab⟩ := pathChart_bsCanon (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym htip hτm hsol hlt hσ hGS
  have hF2 : ∀ τ ∈ Icc τ₁ σ, MemF2 B τ := fun τ hτ => (hwin τ hτ).1.2.1.2.1
  have hsw := hsol_window (D := D) hτm hsol hσ
  -- the one-time boxes, for the frame `(a, b)` and for the graph `(a, b)`
  have hP0B : ∀ τ ∈ Icc τ₁ σ, FluxPtHyp0 S D.toSlowData (BU1 S) (B.alpha τ) (B.a τ) (B.b τ)
      (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
    intro τ hτ
    rw [hαe τ hτ]
    exact ptHyp0_window hTE hU hu hαe hwin hτ (hF2 τ hτ).1 (hF2 τ hτ).2
  have hP0 : ∀ τ ∈ Icc τ₁ σ, FluxPtHyp0 S D.toSlowData (BU1 S) ((P τ).2.2.2) (AMod S D.toSlowData γ θtip (P τ) 0)
      (-(AMod S D.toSlowData γ θtip (P τ) 1)) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) := by
    intro τ hτ
    obtain ⟨ea, eb⟩ := hab τ hτ
    have h1 : |B.a τ| ≤ 1e-6 := (hF2 τ hτ).1
    have h2 : |B.b τ| ≤ 1e-6 := (hF2 τ hτ).2
    rw [ea] at h1; rw [eb] at h2
    exact ptHyp0_window hTE hU hu hαe hwin hτ h1 (by rw [abs_neg]; exact h2)
  -- `700 ≤ Ymax` on the window
  have hYm : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ := fun τ hτ =>
    ymax_ge_700_window_bsOfMod (fun τ' hτ' => hsw τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩)
      (fun τ' hτ' => hF2 τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩) hτ.1
  -- the shell data
  have hSh := TipRay.shellChart_bsCanon hγ hτm hsol hσ hU hu hαe hN hR hTE hCN (fun τ hτ => (hwin τ hτ).1.1) hYm hP0B
  -- `SAReg`
  have ha4 : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := fun τ hτ => by
    rw [← (hab τ hτ).1]; exact a_le_quarter_of_F2 (hF2 τ hτ)
  have hSR : SA.D1.SAReg B σ :=
    ⟨hlt.le, sa_smooth_of_modulation S hN D I γ θtip hγ hsym htip P τ₁ σ hlt hsw ha4 rfl
      (fun τ hτ => bsOfMod_P_of_le hτ.1) (fun τ hτ => (hwin τ hτ).1.1),
      sa_alpha_smooth_of_U1Concl hU.toU1Concl B rfl hαe⟩
  -- the regularity of the windows
  have hRw : FluxWinReg τ₁ σ (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC) :=
    fluxWinReg_of_U1c (U1P.U1c_holds S D.toSlowData5 γ θtip _ _ _ _ _ _ _ τ₁ σ W uC hlt hU)
  -- `FluxMData`
  have hM : FluxMData τ₁ σ (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC) :=
    fluxMData_of_shell (D := D.toSlowData5) (K := Cells.bsConsts Cells.A15.table τ₁ hairK)
      (FC := hairFlux) (r := hairWit) hTE hSP (hairWit_ok_bs τ₁) (mDataArith_hair_bs τ₁) dataArith_hairR rfl hSR
      (fun τ hτ => TipRay.slice_contDiff hU hτ)
      (fun τ hτ => ⟨hαe τ hτ, by rw [← hαe τ hτ]; exact (hwin τ hτ).1.2.1.1.alpha⟩)
      (fun τ hτ => wSl_eqOn hu hαe hτ) hSh (fun τ hτ => (hwin τ hτ).1.2.1.2.2.1.energy)
      (hwin σ ⟨hlt.le, le_rfl⟩).1.2.2.1 hRw
  exact fluxTraj_of_MData hSW arith_hairR.1 arith_hairR.2 dataArith_hairR hP0 hM hRw

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.FluxM.ptHyp0_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ptHyp0_window
/-- info: 'CWFlow.Hairclip.FluxM.fluxObligation_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fluxObligation_bsCanon

end CWFlow.Hairclip.FluxM
