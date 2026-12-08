import CWFlow.Hairclip.Cells.TotSMono

/-!
# Traj T1: `pairings_le_totS` without `H8Box` (the `d2a` form)

`Cells.pairings_le_totS` takes `H8Box α w`, whose second conjunct (`|w|, |w′|, |w″| ≤ 0.02` on
`[31.25, 34.25]`) is not supplied by bootstrap membership. Following `CHECK_TRAJ_DEFECTS.md` §1.3–1.4 (a),
this module replaces `H8Box` by the `B1cBox.d2a` row
`(∀ x ∈ [16.25, 31.25], |w x| ≤ 0.01 ∧ |w′ x| ≤ 0.01) ∧ |α| ≤ 1e-3`:

* `ebox_of_d2a`: `EBox` from `E0Box + d2a + JetBox16` (copy of `ModM.ebox_of` with `h8.1` ↦ `d2a`;
  the `[x_χ₀, x_χ₁]` row is `E0Box.2`, which is the same row as `B1cBox.w34`);
* `modHyp_of_E02_d2a`: `ModHyp` from the E02 hypothesis list with `d2a` in place of `H8Box`;
* `pairings_le_totS_d2a`: same conclusion as `Cells.pairings_le_totS`, with the hair block from
  `ModM.E02_hair_block2_of_d2a`. `EI2.ei_hair` never used `H8Box`.

Note: `d2a` is stated with `deriv w` (as in `E02_hair_block2_of_d2a`); `B1cBox.d2a` uses `wD1 w`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
  CWFlow.Hairclip.ModM CWFlow.Hairclip.Cells

/-- `EBox` from `E0Box + d2a + JetBox16` (no `H8Box`). -/
theorem ebox_of_d2a {S : Shrinker} {α : ℝ} {w : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (h0 : E0Box α w)
    (hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3)
    (hJ : JetBox16 w) : EBox S α w := by
  have c0 := ModM.xChi0_le hlo; have c1 := ModM.xChi1_le hlo; have c0' := ModM.xChi0_ge hhi
  refine ⟨h0.1.trans (by norm_num), fun x hx => ?_, fun x hx => h0.2 x ⟨by linarith [hx.1], hx.2.trans c1⟩⟩
  rcases le_total x 16.25 with h | h
  · exact (hJ x ⟨hx.1, h⟩).1.trans (by norm_num)
  · exact (hd2a.1 x ⟨h, hx.2.trans c0⟩).1

/-- `ModHyp2` from the E02 hypothesis list and `ModHairNum`, with `d2a` in place of `H8Box`
(copy of `ModM.modHyp2_of_E02`; only the `ebox` field changes). -/
theorem modHyp2_of_E02_d2a {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ}
    {P : EISup} {R : E02Sup} (hC : E02Common S D B eiC e02C α a b β w P R) (hN : E02Num S D e02C)
    (h0 : E0Box α w)
    (hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3)
    (hJ : JetBox16 w) (hM : ModHairNum S D B Bf) : ModHyp2 S D modC eiC e02C B Bf α a b β w :=
  { arith := modArith_hair, num := hM.num, spec := hC.spec, e0t := hN.t, e0n := hN.n, nl0 := hM.nl0,
    f3r := hM.f3r, tipLo := hC.tipLo, tipHi := hC.tipHi, reg := hC.reg, tip := hC.tip, f3c := hM.f3c,
    cons := hC.cons, modEq := hC.modEq, valid := hC.box.Bf, e0box := h0, jet16 := hJ,
    agmin := hC.arith.2.2.2.2.2.2.1, ebox := ebox_of_d2a hC.tipLo hC.tipHi h0 hd2a hJ, numT := hM.numT,
    d1core := fun x hx => hC.box.Bc x ⟨by unfold xIR1; linarith [hx.1],
      hx.2.trans ((ModM.xChi0_le hC.tipLo).trans (by unfold xOR1; norm_num))⟩ }

/-- `ModHyp` from the E02 hypothesis list and `ModHairNum`, with `d2a` in place of `H8Box`. -/
theorem modHyp_of_E02_d2a {S : Shrinker} {D : SlowData} {B Bf : Finset ℝ} {α a b β : ℝ} {w : ℝ → ℝ}
    {P : EISup} {R : E02Sup} (hC : E02Common S D B eiC e02C α a b β w P R) (hN : E02Num S D e02C)
    (h0 : E0Box α w)
    (hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3)
    (hJ : JetBox16 w) (hM : ModHairNum S D B Bf) : ModHyp S D modC eiC e02C B α a b β w :=
  (modHyp2_of_E02_d2a hC hN h0 hd2a hJ hM).toModHyp

private lemma epsQ_eq_epsE' : (epsQ : ℝ) = Step3.epsE := by norm_num [epsQ, Step3.epsE]
private lemma muQ_eq_muL' : (muQ : ℝ) = Step3.muL := by norm_num [muQ, Step3.muL]
private lemma epsIQ_eq_epsI' : (epsIQ : ℝ) = Step3.epsI := by norm_num [epsIQ, Step3.epsI]

/-- **`pairings_le_totS` with `d2a` in place of `H8Box`.** Same conclusion as `Cells.pairings_le_totS`. -/
theorem pairings_le_totS_d2a (S : Shrinker) (D : Step3.SlowData) (B Bf : Finset ℝ)
    (α a b β : ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hT : NumEIT S D B eiC) (hN02 : E02Num S D e02C)
    (hSpec : NumSpectral S D e02C) (hM : ModM.ModHairNum2 S D B Bf)
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hreg : EIReg D B w) (htip : E02Tip w) (hcons : Step3.Constraints S D w)
    (hmodEq : ModEq S D α a b β w)
    (hmodB : ModBounds eiC α a b β (normsOf S w) (supsV eiC (normsOf S w)))
    (hBox : EIBox S α w) (hBe : BeBox eiC w)
    (h0 : E0Box α w)
    (hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3)
    (h2 : E2Box α w) (hJ : JetBox16 w) :
    pairE0 S D α a b β w + Step3.epsE * pairE2 S D α a b β w
        + Step3.muL * (pair0 S D α a b β w + Step3.epsI * pair2 S D α a b β w)
      ≤ totS |α| (stateOf (normsOf S w))
          + Step3.muL * (K0OR S D α a b w + Step3.epsI * K2OR S D α a b w) := by
  have hSup : SupHyp w (supsV eiC (normsOf S w)) :=
    EI.derivedSups_statement_proof S D B eiC w hW hreg hlo hhi
  have hRsup : RegSupHyp w (ssetSup e02C eiC (normsOf S w)) :=
    E02S.regSups S D B w hlo hhi hW hreg htip
  have hCommon : E02Common S D B eiC e02C α a b β w
      (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w)) :=
    ⟨hSpec, hlo, hhi, hreg, htip, hcons, hmodEq, hmodB, hSup, hRsup, hBox, e02Arith_hair⟩
  have hMod := modHyp_of_E02_d2a hCommon hN02 h0 hd2a hJ hM.toModHairNum
  obtain ⟨hE0, hE2⟩ := ModM.E02_hair_block2_of_d2a S D B α a b β w
    (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w)) hCommon hW hN02 hMod hM.e0m hM.ff
    h0 hd2a h2 hJ
  obtain ⟨hI0, hI2⟩ := EI2.ei_hair S D B ⟨hW, hT⟩ hlo hhi α a b β w
    (supsV eiC (normsOf S w)) hreg hSup hBox hBe hmodB
  have hmain := pairings_le_totS_of_bounds S D B α a b β w hW hreg hlo hhi hE0 hE2 hI0 hI2
  rw [← epsQ_eq_epsE', ← muQ_eq_muL', ← epsIQ_eq_epsI']
  exact hmain

/-- info: 'CWFlow.Hairclip.Traj.ebox_of_d2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ebox_of_d2a

/-- info: 'CWFlow.Hairclip.Traj.modHyp2_of_E02_d2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modHyp2_of_E02_d2a

/-- info: 'CWFlow.Hairclip.Traj.modHyp_of_E02_d2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modHyp_of_E02_d2a

/-- info: 'CWFlow.Hairclip.Traj.pairings_le_totS_d2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairings_le_totS_d2a

end CWFlow.Hairclip.Traj
