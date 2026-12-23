import CWFlow.Hairclip.CertRed.Structs
import CWFlow.Hairclip.CertRed.IntW
import CWFlow.Hairclip.CertRed.SR
import CWFlow.Hairclip.ModM.FFDerive
import CWFlow.Hairclip.ModM.Arith
import CWFlow.Hairclip.F3Def.Plug
import CWFlow.Hairclip.SDDef.Lamt
import CWFlow.Hairclip.SDDef.Plug

/-!
# CERTRED: filling the removed fields

* `lamt_of_slow`                : `NumSpectral.lamt` for `D := slowData6F S slowLAMT …` (`SDDef.slowLAMT_eq`);
* `f3c1_of_def`                 : `NumModFF.f3c1` from `IsF3Def` and `TipEncl` (`F3Def.f3Reg_of_tipEncl`, `F3Reg.c3`);
* `numModFF_of`, `numSpectral_of`, `qLinkL_of`, `numUCanonOL_of` : the full structures from the reduced ones;
* `numMod_of`                   : `NumMod` from `NumModR` and `NumModFF` (`ModM.Ge_fields_of_FF`, `Gf_fields_of_FF`, `CertRed.SR_of_FF`;
  `ModArith` is the closed arithmetic `ModM.modArith_hair`, the tip bounds come from `TipEncl`, `Continuous D.f3` from
  `IsF3Def`).  No circularity: `NumModFF` is a premise (field `hFF` of `Cert3`), not derived from `NumMod`.
-/

open Set MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.CertRed

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.ModM CWFlow.Hairclip.E02S

/-- `NumSpectral` from the reduced structure and `lamt`. -/
theorem numSpectral_of {S : Shrinker} {D : SlowData} {C : E02C} (h : NumSpectralR S D C)
    (hl : D.lamt = -C.LAMTabs) : NumSpectral S D C := { h with lamt := hl }

/-- `lamt` for the slow data of the main theorem. -/
theorem lamt_of_slow (S : Shrinker) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3) :
    (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).toSlowData.lamt = -(E02S.e02C.LAMTabs) :=
  SDDef.slowLAMT_eq

/-- `f₃ ∈ C¹` on `(-1, 61)`, from the definition of `f₃` (`F3Reg.c3`). -/
theorem f3c1_big_of_def (S : Shrinker) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3) :
    ContDiffOn ℝ 1 (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).toSlowData.f3 (Ioo (-1) 61) :=
  (F3Def.f3Reg_of_tipEncl (D := SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef) hTE hdef).c3.of_le (by norm_num)

/-- `f₃ ∈ C¹` near the strip, from the definition of `f₃`. -/
theorem f3c1_of_def (S : Shrinker) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3) :
    ContDiffOn ℝ 1 (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).toSlowData.f3
      (Ioo (S.xChi0 - 1) (S.xChi1 + 1)) := by
  have r := F3Def.f3Reg_of_tipEncl (D := SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef) hTE hdef
  obtain ⟨hlo, hhi⟩ := Step3.SA.D1.TR.tipEncl_bounds hTE
  refine (r.c3.of_le (by norm_num)).mono fun x hx => ⟨?_, ?_⟩
  · have := hx.1; unfold Shrinker.xChi0 at this; linarith
  · have := hx.2; unfold Shrinker.xChi1 at this; linarith

/-- `NumModFF` from the reduced structure and `f3c1`. -/
theorem numModFF_of {S : Shrinker} {D : SlowData} {C : ModC} (h : NumModFFR S D C)
    (hc : ContDiffOn ℝ 1 D.f3 (Ioo (S.xChi0 - 1) (S.xChi1 + 1))) : NumModFF S D C := { h with f3c1 := hc }

/-- `QLinkL` from `QLinkLR`. -/
theorem qLinkL_of {Q : Step3.LemmaU.NumUHair.UHairTrue} (h : Step3.LemmaU.PU.QLinkLR Q) : Step3.LemmaU.PU.QLinkL Q :=
  { h with int_W_integrable := int_W_integrable_holds }

theorem numUCanonOL_of (h : Step3.LemmaU.PU.NumUCanonOLR) : Step3.LemmaU.PU.NumUCanonOL :=
  ⟨⟨h.1.1, qLinkL_of h.1.2⟩, h.2⟩

/-- `NumMod` from `NumModR` and `NumModFF` (G-e, G-f U-3 form, R-2 form: `SR_of_FF`). -/
theorem numMod_of {S : Shrinker} {D : SlowData} (h : NumModR S D modC e02C) (F : NumModFF S D modC)
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)
    (hf1 : ContDiffOn ℝ 1 D.f3 (Ioo (-1) 61)) :
    NumMod S D modC e02C := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := Ge_fields_of_FF modArith_hair F hlo hhi hf3
  obtain ⟨s0, s1, s2⟩ := Gf_fields_of_FF modArith_hair F hlo hhi hf3
  exact { h with
    EA0 := a0
    EA1 := a1
    EA2 := a2
    EB0 := b0
    EB1 := b1
    EB2 := b2
    SU0 := s0
    SU1 := s1
    SU2 := s2
    SR0 := fun w S0 S1 S2 S3 h4 hs => SR_of_FF F hlo hhi hf1 0 w S0 S1 S2 S3 h4 hs
    SR1 := fun w S0 S1 S2 S3 h4 hs => SR_of_FF F hlo hhi hf1 1 w S0 S1 S2 S3 h4 hs
    SR2 := fun w S0 S1 S2 S3 h4 hs => SR_of_FF F hlo hhi hf1 2 w S0 S1 S2 S3 h4 hs }

/-- info: 'CWFlow.Hairclip.CertRed.numSpectral_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numSpectral_of
/-- info: 'CWFlow.Hairclip.CertRed.lamt_of_slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lamt_of_slow
/-- info: 'CWFlow.Hairclip.CertRed.f3c1_of_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f3c1_of_def
/-- info: 'CWFlow.Hairclip.CertRed.numModFF_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numModFF_of
/-- info: 'CWFlow.Hairclip.CertRed.qLinkL_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qLinkL_of
/-- info: 'CWFlow.Hairclip.CertRed.numUCanonOL_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numUCanonOL_of
/-- info: 'CWFlow.Hairclip.CertRed.numMod_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numMod_of
/-- info: 'CWFlow.Hairclip.CertRed.f3c1_big_of_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms f3c1_big_of_def

end CWFlow.Hairclip.CertRed
