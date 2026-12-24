import CWFlow.Hairclip.ThetaL.R7Main
import CWFlow.Hairclip.ThetaL.Plug
import CWFlow.Hairclip.F3Ex.Reduce

/-!
# THETA7: Cert 2 with no quantifier over a test function in the four fields

`Cert2_LinearCoercivityLS`: `ThetaCert` + `SpecCert` + numbers. Compared with `Cert2_LinearCoercivityLM`:

* `NumSpectralR.theta` ← `ThetaCert` (`Main.lean`); `NumSpectralR.proj123, q2lead`, `NumModR.gb`, `NumModE0.qfull` ← `SpecCert`
  (`R7Main.lean`); `NumSpectralR.u3res`, `NumModR.u3` ← the two bounds `u3n, u3g` of the explicit `u₃` (`F3Ex/Reduce.lean`);
* every other field is copied verbatim.

`numSpectralU_of`, `numModU_of`, `numModE0_of` give the structures of `F3Ex` (for `Main.Cert2F`); `toLM` gives `Cert2_LinearCoercivityLM`.
-/

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.ModM

/-- The numbers of `NumSpectralR` that remain: four integrals. -/
structure NumSpectralS (S : Shrinker) (D : SlowData) (C : E02C) : Prop where
  /-- `‖χψ̂₃‖_ρ ≤ n₃`. -/
  g0norm : nrm S (g0 S D) ≤ C.N3E2
  /-- `‖u₃‖_ρ ≤ ε₁` for the explicit `u₃ = uOp S λ̃ f₃`. -/
  u3n : nrm S (F3Ex.uOp S D.lamt D.f3) ≤ C.EPS1
  /-- `|⟨u₃, g₀⟩| ≤ XU3`. -/
  u3g : |ipRho S (F3Ex.uOp S D.lamt D.f3) (g0 S D)| ≤ C.XU3
  /-- Gram of `f₁, f₂` (`2 × 2`). -/
  nf12 : ∀ y1 y2 : ℝ, nrm S (fun x => y1 * f1 S x + y2 * f2 S x) ≤ C.NF12 * Real.sqrt (y1 ^ 2 + y2 ^ 2)

/-- `NumModR` without `gb`, `u3`: twelve numbers. -/
structure NumModS (S : Shrinker) (D : SlowData) (C : ModC) : Prop where
  m00 : Mem (ipRho S (f1 S) (f1 S)) C.m00lo C.m00hi
  m01 : Mem (ipRho S (f1 S) (f2 S)) C.m01lo C.m01hi
  m11 : Mem (ipRho S (f2 S) (f2 S)) C.m11lo C.m11hi
  c0 : |ipRho S (f1 S) D.f3| ≤ C.g13
  c1 : |ipRho S (f2 S) D.f3| ≤ C.g23
  r0 : Mem (ipRho S (g0 S D) (f1 S)) C.r0lo C.r0hi
  r1 : Mem (ipRho S (g0 S D) (f2 S)) C.r1lo C.r1hi
  g33L : Mem (ipRho S (g0 S D) D.f3) C.g33Llo C.g33Lhi
  g33P : Mem (ipRho S (g0 S D) D.f3) C.g33Plo C.g33Phi
  nf3 : nrm S D.f3 ≤ C.nf3
  gA : Mem (ipRho S (gA S D) D.f3) C.gAlo C.gAhi
  gB : Mem (ipRho S (gB S D) D.f3) C.gBlo C.gBhi

variable {S : Shrinker} {D : SlowData}

theorem N3P_nn : 0 ≤ e02C.N3P := by norm_num [e02C]
theorem MODE2_pos : 0 < e02C.MODE2 := by norm_num [e02C]
theorem Qfull_pos : 0 < modC.Qfull := by norm_num [modC]

theorem numSpectralU_of (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)
    (hC : SpecCert S D modC e02C) (h : NumSpectralS S D e02C) : E02S.NumSpectralU S D e02C where
  proj123 := proj123_of_cert N3P_nn hhi hf3 hC
  g0norm := h.g0norm
  u3n := h.u3n
  u3g := h.u3g
  nf12 := h.nf12
  q2lead := q2lead_of_cert MODE2_pos hlo hhi hf3 hC

theorem numModU_of (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)
    (hC : SpecCert S D modC e02C) (h : NumModS S D modC) : ModM.NumModU S D modC e02C where
  m00 := h.m00
  m01 := h.m01
  m11 := h.m11
  c0 := h.c0
  c1 := h.c1
  r0 := h.r0
  r1 := h.r1
  g33L := h.g33L
  g33P := h.g33P
  nf3 := h.nf3
  gA := h.gA
  gB := h.gB
  gb := gb_of_cert hlo hhi hf3 hC

theorem numModE0_of (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)
    (hC : SpecCert S D modC e02C) (h : |ipRho S (chiH2 S D) D.f3| ≤ modC.h2chi) : ModM.NumModE0 S D modC where
  qfull := qfull_of_cert Qfull_pos hlo hhi hf3 hC
  h2c := h

end CWFlow.Hairclip.ThetaL

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **Cert 2, spectral part from finite data.** -/
structure Cert2_LinearCoercivityLS (S : Shrinker) (D : SlowData6) : Prop where
  /-- 69 one-variable `5 × 5` matrix inequalities. -/
  hTh : ThetaL.ThetaCert S D.toSlowData
  /-- 13 comparisons of numbers (34 integrals of explicit functions). -/
  hSC : ThetaL.SpecCert S D.toSlowData ModM.modC E02S.e02C
  hSpec : ThetaL.NumSpectralS S D.toSlowData E02S.e02C
  hMod : ThetaL.NumModS S D.toSlowData ModM.modC
  h2c : |ipRho S (ModM.chiH2 S D.toSlowData) D.f3| ≤ ModM.modC.h2chi
  hNl0 : ModM.NumNl0 S D.toSlowData ModM.modC
  hHJW : HJWN.HJWCertN

theorem Cert2_LinearCoercivityLS.toLM {S : Shrinker} {D : SlowData6} (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (hf : F3Def.IsF3Def S D.f3) (h : Cert2_LinearCoercivityLS S D) :
    Cert2_LinearCoercivityLM S D :=
  Cert2_LinearCoercivityLT.toLM
  { hTh := h.hTh
    hSpec := F3Ex.numSpectralT_of_U hlo hhi hf (ThetaL.numSpectralU_of hlo hhi D.f3_cont h.hSC h.hSpec)
    hMod := F3Ex.numModR_of_U hlo hhi hf (ThetaL.numModU_of hlo hhi D.f3_cont h.hSC h.hMod) h.hSpec.u3n
    hE0M := ThetaL.numModE0_of hlo hhi D.f3_cont h.hSC h.h2c
    hNl0 := h.hNl0
    hHJW := h.hHJW }

/-- info: 'CWFlow.Hairclip.Main.Cert2_LinearCoercivityLS.toLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cert2_LinearCoercivityLS.toLM

end CWFlow.Hairclip.Main
