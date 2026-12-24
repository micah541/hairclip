import CWFlow.Hairclip.ThetaL.Main
import CWFlow.Hairclip.CertRed.Cert

/-!
# THETA: the certificate boundary `Cert2` with the finite premise `ThetaCert` in place of the field `theta`

`Cert2_LinearCoercivityLT` is `Cert2_LinearCoercivityLM` (`CertRed/Cert.lean`) with `hSpec : NumSpectralR` replaced by
`hTh : ThetaCert` and `hSpec : NumSpectralT` (the other five fields of `NumSpectralR`). It implies `Cert2_LinearCoercivityLM`
for every `SlowData6`, so any theorem over `Cert2_LinearCoercivityLM` holds over it.
-/

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **Cert 2 with the finite coercivity certificate.** -/
structure Cert2_LinearCoercivityLT (S : Shrinker) (D : SlowData6) : Prop where
  /-- 69 one-variable `5 × 5` matrix inequalities; no test function. -/
  hTh : ThetaL.ThetaCert S D.toSlowData
  hSpec : ThetaL.NumSpectralT S D.toSlowData E02S.e02C
  hMod : ModM.NumModR S D.toSlowData ModM.modC E02S.e02C
  hE0M : ModM.NumModE0 S D.toSlowData ModM.modC
  hNl0 : ModM.NumNl0 S D.toSlowData ModM.modC
  hHJW : HJWN.HJWCertN

theorem Cert2_LinearCoercivityLT.toLM {S : Shrinker} {D : SlowData6} (h : Cert2_LinearCoercivityLT S D) :
    Cert2_LinearCoercivityLM S D :=
  ⟨ThetaL.numSpectralR_of_cert D.f3_cont h.hTh h.hSpec, h.hMod, h.hE0M, h.hNl0, h.hHJW⟩

/-- info: 'CWFlow.Hairclip.Main.Cert2_LinearCoercivityLT.toLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cert2_LinearCoercivityLT.toLM

end CWFlow.Hairclip.Main
