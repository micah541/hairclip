import CWFlow.Hairclip.Main.Statement
import CWFlow.Hairclip.Flux3.W57Ctor
import CWFlow.Hairclip.LemmaU.PUQLinkL
import CWFlow.Hairclip.HJWN.All

/-!
# Reduced certificate boundary (task CERTL): `Cert3_PointwiseTablesL`

`Main.Cert3_PointwiseTables` with two premises reduced to their genuine certificate content:
* `hSW : FluxShellNumW …` is replaced by `FluxShellNum …`: the field `W57` (`W ≤ W(57)` on `OR`) is a Lean theorem
  (`Flux3.fluxShellNumW_of`, `W57.wW_le_W57`).
* `hNumU : NumUCanonOC` is replaced by `NumUCanonOL`: the 25 closed-form route-[L] fields of `QLinkC`
  (`D28phi28, phi28, ell1_lo, Fa_0_*, deltaU_0..2, exp_0p6, U1_84, U1_c*, pU1_3795`) are Lean theorems
  (`QLeaf.qleaf_*`, `numUCanonOC_of_L`).
* `Cert2`: `hHJW : HJW.HJWCert` is replaced by `HJWN.HJWCertN` (four fixed-number box/radial facts); the rest of
  `HJWCert` is the Lean theorem `HJWN.hjwCert_of_N`.
`Cert1` contains no such field and is unchanged (alias).
Conversions: `Cert3_PointwiseTablesL.toCert3`, `Cert2_LinearCoercivityL.toCert2`.  The corollary `hairclip_blowupL` is in `CWFlow/HairclipMainL.lean`.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- Alias: `Cert1` has no removable field. -/
abbrev Cert1_ShrinkerS1L := Cert1_ShrinkerS1
/-- **Cert 2, reduced**: as `Cert2_LinearCoercivity` with `hHJW : HJWN.HJWCertN`. -/
structure Cert2_LinearCoercivityL (S : Shrinker) (D : SlowData6) : Prop where
  hSpec : E02S.NumSpectral S D.toSlowData E02S.e02C
  hMod : ModM.NumMod S D.toSlowData ModM.modC E02S.e02C
  hE0M : ModM.NumModE0 S D.toSlowData ModM.modC
  hNl0 : ModM.NumNl0 S D.toSlowData ModM.modC
  /-- Pure-numerics H-J-W certificate (the remainder of `HJW.HJWCert` is proved in Lean). -/
  hHJW : HJWN.HJWCertN

/-- The reduced `Cert2` implies the original `Cert2`. -/
theorem Cert2_LinearCoercivityL.toCert2 {S : Shrinker} {D : SlowData6}
    (h : Cert2_LinearCoercivityL S D) : Cert2_LinearCoercivity S D where
  hSpec := h.hSpec
  hMod := h.hMod
  hE0M := h.hE0M
  hNl0 := h.hNl0
  hHJW := HJWN.hjwCert_of_N h.hHJW

/-- info: 'CWFlow.Hairclip.Main.Cert2_LinearCoercivityL.toCert2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cert2_LinearCoercivityL.toCert2

/-- **Cert 3, reduced**: as `Cert3_PointwiseTables` with `hSW : FluxShellNum` and `hNumU : NumUCanonOL`. -/
structure Cert3_PointwiseTablesL (S : Shrinker) (D : SlowData6) : Prop where
  hNE : NumEIW S eiC
  hNET : NumEIT S D.toSlowData (BU1 S) eiC
  hE02 : E02Num S D.toSlowData e02C
  hFF : ModM.NumModFF S D.toSlowData ModM.modC
  hSP : FluxM.ShellProfNum S D.toSlowData5
  /-- Outer-ramp `[57, 60]` flux tables (`FluxShellNum`; the `W(57)` bound is proved in Lean). -/
  hSW : Flux3.FluxShellNum S D.toSlowData (BU1 S)
  hND1 : SA.D1.NumD1.NumD1
  hND2 : SA.D1.NumD1L2.NumD1L2
  /-- Lemma U certificate bundle with only the `[C]` leaves of `QLinkC`. -/
  hNumU : LemmaU.PU.NumUCanonOL
  hCells : Cells.CellsCert Cells.totS Cells.A15.table

/-- The reduced `Cert3` implies the original `Cert3`. -/
theorem Cert3_PointwiseTablesL.toCert3 {S : Shrinker} {D : SlowData6}
    (h : Cert3_PointwiseTablesL S D) : Cert3_PointwiseTables S D where
  hNE := h.hNE
  hNET := h.hNET
  hE02 := h.hE02
  hFF := h.hFF
  hSP := h.hSP
  hSW := Flux3.fluxShellNumW_of h.hSW
  hND1 := h.hND1
  hND2 := h.hND2
  hNumU := LemmaU.PU.numUCanonOC_of_L h.hNumU
  hCells := h.hCells

/-- info: 'CWFlow.Hairclip.Main.Cert3_PointwiseTablesL.toCert3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cert3_PointwiseTablesL.toCert3

end CWFlow.Hairclip.Main
