import CWFlow.Hairclip.CertRed.Derive
import CWFlow.Hairclip.Main.StatementL

/-!
# CERTRED: the reduced certificate boundary `Cert2_LinearCoercivityLM`, `Cert3_PointwiseTablesLM`

`Cert1_ShrinkerS1L` is unchanged.  `Cert2_LinearCoercivityL` and `Cert3_PointwiseTablesL` (`Main/StatementL.lean`) with
the following fields removed; every other field is copied verbatim:

* `hSpec : NumSpectral`  ->  `NumSpectralR` (no `lamt`),
* `hMod  : NumMod`       ->  `NumModR` (no `EA0-2, EB0-2, SU0-2, SR0-2`),
* `hFF   : NumModFF`     ->  `NumModFFR` (no `f3c1`),
* `hNumU : NumUCanonOL`  ->  `NumUCanonOLR` (no `int_W_integrable`).

The removed fields are proved in `CertRed/Derive.lean`.  `cert23_toL` are stated for the slow data of the
main theorem, `D := slowData6F S slowLAMT f3 hTE hdef`: the facts that need `IsF3Def`, `TipEncl` (`f3c1`, `Continuous f3`,
the tip bounds) and `slowLAMT` are about that `D`.  `hFF` is in `Cert3` and `hMod` in `Cert2`, so the conversion takes both.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Main

open CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-- **Cert 2, reduced further** (see `Cert2_LinearCoercivityL`). -/
structure Cert2_LinearCoercivityLM (S : Shrinker) (D : SlowData6) : Prop where
  hSpec : E02S.NumSpectralR S D.toSlowData E02S.e02C
  hMod : ModM.NumModR S D.toSlowData ModM.modC E02S.e02C
  hE0M : ModM.NumModE0 S D.toSlowData ModM.modC
  hNl0 : ModM.NumNl0 S D.toSlowData ModM.modC
  /-- Pure-numerics H-J-W certificate (the remainder of `HJW.HJWCert` is proved in Lean). -/
  hHJW : HJWN.HJWCertN

/-- **Cert 3, reduced further** (see `Cert3_PointwiseTablesL`). -/
structure Cert3_PointwiseTablesLM (S : Shrinker) (D : SlowData6) : Prop where
  hNE : NumEIW S eiC
  hNET : NumEIT S D.toSlowData (BU1 S) eiC
  hE02 : E02Num S D.toSlowData e02C
  hFF : ModM.NumModFFR S D.toSlowData ModM.modC
  hSP : FluxM.ShellProfNum S D.toSlowData5
  /-- Outer-ramp `[57, 60]` flux tables (`FluxShellNum`; the `W(57)` bound is proved in Lean). -/
  hSW : Flux3.FluxShellNum S D.toSlowData (BU1 S)
  hND1 : SA.D1.NumD1.NumD1
  hND2 : SA.D1.NumD1L2.NumD1L2
  /-- Lemma U certificate bundle with only the `[C]` leaves of `QLinkC`. -/
  hNumU : LemmaU.PU.NumUCanonOLR
  hCells : Cells.CellsCert Cells.totS Cells.A15.table

/-- The reduced `Cert2`, `Cert3` imply `Cert2L`, `Cert3L` for the slow data of the main theorem. -/
theorem cert23_toL (S : Shrinker) (f3 : ℝ → ℝ) (hTE : Step3.SA.D1.TR.TipEncl S) (hdef : F3Def.IsF3Def S f3)
    (h2 : Cert2_LinearCoercivityLM S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef))
    (h3 : Cert3_PointwiseTablesLM S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef)) :
    Cert2_LinearCoercivityL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef) ∧
      Cert3_PointwiseTablesL S (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef) := by
  obtain ⟨hlo, hhi⟩ := Step3.SA.D1.TR.tipEncl_bounds hTE
  have hf3 : Continuous (SDDef.slowData6F S SDDef.slowLAMT f3 hTE hdef).toSlowData.f3 :=
    F3Def.f3_cont_of_tipEncl hTE hdef
  have hFF := CertRed.numModFF_of h3.hFF (CertRed.f3c1_of_def S f3 hTE hdef)
  exact ⟨{ hSpec := CertRed.numSpectral_of h2.hSpec (CertRed.lamt_of_slow S f3 hTE hdef)
           hMod := CertRed.numMod_of h2.hMod hFF hlo hhi hf3 (CertRed.f3c1_big_of_def S f3 hTE hdef)
           hE0M := h2.hE0M
           hNl0 := h2.hNl0
           hHJW := h2.hHJW },
         { hNE := h3.hNE
           hNET := h3.hNET
           hE02 := h3.hE02
           hFF := hFF
           hSP := h3.hSP
           hSW := h3.hSW
           hND1 := h3.hND1
           hND2 := h3.hND2
           hNumU := CertRed.numUCanonOL_of h3.hNumU
           hCells := h3.hCells }⟩

/-- info: 'CWFlow.Hairclip.Main.cert23_toL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cert23_toL

end CWFlow.Hairclip.Main
