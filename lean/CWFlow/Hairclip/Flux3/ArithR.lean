import CWFlow.Hairclip.Flux3.PtHyp
import CWFlow.Hairclip.Flux2.ConstsR

/-!
# W1C P-1: the closed arithmetic of flux lemma v2 (a), (b) at the ConstsR literals

`K0Arith flux2Consts_hairR ∧ K2Arith flux2Consts_hairR` (exact rational, `norm_num`). Rooms [exact,
`W1C/tools/gen_shellnum.py`]: `K0bar` 1.69e-6, `Dpt` 6.4e-6, `Xpt` 3.3e-6, `x3` 2.2e-6, `a3` 1.6e-6, `d110` 8.9e-7.
This is the non-vacuity fact of `k0_of_pt_statement` / `k2_of_pt_statement` (review R_W1BC P-1).
-/

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Flux2

theorem arith_hairR : K0Arith flux2Consts_hairR ∧ K2Arith flux2Consts_hairR := by
  unfold K0Arith K2Arith K0form Dform Xform x3form flux2Consts_hairR c1F s1F
  simp only [kap0F]
  norm_num [HairLitR.N0bar, HairLitR.N1bar, HairLitR.N2bar, HairLitR.K0bar, HairLitR.Dpt, HairLitR.Xpt,
    HairLit.x3, HairLit.a3, HairLit.d110, FSL.G00, FSL.G10, FSL.G20, FSL.G21, FSL.kap2, FSL.t_d010, FSL.t_d110,
    FSL.t_d100, FSL.t_d200, FSL.t_d300, FSL.t_A1, FSL.t_A0, FSL.omW, FSL.c0p, FSL.t_EA1, FSL.fa0, FSL.fa1,
    FSL.fa2, FSL.fa3, FSL.t_c, FSL.z1, FSL.z2, FSL.z3, FSL.t_c_a, FSL.t_c_b, FSL.t_d010_a, FSL.t_d010_b,
    FSL.t_d110_a, FSL.t_d110_b, FSL.t_d300_a, FSL.t_d300_b, FSL.k2, FSL.t_d100_a, FSL.t_d100_b, FSL.t_d200_a,
    FSL.t_d200_b, FSL.X0lin, FSL.t_B1, FSL.t_B0]

/-- info: 'CWFlow.Hairclip.Flux3.arith_hairR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arith_hairR

end CWFlow.Hairclip.Flux3
