import CWFlow.Hairclip.Cells.BSBridge
import CWFlow.Hairclip.E02S.ProofsA
import CWFlow.Hairclip.EIS.KUDerive
import CWFlow.Hairclip.EIS.DerivedSups

/-!
# WP-22 / M3b: `totS` (verifier RHS, `floors=False`) and `JointScaling`

Defines `normsOfVState` (`rhs_iv.py:241–242`) and `totS : Rhs` matching `rhs_iv.rhs_pn(..., floors=False)`
(`rhs_iv.py:100–311`, using `E02S.{R0p, R2p, neg0, neg2, forcE0, forcE2}` and `EIS.{I0, I2, L0, L2}` plus the
diagonal `V₀, V₂, V₄` dissipation terms), and proves `totS_jointScaling : JointScaling totS`
(`Cells/Statement.lean:60`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Cells

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-! ### Nonnegativity of verifier constants (`eiC`, `e02C`) -/

section ConstSigns

structure EICSignsBase (C : EIC) : Prop where
  MU1 : 0 ≤ C.MU1
  MU2 : 0 ≤ C.MU2
  E1 : 0 ≤ C.E1
  E0 : 0 ≤ C.E0
  PSI1 : 0 ≤ C.PSI1
  two_PSI1 : 0 ≤ C.two_PSI1
  PSI2 : 0 ≤ C.PSI2
  KAP_IR : 0 ≤ C.KAP_IR
  KAP_Z1 : 0 ≤ C.KAP_Z1
  KAP : 0 ≤ C.KAP
  RWR : 0 ≤ C.RWR
  KWIR : 0 ≤ C.KWIR
  AF : 0 ≤ C.AF
  BF : 0 ≤ C.BF
  CF0 : 0 ≤ C.CF0
  CF1 : 0 ≤ C.CF1
  CF2 : 0 ≤ C.CF2
  CF3 : 0 ≤ C.CF3
  k4_1 : 0 ≤ C.k4_1
  k4_2 : 0 ≤ C.k4_2
  k4_3 : 0 ≤ C.k4_3
  k4_4 : 0 ≤ C.k4_4
  k3_1 : 0 ≤ C.k3_1
  k3_2 : 0 ≤ C.k3_2
  k3_3 : 0 ≤ C.k3_3
  Z2i : 0 ≤ C.Z2i
  T0 : 0 ≤ C.T0
  T2 : 0 ≤ C.T2
  TC0 : 0 ≤ C.TC0
  TC2 : 0 ≤ C.TC2
  Q2B : 0 ≤ C.Q2B
  NAB : 0 ≤ C.NAB
  NP3 : 0 ≤ C.NP3
  NH2 : 0 ≤ C.NH2
  NP12 : 0 ≤ C.NP12
  C0P : 0 ≤ C.C0P
  C0Hb : 0 ≤ C.C0Hb

structure EICSignsMod (C : EIC) : Prop where
  FNW0 : 0 ≤ C.FNW0
  FNW1 : 0 ≤ C.FNW1
  FNW2 : 0 ≤ C.FNW2
  FNWd0 : 0 ≤ C.FNWd0
  FNWd1 : 0 ≤ C.FNWd1
  FNWd2 : 0 ≤ C.FNWd2
  FN0 : 0 ≤ C.FN0
  FN1 : 0 ≤ C.FN1
  C3 : 0 ≤ C.C3
  CAB0 : 0 ≤ C.CAB0
  CAB0_dlead : 0 ≤ C.CAB0_dlead
  MAB : 0 ≤ C.MAB
  QAB : 0 ≤ C.QAB
  PHIAB : 0 ≤ C.PHIAB
  BETA0 : 0 ≤ C.BETA0
  BETA0_dlead : 0 ≤ C.BETA0_dlead
  BETA1 : 0 ≤ C.BETA1
  QB : 0 ≤ C.QB
  BETAF : 0 ≤ C.BETAF
  SF_ab_0 : 0 ≤ C.SF_ab_0
  SF_ab_al : 0 ≤ C.SF_ab_al
  SF_ab_1 : 0 ≤ C.SF_ab_1
  SF_ab_2 : 0 ≤ C.SF_ab_2
  SF_ab_3 : 0 ≤ C.SF_ab_3
  SF_beta_0 : 0 ≤ C.SF_beta_0
  SF_beta_al : 0 ≤ C.SF_beta_al
  SF_beta_1 : 0 ≤ C.SF_beta_1
  SF_beta_2 : 0 ≤ C.SF_beta_2
  SF_beta_3 : 0 ≤ C.SF_beta_3
  PHI34 : 0 ≤ C.PHI34
  PHI34_c4 : 0 ≤ C.PHI34_c4
  KW : 0 ≤ C.KW
  PSI1W : 0 ≤ C.PSI1W
  C1W : 0 ≤ C.C1W
  c1 : 0 ≤ C.c1
  PHX : 0 ≤ C.PHX
  K12 : 0 ≤ C.K12
  KREG01 : 0 ≤ C.KREG01
  KREG12 : 0 ≤ C.KREG12
  KREG24 : 0 ≤ C.KREG24
  KREG48 : 0 ≤ C.KREG48
  KREG812 : 0 ≤ C.KREG812
  hA0 : 0 ≤ C.hA0
  HA0 : 0 ≤ C.HA0
  hB0 : 0 ≤ C.hB0
  HB0 : 0 ≤ C.HB0
  hEA1 : 0 ≤ C.hEA1
  HEA1 : 0 ≤ C.HEA1
  QUF : 0 ≤ C.QUF
  S0V : 0 ≤ C.S0V
  S1V : 0 ≤ C.S1V

structure EICSignsIR (C : EIC) : Prop where
  IR_c : 0 ≤ C.IR_c
  IR_c_a : 0 ≤ C.IR_c_a
  IR_c_b : 0 ≤ C.IR_c_b
  IR_d010 : 0 ≤ C.IR_d010
  IR_d010_a : 0 ≤ C.IR_d010_a
  IR_d010_b : 0 ≤ C.IR_d010_b
  IR_d100 : 0 ≤ C.IR_d100
  IR_d100_a : 0 ≤ C.IR_d100_a
  IR_d100_b : 0 ≤ C.IR_d100_b
  IR_d200 : 0 ≤ C.IR_d200
  IR_d200_a : 0 ≤ C.IR_d200_a
  IR_d200_b : 0 ≤ C.IR_d200_b
  IR_d110 : 0 ≤ C.IR_d110
  IR_d110_a : 0 ≤ C.IR_d110_a
  IR_d110_b : 0 ≤ C.IR_d110_b
  IR_d300 : 0 ≤ C.IR_d300
  IR_d300_a : 0 ≤ C.IR_d300_a
  IR_d300_b : 0 ≤ C.IR_d300_b
  IR_A0 : 0 ≤ C.IR_A0
  IR_A1 : 0 ≤ C.IR_A1
  IR_B0 : 0 ≤ C.IR_B0
  IR_B1 : 0 ≤ C.IR_B1
  IR_EA0 : 0 ≤ C.IR_EA0
  IR_EA1 : 0 ≤ C.IR_EA1
  IR_DQ0 : 0 ≤ C.IR_DQ0
  IR_DQ1 : 0 ≤ C.IR_DQ1

structure EICSignsZA (C : EIC) : Prop where
  ZA_c : 0 ≤ C.ZA_c
  ZA_c_a : 0 ≤ C.ZA_c_a
  ZA_c_b : 0 ≤ C.ZA_c_b
  ZA_d010 : 0 ≤ C.ZA_d010
  ZA_d010_a : 0 ≤ C.ZA_d010_a
  ZA_d010_b : 0 ≤ C.ZA_d010_b
  ZA_d100 : 0 ≤ C.ZA_d100
  ZA_d100_a : 0 ≤ C.ZA_d100_a
  ZA_d100_b : 0 ≤ C.ZA_d100_b
  ZA_d200 : 0 ≤ C.ZA_d200
  ZA_d200_a : 0 ≤ C.ZA_d200_a
  ZA_d200_b : 0 ≤ C.ZA_d200_b
  ZA_d110 : 0 ≤ C.ZA_d110
  ZA_d110_a : 0 ≤ C.ZA_d110_a
  ZA_d110_b : 0 ≤ C.ZA_d110_b
  ZA_d300 : 0 ≤ C.ZA_d300
  ZA_d300_a : 0 ≤ C.ZA_d300_a
  ZA_d300_b : 0 ≤ C.ZA_d300_b
  ZA_A1 : 0 ≤ C.ZA_A1
  ZA_B1 : 0 ≤ C.ZA_B1
  ZA_EA0 : 0 ≤ C.ZA_EA0
  ZA_DQ0 : 0 ≤ C.ZA_DQ0
  ZA_DQ1 : 0 ≤ C.ZA_DQ1

structure EICSignsZB (C : EIC) : Prop where
  ZB_c : 0 ≤ C.ZB_c
  ZB_c_a : 0 ≤ C.ZB_c_a
  ZB_c_b : 0 ≤ C.ZB_c_b
  ZB_d010 : 0 ≤ C.ZB_d010
  ZB_d010_a : 0 ≤ C.ZB_d010_a
  ZB_d010_b : 0 ≤ C.ZB_d010_b
  ZB_d100 : 0 ≤ C.ZB_d100
  ZB_d100_a : 0 ≤ C.ZB_d100_a
  ZB_d100_b : 0 ≤ C.ZB_d100_b
  ZB_d200 : 0 ≤ C.ZB_d200
  ZB_d200_a : 0 ≤ C.ZB_d200_a
  ZB_d200_b : 0 ≤ C.ZB_d200_b
  ZB_d110 : 0 ≤ C.ZB_d110
  ZB_d110_a : 0 ≤ C.ZB_d110_a
  ZB_d110_b : 0 ≤ C.ZB_d110_b
  ZB_d300 : 0 ≤ C.ZB_d300
  ZB_d300_a : 0 ≤ C.ZB_d300_a
  ZB_d300_b : 0 ≤ C.ZB_d300_b
  ZB_A1 : 0 ≤ C.ZB_A1
  ZB_B1 : 0 ≤ C.ZB_B1
  ZB_EA0 : 0 ≤ C.ZB_EA0
  ZB_DQ0 : 0 ≤ C.ZB_DQ0
  ZB_DQ1 : 0 ≤ C.ZB_DQ1

structure EICSigns (C : EIC) : Prop where
  b : EICSignsBase C
  m : EICSignsMod C
  ir : EICSignsIR C
  za : EICSignsZA C
  zb : EICSignsZB C

theorem eiC_signsBase : EICSignsBase eiC := by constructor <;> norm_num [eiC]
theorem eiC_signsMod : EICSignsMod eiC := by constructor <;> norm_num [eiC]
theorem eiC_signsIR : EICSignsIR eiC := by constructor <;> norm_num [eiC]
theorem eiC_signsZA : EICSignsZA eiC := by constructor <;> norm_num [eiC]
theorem eiC_signsZB : EICSignsZB eiC := by constructor <;> norm_num [eiC]

theorem eiC_signs : EICSigns eiC :=
  ⟨eiC_signsBase, eiC_signsMod, eiC_signsIR, eiC_signsZA, eiC_signsZB⟩

structure E02CSignsBase1 (C : E02C) : Prop where
  MODA : 0 ≤ C.MODA
  f572 : 0 ≤ C.f572
  b752 : 0 ≤ C.b752
  N3P : 0 ≤ C.N3P
  N3E2 : 0 ≤ C.N3E2
  NF12 : 0 ≤ C.NF12
  MODE2 : 0 ≤ C.MODE2
  R143 : 0 ≤ C.R143
  R163 : 0 ≤ C.R163
  R107 : 0 ≤ C.R107
  SB : 0 ≤ C.SB
  SA : 0 ≤ C.SA
  IA : 0 ≤ C.IA
  K2 : 0 ≤ C.K2
  DS0 : 0 ≤ C.DS0
  DS1 : 0 ≤ C.DS1
  DS2 : 0 ≤ C.DS2
  DS3 : 0 ≤ C.DS3
  t22 : 0 ≤ C.t22
  t12 : 0 ≤ C.t12
  ALIN_sq : 0 ≤ C.ALIN_sq
  ALIN_AB : 0 ≤ C.ALIN_AB
  ALIN_W1B : 0 ≤ C.ALIN_W1B
  ALIN_BB : 0 ≤ C.ALIN_BB
  M_STRIP_00 : 0 ≤ C.M_STRIP_00
  M_STRIP_01 : 0 ≤ C.M_STRIP_01
  M_STRIP_02 : 0 ≤ C.M_STRIP_02
  M_STRIP_11 : 0 ≤ C.M_STRIP_11
  M_STRIP_12 : 0 ≤ C.M_STRIP_12
  M_STRIP_22 : 0 ≤ C.M_STRIP_22
  IR : 0 ≤ C.IR
  IRW : 0 ≤ C.IRW
  RW : 0 ≤ C.RW

structure E02CSignsBase2 (C : E02C) : Prop where
  CD0 : 0 ≤ C.CD0
  CD1 : 0 ≤ C.CD1
  CA0 : 0 ≤ C.CA0
  CA1 : 0 ≤ C.CA1
  CB0 : 0 ≤ C.CB0
  CB1 : 0 ≤ C.CB1
  XW_COEF : 0 ≤ C.XW_COEF
  GABN : 0 ≤ C.GABN
  LOOPC : 0 ≤ C.LOOPC
  RA2 : 0 ≤ C.RA2
  RB2 : 0 ≤ C.RB2
  HOB : 0 ≤ C.HOB
  H12AB : 0 ≤ C.H12AB
  H12B : 0 ≤ C.H12B
  DAB : 0 ≤ C.DAB
  NH2R : 0 ≤ C.NH2R
  SRW : 0 ≤ C.SRW
  ND1 : 0 ≤ C.ND1
  ND2 : 0 ≤ C.ND2
  ND3 : 0 ≤ C.ND3
  ND4 : 0 ≤ C.ND4
  ND5 : 0 ≤ C.ND5
  ND6 : 0 ≤ C.ND6
  ND7 : 0 ≤ C.ND7
  ND8 : 0 ≤ C.ND8
  NF1 : 0 ≤ C.NF1
  NF2 : 0 ≤ C.NF2
  NF3 : 0 ≤ C.NF3
  NF4 : 0 ≤ C.NF4
  NF5 : 0 ≤ C.NF5
  NF6 : 0 ≤ C.NF6
  NF7 : 0 ≤ C.NF7

structure E02CSignsC3S (C : E02C) : Prop where
  C3S_012 : 0 ≤ C.C3S_012
  C3S_021 : 0 ≤ C.C3S_021
  C3S_030 : 0 ≤ C.C3S_030
  C3S_102 : 0 ≤ C.C3S_102
  C3S_111 : 0 ≤ C.C3S_111
  C3S_120 : 0 ≤ C.C3S_120
  C3S_201 : 0 ≤ C.C3S_201
  C3S_210 : 0 ≤ C.C3S_210
  C3S_300 : 0 ≤ C.C3S_300

structure CubCoefs (c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
    c201 c202 c210 c211 c212 c300 c301 c302 : ℝ) : Prop where
  h012 : 0 ≤ c012
  h021 : 0 ≤ c021
  h022 : 0 ≤ c022
  h030 : 0 ≤ c030
  h031 : 0 ≤ c031
  h032 : 0 ≤ c032
  h102 : 0 ≤ c102
  h111 : 0 ≤ c111
  h112 : 0 ≤ c112
  h120 : 0 ≤ c120
  h121 : 0 ≤ c121
  h122 : 0 ≤ c122
  h201 : 0 ≤ c201
  h202 : 0 ≤ c202
  h210 : 0 ≤ c210
  h211 : 0 ≤ c211
  h212 : 0 ≤ c212
  h300 : 0 ≤ c300
  h301 : 0 ≤ c301
  h302 : 0 ≤ c302

structure E02CSignsAll (C : E02C) : Prop where
  b1 : E02CSignsBase1 C
  b2 : E02CSignsBase2 C
  c3s : E02CSignsC3S C
  cf0 : CubCoefs C.CF0_012 C.CF0_021 C.CF0_022 C.CF0_030 C.CF0_031 C.CF0_032
    C.CF0_102 C.CF0_111 C.CF0_112 C.CF0_120 C.CF0_121 C.CF0_122
    C.CF0_201 C.CF0_202 C.CF0_210 C.CF0_211 C.CF0_212 C.CF0_300 C.CF0_301 C.CF0_302
  cf1 : CubCoefs C.CF1_012 C.CF1_021 C.CF1_022 C.CF1_030 C.CF1_031 C.CF1_032
    C.CF1_102 C.CF1_111 C.CF1_112 C.CF1_120 C.CF1_121 C.CF1_122
    C.CF1_201 C.CF1_202 C.CF1_210 C.CF1_211 C.CF1_212 C.CF1_300 C.CF1_301 C.CF1_302
  cf2 : CubCoefs C.CF2_012 C.CF2_021 C.CF2_022 C.CF2_030 C.CF2_031 C.CF2_032
    C.CF2_102 C.CF2_111 C.CF2_112 C.CF2_120 C.CF2_121 C.CF2_122
    C.CF2_201 C.CF2_202 C.CF2_210 C.CF2_211 C.CF2_212 C.CF2_300 C.CF2_301 C.CF2_302
  cf3 : CubCoefs C.CF3_012 C.CF3_021 C.CF3_022 C.CF3_030 C.CF3_031 C.CF3_032
    C.CF3_102 C.CF3_111 C.CF3_112 C.CF3_120 C.CF3_121 C.CF3_122
    C.CF3_201 C.CF3_202 C.CF3_210 C.CF3_211 C.CF3_212 C.CF3_300 C.CF3_301 C.CF3_302
  cf4 : CubCoefs C.CF4_012 C.CF4_021 C.CF4_022 C.CF4_030 C.CF4_031 C.CF4_032
    C.CF4_102 C.CF4_111 C.CF4_112 C.CF4_120 C.CF4_121 C.CF4_122
    C.CF4_201 C.CF4_202 C.CF4_210 C.CF4_211 C.CF4_212 C.CF4_300 C.CF4_301 C.CF4_302
  cf5 : CubCoefs C.CF5_012 C.CF5_021 C.CF5_022 C.CF5_030 C.CF5_031 C.CF5_032
    C.CF5_102 C.CF5_111 C.CF5_112 C.CF5_120 C.CF5_121 C.CF5_122
    C.CF5_201 C.CF5_202 C.CF5_210 C.CF5_211 C.CF5_212 C.CF5_300 C.CF5_301 C.CF5_302
  cf6 : CubCoefs C.CF6_012 C.CF6_021 C.CF6_022 C.CF6_030 C.CF6_031 C.CF6_032
    C.CF6_102 C.CF6_111 C.CF6_112 C.CF6_120 C.CF6_121 C.CF6_122
    C.CF6_201 C.CF6_202 C.CF6_210 C.CF6_211 C.CF6_212 C.CF6_300 C.CF6_301 C.CF6_302

theorem e02C_signsBase1 : E02CSignsBase1 e02C := by constructor <;> norm_num [e02C]
theorem e02C_signsBase2 : E02CSignsBase2 e02C := by constructor <;> norm_num [e02C]
theorem e02C_signsC3S : E02CSignsC3S e02C := by constructor <;> norm_num [e02C]

private theorem e02C_cf0 : CubCoefs e02C.CF0_012 e02C.CF0_021 e02C.CF0_022 e02C.CF0_030 e02C.CF0_031 e02C.CF0_032
    e02C.CF0_102 e02C.CF0_111 e02C.CF0_112 e02C.CF0_120 e02C.CF0_121 e02C.CF0_122
    e02C.CF0_201 e02C.CF0_202 e02C.CF0_210 e02C.CF0_211 e02C.CF0_212 e02C.CF0_300 e02C.CF0_301 e02C.CF0_302 := by
  constructor <;> (dsimp [e02C]; norm_num)
private theorem e02C_cf1 : CubCoefs e02C.CF1_012 e02C.CF1_021 e02C.CF1_022 e02C.CF1_030 e02C.CF1_031 e02C.CF1_032
    e02C.CF1_102 e02C.CF1_111 e02C.CF1_112 e02C.CF1_120 e02C.CF1_121 e02C.CF1_122
    e02C.CF1_201 e02C.CF1_202 e02C.CF1_210 e02C.CF1_211 e02C.CF1_212 e02C.CF1_300 e02C.CF1_301 e02C.CF1_302 := by
  constructor <;> (dsimp [e02C]; norm_num)
private theorem e02C_cf2 : CubCoefs e02C.CF2_012 e02C.CF2_021 e02C.CF2_022 e02C.CF2_030 e02C.CF2_031 e02C.CF2_032
    e02C.CF2_102 e02C.CF2_111 e02C.CF2_112 e02C.CF2_120 e02C.CF2_121 e02C.CF2_122
    e02C.CF2_201 e02C.CF2_202 e02C.CF2_210 e02C.CF2_211 e02C.CF2_212 e02C.CF2_300 e02C.CF2_301 e02C.CF2_302 := by
  constructor <;> (dsimp [e02C]; norm_num)
private theorem e02C_cf3 : CubCoefs e02C.CF3_012 e02C.CF3_021 e02C.CF3_022 e02C.CF3_030 e02C.CF3_031 e02C.CF3_032
    e02C.CF3_102 e02C.CF3_111 e02C.CF3_112 e02C.CF3_120 e02C.CF3_121 e02C.CF3_122
    e02C.CF3_201 e02C.CF3_202 e02C.CF3_210 e02C.CF3_211 e02C.CF3_212 e02C.CF3_300 e02C.CF3_301 e02C.CF3_302 := by
  constructor <;> (dsimp [e02C]; norm_num)
private theorem e02C_cf4 : CubCoefs e02C.CF4_012 e02C.CF4_021 e02C.CF4_022 e02C.CF4_030 e02C.CF4_031 e02C.CF4_032
    e02C.CF4_102 e02C.CF4_111 e02C.CF4_112 e02C.CF4_120 e02C.CF4_121 e02C.CF4_122
    e02C.CF4_201 e02C.CF4_202 e02C.CF4_210 e02C.CF4_211 e02C.CF4_212 e02C.CF4_300 e02C.CF4_301 e02C.CF4_302 := by
  constructor <;> (dsimp [e02C]; norm_num)
private theorem e02C_cf5 : CubCoefs e02C.CF5_012 e02C.CF5_021 e02C.CF5_022 e02C.CF5_030 e02C.CF5_031 e02C.CF5_032
    e02C.CF5_102 e02C.CF5_111 e02C.CF5_112 e02C.CF5_120 e02C.CF5_121 e02C.CF5_122
    e02C.CF5_201 e02C.CF5_202 e02C.CF5_210 e02C.CF5_211 e02C.CF5_212 e02C.CF5_300 e02C.CF5_301 e02C.CF5_302 := by
  constructor <;> (dsimp [e02C]; norm_num)
private theorem e02C_cf6 : CubCoefs e02C.CF6_012 e02C.CF6_021 e02C.CF6_022 e02C.CF6_030 e02C.CF6_031 e02C.CF6_032
    e02C.CF6_102 e02C.CF6_111 e02C.CF6_112 e02C.CF6_120 e02C.CF6_121 e02C.CF6_122
    e02C.CF6_201 e02C.CF6_202 e02C.CF6_210 e02C.CF6_211 e02C.CF6_212 e02C.CF6_300 e02C.CF6_301 e02C.CF6_302 := by
  constructor <;> (dsimp [e02C]; norm_num)

theorem e02C_signs : E02CSignsAll e02C :=
  { b1 := e02C_signsBase1
    b2 := e02C_signsBase2
    c3s := e02C_signsC3S
    cf0 := e02C_cf0
    cf1 := e02C_cf1
    cf2 := e02C_cf2
    cf3 := e02C_cf3
    cf4 := e02C_cf4
    cf5 := e02C_cf5
    cf6 := e02C_cf6 }

theorem KR16_nonneg : 0 ≤ KR16 := Real.exp_nonneg _

theorem epsQ_nonneg : (0 : ℝ) ≤ (epsQ : ℝ) := by norm_num [epsQ]
theorem muQ_nonneg : (0 : ℝ) ≤ (muQ : ℝ) := by norm_num [muQ]
theorem epsIQ_nonneg : (0 : ℝ) ≤ (epsIQ : ℝ) := by norm_num [epsIQ]

end ConstSigns

/-! ### Interpolated `EINorms`, `Nonneg`, and `smul` -/

/-- The verifier's interpolated norms from `x : VState` (`rhs_iv.py:241–242`):
`W₁ = (A(B + c₁A))^{1/2}`, `W₃ = (B(D₄ + c₁B))^{1/2}`,
`V₁ = (V₀(V₂ + c_{1W}V₀))^{1/2}`, `V₃ = (V₂(V₄ + c_{1W}V₂))^{1/2}`. -/
def normsOfVState (x : VState) : EINorms where
  A := x.A
  W1 := Real.sqrt (x.A * (x.B + eiC.c1 * x.A))
  B := x.B
  W3 := Real.sqrt (x.B * (x.D4 + eiC.c1 * x.B))
  D4 := x.D4
  V0 := x.V0
  V1 := Real.sqrt (x.V0 * (x.V2 + eiC.C1W * x.V0))
  V2 := x.V2
  V3 := Real.sqrt (x.V2 * (x.V4 + eiC.C1W * x.V2))
  V4 := x.V4

@[simp]
theorem stateOf_normsOfVState (x : VState) : stateOf (normsOfVState x) = x := rfl

theorem lyap_normsOfVState (x : VState) : lyap (stateOf (normsOfVState x)) = lyap x := rfl

end CWFlow.Hairclip.Cells

namespace CWFlow.Hairclip.EIS

structure EINorms.Nonneg (N : EINorms) : Prop where
  A : 0 ≤ N.A
  W1 : 0 ≤ N.W1
  B : 0 ≤ N.B
  W3 : 0 ≤ N.W3
  D4 : 0 ≤ N.D4
  V0 : 0 ≤ N.V0
  V1 : 0 ≤ N.V1
  V2 : 0 ≤ N.V2
  V3 : 0 ≤ N.V3
  V4 : 0 ≤ N.V4

structure EISup.Nonneg (P : EISup) : Prop where
  S0r : 0 ≤ P.S0r
  S1r : 0 ≤ P.S1r
  S2r : 0 ≤ P.S2r
  sI1r : 0 ≤ P.sI1r
  sI2r : 0 ≤ P.sI2r
  sw16 : 0 ≤ P.sw16
  S0s : 0 ≤ P.S0s
  supv2 : 0 ≤ P.supv2
  Sall34 : 0 ≤ P.Sall34

def EINorms.smul (l : ℝ) (N : EINorms) : EINorms where
  A := l * N.A
  W1 := l * N.W1
  B := l * N.B
  W3 := l * N.W3
  D4 := l * N.D4
  V0 := l * N.V0
  V1 := l * N.V1
  V2 := l * N.V2
  V3 := l * N.V3
  V4 := l * N.V4

def EISup.smul (l : ℝ) (P : EISup) : EISup where
  S0r := l * P.S0r
  S1r := l * P.S1r
  S2r := l * P.S2r
  sI1r := l * P.sI1r
  sI2r := l * P.sI2r
  sw16 := l * P.sw16
  S0s := l * P.S0s
  supv2 := l * P.supv2
  Sall34 := l * P.Sall34

theorem EINorms.smul_A (l : ℝ) (N : EINorms) : (N.smul l).A = l * N.A := rfl
theorem EINorms.smul_W1 (l : ℝ) (N : EINorms) : (N.smul l).W1 = l * N.W1 := rfl
theorem EINorms.smul_B (l : ℝ) (N : EINorms) : (N.smul l).B = l * N.B := rfl
theorem EINorms.smul_W3 (l : ℝ) (N : EINorms) : (N.smul l).W3 = l * N.W3 := rfl
theorem EINorms.smul_D4 (l : ℝ) (N : EINorms) : (N.smul l).D4 = l * N.D4 := rfl
theorem EINorms.smul_V0 (l : ℝ) (N : EINorms) : (N.smul l).V0 = l * N.V0 := rfl
theorem EINorms.smul_V1 (l : ℝ) (N : EINorms) : (N.smul l).V1 = l * N.V1 := rfl
theorem EINorms.smul_V2 (l : ℝ) (N : EINorms) : (N.smul l).V2 = l * N.V2 := rfl
theorem EINorms.smul_V3 (l : ℝ) (N : EINorms) : (N.smul l).V3 = l * N.V3 := rfl
theorem EINorms.smul_V4 (l : ℝ) (N : EINorms) : (N.smul l).V4 = l * N.V4 := rfl

theorem EISup.smul_S2r (l : ℝ) (P : EISup) : (P.smul l).S2r = l * P.S2r := rfl
theorem EISup.smul_sw16 (l : ℝ) (P : EISup) : (P.smul l).sw16 = l * P.sw16 := rfl
theorem EISup.smul_S0s (l : ℝ) (P : EISup) : (P.smul l).S0s = l * P.S0s := rfl
theorem EISup.smul_Sall34 (l : ℝ) (P : EISup) : (P.smul l).Sall34 = l * P.Sall34 := rfl

end CWFlow.Hairclip.EIS

namespace CWFlow.Hairclip.E02S

structure E02Sup.Nonneg (R : E02Sup) : Prop where
  rs : ∀ r : Fin 6, ∀ j : Fin 3, 0 ≤ R.rs r j
  w2tip : 0 ≤ R.w2tip

def E02Sup.smul (l : ℝ) (R : E02Sup) : E02Sup where
  rs := fun r j => l * R.rs r j
  w2tip := l * R.w2tip

theorem E02Sup.smul_w2tip (l : ℝ) (R : E02Sup) : (R.smul l).w2tip = l * R.w2tip := rfl

end CWFlow.Hairclip.E02S

namespace CWFlow.Hairclip.Cells

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

theorem normsOfVState_nonneg {x : VState} (hx : x.Nonneg) : (normsOfVState x).Nonneg :=
  ⟨hx.1, Real.sqrt_nonneg _, hx.2.1, Real.sqrt_nonneg _, hx.2.2.1,
    hx.2.2.2.1, Real.sqrt_nonneg _, hx.2.2.2.2.1, Real.sqrt_nonneg _, hx.2.2.2.2.2⟩

theorem normsOf_nonneg (S : Shrinker) (w : ℝ → ℝ) : (normsOf S w).Nonneg :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

theorem supsV_nonneg {N : EINorms} (hN : N.Nonneg) : (supsV eiC N).Nonneg := by
  have hs0 : ∀ K : ℝ, 0 ≤ sset0 eiC N K := fun _ => Real.sqrt_nonneg _
  have hs1 : ∀ K : ℝ, 0 ≤ sset1 eiC N K := fun _ => Real.sqrt_nonneg _
  have hs2 : ∀ K : ℝ, 0 ≤ sset2 eiC N K := fun _ => Real.sqrt_nonneg _
  have hs0s : 0 ≤ S0sV eiC N := add_nonneg (hs0 _) (mul_nonneg (Real.sqrt_nonneg _) hN.V0)
  exact ⟨le_max_of_le_left (hs0 _), le_max_of_le_left (hs1 _), le_max_of_le_left (hs2 _),
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, hs0 _, hs0s, Real.sqrt_nonneg _, le_max_of_le_right hs0s⟩

theorem ssetSup_nonneg (N : EINorms) : (ssetSup e02C eiC N).Nonneg := by
  refine ⟨fun r j => ?_, le_max_of_le_left ?_⟩
  · fin_cases j <;> exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _

private lemma EINorms_ext {N1 N2 : EINorms}
    (hA : N1.A = N2.A) (hW1 : N1.W1 = N2.W1) (hB : N1.B = N2.B) (hW3 : N1.W3 = N2.W3)
    (hD4 : N1.D4 = N2.D4) (hV0 : N1.V0 = N2.V0) (hV1 : N1.V1 = N2.V1)
    (hV2 : N1.V2 = N2.V2) (hV3 : N1.V3 = N2.V3) (hV4 : N1.V4 = N2.V4) : N1 = N2 := by
  cases N1; cases N2; simp_all

private lemma EISup_ext {P1 P2 : EISup}
    (h1 : P1.S0r = P2.S0r) (h2 : P1.S1r = P2.S1r) (h3 : P1.S2r = P2.S2r)
    (h4 : P1.sI1r = P2.sI1r) (h5 : P1.sI2r = P2.sI2r) (h6 : P1.sw16 = P2.sw16)
    (h7 : P1.S0s = P2.S0s) (h8 : P1.supv2 = P2.supv2) (h9 : P1.Sall34 = P2.Sall34) : P1 = P2 := by
  cases P1; cases P2; simp_all

private lemma E02Sup_ext {R1 R2 : E02Sup}
    (hrs : ∀ r j, R1.rs r j = R2.rs r j) (hw : R1.w2tip = R2.w2tip) : R1 = R2 := by
  cases R1; cases R2
  congr 1
  exact funext fun r => funext fun j => hrs r j

private lemma sqrt_quad_smul {l : ℝ} (hl : 0 ≤ l) (a b c : ℝ) :
    Real.sqrt ((l * a) * (l * b + c * (l * a))) = l * Real.sqrt (a * (b + c * a)) := by
  have heq : (l * a) * (l * b + c * (l * a)) = l ^ 2 * (a * (b + c * a)) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl]

private lemma sqrt_k_quad_smul {l : ℝ} (hl : 0 ≤ l) (a K ph b : ℝ) :
    Real.sqrt ((l * a) * (K * (ph * (l * a) + 2 * (l * b))))
      = l * Real.sqrt (a * (K * (ph * a + 2 * b))) := by
  have heq : (l * a) * (K * (ph * (l * a) + 2 * (l * b)))
      = l ^ 2 * (a * (K * (ph * a + 2 * b))) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl]

private lemma max_mul_of_nonneg {l : ℝ} (hl : 0 ≤ l) (a b : ℝ) :
    max (l * a) (l * b) = l * max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab hl)]
  · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba hl)]

theorem normsOfVState_smul {l : ℝ} (hl : 0 ≤ l) (x : VState) :
    normsOfVState (x.smul l) = (normsOfVState x).smul l := by
  apply EINorms_ext <;>
    simp only [normsOfVState, VState.smul, EINorms.smul]
  · exact sqrt_quad_smul hl x.A x.B eiC.c1
  · exact sqrt_quad_smul hl x.B x.D4 eiC.c1
  · exact sqrt_quad_smul hl x.V0 x.V2 eiC.C1W
  · exact sqrt_quad_smul hl x.V2 x.V4 eiC.C1W

theorem supsV_smul {l : ℝ} (hl : 0 ≤ l) (N : EINorms) :
    supsV eiC (N.smul l) = (supsV eiC N).smul l := by
  have h0 : ∀ K : ℝ, sset0 eiC (N.smul l) K = l * sset0 eiC N K := fun K =>
    sqrt_k_quad_smul hl N.A K eiC.PHX N.W1
  have h1 : ∀ K : ℝ, sset1 eiC (N.smul l) K = l * sset1 eiC N K := fun K =>
    sqrt_k_quad_smul hl N.W1 K eiC.PHX N.B
  have h2 : ∀ K : ℝ, sset2 eiC (N.smul l) K = l * sset2 eiC N K := fun K =>
    sqrt_k_quad_smul hl N.B K eiC.PHX N.W3
  have hs0s : S0sV eiC (N.smul l) = l * S0sV eiC N := by
    simp only [S0sV, EINorms.smul_V0, h0 KR16]; ring
  apply EISup_ext <;> simp only [supsV, EISup.smul, sI1V, sI2V, supv2V]
  · rw [h0, h0, max_mul_of_nonneg hl]
  · rw [h1, h1, max_mul_of_nonneg hl]
  · rw [h2, h2, max_mul_of_nonneg hl]
  · simp only [EINorms.smul_V0, EINorms.smul_V1]
    exact sqrt_k_quad_smul hl N.V0 eiC.KW eiC.PSI1W N.V1
  · simp only [EINorms.smul_V1, EINorms.smul_V2]
    exact sqrt_k_quad_smul hl N.V1 eiC.KW eiC.PSI1W N.V2
  · exact h0 KR16
  · exact hs0s
  · simp only [EINorms.smul_V2, EINorms.smul_V3]
    exact sqrt_k_quad_smul hl N.V2 eiC.KW eiC.PSI1W N.V3
  · rw [h0, h0, h0, h0, h0, h0, hs0s]
    simp only [max_mul_of_nonneg hl]

theorem ssetSup_smul {l : ℝ} (hl : 0 ≤ l) (N : EINorms) :
    ssetSup e02C eiC (N.smul l) = (ssetSup e02C eiC N).smul l := by
  have hss : ∀ K (j : Fin 3), sset eiC K (N.smul l) j = l * sset eiC K N j := by
    intro K j
    fin_cases j <;> simp only [sset, EINorms.smul]
    · exact sqrt_k_quad_smul hl N.A K eiC.PHX N.W1
    · exact sqrt_k_quad_smul hl N.W1 K eiC.PHX N.B
    · exact sqrt_k_quad_smul hl N.B K eiC.PHX N.W3
  apply E02Sup_ext
  · intro r j; exact hss (Kreg eiC r) j
  · simp only [ssetSup, E02Sup.smul, hss, max_mul_of_nonneg hl]

/-! ### Definition of `totS` (`rhs_iv.rhs_pn(..., floors=False)`) -/

/-- Positive `H`-part (`x`-degree ≥ 2) of `totS` (`rhs_iv.py:304`). -/
def totS_H (al : ℝ) (N : EINorms) (P : EISup) (R : E02Sup) : ℝ :=
  R0p e02C eiC al N P R + (epsQ : ℝ) * R2p e02C eiC al N P R
    + (muQ : ℝ) * (I0 eiC al N P + (epsIQ : ℝ) * I2 eiC al N P)

/-- Positive `L`-part (forcing, joint `(α, x)`-degree ≥ 2, `floors=False`) of `totS` (`rhs_iv.py:114–116, 226–230, 305`). -/
def totS_L (al : ℝ) (N : EINorms) : ℝ :=
  forcE0 e02C eiC al N + (epsQ : ℝ) * forcE2 e02C eiC al N
    + (muQ : ℝ) * (L0 eiC al N + (epsIQ : ℝ) * L2 eiC al N)

/-- Negative quadratic dissipation `NEG` of `totS` (`rhs_iv.py:306`). -/
def totS_NEG (N : EINorms) : ℝ :=
  neg0 e02C N + (epsQ : ℝ) * neg2 N
    + (muQ : ℝ) * (eiC.MU1 * N.V0 ^ 2 + 1 / 2 * N.V2 ^ 2
      + (epsIQ : ℝ) * (1 / 2 * N.V4 ^ 2 + eiC.MU2 * N.V2 ^ 2))

/-- Combined RHS evaluated at arbitrary norms `N`, base sups `P`, and region sups `R` (`floors = false`). -/
def totSOf (al : ℝ) (N : EINorms) (P : EISup) (R : E02Sup) : ℝ :=
  totS_H al N P R + totS_L al N - totS_NEG N

/-- **The verifier's RHS `totS`** (`rhs_iv.rhs_pn(..., floors=False)`). -/
def totS : Rhs := fun al x =>
  let N := normsOfVState x
  totSOf al N (supsV eiC N) (ssetSup e02C eiC N)

theorem totS_eq (al : ℝ) (x : VState) :
    let N := normsOfVState x
    totS al x = totS_H al N (supsV eiC N) (ssetSup e02C eiC N) + totS_L al N - totS_NEG N := rfl

/-! ### Nonnegativity of `EIS` and `E02S` building blocks -/

section NonnegBlocks

variable {al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}

theorem sZ_nonneg (hP : P.Nonneg) : 0 ≤ sZ eiC P :=
  le_max_of_le_left hP.sI2r

theorem sOR_nonneg : 0 ≤ sOR eiC := by
  have hc := eiC_signsMod
  exact add_nonneg (div_nonneg hc.S1V (by norm_num)) (mul_nonneg (by norm_num) hc.S0V)

theorem sg1_nonneg (hP : P.Nonneg) : 0 ≤ sg1 eiC P :=
  le_max_of_le_left (sZ_nonneg hP)

theorem sG_nonneg (hP : P.Nonneg) : 0 ≤ sG eiC P :=
  le_max_of_le_left (le_max_of_le_left (sZ_nonneg hP))

theorem S1z_nonneg (hP : P.Nonneg) : 0 ≤ S1z eiC N P :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hP.S1r)

theorem S2z_nonneg (hP : P.Nonneg) : 0 ≤ S2z eiC N P :=
  add_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hP.S2r))
    (mul_nonneg eiC_signsBase.Z2i hP.S1r)

theorem DV_nonneg (hN : N.Nonneg) : 0 ≤ DV eiC N := by
  have hc := eiC_signsBase
  exact add_nonneg (add_nonneg hN.V4 (mul_nonneg hc.two_PSI1 hN.V3))
    (mul_nonneg hc.PSI2 hN.V2)

theorem cbar_nonneg : 0 ≤ cbar eiC :=
  le_max_of_le_left (le_max_of_le_left eiC_signsZA.ZA_c)

theorem C1_nonneg (hP : P.Nonneg) : 0 ≤ C1 eiC P :=
  add_nonneg (le_max_of_le_left (le_max_of_le_left eiC_signsZA.ZA_c_a))
    (mul_nonneg (le_max_of_le_left (le_max_of_le_left eiC_signsZA.ZA_c_b)) (sg1_nonneg hP))

theorem RQ_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ RQ eiC N P := by
  have hb := eiC_signsBase; have hir := eiC_signsIR
  refine add_nonneg (mul_nonneg hir.IR_c ?_) (mul_nonneg (add_nonneg hir.IR_c_a (mul_nonneg hir.IR_c_b hP.S2r)) ?_)
  · exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hb.k4_1 hN.D4)
      (mul_nonneg hb.k4_2 hN.W3)) (mul_nonneg hb.k4_3 hN.B)) (mul_nonneg hb.k4_4 hN.W1)
  · exact add_nonneg (add_nonneg (mul_nonneg hb.k3_1 hN.W3)
      (mul_nonneg hb.k3_2 hN.B)) (mul_nonneg hb.k3_3 hN.W1)

theorem C0W_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ C0W eiC N P :=
  add_nonneg (mul_nonneg eiC_signsBase.C0P hP.Sall34)
    (mul_nonneg eiC_signsBase.C0Hb hN.V0)

theorem Fn_nonneg (hal : 0 ≤ al) : 0 ≤ Fn eiC al := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg (mul_nonneg hm.FN0 hal) (mul_nonneg hm.FN1 (sq_nonneg _)))
    (mul_nonneg hm.C3 (pow_nonneg hal 3))

theorem FnW_nonneg (hal : 0 ≤ al) : 0 ≤ FnW eiC al := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg (mul_nonneg hm.FNW0 hal) (mul_nonneg hm.FNW1 (sq_nonneg _)))
    (mul_nonneg hm.FNW2 (pow_nonneg hal 3))

theorem FnWd_nonneg (hal : 0 ≤ al) : 0 ≤ FnWd eiC al := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg (mul_nonneg hm.FNWd0 hal) (mul_nonneg hm.FNWd1 (sq_nonneg _)))
    (mul_nonneg hm.FNWd2 (pow_nonneg hal 3))

theorem Qs_nonneg (N : EINorms) : 0 ≤ Qs N := sq_nonneg _

theorem ABs_nonneg (hal : 0 ≤ al) (hP : P.Nonneg) : 0 ≤ ABs eiC al P := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (add_nonneg hm.SF_ab_0 (mul_nonneg hm.SF_ab_al hal)) hP.S0s)
    (mul_nonneg hm.SF_ab_1 hP.sI1r)) (mul_nonneg hm.SF_ab_2 hP.sI2r))
    (mul_nonneg hm.SF_ab_3 hP.supv2)

theorem BTs_nonneg (hal : 0 ≤ al) (hP : P.Nonneg) : 0 ≤ BTs eiC al P := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (add_nonneg hm.SF_beta_0 (mul_nonneg hm.SF_beta_al hal)) hP.S0s)
    (mul_nonneg hm.SF_beta_1 hP.sI1r)) (mul_nonneg hm.SF_beta_2 hP.sI2r))
    (mul_nonneg hm.SF_beta_3 hP.supv2)

theorem ABx_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ ABx eiC al N P := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg
    (mul_nonneg (add_nonneg (add_nonneg hm.CAB0 hm.CAB0_dlead) (mul_nonneg hm.MAB hal)) hN.A)
    (mul_nonneg hm.QAB (Qs_nonneg N))) (ABs_nonneg hal hP)

theorem BTx_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ BTx eiC al N P := by
  have hm := eiC_signsMod
  exact add_nonneg (add_nonneg
    (mul_nonneg (add_nonneg (add_nonneg hm.BETA0 hm.BETA0_dlead) (mul_nonneg hm.BETA1 hal)) hN.A)
    (mul_nonneg hm.QB (Qs_nonneg N))) (BTs_nonneg hal hP)

theorem ABc_nonneg (hal : 0 ≤ al) : 0 ≤ ABc eiC al :=
  mul_nonneg eiC_signsMod.PHIAB (Fn_nonneg hal)

theorem BTc_nonneg (hal : 0 ≤ al) : 0 ≤ BTc eiC al :=
  mul_nonneg eiC_signsMod.BETAF (Fn_nonneg hal)

theorem AB_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ AB eiC al N P :=
  add_nonneg (ABx_nonneg hal hN hP) (ABc_nonneg hal)

theorem np3_nonneg (hal : 0 ≤ al) : 0 ≤ np3 eiC al :=
  add_nonneg eiC_signsBase.NP3 (mul_nonneg (mul_nonneg (by norm_num) hal) eiC_signsBase.NH2)

theorem EAt_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ EAt eiC N P := by
  have hm := eiC_signsMod; have hir := eiC_signsIR; have hza := eiC_signsZA
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (le_max_of_le_left (le_max_of_le_left hza.ZA_EA0)) hN.V0)
    (mul_nonneg (mul_nonneg eiC_signsBase.RWR hir.IR_EA1) hN.A))
    (mul_nonneg hm.hEA1 hP.sw16))
    (mul_nonneg hm.HEA1 hN.V0)

theorem SigmaZ_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ SigmaZ eiC N P := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hza := eiC_signsZA
  have hsZ := sZ_nonneg hP
  have hsG := sG_nonneg hP
  have hV0 := hN.V0; have hV1 := hN.V1; have hV2 := hN.V2; have hV3 := hN.V3
  have hsw := hP.sw16
  have _ := hm.hB0; have _ := hm.HB0; have _ := hb.PSI1
  have _ : 0 ≤ max eiC.ZA_d010 eiC.ZB_d010 := le_max_of_le_left hza.ZA_d010
  have _ : 0 ≤ max eiC.ZA_d010_a eiC.ZB_d010_a := le_max_of_le_left hza.ZA_d010_a
  have _ : 0 ≤ max eiC.ZA_d100 eiC.ZB_d100 := le_max_of_le_left hza.ZA_d100
  have _ : 0 ≤ max eiC.ZA_d010_b eiC.ZB_d010_b := le_max_of_le_left hza.ZA_d010_b
  have _ : 0 ≤ max eiC.ZA_d100_a eiC.ZB_d100_a := le_max_of_le_left hza.ZA_d100_a
  have _ : 0 ≤ max eiC.ZA_d100_b eiC.ZB_d100_b := le_max_of_le_left hza.ZA_d100_b
  have _ : 0 ≤ max eiC.ZA_d200 eiC.ZB_d200 := le_max_of_le_left hza.ZA_d200
  have _ : 0 ≤ max eiC.ZA_d200_a eiC.ZB_d200_a := le_max_of_le_left hza.ZA_d200_a
  have _ : 0 ≤ max eiC.ZA_d200_b eiC.ZB_d200_b := le_max_of_le_left hza.ZA_d200_b
  have _ : 0 ≤ max eiC.ZA_d110 eiC.ZB_d110 := le_max_of_le_left hza.ZA_d110
  have _ : 0 ≤ max eiC.ZA_d110_a eiC.ZB_d110_a := le_max_of_le_left hza.ZA_d110_a
  have _ : 0 ≤ max eiC.ZA_d110_b eiC.ZB_d110_b := le_max_of_le_left hza.ZA_d110_b
  have _ : 0 ≤ max eiC.ZA_d300 eiC.ZB_d300 := le_max_of_le_left hza.ZA_d300
  have _ : 0 ≤ max eiC.ZA_d300_a eiC.ZB_d300_a := le_max_of_le_left hza.ZA_d300_a
  have _ : 0 ≤ max eiC.ZA_d300_b eiC.ZB_d300_b := le_max_of_le_left hza.ZA_d300_b
  have _ : 0 ≤ max eiC.ZA_A1 eiC.ZB_A1 := le_max_of_le_left hza.ZA_A1
  have _ : 0 ≤ max eiC.ZA_B1 eiC.ZB_B1 := le_max_of_le_left hza.ZA_B1
  unfold SigmaZ
  positivity

theorem R5_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ R5 eiC N P := by
  have hir := eiC_signsIR
  have hS1 := S1z_nonneg (N := N) hP
  have hS2 := S2z_nonneg (N := N) hP
  have hS2r := hP.S2r
  have hA := hN.A; have hW1 := hN.W1; have hB := hN.B; have hW3 := hN.W3; have hD4 := hN.D4
  have _ := hir.IR_d010; have _ := hir.IR_d010_a; have _ := hir.IR_d100; have _ := hir.IR_d010_b
  have _ := hir.IR_d100_a; have _ := hir.IR_d100_b; have _ := hir.IR_d200; have _ := hir.IR_d200_a
  have _ := hir.IR_d200_b; have _ := hir.IR_d110; have _ := hir.IR_d110_a; have _ := hir.IR_d110_b
  have _ := hir.IR_d300; have _ := hir.IR_d300_a; have _ := hir.IR_d300_b
  have _ := hir.IR_A1; have _ := hir.IR_B1; have _ := hir.IR_B0
  unfold R5
  positivity

theorem W1X_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ W1X e02C N P :=
  add_nonneg hN.W1 (mul_nonneg e02C_signsBase2.XW_COEF hP.S0s)

theorem Dq_nonneg (hN : N.Nonneg) : 0 ≤ Dq e02C N :=
  add_nonneg (add_nonneg hN.D4 (mul_nonneg e02C_signsBase1.t22 hN.W3))
    (mul_nonneg e02C_signsBase1.t12 hN.B)

theorem supw2f_nonneg (hP : P.Nonneg) : 0 ≤ supw2f eiC P R :=
  le_max_of_le_right (le_max_of_le_left hP.sI2r)

theorem wstrip_nonneg (hP : P.Nonneg) : 0 ≤ wstrip P :=
  mul_nonneg (Real.sqrt_nonneg _) hP.S0s

theorem wprt_nonneg (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ wprt e02C N P := by
  have hb := e02C_signsBase2
  exact add_nonneg (mul_nonneg (by linarith [hb.CA0, hb.CB0]) hN.A)
    (mul_nonneg (add_nonneg hb.CA1 hb.CB1) (add_nonneg hN.W1 (mul_nonneg hb.XW_COEF hP.S0s)))

theorem u0pr_nonneg (hal : 0 ≤ al) : 0 ≤ u0pr e02C al := by
  have hb := e02C_signsBase2
  exact mul_nonneg hal (add_nonneg hb.GABN (mul_nonneg hal (add_nonneg hb.RA2 hb.RB2)))

theorem FE2_nonneg (hal : 0 ≤ al) : 0 ≤ FE2 e02C eiC al := by
  have hm := eiC_signsMod; have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2
  have _ := hm.BETAF; have _ := hm.PHIAB; have _ := hb1.N3E2; have _ := hb1.NF12
  have _ := hb2.NH2R; have _ := hb2.GABN; have _ := hb2.RA2; have _ := hb2.RB2
  unfold FE2
  positivity

theorem sFar_nonneg (hP : P.Nonneg) (j : Fin 3) : 0 ≤ sFar eiC P j := by
  fin_cases j
  · simp [sFar, hP.S0s]
  · simp [sFar, le_max_of_le_left hP.sI1r]
  · simp [sFar, le_max_of_le_left hP.sI2r]

end NonnegBlocks

/-! ### Algebraic scaling primitives (`0 ≤ l ≤ 1`) -/

section ScalePrims

private lemma mul_le_self_of_nonneg {l x : ℝ} (hl1 : l ≤ 1) (hx : 0 ≤ x) :
    l * x ≤ x := mul_le_of_le_one_left hx hl1

private lemma sq_le_self_of_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : l ^ 2 ≤ l := by
  nlinarith

private lemma cube_le_sq_of_nonneg {l : ℝ} (hl1 : l ≤ 1) : l ^ 3 ≤ l ^ 2 := by
  rw [show l ^ 3 = l * l ^ 2 by ring]
  exact mul_le_of_le_one_left (sq_nonneg l) hl1

private lemma sq_mul_le_mul {l x : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 0 ≤ x) :
    l ^ 2 * x ≤ l * x :=
  mul_le_mul_of_nonneg_right (sq_le_self_of_nonneg hl0 hl1) hx

private lemma pow3_mul_le_mul {l x : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 0 ≤ x) :
    l ^ 3 * x ≤ l * x :=
  mul_le_mul_of_nonneg_right ((cube_le_sq_of_nonneg hl1).trans (sq_le_self_of_nonneg hl0 hl1)) hx

private lemma pow3_mul_le_sq_mul {l x : ℝ} (hl1 : l ≤ 1) (hx : 0 ≤ x) :
    l ^ 3 * x ≤ l ^ 2 * x :=
  mul_le_mul_of_nonneg_right (cube_le_sq_of_nonneg hl1) hx

private lemma pow4_mul_le_sq_mul {l x : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hx : 0 ≤ x) :
    l ^ 4 * x ≤ l ^ 2 * x := by
  have h : l ^ 4 ≤ l ^ 2 := by
    rw [show l ^ 4 = l ^ 2 * l ^ 2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg l) (by nlinarith)
  exact mul_le_mul_of_nonneg_right h hx

private lemma mul_deg01 {l a' a b' b : ℝ} (ha0 : 0 ≤ a) (hb'0 : 0 ≤ b')
    (ha : a' ≤ a) (hb : b' ≤ l * b) : a' * b' ≤ l * (a * b) := by
  calc a' * b' ≤ a * (l * b) := mul_le_mul ha hb hb'0 ha0
    _ = l * (a * b) := by ring

private lemma mul_deg11 {l a' a b' b : ℝ} (hl0 : 0 ≤ l) (ha0 : 0 ≤ a) (hb'0 : 0 ≤ b')
    (ha : a' ≤ l * a) (hb : b' ≤ l * b) : a' * b' ≤ l ^ 2 * (a * b) := by
  calc a' * b' ≤ (l * a) * (l * b) := mul_le_mul ha hb hb'0 (mul_nonneg hl0 ha0)
    _ = l ^ 2 * (a * b) := by ring

private lemma mul_deg12 {l a' a b' b : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb'0 : 0 ≤ b') (ha : a' ≤ l * a) (hb : b' ≤ l ^ 2 * b) : a' * b' ≤ l ^ 2 * (a * b) := by
  calc a' * b' ≤ (l * a) * (l ^ 2 * b) := mul_le_mul ha hb hb'0 (mul_nonneg hl0 ha0)
    _ = l ^ 3 * (a * b) := by ring
    _ ≤ l ^ 2 * (a * b) := pow3_mul_le_sq_mul hl1 (mul_nonneg ha0 hb0)

private lemma mul_deg21 {l a' a b' b : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb'0 : 0 ≤ b') (ha : a' ≤ l ^ 2 * a) (hb : b' ≤ l * b) : a' * b' ≤ l ^ 2 * (a * b) := by
  calc a' * b' ≤ (l ^ 2 * a) * (l * b) := mul_le_mul ha hb hb'0 (mul_nonneg (sq_nonneg l) ha0)
    _ = l ^ 3 * (a * b) := by ring
    _ ≤ l ^ 2 * (a * b) := pow3_mul_le_sq_mul hl1 (mul_nonneg ha0 hb0)

private lemma mul_deg02 {l a' a b' b : ℝ} (ha0 : 0 ≤ a) (hb'0 : 0 ≤ b')
    (ha : a' ≤ a) (hb : b' ≤ l ^ 2 * b) : a' * b' ≤ l ^ 2 * (a * b) := by
  calc a' * b' ≤ a * (l ^ 2 * b) := mul_le_mul ha hb hb'0 ha0
    _ = l ^ 2 * (a * b) := by ring

private lemma mul_deg11_le1 {l a' a b' b : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hb'0 : 0 ≤ b') (ha : a' ≤ l * a) (hb : b' ≤ l * b) : a' * b' ≤ l * (a * b) :=
  (mul_deg11 hl0 ha0 hb'0 ha hb).trans (sq_mul_le_mul hl0 hl1 (mul_nonneg ha0 hb0))

private lemma mul_deg01_const {l c x' x : ℝ} (hc : 0 ≤ c) (hx : x' ≤ l * x) :
    c * x' ≤ l * (c * x) := by
  calc c * x' ≤ c * (l * x) := mul_le_mul_of_nonneg_left hx hc
    _ = l * (c * x) := by ring

private lemma mul_deg02_const {l c x' x : ℝ} (hc : 0 ≤ c) (hx : x' ≤ l ^ 2 * x) :
    c * x' ≤ l ^ 2 * (c * x) := by
  calc c * x' ≤ c * (l ^ 2 * x) := mul_le_mul_of_nonneg_left hx hc
    _ = l ^ 2 * (c * x) := by ring

end ScalePrims

/-! ### Scaling of `EIS` expressions under `(l * al, N.smul l, P.smul l)` -/

section EISSmul

variable {l al : ℝ} {N : EINorms} {P : EISup}

theorem sZ_smul (hl1 : l ≤ 1) (hP : P.Nonneg) :
    sZ eiC (P.smul l) ≤ sZ eiC P :=
  max_le_max (mul_le_self_of_nonneg hl1 hP.sI2r) le_rfl

theorem sg1_smul (hl1 : l ≤ 1) (hP : P.Nonneg) :
    sg1 eiC (P.smul l) ≤ sg1 eiC P :=
  max_le_max (sZ_smul hl1 hP) (mul_le_self_of_nonneg hl1 hP.S2r)

theorem sG_smul (hl1 : l ≤ 1) (hP : P.Nonneg) :
    sG eiC (P.smul l) ≤ sG eiC P := by
  refine max_le_max (max_le_max (sZ_smul hl1 hP) le_rfl) ?_
  exact add_le_add (mul_le_self_of_nonneg hl1 hP.S2r)
    (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hP.S1r) (by norm_num))

theorem S1z_smul (hl0 : 0 ≤ l) (N : EINorms) (P : EISup) :
    S1z eiC (N.smul l) (P.smul l) = l * S1z eiC N P := by
  simp only [S1z, EINorms.smul, EISup.smul]
  have heq : (l * N.V1) * (2 * eiC.KWIR * (l * N.V2)) = l ^ 2 * (N.V1 * (2 * eiC.KWIR * N.V2)) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]
  ring

theorem S2z_smul (hl0 : 0 ≤ l) (N : EINorms) (P : EISup) :
    S2z eiC (N.smul l) (P.smul l) = l * S2z eiC N P := by
  simp only [S2z, EINorms.smul, EISup.smul]
  have heq : (l * N.V2) * (2 * eiC.KWIR * (l * N.V3)) = l ^ 2 * (N.V2 * (2 * eiC.KWIR * N.V3)) := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]
  ring

theorem DV_smul (l : ℝ) (N : EINorms) : DV eiC (N.smul l) = l * DV eiC N := by
  simp only [DV, EINorms.smul]; ring

theorem C1_smul (hl1 : l ≤ 1) (hP : P.Nonneg) :
    C1 eiC (P.smul l) ≤ C1 eiC P := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sg1_smul hl1 hP) ?_)
  exact le_max_of_le_left (le_max_of_le_left eiC_signsZA.ZA_c_b)

theorem RQ_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : N.Nonneg) (hP : P.Nonneg) :
    RQ eiC (N.smul l) (P.smul l) ≤ l * RQ eiC N P := by
  have hb := eiC_signsBase; have hir := eiC_signsIR
  simp only [RQ, EINorms.smul, EISup.smul]
  have h4 : eiC.k4_1 * (l * N.D4) + eiC.k4_2 * (l * N.W3) + eiC.k4_3 * (l * N.B) + eiC.k4_4 * (l * N.W1)
      = l * (eiC.k4_1 * N.D4 + eiC.k4_2 * N.W3 + eiC.k4_3 * N.B + eiC.k4_4 * N.W1) := by ring
  have h3 : eiC.k3_1 * (l * N.W3) + eiC.k3_2 * (l * N.B) + eiC.k3_3 * (l * N.W1)
      = l * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1) := by ring
  have h3nn : 0 ≤ eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1 :=
    add_nonneg (add_nonneg (mul_nonneg hb.k3_1 hN.W3) (mul_nonneg hb.k3_2 hN.B)) (mul_nonneg hb.k3_3 hN.W1)
  have hcb : eiC.IR_c_a + eiC.IR_c_b * (l * P.S2r) ≤ eiC.IR_c_a + eiC.IR_c_b * P.S2r :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hP.S2r) hir.IR_c_b)
  have ht2 : (eiC.IR_c_a + eiC.IR_c_b * (l * P.S2r)) * (eiC.k3_1 * (l * N.W3) + eiC.k3_2 * (l * N.B) + eiC.k3_3 * (l * N.W1))
      ≤ l * ((eiC.IR_c_a + eiC.IR_c_b * P.S2r) * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1)) := by
    rw [h3]
    calc (eiC.IR_c_a + eiC.IR_c_b * (l * P.S2r)) * (l * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1))
        ≤ (eiC.IR_c_a + eiC.IR_c_b * P.S2r) * (l * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1)) :=
          mul_le_mul_of_nonneg_right hcb (mul_nonneg hl0 h3nn)
      _ = l * ((eiC.IR_c_a + eiC.IR_c_b * P.S2r) * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1)) := by ring
  rw [h4]
  calc eiC.IR_c * (l * (eiC.k4_1 * N.D4 + eiC.k4_2 * N.W3 + eiC.k4_3 * N.B + eiC.k4_4 * N.W1))
        + (eiC.IR_c_a + eiC.IR_c_b * (l * P.S2r)) * (eiC.k3_1 * (l * N.W3) + eiC.k3_2 * (l * N.B) + eiC.k3_3 * (l * N.W1))
      ≤ eiC.IR_c * (l * (eiC.k4_1 * N.D4 + eiC.k4_2 * N.W3 + eiC.k4_3 * N.B + eiC.k4_4 * N.W1))
        + l * ((eiC.IR_c_a + eiC.IR_c_b * P.S2r) * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1)) :=
          add_le_add le_rfl ht2
    _ = l * (eiC.IR_c * (eiC.k4_1 * N.D4 + eiC.k4_2 * N.W3 + eiC.k4_3 * N.B + eiC.k4_4 * N.W1)
        + (eiC.IR_c_a + eiC.IR_c_b * P.S2r) * (eiC.k3_1 * N.W3 + eiC.k3_2 * N.B + eiC.k3_3 * N.W1)) := by ring

theorem C0W_smul (l : ℝ) (N : EINorms) (P : EISup) :
    C0W eiC (N.smul l) (P.smul l) = l * C0W eiC N P := by
  simp only [C0W, EINorms.smul, EISup.smul]; ring

theorem Fn_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    Fn eiC (l * al) ≤ l * Fn eiC al := by
  have hm := eiC_signsMod
  simp only [Fn]
  have h1 : eiC.FN0 * (l * al) = l * (eiC.FN0 * al) := by ring
  have h2 : eiC.FN1 * (l * al) ^ 2 ≤ l * (eiC.FN1 * al ^ 2) := by
    rw [show eiC.FN1 * (l * al) ^ 2 = l ^ 2 * (eiC.FN1 * al ^ 2) by ring]
    exact sq_mul_le_mul hl0 hl1 (mul_nonneg hm.FN1 (sq_nonneg al))
  have h3 : eiC.C3 * (l * al) ^ 3 ≤ l * (eiC.C3 * al ^ 3) := by
    rw [show eiC.C3 * (l * al) ^ 3 = l ^ 3 * (eiC.C3 * al ^ 3) by ring]
    exact pow3_mul_le_mul hl0 hl1 (mul_nonneg hm.C3 (pow_nonneg hal 3))
  calc eiC.FN0 * (l * al) + eiC.FN1 * (l * al) ^ 2 + eiC.C3 * (l * al) ^ 3
      ≤ l * (eiC.FN0 * al) + l * (eiC.FN1 * al ^ 2) + l * (eiC.C3 * al ^ 3) := by linarith
    _ = l * (eiC.FN0 * al + eiC.FN1 * al ^ 2 + eiC.C3 * al ^ 3) := by ring

theorem FnW_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    FnW eiC (l * al) ≤ l * FnW eiC al := by
  have hm := eiC_signsMod
  simp only [FnW]
  have h2 : eiC.FNW1 * (l * al) ^ 2 ≤ l * (eiC.FNW1 * al ^ 2) := by
    rw [show eiC.FNW1 * (l * al) ^ 2 = l ^ 2 * (eiC.FNW1 * al ^ 2) by ring]
    exact sq_mul_le_mul hl0 hl1 (mul_nonneg hm.FNW1 (sq_nonneg al))
  have h3 : eiC.FNW2 * (l * al) ^ 3 ≤ l * (eiC.FNW2 * al ^ 3) := by
    rw [show eiC.FNW2 * (l * al) ^ 3 = l ^ 3 * (eiC.FNW2 * al ^ 3) by ring]
    exact pow3_mul_le_mul hl0 hl1 (mul_nonneg hm.FNW2 (pow_nonneg hal 3))
  calc eiC.FNW0 * (l * al) + eiC.FNW1 * (l * al) ^ 2 + eiC.FNW2 * (l * al) ^ 3
      ≤ l * (eiC.FNW0 * al) + l * (eiC.FNW1 * al ^ 2) + l * (eiC.FNW2 * al ^ 3) := by linarith
    _ = l * (eiC.FNW0 * al + eiC.FNW1 * al ^ 2 + eiC.FNW2 * al ^ 3) := by ring

theorem FnWd_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    FnWd eiC (l * al) ≤ l * FnWd eiC al := by
  have hm := eiC_signsMod
  simp only [FnWd]
  have h2 : eiC.FNWd1 * (l * al) ^ 2 ≤ l * (eiC.FNWd1 * al ^ 2) := by
    rw [show eiC.FNWd1 * (l * al) ^ 2 = l ^ 2 * (eiC.FNWd1 * al ^ 2) by ring]
    exact sq_mul_le_mul hl0 hl1 (mul_nonneg hm.FNWd1 (sq_nonneg al))
  have h3 : eiC.FNWd2 * (l * al) ^ 3 ≤ l * (eiC.FNWd2 * al ^ 3) := by
    rw [show eiC.FNWd2 * (l * al) ^ 3 = l ^ 3 * (eiC.FNWd2 * al ^ 3) by ring]
    exact pow3_mul_le_mul hl0 hl1 (mul_nonneg hm.FNWd2 (pow_nonneg hal 3))
  calc eiC.FNWd0 * (l * al) + eiC.FNWd1 * (l * al) ^ 2 + eiC.FNWd2 * (l * al) ^ 3
      ≤ l * (eiC.FNWd0 * al) + l * (eiC.FNWd1 * al ^ 2) + l * (eiC.FNWd2 * al ^ 3) := by linarith
    _ = l * (eiC.FNWd0 * al + eiC.FNWd1 * al ^ 2 + eiC.FNWd2 * al ^ 3) := by ring

theorem Qs_smul (l : ℝ) (N : EINorms) : Qs (N.smul l) = l ^ 2 * Qs N := by
  simp only [Qs, EINorms.smul]; ring

theorem Qs_smul_le (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (N : EINorms) :
    Qs (N.smul l) ≤ l * Qs N := by
  rw [Qs_smul]; exact sq_mul_le_mul hl0 hl1 (Qs_nonneg N)

theorem ABs_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hP : P.Nonneg) :
    ABs eiC (l * al) (P.smul l) ≤ l * ABs eiC al P := by
  have hm := eiC_signsMod
  simp only [ABs, EISup.smul]
  have h0 : eiC.SF_ab_0 + eiC.SF_ab_al * (l * al) ≤ eiC.SF_ab_0 + eiC.SF_ab_al * al :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hal) hm.SF_ab_al)
  have ht0 : (eiC.SF_ab_0 + eiC.SF_ab_al * (l * al)) * (l * P.S0s)
      ≤ l * ((eiC.SF_ab_0 + eiC.SF_ab_al * al) * P.S0s) := by
    calc (eiC.SF_ab_0 + eiC.SF_ab_al * (l * al)) * (l * P.S0s)
        ≤ (eiC.SF_ab_0 + eiC.SF_ab_al * al) * (l * P.S0s) :=
          mul_le_mul_of_nonneg_right h0 (mul_nonneg hl0 hP.S0s)
      _ = l * ((eiC.SF_ab_0 + eiC.SF_ab_al * al) * P.S0s) := by ring
  calc (eiC.SF_ab_0 + eiC.SF_ab_al * (l * al)) * (l * P.S0s)
        + eiC.SF_ab_1 * (l * P.sI1r) + eiC.SF_ab_2 * (l * P.sI2r) + eiC.SF_ab_3 * (l * P.supv2)
      ≤ l * ((eiC.SF_ab_0 + eiC.SF_ab_al * al) * P.S0s)
        + l * (eiC.SF_ab_1 * P.sI1r) + l * (eiC.SF_ab_2 * P.sI2r) + l * (eiC.SF_ab_3 * P.supv2) := by
          linarith
    _ = l * ((eiC.SF_ab_0 + eiC.SF_ab_al * al) * P.S0s
        + eiC.SF_ab_1 * P.sI1r + eiC.SF_ab_2 * P.sI2r + eiC.SF_ab_3 * P.supv2) := by ring

theorem BTs_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hP : P.Nonneg) :
    BTs eiC (l * al) (P.smul l) ≤ l * BTs eiC al P := by
  have hm := eiC_signsMod
  simp only [BTs, EISup.smul]
  have h0 : eiC.SF_beta_0 + eiC.SF_beta_al * (l * al) ≤ eiC.SF_beta_0 + eiC.SF_beta_al * al :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hal) hm.SF_beta_al)
  have ht0 : (eiC.SF_beta_0 + eiC.SF_beta_al * (l * al)) * (l * P.S0s)
      ≤ l * ((eiC.SF_beta_0 + eiC.SF_beta_al * al) * P.S0s) := by
    calc (eiC.SF_beta_0 + eiC.SF_beta_al * (l * al)) * (l * P.S0s)
        ≤ (eiC.SF_beta_0 + eiC.SF_beta_al * al) * (l * P.S0s) :=
          mul_le_mul_of_nonneg_right h0 (mul_nonneg hl0 hP.S0s)
      _ = l * ((eiC.SF_beta_0 + eiC.SF_beta_al * al) * P.S0s) := by ring
  calc (eiC.SF_beta_0 + eiC.SF_beta_al * (l * al)) * (l * P.S0s)
        + eiC.SF_beta_1 * (l * P.sI1r) + eiC.SF_beta_2 * (l * P.sI2r) + eiC.SF_beta_3 * (l * P.supv2)
      ≤ l * ((eiC.SF_beta_0 + eiC.SF_beta_al * al) * P.S0s)
        + l * (eiC.SF_beta_1 * P.sI1r) + l * (eiC.SF_beta_2 * P.sI2r) + l * (eiC.SF_beta_3 * P.supv2) := by
          linarith
    _ = l * ((eiC.SF_beta_0 + eiC.SF_beta_al * al) * P.S0s
        + eiC.SF_beta_1 * P.sI1r + eiC.SF_beta_2 * P.sI2r + eiC.SF_beta_3 * P.supv2) := by ring

theorem ABx_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    ABx eiC (l * al) (N.smul l) (P.smul l) ≤ l * ABx eiC al N P := by
  have hm := eiC_signsMod
  have h1 : (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * (l * al)) * (l * N.A)
      ≤ l * ((eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A) := by
    have ha : eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * (l * al)
        ≤ eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hal) hm.MAB)
    calc (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * (l * al)) * (l * N.A)
        ≤ (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * (l * N.A) :=
          mul_le_mul_of_nonneg_right ha (mul_nonneg hl0 hN.A)
      _ = l * ((eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A) := by ring
  have h2 : eiC.QAB * Qs (N.smul l) ≤ l * (eiC.QAB * Qs N) :=
    mul_deg01_const hm.QAB (Qs_smul_le hl0 hl1 N)
  have h3 := ABs_smul hl0 hl1 hal hP
  calc ABx eiC (l * al) (N.smul l) (P.smul l)
      = (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * (l * al)) * (l * N.A)
        + eiC.QAB * Qs (N.smul l) + ABs eiC (l * al) (P.smul l) := rfl
    _ ≤ l * ((eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A)
        + l * (eiC.QAB * Qs N) + l * ABs eiC al P := add_le_add (add_le_add h1 h2) h3
    _ = l * ABx eiC al N P := by unfold ABx; ring

theorem BTx_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    BTx eiC (l * al) (N.smul l) (P.smul l) ≤ l * BTx eiC al N P := by
  have hm := eiC_signsMod
  have h1 : (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * (l * al)) * (l * N.A)
      ≤ l * ((eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * N.A) := by
    have ha : eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * (l * al)
        ≤ eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hal) hm.BETA1)
    calc (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * (l * al)) * (l * N.A)
        ≤ (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * (l * N.A) :=
          mul_le_mul_of_nonneg_right ha (mul_nonneg hl0 hN.A)
      _ = l * ((eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * N.A) := by ring
  have h2 : eiC.QB * Qs (N.smul l) ≤ l * (eiC.QB * Qs N) :=
    mul_deg01_const hm.QB (Qs_smul_le hl0 hl1 N)
  have h3 := BTs_smul hl0 hl1 hal hP
  calc BTx eiC (l * al) (N.smul l) (P.smul l)
      = (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * (l * al)) * (l * N.A)
        + eiC.QB * Qs (N.smul l) + BTs eiC (l * al) (P.smul l) := rfl
    _ ≤ l * ((eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * N.A)
        + l * (eiC.QB * Qs N) + l * BTs eiC al P := add_le_add (add_le_add h1 h2) h3
    _ = l * BTx eiC al N P := by unfold BTx; ring

theorem ABc_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    ABc eiC (l * al) ≤ l * ABc eiC al :=
  mul_deg01_const eiC_signsMod.PHIAB (Fn_smul hl0 hl1 hal)

theorem BTc_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    BTc eiC (l * al) ≤ l * BTc eiC al :=
  mul_deg01_const eiC_signsMod.BETAF (Fn_smul hl0 hl1 hal)

theorem AB_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    AB eiC (l * al) (N.smul l) (P.smul l) ≤ l * AB eiC al N P := by
  calc AB eiC (l * al) (N.smul l) (P.smul l)
      = ABx eiC (l * al) (N.smul l) (P.smul l) + ABc eiC (l * al) := rfl
    _ ≤ l * ABx eiC al N P + l * ABc eiC al :=
        add_le_add (ABx_smul hl0 hl1 hal hN hP) (ABc_smul hl0 hl1 hal)
    _ = l * AB eiC al N P := by unfold AB; ring

theorem np3_smul (hl1 : l ≤ 1) (hal : 0 ≤ al) : np3 eiC (l * al) ≤ np3 eiC al := by
  unfold np3
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_self_of_nonneg hl1 hal) (by norm_num)) eiC_signsBase.NH2)

theorem EAt_smul (l : ℝ) (N : EINorms) (P : EISup) :
    EAt eiC (N.smul l) (P.smul l) = l * EAt eiC N P := by
  simp only [EAt, EINorms.smul, EISup.smul]; ring

theorem SigmaZ_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : N.Nonneg) (hP : P.Nonneg) :
    SigmaZ eiC (N.smul l) (P.smul l) ≤ l * SigmaZ eiC N P := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hza := eiC_signsZA
  have hsZ := sZ_nonneg hP
  have hsZ' : sZ eiC (P.smul l) ≤ sZ eiC P := sZ_smul hl1 hP
  have hsZ'0 : 0 ≤ sZ eiC (P.smul l) := sZ_nonneg ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hsG' : sG eiC (P.smul l) ≤ sG eiC P := sG_smul hl1 hP
  have hsZ2' : sZ eiC (P.smul l) ^ 2 ≤ sZ eiC P ^ 2 := pow_le_pow_left₀ hsZ'0 hsZ' 2
  have hsZ3' : sZ eiC (P.smul l) ^ 3 ≤ sZ eiC P ^ 3 := pow_le_pow_left₀ hsZ'0 hsZ' 3
  have h010 : 0 ≤ max eiC.ZA_d010 eiC.ZB_d010 := le_max_of_le_left hza.ZA_d010
  have h010a : 0 ≤ max eiC.ZA_d010_a eiC.ZB_d010_a := le_max_of_le_left hza.ZA_d010_a
  have h100 : 0 ≤ max eiC.ZA_d100 eiC.ZB_d100 := le_max_of_le_left hza.ZA_d100
  have h010b : 0 ≤ max eiC.ZA_d010_b eiC.ZB_d010_b := le_max_of_le_left hza.ZA_d010_b
  have h100a : 0 ≤ max eiC.ZA_d100_a eiC.ZB_d100_a := le_max_of_le_left hza.ZA_d100_a
  have h100b : 0 ≤ max eiC.ZA_d100_b eiC.ZB_d100_b := le_max_of_le_left hza.ZA_d100_b
  have h200 : 0 ≤ max eiC.ZA_d200 eiC.ZB_d200 := le_max_of_le_left hza.ZA_d200
  have h200a : 0 ≤ max eiC.ZA_d200_a eiC.ZB_d200_a := le_max_of_le_left hza.ZA_d200_a
  have h200b : 0 ≤ max eiC.ZA_d200_b eiC.ZB_d200_b := le_max_of_le_left hza.ZA_d200_b
  have h110 : 0 ≤ max eiC.ZA_d110 eiC.ZB_d110 := le_max_of_le_left hza.ZA_d110
  have h110a : 0 ≤ max eiC.ZA_d110_a eiC.ZB_d110_a := le_max_of_le_left hza.ZA_d110_a
  have h110b : 0 ≤ max eiC.ZA_d110_b eiC.ZB_d110_b := le_max_of_le_left hza.ZA_d110_b
  have h300 : 0 ≤ max eiC.ZA_d300 eiC.ZB_d300 := le_max_of_le_left hza.ZA_d300
  have h300a : 0 ≤ max eiC.ZA_d300_a eiC.ZB_d300_a := le_max_of_le_left hza.ZA_d300_a
  have h300b : 0 ≤ max eiC.ZA_d300_b eiC.ZB_d300_b := le_max_of_le_left hza.ZA_d300_b
  have hA1 : 0 ≤ max eiC.ZA_A1 eiC.ZB_A1 := le_max_of_le_left hza.ZA_A1
  have hB1 : 0 ≤ max eiC.ZA_B1 eiC.ZB_B1 := le_max_of_le_left hza.ZA_B1
  have hV0 := hN.V0; have hV1 := hN.V1; have hV2 := hN.V2; have hV3 := hN.V3
  have _ := hm.hB0; have _ := hm.HB0; have _ := hb.PSI1; have _ := hP.sw16
  unfold SigmaZ
  simp only [EINorms.smul, EISup.smul]
  calc max eiC.ZA_d010 eiC.ZB_d010 * (l * N.V3)
        + (max eiC.ZA_d010_a eiC.ZB_d010_a + max eiC.ZA_d100 eiC.ZB_d100) * (l * N.V2)
        + max eiC.ZA_d010_b eiC.ZB_d010_b * sZ eiC (P.smul l) * (l * N.V2)
        + max eiC.ZA_d100_a eiC.ZB_d100_a * (l * N.V1)
        + max eiC.ZA_d100_b eiC.ZB_d100_b * sZ eiC (P.smul l) * (l * N.V1)
        + 2 * max eiC.ZA_d200 eiC.ZB_d200 * sZ eiC (P.smul l) * (l * N.V2)
        + max eiC.ZA_d200_a eiC.ZB_d200_a * sZ eiC (P.smul l) * (l * N.V1)
        + max eiC.ZA_d200_b eiC.ZB_d200_b * sZ eiC (P.smul l) ^ 2 * (l * N.V1)
        + max eiC.ZA_d110 eiC.ZB_d110 * sG eiC (P.smul l) * (3 * (l * N.V3) + eiC.PSI1 * (l * N.V2))
        + max eiC.ZA_d110 eiC.ZB_d110 * sZ eiC (P.smul l) * (l * N.V3)
        + max eiC.ZA_d110_a eiC.ZB_d110_a * sZ eiC (P.smul l) * (l * N.V2)
        + max eiC.ZA_d110_b eiC.ZB_d110_b * sZ eiC (P.smul l) ^ 2 * (l * N.V2)
        + 3 * max eiC.ZA_d300 eiC.ZB_d300 * sZ eiC (P.smul l) ^ 2 * (l * N.V2)
        + max eiC.ZA_d300_a eiC.ZB_d300_a * sZ eiC (P.smul l) ^ 2 * (l * N.V1)
        + max eiC.ZA_d300_b eiC.ZB_d300_b * sZ eiC (P.smul l) ^ 3 * (l * N.V1)
        + max eiC.ZA_A1 eiC.ZB_A1 * (l * N.V1)
        + max eiC.ZA_B1 eiC.ZB_B1 * (l * N.V0)
        + eiC.hB0 * (l * P.sw16) + eiC.HB0 * (l * N.V0)
      ≤ max eiC.ZA_d010 eiC.ZB_d010 * (l * N.V3)
        + (max eiC.ZA_d010_a eiC.ZB_d010_a + max eiC.ZA_d100 eiC.ZB_d100) * (l * N.V2)
        + max eiC.ZA_d010_b eiC.ZB_d010_b * sZ eiC P * (l * N.V2)
        + max eiC.ZA_d100_a eiC.ZB_d100_a * (l * N.V1)
        + max eiC.ZA_d100_b eiC.ZB_d100_b * sZ eiC P * (l * N.V1)
        + 2 * max eiC.ZA_d200 eiC.ZB_d200 * sZ eiC P * (l * N.V2)
        + max eiC.ZA_d200_a eiC.ZB_d200_a * sZ eiC P * (l * N.V1)
        + max eiC.ZA_d200_b eiC.ZB_d200_b * sZ eiC P ^ 2 * (l * N.V1)
        + max eiC.ZA_d110 eiC.ZB_d110 * sG eiC P * (3 * (l * N.V3) + eiC.PSI1 * (l * N.V2))
        + max eiC.ZA_d110 eiC.ZB_d110 * sZ eiC P * (l * N.V3)
        + max eiC.ZA_d110_a eiC.ZB_d110_a * sZ eiC P * (l * N.V2)
        + max eiC.ZA_d110_b eiC.ZB_d110_b * sZ eiC P ^ 2 * (l * N.V2)
        + 3 * max eiC.ZA_d300 eiC.ZB_d300 * sZ eiC P ^ 2 * (l * N.V2)
        + max eiC.ZA_d300_a eiC.ZB_d300_a * sZ eiC P ^ 2 * (l * N.V1)
        + max eiC.ZA_d300_b eiC.ZB_d300_b * sZ eiC P ^ 3 * (l * N.V1)
        + max eiC.ZA_A1 eiC.ZB_A1 * (l * N.V1)
        + max eiC.ZA_B1 eiC.ZB_B1 * (l * N.V0)
        + eiC.hB0 * (l * P.sw16) + eiC.HB0 * (l * N.V0) := by gcongr
    _ = l * SigmaZ eiC N P := by unfold SigmaZ; ring

theorem R5_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : N.Nonneg) (hP : P.Nonneg) :
    R5 eiC (N.smul l) (P.smul l) ≤ l * R5 eiC N P := by
  have hir := eiC_signsIR
  have hS1 := S1z_smul hl0 N P
  have hS2 := S2z_smul hl0 N P
  have hS1nn := S1z_nonneg (N := N) hP
  have hS2nn := S2z_nonneg (N := N) hP
  have hS2r_le : l * P.S2r ≤ P.S2r := mul_le_self_of_nonneg hl1 hP.S2r
  have hS2r_sq : (l * P.S2r) ^ 2 ≤ P.S2r ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hl0 hP.S2r) hS2r_le 2
  have hS2r_cu : (l * P.S2r) ^ 3 ≤ P.S2r ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg hl0 hP.S2r) hS2r_le 3
  have hS1_le : l * S1z eiC N P ≤ S1z eiC N P := mul_le_self_of_nonneg hl1 hS1nn
  have hS2_le : l * S2z eiC N P ≤ S2z eiC N P := mul_le_self_of_nonneg hl1 hS2nn
  have hA := hN.A; have hW1 := hN.W1; have hB := hN.B; have hW3 := hN.W3; have hD4 := hN.D4
  have _ := hP.S2r
  have _ := hir.IR_d010; have _ := hir.IR_d010_a; have _ := hir.IR_d100; have _ := hir.IR_d010_b
  have _ := hir.IR_d100_a; have _ := hir.IR_d100_b; have _ := hir.IR_d200; have _ := hir.IR_d200_a
  have _ := hir.IR_d200_b; have _ := hir.IR_d110; have _ := hir.IR_d110_a; have _ := hir.IR_d110_b
  have _ := hir.IR_d300; have _ := hir.IR_d300_a; have _ := hir.IR_d300_b
  have _ := hir.IR_A1; have _ := hir.IR_B1; have _ := hir.IR_B0
  unfold R5
  rw [hS1, hS2]
  simp only [EINorms.smul, EISup.smul]
  calc eiC.IR_d010 * (l * N.D4)
        + (eiC.IR_d010_a + eiC.IR_d100) * (l * N.W3)
        + eiC.IR_d010_b * (l * P.S2r) * (l * N.W3)
        + eiC.IR_d100_a * (l * N.B)
        + eiC.IR_d100_b * (l * P.S2r) * (l * N.B)
        + 2 * eiC.IR_d200 * (l * P.S2r) * (l * N.W3)
        + eiC.IR_d200_a * (l * P.S2r) * (l * N.B)
        + eiC.IR_d200_b * (l * P.S2r) ^ 2 * (l * N.B)
        + eiC.IR_d110 * (l * S1z eiC N P * (l * N.D4) + l * S2z eiC N P * (l * N.W3))
        + eiC.IR_d110_a * (l * P.S2r) * (l * N.W3)
        + eiC.IR_d110_b * (l * P.S2r) ^ 2 * (l * N.W3)
        + 3 * eiC.IR_d300 * (l * P.S2r) ^ 2 * (l * N.W3)
        + eiC.IR_d300_a * (l * P.S2r) ^ 2 * (l * N.B)
        + eiC.IR_d300_b * (l * P.S2r) ^ 3 * (l * N.B)
        + eiC.IR_A1 * (l * N.B)
        + eiC.IR_B1 * (l * N.W1)
        + eiC.IR_B0 * (l * N.A)
      ≤ eiC.IR_d010 * (l * N.D4)
        + (eiC.IR_d010_a + eiC.IR_d100) * (l * N.W3)
        + eiC.IR_d010_b * P.S2r * (l * N.W3)
        + eiC.IR_d100_a * (l * N.B)
        + eiC.IR_d100_b * P.S2r * (l * N.B)
        + 2 * eiC.IR_d200 * P.S2r * (l * N.W3)
        + eiC.IR_d200_a * P.S2r * (l * N.B)
        + eiC.IR_d200_b * P.S2r ^ 2 * (l * N.B)
        + eiC.IR_d110 * (S1z eiC N P * (l * N.D4) + S2z eiC N P * (l * N.W3))
        + eiC.IR_d110_a * P.S2r * (l * N.W3)
        + eiC.IR_d110_b * P.S2r ^ 2 * (l * N.W3)
        + 3 * eiC.IR_d300 * P.S2r ^ 2 * (l * N.W3)
        + eiC.IR_d300_a * P.S2r ^ 2 * (l * N.B)
        + eiC.IR_d300_b * P.S2r ^ 3 * (l * N.B)
        + eiC.IR_A1 * (l * N.B)
        + eiC.IR_B1 * (l * N.W1)
        + eiC.IR_B0 * (l * N.A) := by gcongr
    _ = l * R5 eiC N P := by unfold R5; ring

theorem I0_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    I0 eiC (l * al) (N.smul l) (P.smul l) ≤ l ^ 2 * I0 eiC al N P := by
  have hb := eiC_signsBase; have hm := eiC_signsMod
  have hir := eiC_signsIR; have hza := eiC_signsZA
  have hP' : (P.smul l).Nonneg := ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hc1 := C1_smul hl1 hP
  have hc1_0 : 0 ≤ C1 eiC (P.smul l) := C1_nonneg hP'
  have hc1nn : 0 ≤ C1 eiC P := C1_nonneg hP
  have hsz := sZ_smul hl1 hP
  have hsz0 : 0 ≤ sZ eiC (P.smul l) := sZ_nonneg hP'
  have hsz2 : sZ eiC (P.smul l) ^ 2 ≤ sZ eiC P ^ 2 := pow_le_pow_left₀ hsz0 hsz 2
  have hRQ := RQ_smul hl0 hl1 hN hP
  have hC0W := C0W_smul l N P
  have hEAt := EAt_smul l N P
  have hABx := ABx_smul hl0 hl1 hal hN hP
  have hBTx := BTx_smul hl0 hl1 hal hN hP
  have hAB := AB_smul hl0 hl1 hal hN hP
  have hnp3 := np3_smul hl1 hal
  have hABx_le0 : ABx eiC (l * al) (N.smul l) (P.smul l) ≤ ABx eiC al N P :=
    hABx.trans (mul_le_self_of_nonneg hl1 (ABx_nonneg hal hN hP))
  have hAB_le0 : AB eiC (l * al) (N.smul l) (P.smul l) ≤ AB eiC al N P :=
    hAB.trans (mul_le_self_of_nonneg hl1 (AB_nonneg hal hN hP))
  have hBTx_le0 : BTx eiC (l * al) (N.smul l) (P.smul l) ≤ BTx eiC al N P :=
    hBTx.trans (mul_le_self_of_nonneg hl1 (BTx_nonneg hal hN hP))
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  have hS2r_le : l * P.S2r ≤ P.S2r := mul_le_self_of_nonneg hl1 hP.S2r
  have hS2r_sq : (l * P.S2r) ^ 2 ≤ P.S2r ^ 2 := pow_le_pow_left₀ (mul_nonneg hl0 hP.S2r) hS2r_le 2
  have hW1 := hN.W1; have hB := hN.B; have hW3 := hN.W3; have hA := hN.A
  have hV0 := hN.V0; have hV1 := hN.V1; have hV2 := hN.V2
  have _ := hP.sw16; have _ := hP.S2r
  have _ := hb.AF; have _ := hb.BF; have _ := cbar_nonneg; have _ := hb.two_PSI1
  have _ := hb.PSI1; have _ := hb.PSI2; have _ := hb.KAP_Z1; have _ := hb.KAP_IR; have _ := hb.RWR
  have _ := hm.hA0; have _ := hm.HA0; have _ := hb.T0; have _ := hb.TC0; have _ := hm.QUF
  have _ := hb.NAB; have _ := hb.NP12
  have _ := hir.IR_d010; have _ := hir.IR_d100; have _ := hir.IR_A1; have _ := hir.IR_A0
  have _ := hir.IR_d200; have _ := hir.IR_d110; have _ := hir.IR_d300
  have _ : 0 ≤ max eiC.ZA_d010 eiC.ZB_d010 := le_max_of_le_left hza.ZA_d010
  have _ : 0 ≤ max eiC.ZA_d100 eiC.ZB_d100 := le_max_of_le_left hza.ZA_d100
  have _ : 0 ≤ max eiC.ZA_A1 eiC.ZB_A1 := le_max_of_le_left hza.ZA_A1
  have _ : 0 ≤ max eiC.ZA_d200 eiC.ZB_d200 := le_max_of_le_left hza.ZA_d200
  have _ : 0 ≤ max eiC.ZA_d110 eiC.ZB_d110 := le_max_of_le_left hza.ZA_d110
  have _ : 0 ≤ max eiC.ZA_d300 eiC.ZB_d300 := le_max_of_le_left hza.ZA_d300
  have _ : 0 ≤ max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ0)
  have _ : 0 ≤ max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ1)
  have hRQnn : 0 ≤ RQ eiC N P := RQ_nonneg hN hP
  have hEAt_nn : 0 ≤ EAt eiC N P := EAt_nonneg hN hP
  have hAB_nn : 0 ≤ AB eiC al N P := AB_nonneg hal hN hP
  have hABx_nn : 0 ≤ ABx eiC al N P := ABx_nonneg hal hN hP
  have hBTx_nn : 0 ≤ BTx eiC al N P := BTx_nonneg hal hN hP
  have hnp3_nn : 0 ≤ np3 eiC al := np3_nonneg hal
  have hN' : (N.smul l).Nonneg := ⟨mul_nonneg hl0 hN.A, mul_nonneg hl0 hN.W1,
    mul_nonneg hl0 hN.B, mul_nonneg hl0 hN.W3, mul_nonneg hl0 hN.D4, mul_nonneg hl0 hN.V0,
    mul_nonneg hl0 hN.V1, mul_nonneg hl0 hN.V2, mul_nonneg hl0 hN.V3, mul_nonneg hl0 hN.V4⟩
  have hAB_sm_nn : 0 ≤ AB eiC (l * al) (N.smul l) (P.smul l) :=
    AB_nonneg (mul_nonneg hl0 hal) hN' hP'
  have hRQ_sm_nn : 0 ≤ RQ eiC (N.smul l) (P.smul l) := RQ_nonneg hN' hP'
  have h1 : (l * N.V0) * RQ eiC (N.smul l) (P.smul l) ≤ l ^ 2 * (N.V0 * RQ eiC N P) :=
    mul_deg11 hl0 hV0 hRQ_sm_nn le_rfl hRQ
  have h2 : AB eiC (l * al) (N.smul l) (P.smul l) * eiC.T0 * (l * N.V0) ^ 2
      ≤ l ^ 2 * (AB eiC al N P * eiC.T0 * N.V0 ^ 2) := by
    calc AB eiC (l * al) (N.smul l) (P.smul l) * eiC.T0 * (l * N.V0) ^ 2
        ≤ AB eiC al N P * eiC.T0 * (l * N.V0) ^ 2 := by gcongr
      _ = l ^ 2 * (AB eiC al N P * eiC.T0 * N.V0 ^ 2) := by ring
  have h3 : AB eiC (l * al) (N.smul l) (P.smul l) * eiC.TC0 * eiC.QUF * (l * N.W1) ^ 2
      ≤ l ^ 2 * (AB eiC al N P * eiC.TC0 * eiC.QUF * N.W1 ^ 2) := by
    calc AB eiC (l * al) (N.smul l) (P.smul l) * eiC.TC0 * eiC.QUF * (l * N.W1) ^ 2
        ≤ AB eiC al N P * eiC.TC0 * eiC.QUF * (l * N.W1) ^ 2 := by gcongr
      _ = l ^ 2 * (AB eiC al N P * eiC.TC0 * eiC.QUF * N.W1 ^ 2) := by ring
  have h4 : ABx eiC (l * al) (N.smul l) (P.smul l) * (l * al) * eiC.NAB * (l * N.V0)
      ≤ l ^ 2 * (ABx eiC al N P * al * eiC.NAB * N.V0) := by
    calc ABx eiC (l * al) (N.smul l) (P.smul l) * (l * al) * eiC.NAB * (l * N.V0)
        ≤ ABx eiC al N P * (l * al) * eiC.NAB * (l * N.V0) := by gcongr
      _ = l ^ 2 * (ABx eiC al N P * al * eiC.NAB * N.V0) := by ring
  have h5 : BTx eiC (l * al) (N.smul l) (P.smul l) * np3 eiC (l * al) * (l * N.V0)
      ≤ l ^ 2 * (BTx eiC al N P * np3 eiC al * N.V0) := by
    calc BTx eiC (l * al) (N.smul l) (P.smul l) * np3 eiC (l * al) * (l * N.V0)
        ≤ (l * BTx eiC al N P) * np3 eiC al * (l * N.V0) := by
          have := np3_nonneg (al := l * al) (mul_nonneg hl0 hal)
          gcongr
      _ = l ^ 2 * (BTx eiC al N P * np3 eiC al * N.V0) := by ring
  have h6 : ABx eiC (l * al) (N.smul l) (P.smul l) * eiC.NP12 * (l * N.V0)
      ≤ l ^ 2 * (ABx eiC al N P * eiC.NP12 * N.V0) := by
    calc ABx eiC (l * al) (N.smul l) (P.smul l) * eiC.NP12 * (l * N.V0)
        ≤ (l * ABx eiC al N P) * eiC.NP12 * (l * N.V0) := by gcongr
      _ = l ^ 2 * (ABx eiC al N P * eiC.NP12 * N.V0) := by ring
  have h7 : AB eiC (l * al) (N.smul l) (P.smul l) *
        (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * ((l * N.V0) * (l * N.V1))
        + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * (l * N.V0) ^ 2)
      ≤ l ^ 2 * (AB eiC al N P * (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * (N.V0 * N.V1)
        + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * N.V0 ^ 2)) := by
    calc AB eiC (l * al) (N.smul l) (P.smul l) *
          (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * ((l * N.V0) * (l * N.V1))
          + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * (l * N.V0) ^ 2)
        ≤ AB eiC al N P * (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * ((l * N.V0) * (l * N.V1))
          + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * (l * N.V0) ^ 2) := by gcongr
      _ = l ^ 2 * (AB eiC al N P * (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * (N.V0 * N.V1)
          + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * N.V0 ^ 2)) := by ring
  have h8 : AB eiC (l * al) (N.smul l) (P.smul l) * (l * N.V0) * EAt eiC (N.smul l) (P.smul l)
      ≤ l ^ 2 * (AB eiC al N P * N.V0 * EAt eiC N P) := by
    rw [hEAt]
    calc AB eiC (l * al) (N.smul l) (P.smul l) * (l * N.V0) * (l * EAt eiC N P)
        ≤ AB eiC al N P * (l * N.V0) * (l * EAt eiC N P) := by gcongr
      _ = l ^ 2 * (AB eiC al N P * N.V0 * EAt eiC N P) := by ring
  unfold I0
  rw [hC0W]
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EISup.smul_S2r, EISup.smul_sw16]
  let rhs012 : ℝ :=
    eiC.AF * N.W1 ^ 2 + eiC.BF * N.B ^ 2
    + cbar eiC * N.V2 ^ 2
    + (C1 eiC P + eiC.two_PSI1 * cbar eiC) * (N.V1 * N.V2)
    + (eiC.PSI1 * C1 eiC P + eiC.PSI2 * cbar eiC) * (N.V0 * N.V2)
    + (N.V1 + eiC.KAP_Z1 * N.V0) *
        (max eiC.ZA_d010 eiC.ZB_d010 * N.V2 + max eiC.ZA_d100 eiC.ZB_d100 * N.V1
        + max eiC.ZA_A1 eiC.ZB_A1 * N.V0 + max eiC.ZA_d200 eiC.ZB_d200 * sZ eiC P * N.V1
        + max eiC.ZA_d110 eiC.ZB_d110 * sZ eiC P * N.V2
        + max eiC.ZA_d300 eiC.ZB_d300 * sZ eiC P ^ 2 * N.V1
        + eiC.hA0 * P.sw16 + eiC.HA0 * N.V0)
    + (N.V1 + eiC.KAP_IR * N.V0) * eiC.RWR *
        (eiC.IR_d010 * N.W3 + eiC.IR_d100 * N.B + eiC.IR_A1 * N.W1 + eiC.IR_A0 * N.A
        + eiC.IR_d200 * P.S2r * N.B + eiC.IR_d110 * P.S2r * N.W3
        + eiC.IR_d300 * P.S2r ^ 2 * N.B)
    + N.V0 * C0W eiC N P
  have h012 :
      eiC.AF * (l * N.W1) ^ 2 + eiC.BF * (l * N.B) ^ 2
      + cbar eiC * (l * N.V2) ^ 2
      + (C1 eiC (P.smul l) + eiC.two_PSI1 * cbar eiC) * ((l * N.V1) * (l * N.V2))
      + (eiC.PSI1 * C1 eiC (P.smul l) + eiC.PSI2 * cbar eiC) * ((l * N.V0) * (l * N.V2))
      + (l * N.V1 + eiC.KAP_Z1 * (l * N.V0)) *
          (max eiC.ZA_d010 eiC.ZB_d010 * (l * N.V2) + max eiC.ZA_d100 eiC.ZB_d100 * (l * N.V1)
          + max eiC.ZA_A1 eiC.ZB_A1 * (l * N.V0) + max eiC.ZA_d200 eiC.ZB_d200 * sZ eiC (P.smul l) * (l * N.V1)
          + max eiC.ZA_d110 eiC.ZB_d110 * sZ eiC (P.smul l) * (l * N.V2)
          + max eiC.ZA_d300 eiC.ZB_d300 * sZ eiC (P.smul l) ^ 2 * (l * N.V1)
          + eiC.hA0 * (l * P.sw16) + eiC.HA0 * (l * N.V0))
      + (l * N.V1 + eiC.KAP_IR * (l * N.V0)) * eiC.RWR *
          (eiC.IR_d010 * (l * N.W3) + eiC.IR_d100 * (l * N.B) + eiC.IR_A1 * (l * N.W1) + eiC.IR_A0 * (l * N.A)
          + eiC.IR_d200 * (l * P.S2r) * (l * N.B) + eiC.IR_d110 * (l * P.S2r) * (l * N.W3)
          + eiC.IR_d300 * (l * P.S2r) ^ 2 * (l * N.B))
      + (l * N.V0) * (l * C0W eiC N P)
    ≤ l ^ 2 * rhs012 := by
    calc _ ≤ eiC.AF * (l * N.W1) ^ 2 + eiC.BF * (l * N.B) ^ 2
          + cbar eiC * (l * N.V2) ^ 2
          + (C1 eiC P + eiC.two_PSI1 * cbar eiC) * ((l * N.V1) * (l * N.V2))
          + (eiC.PSI1 * C1 eiC P + eiC.PSI2 * cbar eiC) * ((l * N.V0) * (l * N.V2))
          + (l * N.V1 + eiC.KAP_Z1 * (l * N.V0)) *
              (max eiC.ZA_d010 eiC.ZB_d010 * (l * N.V2) + max eiC.ZA_d100 eiC.ZB_d100 * (l * N.V1)
              + max eiC.ZA_A1 eiC.ZB_A1 * (l * N.V0) + max eiC.ZA_d200 eiC.ZB_d200 * sZ eiC P * (l * N.V1)
              + max eiC.ZA_d110 eiC.ZB_d110 * sZ eiC P * (l * N.V2)
              + max eiC.ZA_d300 eiC.ZB_d300 * sZ eiC P ^ 2 * (l * N.V1)
              + eiC.hA0 * (l * P.sw16) + eiC.HA0 * (l * N.V0))
          + (l * N.V1 + eiC.KAP_IR * (l * N.V0)) * eiC.RWR *
              (eiC.IR_d010 * (l * N.W3) + eiC.IR_d100 * (l * N.B) + eiC.IR_A1 * (l * N.W1) + eiC.IR_A0 * (l * N.A)
              + eiC.IR_d200 * P.S2r * (l * N.B) + eiC.IR_d110 * P.S2r * (l * N.W3)
              + eiC.IR_d300 * P.S2r ^ 2 * (l * N.B))
          + (l * N.V0) * (l * C0W eiC N P) := by gcongr
      _ = l ^ 2 * rhs012 := by simp only [rhs012]; ring
  calc _ ≤ l ^ 2 * rhs012 + l ^ 2 * (N.V0 * RQ eiC N P)
        + l ^ 2 * (AB eiC al N P * eiC.T0 * N.V0 ^ 2)
        + l ^ 2 * (AB eiC al N P * eiC.TC0 * eiC.QUF * N.W1 ^ 2)
        + l ^ 2 * (ABx eiC al N P * al * eiC.NAB * N.V0)
        + l ^ 2 * (BTx eiC al N P * np3 eiC al * N.V0)
        + l ^ 2 * (ABx eiC al N P * eiC.NP12 * N.V0)
        + l ^ 2 * (AB eiC al N P * (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * (N.V0 * N.V1)
          + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * N.V0 ^ 2))
        + l ^ 2 * (AB eiC al N P * N.V0 * EAt eiC N P) := by linarith
    _ = l ^ 2 * I0 eiC al N P := by simp only [rhs012]; unfold I0; ring

theorem I2_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    I2 eiC (l * al) (N.smul l) (P.smul l) ≤ l ^ 2 * I2 eiC al N P := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hza := eiC_signsZA
  have hP' : (P.smul l).Nonneg := ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hN' : (N.smul l).Nonneg := ⟨mul_nonneg hl0 hN.A, mul_nonneg hl0 hN.W1,
    mul_nonneg hl0 hN.B, mul_nonneg hl0 hN.W3, mul_nonneg hl0 hN.D4, mul_nonneg hl0 hN.V0,
    mul_nonneg hl0 hN.V1, mul_nonneg hl0 hN.V2, mul_nonneg hl0 hN.V3, mul_nonneg hl0 hN.V4⟩
  have hDV := DV_smul l N
  have hDVnn : 0 ≤ DV eiC N := DV_nonneg hN
  have hc1 := C1_smul hl1 hP
  have hRQ := RQ_smul hl0 hl1 hN hP
  have hSig := SigmaZ_smul hl0 hl1 hN hP
  have hR5 := R5_smul hl0 hl1 hN hP
  have hC0W := C0W_smul l N P
  have hEAt := EAt_smul l N P
  have hABx := ABx_smul hl0 hl1 hal hN hP
  have hBTx := BTx_smul hl0 hl1 hal hN hP
  have hAB := AB_smul hl0 hl1 hal hN hP
  have hnp3 := np3_smul hl1 hal
  have hAB_le0 : AB eiC (l * al) (N.smul l) (P.smul l) ≤ AB eiC al N P :=
    hAB.trans (mul_le_self_of_nonneg hl1 (AB_nonneg hal hN hP))
  have hABx_le0 : ABx eiC (l * al) (N.smul l) (P.smul l) ≤ ABx eiC al N P :=
    hABx.trans (mul_le_self_of_nonneg hl1 (ABx_nonneg hal hN hP))
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  have hW1 := hN.W1; have hB := hN.B; have hW3 := hN.W3; have hD4 := hN.D4
  have hV0 := hN.V0; have hV1 := hN.V1; have hV2 := hN.V2; have hV3 := hN.V3; have hV4 := hN.V4
  have _ := hb.E1; have _ := hb.E0; have _ := hb.CF0; have _ := hb.CF1; have _ := hb.CF2; have _ := hb.CF3
  have _ := cbar_nonneg; have _ := hb.RWR; have _ := hb.T2; have _ := hb.Q2B; have _ := hb.PSI1
  have _ := hb.TC2; have _ := hm.QUF; have _ := hb.NAB; have _ := hb.NP12
  have _ := C1_nonneg hP; have _ := C1_nonneg hP'
  have _ := RQ_nonneg hN hP; have _ := RQ_nonneg hN' hP'
  have _ := SigmaZ_nonneg hN hP; have _ := SigmaZ_nonneg hN' hP'
  have _ := R5_nonneg hN hP; have _ := R5_nonneg hN' hP'
  have _ := EAt_nonneg hN hP
  have _ := AB_nonneg hal hN hP; have _ := AB_nonneg (mul_nonneg hl0 hal) hN' hP'
  have _ := ABx_nonneg hal hN hP; have _ := ABx_nonneg (mul_nonneg hl0 hal) hN' hP'
  have _ := BTx_nonneg hal hN hP; have _ := BTx_nonneg (mul_nonneg hl0 hal) hN' hP'
  have _ := np3_nonneg hal; have _ := np3_nonneg (mul_nonneg hl0 hal)
  have _ : 0 ≤ max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ0)
  have _ : 0 ≤ max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ1)
  unfold I2
  rw [hDV, hC0W, hEAt]
  have tRQ : RQ eiC (N.smul l) (P.smul l) * (l * DV eiC N) ≤ l ^ 2 * (RQ eiC N P * DV eiC N) :=
    mul_deg11 hl0 (RQ_nonneg hN hP) (mul_nonneg hl0 hDVnn) hRQ le_rfl
  have tSig : SigmaZ eiC (N.smul l) (P.smul l) * (l * DV eiC N) ≤ l ^ 2 * (SigmaZ eiC N P * DV eiC N) :=
    mul_deg11 hl0 (SigmaZ_nonneg hN hP) (mul_nonneg hl0 hDVnn) hSig le_rfl
  have tR5 : eiC.RWR * R5 eiC (N.smul l) (P.smul l) * (l * DV eiC N)
      ≤ l ^ 2 * (eiC.RWR * R5 eiC N P * DV eiC N) := by
    calc eiC.RWR * R5 eiC (N.smul l) (P.smul l) * (l * DV eiC N)
        ≤ eiC.RWR * (l * R5 eiC N P) * (l * DV eiC N) := by gcongr
      _ = l ^ 2 * (eiC.RWR * R5 eiC N P * DV eiC N) := by ring
  have tBTx : BTx eiC (l * al) (N.smul l) (P.smul l) * np3 eiC (l * al) * (l * DV eiC N)
      ≤ l ^ 2 * (BTx eiC al N P * np3 eiC al * DV eiC N) := by
    calc BTx eiC (l * al) (N.smul l) (P.smul l) * np3 eiC (l * al) * (l * DV eiC N)
        ≤ (l * BTx eiC al N P) * np3 eiC al * (l * DV eiC N) := by gcongr
      _ = l ^ 2 * (BTx eiC al N P * np3 eiC al * DV eiC N) := by ring
  have tABx12 : ABx eiC (l * al) (N.smul l) (P.smul l) * eiC.NP12 * (l * DV eiC N)
      ≤ l ^ 2 * (ABx eiC al N P * eiC.NP12 * DV eiC N) := by
    calc ABx eiC (l * al) (N.smul l) (P.smul l) * eiC.NP12 * (l * DV eiC N)
        ≤ (l * ABx eiC al N P) * eiC.NP12 * (l * DV eiC N) := by gcongr
      _ = l ^ 2 * (ABx eiC al N P * eiC.NP12 * DV eiC N) := by ring
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  let rhsRest : ℝ :=
    eiC.E1 * (N.V1 * N.V2) + eiC.E0 * (N.V0 * N.V2)
    + (eiC.CF0 * N.D4 + eiC.CF1 * N.W3 + eiC.CF2 * N.B + eiC.CF3 * N.W1) * DV eiC N
    + cbar eiC * N.V4 * DV eiC N
    + C1 eiC P * N.V3 * DV eiC N
    + C0W eiC N P * DV eiC N
    + AB eiC al N P * (eiC.T2 * N.V2 ^ 2 + 2 * eiC.Q2B * (N.V1 * N.V2) + eiC.Q2B * N.V0 * (N.V3 + eiC.PSI1 * N.V2))
    + AB eiC al N P * eiC.TC2 * eiC.QUF * N.W1 * DV eiC N
    + ABx eiC al N P * al * eiC.NAB * DV eiC N
    + AB eiC al N P *
        (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * N.V1
        + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * N.V0) * DV eiC N
    + AB eiC al N P * EAt eiC N P * DV eiC N
  have tRest :
      eiC.E1 * ((l * N.V1) * (l * N.V2)) + eiC.E0 * ((l * N.V0) * (l * N.V2))
      + (eiC.CF0 * (l * N.D4) + eiC.CF1 * (l * N.W3) + eiC.CF2 * (l * N.B) + eiC.CF3 * (l * N.W1)) * (l * DV eiC N)
      + cbar eiC * (l * N.V4) * (l * DV eiC N)
      + C1 eiC (P.smul l) * (l * N.V3) * (l * DV eiC N)
      + (l * C0W eiC N P) * (l * DV eiC N)
      + AB eiC (l * al) (N.smul l) (P.smul l) *
          (eiC.T2 * (l * N.V2) ^ 2 + 2 * eiC.Q2B * ((l * N.V1) * (l * N.V2))
          + eiC.Q2B * (l * N.V0) * (l * N.V3 + eiC.PSI1 * (l * N.V2)))
      + AB eiC (l * al) (N.smul l) (P.smul l) * eiC.TC2 * eiC.QUF * (l * N.W1) * (l * DV eiC N)
      + ABx eiC (l * al) (N.smul l) (P.smul l) * (l * al) * eiC.NAB * (l * DV eiC N)
      + AB eiC (l * al) (N.smul l) (P.smul l) *
          (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * (l * N.V1)
          + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * (l * N.V0)) * (l * DV eiC N)
      + AB eiC (l * al) (N.smul l) (P.smul l) * (l * EAt eiC N P) * (l * DV eiC N)
    ≤ l ^ 2 * rhsRest := by
    calc _ ≤ eiC.E1 * ((l * N.V1) * (l * N.V2)) + eiC.E0 * ((l * N.V0) * (l * N.V2))
          + (eiC.CF0 * (l * N.D4) + eiC.CF1 * (l * N.W3) + eiC.CF2 * (l * N.B) + eiC.CF3 * (l * N.W1)) * (l * DV eiC N)
          + cbar eiC * (l * N.V4) * (l * DV eiC N)
          + C1 eiC P * (l * N.V3) * (l * DV eiC N)
          + (l * C0W eiC N P) * (l * DV eiC N)
          + AB eiC al N P *
              (eiC.T2 * (l * N.V2) ^ 2 + 2 * eiC.Q2B * ((l * N.V1) * (l * N.V2))
              + eiC.Q2B * (l * N.V0) * (l * N.V3 + eiC.PSI1 * (l * N.V2)))
          + AB eiC al N P * eiC.TC2 * eiC.QUF * (l * N.W1) * (l * DV eiC N)
          + ABx eiC al N P * (l * al) * eiC.NAB * (l * DV eiC N)
          + AB eiC al N P *
              (max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 * (l * N.V1)
              + max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 * (l * N.V0)) * (l * DV eiC N)
          + AB eiC al N P * (l * EAt eiC N P) * (l * DV eiC N) := by gcongr
      _ = l ^ 2 * rhsRest := by simp only [rhsRest]; ring
  calc _ ≤ l ^ 2 * rhsRest + l ^ 2 * (RQ eiC N P * DV eiC N) + l ^ 2 * (SigmaZ eiC N P * DV eiC N)
        + l ^ 2 * (eiC.RWR * R5 eiC N P * DV eiC N)
        + l ^ 2 * (BTx eiC al N P * np3 eiC al * DV eiC N)
        + l ^ 2 * (ABx eiC al N P * eiC.NP12 * DV eiC N) := by linarith
    _ = l ^ 2 * I2 eiC al N P := by simp only [rhsRest]; unfold I2; ring

theorem L0_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    L0 eiC (l * al) (N.smul l) ≤ l ^ 2 * L0 eiC al N := by
  have hb := eiC_signsBase
  have hFnW := FnW_smul hl0 hl1 hal
  have hABc := ABc_smul hl0 hl1 hal
  have hBTc := BTc_smul hl0 hl1 hal
  have hnp3 := np3_smul hl1 hal
  have hV0 := hN.V0; have hV1 := hN.V1
  have _ := hb.KAP; have _ := hb.NAB; have _ := hb.NP12
  have _ := FnW_nonneg (mul_nonneg hl0 hal); have _ := ABc_nonneg (mul_nonneg hl0 hal)
  have _ := BTc_nonneg (mul_nonneg hl0 hal); have _ := np3_nonneg (mul_nonneg hl0 hal)
  have _ := FnW_nonneg hal; have _ := ABc_nonneg hal; have _ := BTc_nonneg hal; have _ := np3_nonneg hal
  have hABc_le0 : ABc eiC (l * al) ≤ ABc eiC al := hABc.trans (mul_le_self_of_nonneg hl1 (ABc_nonneg hal))
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  unfold L0
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  calc FnW eiC (l * al) * (l * N.V1 + eiC.KAP * (l * N.V0))
        + ABc eiC (l * al) * (l * al) * eiC.NAB * (l * N.V0)
        + BTc eiC (l * al) * np3 eiC (l * al) * (l * N.V0)
        + ABc eiC (l * al) * eiC.NP12 * (l * N.V0)
      ≤ (l * FnW eiC al) * (l * N.V1 + eiC.KAP * (l * N.V0))
        + ABc eiC al * (l * al) * eiC.NAB * (l * N.V0)
        + (l * BTc eiC al) * np3 eiC al * (l * N.V0)
        + (l * ABc eiC al) * eiC.NP12 * (l * N.V0) := by gcongr
    _ = l ^ 2 * L0 eiC al N := by unfold L0; ring

theorem L2_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    L2 eiC (l * al) (N.smul l) ≤ l ^ 2 * L2 eiC al N := by
  have hb := eiC_signsBase
  have hDV := DV_smul l N
  have hDVnn := DV_nonneg hN
  have hFnWd := FnWd_smul hl0 hl1 hal
  have hABc := ABc_smul hl0 hl1 hal
  have hBTc := BTc_smul hl0 hl1 hal
  have hnp3 := np3_smul hl1 hal
  have hABc_le0 : ABc eiC (l * al) ≤ ABc eiC al := hABc.trans (mul_le_self_of_nonneg hl1 (ABc_nonneg hal))
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  have _ := hb.NAB; have _ := hb.NP12
  have _ := FnWd_nonneg (mul_nonneg hl0 hal); have _ := ABc_nonneg (mul_nonneg hl0 hal)
  have _ := BTc_nonneg (mul_nonneg hl0 hal); have _ := np3_nonneg (mul_nonneg hl0 hal)
  have _ := FnWd_nonneg hal; have _ := ABc_nonneg hal; have _ := BTc_nonneg hal; have _ := np3_nonneg hal
  unfold L2
  rw [hDV]
  calc (FnWd eiC (l * al) + ABc eiC (l * al) * (l * al) * eiC.NAB
        + BTc eiC (l * al) * np3 eiC (l * al) + ABc eiC (l * al) * eiC.NP12) * (l * DV eiC N)
      ≤ (l * FnWd eiC al + ABc eiC al * (l * al) * eiC.NAB
        + (l * BTc eiC al) * np3 eiC al + (l * ABc eiC al) * eiC.NP12) * (l * DV eiC N) := by gcongr
    _ = l ^ 2 * L2 eiC al N := by unfold L2; ring

end EISSmul

/-! ### Scaling of `E02S` expressions under `(l * al, N.smul l, P.smul l, R.smul l)` -/

section E02SSmul

variable {l al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}

theorem sFar_smul (hl1 : l ≤ 1) (hP : P.Nonneg) (j : Fin 3) :
    sFar eiC (P.smul l) j ≤ sFar eiC P j := by
  fin_cases j
  · simp [sFar, EISup.smul, mul_le_self_of_nonneg hl1 hP.S0s]
  · simp [sFar, EISup.smul, max_le_max (mul_le_self_of_nonneg hl1 hP.sI1r) le_rfl]
  · simp [sFar, EISup.smul, max_le_max (mul_le_self_of_nonneg hl1 hP.sI2r) le_rfl]

/-- Generic 20-monomial cubic form matching `cubReg0`..`cubReg6`. -/
def cubGen (c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
    c201 c202 c210 c211 c212 c300 c301 c302 : ℝ) (N : EINorms) (s : Fin 3 → ℝ) : ℝ :=
    1 / 2 * c012 * N.B * N.B * s 1
  + 1 / 2 * c021 * N.B * N.W1 * s 1
  + 1 / 2 * c022 * N.B * N.B * s 1 * s 1
  + 1 / 2 * c030 * N.W1 * N.W1 * s 1
  + 1 / 2 * c031 * N.B * N.W1 * s 1 * s 1
  + 1 / 2 * c032 * N.B * N.B * s 1 * s 1 * s 1
  + 1 / 2 * c102 * N.B * N.B * s 0
  + 1 / 2 * c111 * N.B * N.W1 * s 0
  + 1 / 2 * c112 * N.B * N.B * s 1 * s 0
  + 1 / 2 * c120 * N.W1 * N.W1 * s 0
  + 1 / 2 * c121 * N.B * N.W1 * s 1 * s 0
  + 1 / 2 * c122 * N.B * N.B * s 1 * s 1 * s 0
  + 1 / 2 * c201 * N.B * N.A * s 0
  + 1 / 2 * c202 * N.B * N.B * s 0 * s 0
  + 1 / 2 * c210 * N.W1 * N.A * s 0
  + 1 / 2 * c211 * N.B * N.W1 * s 0 * s 0
  + 1 / 2 * c212 * N.B * N.B * s 1 * s 0 * s 0
  + 1 / 2 * c300 * N.A * N.A * s 0
  + 1 / 2 * c301 * N.B * N.A * s 0 * s 0
  + 1 / 2 * c302 * N.B * N.B * s 0 * s 0 * s 0

theorem cubGen_nonneg {c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
    c201 c202 c210 c211 c212 c300 c301 c302 : ℝ}
    (hc : CubCoefs c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
      c201 c202 c210 c211 c212 c300 c301 c302)
    (hN : N.Nonneg) {s : Fin 3 → ℝ} (hs0 : 0 ≤ s 0) (hs1 : 0 ≤ s 1) :
    0 ≤ cubGen c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
      c201 c202 c210 c211 c212 c300 c301 c302 N s := by
  have _ := hc.h012; have _ := hc.h021; have _ := hc.h022; have _ := hc.h030
  have _ := hc.h031; have _ := hc.h032; have _ := hc.h102; have _ := hc.h111
  have _ := hc.h112; have _ := hc.h120; have _ := hc.h121; have _ := hc.h122
  have _ := hc.h201; have _ := hc.h202; have _ := hc.h210; have _ := hc.h211
  have _ := hc.h212; have _ := hc.h300; have _ := hc.h301; have _ := hc.h302
  have _ := hN.A; have _ := hN.W1; have _ := hN.B
  unfold cubGen
  positivity

theorem cubGen_smul {c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
    c201 c202 c210 c211 c212 c300 c301 c302 : ℝ}
    (hc : CubCoefs c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
      c201 c202 c210 c211 c212 c300 c301 c302)
    (hl0 : 0 ≤ l) (hN : N.Nonneg) {s' s : Fin 3 → ℝ}
    (hs0' : 0 ≤ s' 0) (hs1' : 0 ≤ s' 1) (hs0 : s' 0 ≤ s 0) (hs1 : s' 1 ≤ s 1) :
    cubGen c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
      c201 c202 c210 c211 c212 c300 c301 c302 (N.smul l) s'
      ≤ l ^ 2 * cubGen c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
          c201 c202 c210 c211 c212 c300 c301 c302 N s := by
  have _ := hc.h012; have _ := hc.h021; have _ := hc.h022; have _ := hc.h030
  have _ := hc.h031; have _ := hc.h032; have _ := hc.h102; have _ := hc.h111
  have _ := hc.h112; have _ := hc.h120; have _ := hc.h121; have _ := hc.h122
  have _ := hc.h201; have _ := hc.h202; have _ := hc.h210; have _ := hc.h211
  have _ := hc.h212; have _ := hc.h300; have _ := hc.h301; have _ := hc.h302
  have _ := hN.A; have _ := hN.W1; have _ := hN.B
  have _ := hs0'.trans hs0; have _ := hs1'.trans hs1
  unfold cubGen
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  calc _ ≤
      1 / 2 * c012 * (l * N.B) * (l * N.B) * s 1
    + 1 / 2 * c021 * (l * N.B) * (l * N.W1) * s 1
    + 1 / 2 * c022 * (l * N.B) * (l * N.B) * s 1 * s 1
    + 1 / 2 * c030 * (l * N.W1) * (l * N.W1) * s 1
    + 1 / 2 * c031 * (l * N.B) * (l * N.W1) * s 1 * s 1
    + 1 / 2 * c032 * (l * N.B) * (l * N.B) * s 1 * s 1 * s 1
    + 1 / 2 * c102 * (l * N.B) * (l * N.B) * s 0
    + 1 / 2 * c111 * (l * N.B) * (l * N.W1) * s 0
    + 1 / 2 * c112 * (l * N.B) * (l * N.B) * s 1 * s 0
    + 1 / 2 * c120 * (l * N.W1) * (l * N.W1) * s 0
    + 1 / 2 * c121 * (l * N.B) * (l * N.W1) * s 1 * s 0
    + 1 / 2 * c122 * (l * N.B) * (l * N.B) * s 1 * s 1 * s 0
    + 1 / 2 * c201 * (l * N.B) * (l * N.A) * s 0
    + 1 / 2 * c202 * (l * N.B) * (l * N.B) * s 0 * s 0
    + 1 / 2 * c210 * (l * N.W1) * (l * N.A) * s 0
    + 1 / 2 * c211 * (l * N.B) * (l * N.W1) * s 0 * s 0
    + 1 / 2 * c212 * (l * N.B) * (l * N.B) * s 1 * s 0 * s 0
    + 1 / 2 * c300 * (l * N.A) * (l * N.A) * s 0
    + 1 / 2 * c301 * (l * N.B) * (l * N.A) * s 0 * s 0
    + 1 / 2 * c302 * (l * N.B) * (l * N.B) * s 0 * s 0 * s 0 := by gcongr
    _ = _ := by ring

theorem cubE0_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    cubE0 e02C eiC (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * cubE0 e02C eiC N P R := by
  have hs := e02C_signs
  have hP' : (P.smul l).Nonneg := ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hr : ∀ r : Fin 6, ∀ j : Fin 3, (R.smul l).rs r j ≤ R.rs r j := fun r j =>
    mul_le_self_of_nonneg hl1 (hR.rs r j)
  have hr0 : ∀ r : Fin 6, ∀ j : Fin 3, 0 ≤ (R.smul l).rs r j := fun r j =>
    mul_nonneg hl0 (hR.rs r j)
  have t0 : cubReg0 e02C (N.smul l) ((R.smul l).rs 0) ≤ l ^ 2 * cubReg0 e02C N (R.rs 0) :=
    cubGen_smul hs.cf0 hl0 hN (hr0 0 0) (hr0 0 1) (hr 0 0) (hr 0 1)
  have t1 : cubReg1 e02C (N.smul l) ((R.smul l).rs 1) ≤ l ^ 2 * cubReg1 e02C N (R.rs 1) :=
    cubGen_smul hs.cf1 hl0 hN (hr0 1 0) (hr0 1 1) (hr 1 0) (hr 1 1)
  have t2 : cubReg2 e02C (N.smul l) ((R.smul l).rs 2) ≤ l ^ 2 * cubReg2 e02C N (R.rs 2) :=
    cubGen_smul hs.cf2 hl0 hN (hr0 2 0) (hr0 2 1) (hr 2 0) (hr 2 1)
  have t3 : cubReg3 e02C (N.smul l) ((R.smul l).rs 3) ≤ l ^ 2 * cubReg3 e02C N (R.rs 3) :=
    cubGen_smul hs.cf3 hl0 hN (hr0 3 0) (hr0 3 1) (hr 3 0) (hr 3 1)
  have t4 : cubReg4 e02C (N.smul l) ((R.smul l).rs 4) ≤ l ^ 2 * cubReg4 e02C N (R.rs 4) :=
    cubGen_smul hs.cf4 hl0 hN (hr0 4 0) (hr0 4 1) (hr 4 0) (hr 4 1)
  have t5 : cubReg5 e02C (N.smul l) ((R.smul l).rs 5) ≤ l ^ 2 * cubReg5 e02C N (R.rs 5) :=
    cubGen_smul hs.cf5 hl0 hN (hr0 5 0) (hr0 5 1) (hr 5 0) (hr 5 1)
  have t6 : cubReg6 e02C (N.smul l) (sFar eiC (P.smul l)) ≤ l ^ 2 * cubReg6 e02C N (sFar eiC P) :=
    cubGen_smul hs.cf6 hl0 hN (sFar_nonneg hP' 0) (sFar_nonneg hP' 1)
      (sFar_smul hl1 hP 0) (sFar_smul hl1 hP 1)
  unfold cubE0
  simp only [E02Sup.smul] at t0 t1 t2 t3 t4 t5 t6 ⊢
  linarith

theorem h8E0_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : N.Nonneg) (hP : P.Nonneg) :
    h8E0 e02C (N.smul l) (P.smul l) ≤ l ^ 2 * h8E0 e02C N P := by
  have hb1 := e02C_signsBase1; have hc := e02C_signsC3S
  have heq : h8E0 e02C (N.smul l) (P.smul l) = l ^ 3 * h8E0 e02C N P := by
    unfold h8E0; simp only [EINorms.smul, EISup.smul]; ring
  have hnn : 0 ≤ h8E0 e02C N P := by
    have _ := hb1.RW; have _ := hb1.IRW; have _ := hb1.IR
    have _ := hc.C3S_030; have _ := hc.C3S_120; have _ := hc.C3S_021; have _ := hc.C3S_111
    have _ := hc.C3S_012; have _ := hc.C3S_102; have _ := hc.C3S_201; have _ := hc.C3S_210; have _ := hc.C3S_300
    have _ := hN.V0; have _ := hN.V1; have _ := hP.sI1r; have _ := hP.S0s
    unfold h8E0; positivity
  rw [heq]
  exact pow3_mul_le_sq_mul hl1 hnn

theorem alinE0_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    alinE0 e02C (l * al) (N.smul l) ≤ l ^ 2 * alinE0 e02C al N := by
  have hb1 := e02C_signsBase1
  have heq : alinE0 e02C (l * al) (N.smul l) = l ^ 3 * alinE0 e02C al N := by
    unfold alinE0; simp only [EINorms.smul]; ring
  have hnn : 0 ≤ alinE0 e02C al N := by
    have _ := hb1.ALIN_sq; have _ := hb1.ALIN_AB; have _ := hb1.ALIN_W1B; have _ := hb1.ALIN_BB
    have _ := hN.A; have _ := hN.W1; have _ := hN.B
    unfold alinE0; positivity
  rw [heq]
  exact pow3_mul_le_sq_mul hl1 hnn

theorem modE0_smul (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    modE0 e02C (l * al) (N.smul l) ≤ l ^ 2 * modE0 e02C al N := by
  have heq : modE0 e02C (l * al) (N.smul l) = l ^ 3 * modE0 e02C al N := by
    unfold modE0; simp only [EINorms.smul]; ring
  have hnn : 0 ≤ modE0 e02C al N := by
    have _ := e02C_signsBase1.MODA; have _ := hN.A
    unfold modE0; positivity
  rw [heq]
  exact pow3_mul_le_sq_mul hl1 hnn

theorem stripE0_smul (l : ℝ) (N : EINorms) :
    stripE0 e02C eiC (N.smul l) = l ^ 2 * stripE0 e02C eiC N := by
  unfold stripE0; simp only [EINorms.smul]; ring

theorem qbE0_smul (hl1 : l ≤ 1) (hN : N.Nonneg) :
    qbE0 e02C eiC (N.smul l) ≤ l ^ 2 * qbE0 e02C eiC N := by
  have heq : qbE0 e02C eiC (N.smul l) = l ^ 3 * qbE0 e02C eiC N := by
    unfold qbE0 Qs; simp only [EINorms.smul]; ring
  have hnn : 0 ≤ qbE0 e02C eiC N := by
    have _ := e02C_signsBase1.b752; have _ := eiC_signsMod.QB; have _ := Qs_nonneg N; have _ := hN.A
    unfold qbE0; positivity
  rw [heq]
  exact pow3_mul_le_sq_mul hl1 hnn

theorem W1X_smul (l : ℝ) (N : EINorms) (P : EISup) :
    W1X e02C (N.smul l) (P.smul l) = l * W1X e02C N P := by
  unfold W1X; simp only [EINorms.smul, EISup.smul]; ring

theorem R0add_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    R0add e02C eiC (l * al) (N.smul l) (P.smul l) ≤ l ^ 2 * R0add e02C eiC al N P := by
  have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2; have hm := eiC_signsMod
  have hP' : (P.smul l).Nonneg := ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hBTs := BTs_smul hl0 hl1 hal hP
  have hABs := ABs_smul hl0 hl1 hal hP
  have hABx := ABx_smul hl0 hl1 hal hN hP
  have hBTx := BTx_smul hl0 hl1 hal hN hP
  have hAB := AB_smul hl0 hl1 hal hN hP
  have hQs := Qs_smul l N
  have hQs_le := Qs_smul_le hl0 hl1 N
  have hW1X := W1X_smul l N P
  have hW1X_nn := W1X_nonneg hN hP
  have hBTs_le0 : BTs eiC (l * al) (P.smul l) ≤ BTs eiC al P :=
    hBTs.trans (mul_le_self_of_nonneg hl1 (BTs_nonneg hal hP))
  have hABs_le0 : ABs eiC (l * al) (P.smul l) ≤ ABs eiC al P :=
    hABs.trans (mul_le_self_of_nonneg hl1 (ABs_nonneg hal hP))
  have hABx_le0 : ABx eiC (l * al) (N.smul l) (P.smul l) ≤ ABx eiC al N P :=
    hABx.trans (mul_le_self_of_nonneg hl1 (ABx_nonneg hal hN hP))
  have hBTx_le0 : BTx eiC (l * al) (N.smul l) (P.smul l) ≤ BTx eiC al N P :=
    hBTx.trans (mul_le_self_of_nonneg hl1 (BTx_nonneg hal hN hP))
  have hAB_le0 : AB eiC (l * al) (N.smul l) (P.smul l) ≤ AB eiC al N P :=
    hAB.trans (mul_le_self_of_nonneg hl1 (AB_nonneg hal hN hP))
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  have hl2_le : l ^ 2 ≤ l := sq_le_self_of_nonneg hl0 hl1
  have hA := hN.A; have hV0 := hN.V0; have hV1 := hN.V1
  have _ := hP.S0s; have _ := hP.Sall34
  have _ := hb1.N3P; have _ := hb1.M_STRIP_00; have _ := hb1.M_STRIP_01; have _ := hb1.M_STRIP_02
  have _ := hb1.M_STRIP_11; have _ := hb1.M_STRIP_12; have _ := hb1.M_STRIP_22
  have _ := hb1.IR; have _ := hb1.IRW; have _ := hb1.RW
  have _ := hb2.CD0; have _ := hb2.CD1; have _ := hb2.CA0; have _ := hb2.CB0
  have _ := hb2.CA1; have _ := hb2.CB1; have _ := hb2.GABN; have _ := hb2.LOOPC
  have _ := hb2.RA2; have _ := hb2.RB2; have _ := hb2.HOB; have _ := hb2.H12AB; have _ := hb2.H12B
  have _ := hm.QAB; have _ := hm.BETA1; have _ := hm.QB; have _ := Qs_nonneg N
  have _ := ABs_nonneg (mul_nonneg hl0 hal) hP'; have _ := ABs_nonneg hal hP
  have _ := BTs_nonneg (mul_nonneg hl0 hal) hP'; have _ := BTs_nonneg hal hP
  have hN' : (N.smul l).Nonneg := ⟨mul_nonneg hl0 hN.A, mul_nonneg hl0 hN.W1,
    mul_nonneg hl0 hN.B, mul_nonneg hl0 hN.W3, mul_nonneg hl0 hN.D4, mul_nonneg hl0 hN.V0,
    mul_nonneg hl0 hN.V1, mul_nonneg hl0 hN.V2, mul_nonneg hl0 hN.V3, mul_nonneg hl0 hN.V4⟩
  have _ := ABx_nonneg (mul_nonneg hl0 hal) hN' hP'
  have _ := ABx_nonneg hal hN hP
  have _ := BTx_nonneg hal hN hP
  have _ := AB_nonneg hal hN hP
  unfold R0add
  have hNA : l * N.A ≤ N.A := mul_le_self_of_nonneg hl1 hA
  have hTerm1 : e02C.N3P * BTs eiC (l * al) (P.smul l) * (l * N.A)
      ≤ l ^ 2 * (e02C.N3P * BTs eiC al P * N.A) := by
    calc e02C.N3P * BTs eiC (l * al) (P.smul l) * (l * N.A)
        ≤ e02C.N3P * (l * BTs eiC al P) * (l * N.A) := by gcongr
      _ = l ^ 2 * (e02C.N3P * BTs eiC al P * N.A) := by ring
  have hTerm6 : ABx eiC (l * al) (N.smul l) (P.smul l) * (l * al) ^ 2 * (e02C.RA2 + e02C.RB2) * (l * N.A)
      ≤ l ^ 2 * (ABx eiC al N P * al ^ 2 * (e02C.RA2 + e02C.RB2) * N.A) := by
    calc ABx eiC (l * al) (N.smul l) (P.smul l) * (l * al) ^ 2 * (e02C.RA2 + e02C.RB2) * (l * N.A)
        ≤ ABx eiC al N P * (l * al) ^ 2 * (e02C.RA2 + e02C.RB2) * N.A := by gcongr
      _ = l ^ 2 * (ABx eiC al N P * al ^ 2 * (e02C.RA2 + e02C.RB2) * N.A) := by ring
  let rhsRest : ℝ :=
    al * (e02C.M_STRIP_00 * e02C.IR * P.S0s ^ 2
      + (e02C.M_STRIP_01 * N.V0 + e02C.M_STRIP_02 * N.V1) * e02C.IRW * P.S0s
      + e02C.RW * (e02C.M_STRIP_11 * N.V0 ^ 2 + e02C.M_STRIP_12 * (N.V0 * N.V1)
        + e02C.M_STRIP_22 * N.V1 ^ 2))
    + P.Sall34 * (e02C.CD1 * N.A * W1X e02C N P + e02C.CD0 * N.A ^ 2)
    + AB eiC al N P *
        ((1 + e02C.CA0 + e02C.CB0) * N.A ^ 2 + (e02C.CA1 + e02C.CB1) * N.A * W1X e02C N P)
    + al * (e02C.GABN + e02C.LOOPC) * (eiC.QAB * Qs N + ABs eiC al P) * N.A
    + al * e02C.HOB * (eiC.BETA1 * al * N.A + eiC.QB * Qs N + BTs eiC al P) * N.A
    + al * (e02C.H12AB * ABx eiC al N P + e02C.H12B * BTx eiC al N P) * N.A
  have hRest :
      (l * al) * (e02C.M_STRIP_00 * e02C.IR * (l * P.S0s) ^ 2
        + (e02C.M_STRIP_01 * (l * N.V0) + e02C.M_STRIP_02 * (l * N.V1)) * e02C.IRW * (l * P.S0s)
        + e02C.RW * (e02C.M_STRIP_11 * (l * N.V0) ^ 2 + e02C.M_STRIP_12 * ((l * N.V0) * (l * N.V1))
          + e02C.M_STRIP_22 * (l * N.V1) ^ 2))
      + (l * P.Sall34) * (e02C.CD1 * (l * N.A) * (l * W1X e02C N P) + e02C.CD0 * (l * N.A) ^ 2)
      + AB eiC (l * al) (N.smul l) (P.smul l) *
          ((1 + e02C.CA0 + e02C.CB0) * (l * N.A) ^ 2 + (e02C.CA1 + e02C.CB1) * (l * N.A) * (l * W1X e02C N P))
      + (l * al) * (e02C.GABN + e02C.LOOPC) * (eiC.QAB * (l ^ 2 * Qs N) + ABs eiC (l * al) (P.smul l)) * (l * N.A)
      + (l * al) * e02C.HOB * (eiC.BETA1 * (l * al) * (l * N.A) + eiC.QB * (l ^ 2 * Qs N) + BTs eiC (l * al) (P.smul l)) * (l * N.A)
      + (l * al) * (e02C.H12AB * ABx eiC (l * al) (N.smul l) (P.smul l)
        + e02C.H12B * BTx eiC (l * al) (N.smul l) (P.smul l)) * (l * N.A)
    ≤ l ^ 2 * rhsRest := by
    have hqsq : l ^ 2 * Qs N ≤ Qs N := by
      have : l ^ 2 ≤ 1 := by nlinarith only [hl0, hl1]
      exact mul_le_of_le_one_left (Qs_nonneg N) this
    have hSall : l * P.Sall34 ≤ P.Sall34 := mul_le_self_of_nonneg hl1 hP.Sall34
    have hbet_le : eiC.BETA1 * (l * al) * (l * N.A) ≤ eiC.BETA1 * al * N.A := by gcongr
    calc _ ≤ al * (e02C.M_STRIP_00 * e02C.IR * (l * P.S0s) ^ 2
            + (e02C.M_STRIP_01 * (l * N.V0) + e02C.M_STRIP_02 * (l * N.V1)) * e02C.IRW * (l * P.S0s)
            + e02C.RW * (e02C.M_STRIP_11 * (l * N.V0) ^ 2 + e02C.M_STRIP_12 * ((l * N.V0) * (l * N.V1))
              + e02C.M_STRIP_22 * (l * N.V1) ^ 2))
          + P.Sall34 * (e02C.CD1 * (l * N.A) * (l * W1X e02C N P) + e02C.CD0 * (l * N.A) ^ 2)
          + AB eiC al N P *
              ((1 + e02C.CA0 + e02C.CB0) * (l * N.A) ^ 2 + (e02C.CA1 + e02C.CB1) * (l * N.A) * (l * W1X e02C N P))
          + (l * al) * (e02C.GABN + e02C.LOOPC) * (eiC.QAB * Qs N + ABs eiC al P) * (l * N.A)
          + (l * al) * e02C.HOB * (eiC.BETA1 * al * N.A + eiC.QB * Qs N + BTs eiC al P) * (l * N.A)
          + (l * al) * (e02C.H12AB * ABx eiC al N P + e02C.H12B * BTx eiC al N P) * (l * N.A) := by gcongr
      _ = l ^ 2 * rhsRest := by simp only [rhsRest]; ring
  rw [hW1X, hQs]
  simp only [EINorms.smul_A, EINorms.smul_V0, EINorms.smul_V1, EISup.smul_S0s, EISup.smul_Sall34]
  calc _ ≤ l ^ 2 * (e02C.N3P * BTs eiC al P * N.A)
        + l ^ 2 * (ABx eiC al N P * al ^ 2 * (e02C.RA2 + e02C.RB2) * N.A)
        + l ^ 2 * rhsRest := by linarith only [hTerm1, hTerm6, hRest]
    _ = l ^ 2 * R0add e02C eiC al N P := by simp only [rhsRest]; unfold R0add; ring

theorem R0p_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    R0p e02C eiC (l * al) (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * R0p e02C eiC al N P R := by
  have ha := alinE0_smul hl0 hl1 hal hN
  have hm := modE0_smul hl1 hal hN
  have hc := cubE0_smul hl0 hl1 hN hP hR
  have hh := h8E0_smul hl0 hl1 hN hP
  have hs := stripE0_smul l N
  have hq := qbE0_smul hl1 hN
  have hr := R0add_smul hl0 hl1 hal hN hP
  unfold R0p
  linarith

theorem forcE0_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    forcE0 e02C eiC (l * al) (N.smul l) ≤ l ^ 2 * forcE0 e02C eiC al N := by
  have hFn := Fn_smul hl0 hl1 hal
  have _ := e02C_signsBase1.f572
  have _ := Fn_nonneg (mul_nonneg hl0 hal)
  have _ := hN.A
  unfold forcE0
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  calc e02C.f572 * Fn eiC (l * al) * (l * N.A)
      ≤ e02C.f572 * (l * Fn eiC al) * (l * N.A) := by gcongr
    _ = l ^ 2 * (e02C.f572 * Fn eiC al * N.A) := by ring

theorem Dq_smul (l : ℝ) (N : EINorms) : Dq e02C (N.smul l) = l * Dq e02C N := by
  unfold Dq; simp only [EINorms.smul]; ring

theorem supw2f_smul (hl1 : l ≤ 1) (hP : P.Nonneg) (hR : R.Nonneg) :
    supw2f eiC (P.smul l) (R.smul l) ≤ supw2f eiC P R := by
  unfold supw2f
  simp only [EISup.smul, E02Sup.smul]
  refine max_le_max (max_le_max (max_le_max ?_ ?_) (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ ?_)))
    (max_le_max ?_ le_rfl)
  · exact mul_le_self_of_nonneg hl1 (hR.rs 0 2)
  · exact mul_le_self_of_nonneg hl1 (hR.rs 1 2)
  · exact mul_le_self_of_nonneg hl1 (hR.rs 2 2)
  · exact mul_le_self_of_nonneg hl1 (hR.rs 3 2)
  · exact mul_le_self_of_nonneg hl1 (hR.rs 4 2)
  · exact mul_le_self_of_nonneg hl1 (hR.rs 5 2)
  · exact mul_le_self_of_nonneg hl1 hP.sI2r

theorem wstrip_smul (l : ℝ) (P : EISup) : wstrip (P.smul l) = l * wstrip P := by
  unfold wstrip; simp only [EISup.smul]; ring

theorem ND_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    ND e02C eiC (N.smul l) (P.smul l) (R.smul l) ≤ l * ND e02C eiC N P R := by
  have hb2 := e02C_signsBase2
  have hP' : (P.smul l).Nonneg := ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hsup := supw2f_smul (R := R) hl1 hP hR
  have hsup0 : 0 ≤ supw2f eiC (P.smul l) (R.smul l) := supw2f_nonneg hP'
  have hsup2 : supw2f eiC (P.smul l) (R.smul l) ^ 2 ≤ supw2f eiC P R ^ 2 :=
    pow_le_pow_left₀ hsup0 hsup 2
  have hw2_le : l * R.w2tip ≤ R.w2tip := mul_le_self_of_nonneg hl1 hR.w2tip
  have hw2_sq : (l * R.w2tip) ^ 2 ≤ R.w2tip ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hl0 hR.w2tip) hw2_le 2
  have _ := hN.A; have _ := hN.W1; have _ := hN.B; have _ := hN.W3; have _ := hN.D4
  have _ := hR.w2tip; have _ := supw2f_nonneg (R := R) hP
  have _ := hb2.ND1; have _ := hb2.ND2; have _ := hb2.ND3; have _ := hb2.ND4
  have _ := hb2.ND5; have _ := hb2.ND6; have _ := hb2.ND7; have _ := hb2.ND8
  have _ := hb2.NF1; have _ := hb2.NF2; have _ := hb2.NF3; have _ := hb2.NF4
  have _ := hb2.NF5; have _ := hb2.NF6; have _ := hb2.NF7
  unfold ND
  simp only [EINorms.smul, E02Sup.smul_w2tip]
  calc _ ≤
      e02C.ND1 * (l * N.D4) + e02C.ND2 * (l * N.W3) + e02C.ND3 * (l * N.B) + e02C.ND4 * (l * N.A)
      + e02C.ND5 * (l * N.W1) + e02C.ND6 * R.w2tip * (l * N.B) + e02C.ND7 * R.w2tip * (l * N.W3)
      + e02C.ND8 * R.w2tip ^ 2 * (l * N.B) + e02C.NF1 * (l * N.D4) + e02C.NF2 * (l * N.W3)
      + e02C.NF3 * (l * N.B) + e02C.NF4 * supw2f eiC P R * (l * N.B)
      + e02C.NF5 * supw2f eiC P R * (l * N.W3) + e02C.NF6 * supw2f eiC P R ^ 2 * (l * N.B)
      + e02C.NF7 * (l * N.A) + e02C.NF7 * (l * N.W1) := by gcongr
    _ = l * ND e02C eiC N P R := by unfold ND; ring

theorem ND_nonneg (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) : 0 ≤ ND e02C eiC N P R := by
  have hb2 := e02C_signsBase2
  have _ := hN.A; have _ := hN.W1; have _ := hN.B; have _ := hN.W3; have _ := hN.D4
  have _ := hR.w2tip; have _ := supw2f_nonneg (R := R) hP
  have _ := hb2.ND1; have _ := hb2.ND2; have _ := hb2.ND3; have _ := hb2.ND4
  have _ := hb2.ND5; have _ := hb2.ND6; have _ := hb2.ND7; have _ := hb2.ND8
  have _ := hb2.NF1; have _ := hb2.NF2; have _ := hb2.NF3; have _ := hb2.NF4
  have _ := hb2.NF5; have _ := hb2.NF6; have _ := hb2.NF7
  unfold ND; positivity

theorem wprt_smul (l : ℝ) (N : EINorms) (P : EISup) :
    wprt e02C (N.smul l) (P.smul l) = l * wprt e02C N P := by
  unfold wprt; simp only [EINorms.smul, EISup.smul]; ring

theorem u0pr_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    u0pr e02C (l * al) ≤ l * u0pr e02C al := by
  have hb2 := e02C_signsBase2
  have _ := hb2.GABN; have _ := hb2.RA2; have _ := hb2.RB2
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  unfold u0pr
  calc (l * al) * (e02C.GABN + (l * al) * (e02C.RA2 + e02C.RB2))
      ≤ (l * al) * (e02C.GABN + al * (e02C.RA2 + e02C.RB2)) := by gcongr
    _ = l * (al * (e02C.GABN + al * (e02C.RA2 + e02C.RB2))) := by ring

theorem E2add_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    E2add e02C eiC (l * al) (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * E2add e02C eiC al N P R := by
  have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2; have hm := eiC_signsMod
  have hP' : (P.smul l).Nonneg := ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r,
    mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r, mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16,
    mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2, mul_nonneg hl0 hP.Sall34⟩
  have hN' : (N.smul l).Nonneg := ⟨mul_nonneg hl0 hN.A, mul_nonneg hl0 hN.W1,
    mul_nonneg hl0 hN.B, mul_nonneg hl0 hN.W3, mul_nonneg hl0 hN.D4, mul_nonneg hl0 hN.V0,
    mul_nonneg hl0 hN.V1, mul_nonneg hl0 hN.V2, mul_nonneg hl0 hN.V3, mul_nonneg hl0 hN.V4⟩
  have hDq := Dq_smul l N
  have hDqnn := Dq_nonneg hN
  have hABs := ABs_smul hl0 hl1 hal hP
  have hBTx := BTx_smul hl0 hl1 hal hN hP
  have hABx := ABx_smul hl0 hl1 hal hN hP
  have hABc := ABc_smul hl0 hl1 hal
  have hQs_le := Qs_smul_le hl0 hl1 N
  have hsup := supw2f_smul (R := R) hl1 hP hR
  have hwstrip := wstrip_smul l P
  have hwprt := wprt_smul l N P
  have hu0pr := u0pr_smul hl0 hl1 hal
  have hABx_le0 : ABx eiC (l * al) (N.smul l) (P.smul l) ≤ ABx eiC al N P :=
    hABx.trans (mul_le_self_of_nonneg hl1 (ABx_nonneg hal hN hP))
  have hABc_le0 : ABc eiC (l * al) ≤ ABc eiC al :=
    hABc.trans (mul_le_self_of_nonneg hl1 (ABc_nonneg hal))
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  have hsup0 : 0 ≤ supw2f eiC (P.smul l) (R.smul l) := supw2f_nonneg hP'
  have hsup2 : supw2f eiC (P.smul l) (R.smul l) ^ 2 ≤ supw2f eiC P R ^ 2 :=
    pow_le_pow_left₀ hsup0 hsup 2
  have _ := hN.A; have _ := hN.V0; have _ := hN.V1; have _ := hN.V2; have _ := hN.V3
  have _ := hb1.NF12; have _ := hb1.N3E2
  have _ := hb2.DAB; have _ := hb2.NH2R; have _ := hb2.SRW
  have _ := hb2.NF1; have _ := hb2.NF2; have _ := hb2.NF3; have _ := hb2.NF4
  have _ := hb2.NF5; have _ := hb2.NF6; have _ := hb2.NF7
  have _ := hm.CAB0_dlead; have _ := hm.MAB; have _ := hm.QAB
  have _ := Qs_nonneg N; have _ := Qs_nonneg (N.smul l)
  have _ := ABs_nonneg (mul_nonneg hl0 hal) hP'; have _ := ABs_nonneg hal hP
  have _ := BTx_nonneg (mul_nonneg hl0 hal) hN' hP'; have _ := BTx_nonneg hal hN hP
  have _ := ABx_nonneg (mul_nonneg hl0 hal) hN' hP'; have _ := ABx_nonneg hal hN hP
  have _ := ABc_nonneg (mul_nonneg hl0 hal); have _ := ABc_nonneg hal
  have _ := u0pr_nonneg (mul_nonneg hl0 hal); have _ := u0pr_nonneg hal
  have _ := wprt_nonneg hN hP; have _ := wstrip_nonneg hP
  have _ := supw2f_nonneg (R := R) hP
  unfold E2add
  rw [hDq, hwstrip, hwprt]
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  calc _ ≤
      ((((e02C.DAB + eiC.CAB0_dlead + eiC.MAB * al) * (l * N.A) + eiC.QAB * (l * Qs N) + l * ABs eiC al P) * e02C.NF12
        + (l * BTx eiC al N P) * (e02C.N3E2 + 2 * al * e02C.NH2R) + ABx eiC al N P * (l * u0pr e02C al + l * wprt e02C N P)
        + ABc eiC al * (l * wprt e02C N P)
        + e02C.SRW * (e02C.NF1 * (l * N.V3) + e02C.NF2 * (l * N.V2) + e02C.NF3 * (l * N.V1)
          + e02C.NF7 * (l * N.V0 + l * wstrip P)
          + supw2f eiC P R * (e02C.NF4 * (l * N.V1) + e02C.NF5 * (l * N.V2))
          + e02C.NF6 * supw2f eiC P R ^ 2 * (l * N.V1))) * (l * Dq e02C N)) := by gcongr
    _ = l ^ 2 * E2add e02C eiC al N P R := by unfold E2add; ring

theorem R2p_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    R2p e02C eiC (l * al) (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * R2p e02C eiC al N P R := by
  have hb1 := e02C_signsBase1
  have hDq := Dq_smul l N
  have hDqnn := Dq_nonneg hN
  have hwstrip := wstrip_smul l P
  have hND := ND_smul hl0 hl1 hN hP hR
  have hE2add := E2add_smul hl0 hl1 hal hN hP hR
  have _ := hb1.DS0; have _ := hb1.DS1; have _ := hb1.DS2; have _ := hb1.DS3
  have _ := hb1.R143; have _ := hb1.R163; have _ := hb1.R107; have _ := hb1.MODE2
  have _ := hN.A; have _ := hN.W1; have _ := hN.B; have _ := hN.V0; have _ := hN.V1; have _ := hN.V2
  have _ := wstrip_nonneg hP
  have hND_sm : ND e02C eiC (N.smul l) (P.smul l) (R.smul l) * (l * Dq e02C N)
      ≤ l ^ 2 * (ND e02C eiC N P R * Dq e02C N) :=
    mul_deg11 hl0 (ND_nonneg hN hP hR) (mul_nonneg hl0 hDqnn) hND le_rfl
  let rhsRest : ℝ :=
    (e02C.DS0 * N.V2 + e02C.DS1 * N.V1 + e02C.DS2 * N.V0 + e02C.DS3 * wstrip P) * Dq e02C N
    + e02C.R143 * N.B ^ 2 + e02C.R163 * (N.W1 * N.B) + e02C.R107 * (N.A * N.B) + e02C.MODE2 * N.A ^ 2
  have hRest :
      (e02C.DS0 * (l * N.V2) + e02C.DS1 * (l * N.V1) + e02C.DS2 * (l * N.V0) + e02C.DS3 * (l * wstrip P)) * (l * Dq e02C N)
      + e02C.R143 * (l * N.B) ^ 2 + e02C.R163 * ((l * N.W1) * (l * N.B))
      + e02C.R107 * ((l * N.A) * (l * N.B)) + e02C.MODE2 * (l * N.A) ^ 2
      = l ^ 2 * rhsRest := by simp only [rhsRest]; ring
  unfold R2p
  rw [hDq, hwstrip]
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  calc _ ≤ l ^ 2 * rhsRest + l ^ 2 * (ND e02C eiC N P R * Dq e02C N)
        + l ^ 2 * E2add e02C eiC al N P R := by linarith
    _ = l ^ 2 * R2p e02C eiC al N P R := by simp only [rhsRest]; unfold R2p; ring

theorem FE2_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) :
    FE2 e02C eiC (l * al) ≤ FE2 e02C eiC al := by
  have hm := eiC_signsMod; have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2
  have hal_le : l * al ≤ al := mul_le_self_of_nonneg hl1 hal
  have _ := hm.BETAF; have _ := hm.PHIAB; have _ := hb1.N3E2; have _ := hb1.NF12
  have _ := hb2.NH2R; have _ := hb2.GABN; have _ := hb2.RA2; have _ := hb2.RB2
  unfold FE2
  gcongr

theorem forcE2_smul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    forcE2 e02C eiC (l * al) (N.smul l) ≤ l ^ 2 * forcE2 e02C eiC al N := by
  have hFE2 := FE2_smul hl0 hl1 hal
  have hFn := Fn_smul hl0 hl1 hal
  have hDq := Dq_smul l N
  have _ := FE2_nonneg (mul_nonneg hl0 hal)
  have _ := FE2_nonneg hal
  have _ := Fn_nonneg (mul_nonneg hl0 hal)
  have _ := Fn_nonneg hal
  have _ := Dq_nonneg hN
  unfold forcE2
  rw [hDq]
  calc FE2 e02C eiC (l * al) * Fn eiC (l * al) * (l * Dq e02C N)
      ≤ FE2 e02C eiC al * (l * Fn eiC al) * (l * Dq e02C N) := by gcongr
    _ = l ^ 2 * (FE2 e02C eiC al * Fn eiC al * Dq e02C N) := by ring

end E02SSmul

/-! ### Nonnegativity of full `totS` blocks (reused in `TotSMono.lean`) -/

section FullNonneg

variable {al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}

theorem I0_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ I0 eiC al N P := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hir := eiC_signsIR; have hza := eiC_signsZA
  have _ := hN.A; have _ := hN.W1; have _ := hN.B; have _ := hN.W3; have _ := hN.D4
  have _ := hN.V0; have _ := hN.V1; have _ := hN.V2
  have _ := hP.sw16; have _ := hP.S2r
  have _ := hb.AF; have _ := hb.BF; have _ := cbar_nonneg; have _ := C1_nonneg hP
  have _ := hb.two_PSI1; have _ := hb.PSI1; have _ := hb.PSI2
  have _ := RQ_nonneg hN hP; have _ := hb.KAP_Z1; have _ := sZ_nonneg hP
  have _ := hm.hA0; have _ := hm.HA0; have _ := hb.KAP_IR; have _ := hb.RWR
  have _ := C0W_nonneg hN hP; have _ := AB_nonneg hal hN hP
  have _ := hb.T0; have _ := hb.TC0; have _ := hm.QUF
  have _ := ABx_nonneg hal hN hP; have _ := hb.NAB; have _ := BTx_nonneg hal hN hP
  have _ := np3_nonneg hal; have _ := hb.NP12; have _ := EAt_nonneg hN hP
  have _ := hir.IR_d010; have _ := hir.IR_d100; have _ := hir.IR_A1; have _ := hir.IR_A0
  have _ := hir.IR_d200; have _ := hir.IR_d110; have _ := hir.IR_d300
  have _ : 0 ≤ max eiC.ZA_d010 eiC.ZB_d010 := le_max_of_le_left hza.ZA_d010
  have _ : 0 ≤ max eiC.ZA_d100 eiC.ZB_d100 := le_max_of_le_left hza.ZA_d100
  have _ : 0 ≤ max eiC.ZA_A1 eiC.ZB_A1 := le_max_of_le_left hza.ZA_A1
  have _ : 0 ≤ max eiC.ZA_d200 eiC.ZB_d200 := le_max_of_le_left hza.ZA_d200
  have _ : 0 ≤ max eiC.ZA_d110 eiC.ZB_d110 := le_max_of_le_left hza.ZA_d110
  have _ : 0 ≤ max eiC.ZA_d300 eiC.ZB_d300 := le_max_of_le_left hza.ZA_d300
  have _ : 0 ≤ max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ0)
  have _ : 0 ≤ max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ1)
  unfold I0; positivity

theorem I2_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) : 0 ≤ I2 eiC al N P := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hza := eiC_signsZA
  have _ := hN.W1; have _ := hN.B; have _ := hN.W3; have _ := hN.D4
  have _ := hN.V0; have _ := hN.V1; have _ := hN.V2; have _ := hN.V3; have _ := hN.V4
  have _ := hb.E1; have _ := hb.E0; have _ := hb.CF0; have _ := hb.CF1; have _ := hb.CF2; have _ := hb.CF3
  have _ := DV_nonneg hN; have _ := cbar_nonneg; have _ := C1_nonneg hP
  have _ := RQ_nonneg hN hP; have _ := SigmaZ_nonneg hN hP; have _ := hb.RWR
  have _ := R5_nonneg hN hP; have _ := C0W_nonneg hN hP; have _ := AB_nonneg hal hN hP
  have _ := hb.T2; have _ := hb.Q2B; have _ := hb.PSI1; have _ := hb.TC2; have _ := hm.QUF
  have _ := ABx_nonneg hal hN hP; have _ := hb.NAB; have _ := BTx_nonneg hal hN hP
  have _ := np3_nonneg hal; have _ := hb.NP12; have _ := EAt_nonneg hN hP
  have _ : 0 ≤ max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ0)
  have _ : 0 ≤ max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ1)
  unfold I2; positivity

theorem L0_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) : 0 ≤ L0 eiC al N := by
  have hb := eiC_signsBase
  have _ := FnW_nonneg hal; have _ := ABc_nonneg hal; have _ := BTc_nonneg hal
  have _ := np3_nonneg hal; have _ := hN.V0; have _ := hN.V1
  have _ := hb.KAP; have _ := hb.NAB; have _ := hb.NP12
  unfold L0; positivity

theorem L2_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) : 0 ≤ L2 eiC al N := by
  have hb := eiC_signsBase
  have _ := FnWd_nonneg hal; have _ := ABc_nonneg hal; have _ := BTc_nonneg hal
  have _ := np3_nonneg hal; have _ := DV_nonneg hN; have _ := hb.NAB; have _ := hb.NP12
  unfold L2; positivity

theorem forcE0_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) : 0 ≤ forcE0 e02C eiC al N :=
  mul_nonneg (mul_nonneg e02C_signsBase1.f572 (Fn_nonneg hal)) hN.A

theorem forcE2_nonneg (hal : 0 ≤ al) (hN : N.Nonneg) : 0 ≤ forcE2 e02C eiC al N :=
  mul_nonneg (mul_nonneg (FE2_nonneg hal) (Fn_nonneg hal)) (Dq_nonneg hN)

end FullNonneg

/-! ### `totS` scaling and `totS_jointScaling` -/

theorem totS_H_smul {l al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    totS_H (l * al) (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * totS_H al N P R := by
  have hR0 := R0p_smul hl0 hl1 hal hN hP hR
  have hR2 := R2p_smul hl0 hl1 hal hN hP hR
  have hI0 := I0_smul hl0 hl1 hal hN hP
  have hI2 := I2_smul hl0 hl1 hal hN hP
  have _ := epsQ_nonneg; have _ := muQ_nonneg; have _ := epsIQ_nonneg
  unfold totS_H
  calc R0p e02C eiC (l * al) (N.smul l) (P.smul l) (R.smul l)
        + (epsQ : ℝ) * R2p e02C eiC (l * al) (N.smul l) (P.smul l) (R.smul l)
        + (muQ : ℝ) * (I0 eiC (l * al) (N.smul l) (P.smul l)
          + (epsIQ : ℝ) * I2 eiC (l * al) (N.smul l) (P.smul l))
      ≤ l ^ 2 * R0p e02C eiC al N P R + (epsQ : ℝ) * (l ^ 2 * R2p e02C eiC al N P R)
        + (muQ : ℝ) * (l ^ 2 * I0 eiC al N P + (epsIQ : ℝ) * (l ^ 2 * I2 eiC al N P)) := by gcongr
    _ = l ^ 2 * (R0p e02C eiC al N P R + (epsQ : ℝ) * R2p e02C eiC al N P R
        + (muQ : ℝ) * (I0 eiC al N P + (epsIQ : ℝ) * I2 eiC al N P)) := by ring

theorem totS_L_smul {l al : ℝ} {N : EINorms}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    totS_L (l * al) (N.smul l) ≤ l ^ 2 * totS_L al N := by
  have hf0 := forcE0_smul hl0 hl1 hal hN
  have hf2 := forcE2_smul hl0 hl1 hal hN
  have hL0 := L0_smul hl0 hl1 hal hN
  have hL2 := L2_smul hl0 hl1 hal hN
  have _ := epsQ_nonneg; have _ := muQ_nonneg; have _ := epsIQ_nonneg
  unfold totS_L
  calc forcE0 e02C eiC (l * al) (N.smul l) + (epsQ : ℝ) * forcE2 e02C eiC (l * al) (N.smul l)
        + (muQ : ℝ) * (L0 eiC (l * al) (N.smul l) + (epsIQ : ℝ) * L2 eiC (l * al) (N.smul l))
      ≤ l ^ 2 * forcE0 e02C eiC al N + (epsQ : ℝ) * (l ^ 2 * forcE2 e02C eiC al N)
        + (muQ : ℝ) * (l ^ 2 * L0 eiC al N + (epsIQ : ℝ) * (l ^ 2 * L2 eiC al N)) := by gcongr
    _ = l ^ 2 * (forcE0 e02C eiC al N + (epsQ : ℝ) * forcE2 e02C eiC al N
        + (muQ : ℝ) * (L0 eiC al N + (epsIQ : ℝ) * L2 eiC al N)) := by ring

theorem totS_NEG_smul (l : ℝ) (N : EINorms) :
    totS_NEG (N.smul l) = l ^ 2 * totS_NEG N := by
  unfold totS_NEG neg0 neg2
  simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B, EINorms.smul_W3, EINorms.smul_D4,
    EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3, EINorms.smul_V4]
  ring

theorem totSOf_smul {l al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    totSOf (l * al) (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * totSOf al N P R := by
  have hH := totS_H_smul hl0 hl1 hal hN hP hR
  have hL := totS_L_smul hl0 hl1 hal hN
  have hNEG := totS_NEG_smul l N
  unfold totSOf
  linarith

/-- **`JointScaling totS`** (`Cells/Statement.lean:60`): for `0 < l ≤ 1`, `0 ≤ a`, and `x.Nonneg`,
`totS (l * a) (x.smul l) ≤ l ^ 2 * totS a x`. -/
theorem totS_jointScaling : JointScaling totS := by
  intro l a x hl0 hl1 ha hx
  have hN := normsOfVState_nonneg hx
  have hP := supsV_nonneg hN
  have hR := ssetSup_nonneg (normsOfVState x)
  change totSOf (l * a) (normsOfVState (x.smul l)) (supsV eiC (normsOfVState (x.smul l)))
      (ssetSup e02C eiC (normsOfVState (x.smul l)))
    ≤ l ^ 2 * totSOf a (normsOfVState x) (supsV eiC (normsOfVState x))
      (ssetSup e02C eiC (normsOfVState x))
  rw [normsOfVState_smul hl0.le, supsV_smul hl0.le, ssetSup_smul hl0.le]
  exact totSOf_smul hl0.le hl1 ha hN hP hR

/-- info: 'CWFlow.Hairclip.Cells.totS_jointScaling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms totS_jointScaling

end CWFlow.Hairclip.Cells

