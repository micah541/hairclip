/-- cubic form, region `0<x<=1` (20 monomials; `s0 j` = the region sup of `|w^{(j)}|`). -/
def cubReg0 (s0 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF0_012 * N.B * N.B * s0 1
  + 1 / 2 * C.CF0_021 * N.B * N.W1 * s0 1
  + 1 / 2 * C.CF0_022 * N.B * N.B * s0 1 * s0 1
  + 1 / 2 * C.CF0_030 * N.W1 * N.W1 * s0 1
  + 1 / 2 * C.CF0_031 * N.B * N.W1 * s0 1 * s0 1
  + 1 / 2 * C.CF0_032 * N.B * N.B * s0 1 * s0 1 * s0 1
  + 1 / 2 * C.CF0_102 * N.B * N.B * s0 0
  + 1 / 2 * C.CF0_111 * N.B * N.W1 * s0 0
  + 1 / 2 * C.CF0_112 * N.B * N.B * s0 1 * s0 0
  + 1 / 2 * C.CF0_120 * N.W1 * N.W1 * s0 0
  + 1 / 2 * C.CF0_121 * N.B * N.W1 * s0 1 * s0 0
  + 1 / 2 * C.CF0_122 * N.B * N.B * s0 1 * s0 1 * s0 0
  + 1 / 2 * C.CF0_201 * N.B * N.A * s0 0
  + 1 / 2 * C.CF0_202 * N.B * N.B * s0 0 * s0 0
  + 1 / 2 * C.CF0_210 * N.W1 * N.A * s0 0
  + 1 / 2 * C.CF0_211 * N.B * N.W1 * s0 0 * s0 0
  + 1 / 2 * C.CF0_212 * N.B * N.B * s0 1 * s0 0 * s0 0
  + 1 / 2 * C.CF0_300 * N.A * N.A * s0 0
  + 1 / 2 * C.CF0_301 * N.B * N.A * s0 0 * s0 0
  + 1 / 2 * C.CF0_302 * N.B * N.B * s0 0 * s0 0 * s0 0

/-- cubic form, region `1<x<=2` (20 monomials; `s1 j` = the region sup of `|w^{(j)}|`). -/
def cubReg1 (s1 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF1_012 * N.B * N.B * s1 1
  + 1 / 2 * C.CF1_021 * N.B * N.W1 * s1 1
  + 1 / 2 * C.CF1_022 * N.B * N.B * s1 1 * s1 1
  + 1 / 2 * C.CF1_030 * N.W1 * N.W1 * s1 1
  + 1 / 2 * C.CF1_031 * N.B * N.W1 * s1 1 * s1 1
  + 1 / 2 * C.CF1_032 * N.B * N.B * s1 1 * s1 1 * s1 1
  + 1 / 2 * C.CF1_102 * N.B * N.B * s1 0
  + 1 / 2 * C.CF1_111 * N.B * N.W1 * s1 0
  + 1 / 2 * C.CF1_112 * N.B * N.B * s1 1 * s1 0
  + 1 / 2 * C.CF1_120 * N.W1 * N.W1 * s1 0
  + 1 / 2 * C.CF1_121 * N.B * N.W1 * s1 1 * s1 0
  + 1 / 2 * C.CF1_122 * N.B * N.B * s1 1 * s1 1 * s1 0
  + 1 / 2 * C.CF1_201 * N.B * N.A * s1 0
  + 1 / 2 * C.CF1_202 * N.B * N.B * s1 0 * s1 0
  + 1 / 2 * C.CF1_210 * N.W1 * N.A * s1 0
  + 1 / 2 * C.CF1_211 * N.B * N.W1 * s1 0 * s1 0
  + 1 / 2 * C.CF1_212 * N.B * N.B * s1 1 * s1 0 * s1 0
  + 1 / 2 * C.CF1_300 * N.A * N.A * s1 0
  + 1 / 2 * C.CF1_301 * N.B * N.A * s1 0 * s1 0
  + 1 / 2 * C.CF1_302 * N.B * N.B * s1 0 * s1 0 * s1 0

/-- cubic form, region `2<x<=4` (20 monomials; `s2 j` = the region sup of `|w^{(j)}|`). -/
def cubReg2 (s2 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF2_012 * N.B * N.B * s2 1
  + 1 / 2 * C.CF2_021 * N.B * N.W1 * s2 1
  + 1 / 2 * C.CF2_022 * N.B * N.B * s2 1 * s2 1
  + 1 / 2 * C.CF2_030 * N.W1 * N.W1 * s2 1
  + 1 / 2 * C.CF2_031 * N.B * N.W1 * s2 1 * s2 1
  + 1 / 2 * C.CF2_032 * N.B * N.B * s2 1 * s2 1 * s2 1
  + 1 / 2 * C.CF2_102 * N.B * N.B * s2 0
  + 1 / 2 * C.CF2_111 * N.B * N.W1 * s2 0
  + 1 / 2 * C.CF2_112 * N.B * N.B * s2 1 * s2 0
  + 1 / 2 * C.CF2_120 * N.W1 * N.W1 * s2 0
  + 1 / 2 * C.CF2_121 * N.B * N.W1 * s2 1 * s2 0
  + 1 / 2 * C.CF2_122 * N.B * N.B * s2 1 * s2 1 * s2 0
  + 1 / 2 * C.CF2_201 * N.B * N.A * s2 0
  + 1 / 2 * C.CF2_202 * N.B * N.B * s2 0 * s2 0
  + 1 / 2 * C.CF2_210 * N.W1 * N.A * s2 0
  + 1 / 2 * C.CF2_211 * N.B * N.W1 * s2 0 * s2 0
  + 1 / 2 * C.CF2_212 * N.B * N.B * s2 1 * s2 0 * s2 0
  + 1 / 2 * C.CF2_300 * N.A * N.A * s2 0
  + 1 / 2 * C.CF2_301 * N.B * N.A * s2 0 * s2 0
  + 1 / 2 * C.CF2_302 * N.B * N.B * s2 0 * s2 0 * s2 0

/-- cubic form, region `4<x<=8` (20 monomials; `s3 j` = the region sup of `|w^{(j)}|`). -/
def cubReg3 (s3 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF3_012 * N.B * N.B * s3 1
  + 1 / 2 * C.CF3_021 * N.B * N.W1 * s3 1
  + 1 / 2 * C.CF3_022 * N.B * N.B * s3 1 * s3 1
  + 1 / 2 * C.CF3_030 * N.W1 * N.W1 * s3 1
  + 1 / 2 * C.CF3_031 * N.B * N.W1 * s3 1 * s3 1
  + 1 / 2 * C.CF3_032 * N.B * N.B * s3 1 * s3 1 * s3 1
  + 1 / 2 * C.CF3_102 * N.B * N.B * s3 0
  + 1 / 2 * C.CF3_111 * N.B * N.W1 * s3 0
  + 1 / 2 * C.CF3_112 * N.B * N.B * s3 1 * s3 0
  + 1 / 2 * C.CF3_120 * N.W1 * N.W1 * s3 0
  + 1 / 2 * C.CF3_121 * N.B * N.W1 * s3 1 * s3 0
  + 1 / 2 * C.CF3_122 * N.B * N.B * s3 1 * s3 1 * s3 0
  + 1 / 2 * C.CF3_201 * N.B * N.A * s3 0
  + 1 / 2 * C.CF3_202 * N.B * N.B * s3 0 * s3 0
  + 1 / 2 * C.CF3_210 * N.W1 * N.A * s3 0
  + 1 / 2 * C.CF3_211 * N.B * N.W1 * s3 0 * s3 0
  + 1 / 2 * C.CF3_212 * N.B * N.B * s3 1 * s3 0 * s3 0
  + 1 / 2 * C.CF3_300 * N.A * N.A * s3 0
  + 1 / 2 * C.CF3_301 * N.B * N.A * s3 0 * s3 0
  + 1 / 2 * C.CF3_302 * N.B * N.B * s3 0 * s3 0 * s3 0

/-- cubic form, region `8<x<=12` (20 monomials; `s4 j` = the region sup of `|w^{(j)}|`). -/
def cubReg4 (s4 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF4_012 * N.B * N.B * s4 1
  + 1 / 2 * C.CF4_021 * N.B * N.W1 * s4 1
  + 1 / 2 * C.CF4_022 * N.B * N.B * s4 1 * s4 1
  + 1 / 2 * C.CF4_030 * N.W1 * N.W1 * s4 1
  + 1 / 2 * C.CF4_031 * N.B * N.W1 * s4 1 * s4 1
  + 1 / 2 * C.CF4_032 * N.B * N.B * s4 1 * s4 1 * s4 1
  + 1 / 2 * C.CF4_102 * N.B * N.B * s4 0
  + 1 / 2 * C.CF4_111 * N.B * N.W1 * s4 0
  + 1 / 2 * C.CF4_112 * N.B * N.B * s4 1 * s4 0
  + 1 / 2 * C.CF4_120 * N.W1 * N.W1 * s4 0
  + 1 / 2 * C.CF4_121 * N.B * N.W1 * s4 1 * s4 0
  + 1 / 2 * C.CF4_122 * N.B * N.B * s4 1 * s4 1 * s4 0
  + 1 / 2 * C.CF4_201 * N.B * N.A * s4 0
  + 1 / 2 * C.CF4_202 * N.B * N.B * s4 0 * s4 0
  + 1 / 2 * C.CF4_210 * N.W1 * N.A * s4 0
  + 1 / 2 * C.CF4_211 * N.B * N.W1 * s4 0 * s4 0
  + 1 / 2 * C.CF4_212 * N.B * N.B * s4 1 * s4 0 * s4 0
  + 1 / 2 * C.CF4_300 * N.A * N.A * s4 0
  + 1 / 2 * C.CF4_301 * N.B * N.A * s4 0 * s4 0
  + 1 / 2 * C.CF4_302 * N.B * N.B * s4 0 * s4 0 * s4 0

/-- cubic form, region `12<x<=16.25` (20 monomials; `s5 j` = the region sup of `|w^{(j)}|`). -/
def cubReg5 (s5 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF5_012 * N.B * N.B * s5 1
  + 1 / 2 * C.CF5_021 * N.B * N.W1 * s5 1
  + 1 / 2 * C.CF5_022 * N.B * N.B * s5 1 * s5 1
  + 1 / 2 * C.CF5_030 * N.W1 * N.W1 * s5 1
  + 1 / 2 * C.CF5_031 * N.B * N.W1 * s5 1 * s5 1
  + 1 / 2 * C.CF5_032 * N.B * N.B * s5 1 * s5 1 * s5 1
  + 1 / 2 * C.CF5_102 * N.B * N.B * s5 0
  + 1 / 2 * C.CF5_111 * N.B * N.W1 * s5 0
  + 1 / 2 * C.CF5_112 * N.B * N.B * s5 1 * s5 0
  + 1 / 2 * C.CF5_120 * N.W1 * N.W1 * s5 0
  + 1 / 2 * C.CF5_121 * N.B * N.W1 * s5 1 * s5 0
  + 1 / 2 * C.CF5_122 * N.B * N.B * s5 1 * s5 1 * s5 0
  + 1 / 2 * C.CF5_201 * N.B * N.A * s5 0
  + 1 / 2 * C.CF5_202 * N.B * N.B * s5 0 * s5 0
  + 1 / 2 * C.CF5_210 * N.W1 * N.A * s5 0
  + 1 / 2 * C.CF5_211 * N.B * N.W1 * s5 0 * s5 0
  + 1 / 2 * C.CF5_212 * N.B * N.B * s5 1 * s5 0 * s5 0
  + 1 / 2 * C.CF5_300 * N.A * N.A * s5 0
  + 1 / 2 * C.CF5_301 * N.B * N.A * s5 0 * s5 0
  + 1 / 2 * C.CF5_302 * N.B * N.B * s5 0 * s5 0 * s5 0

/-- cubic form, region `16.25<x<=31.25` (20 monomials; `s6 j` = the region sup of `|w^{(j)}|`). -/
def cubReg6 (s6 : Fin 3 → ℝ) : ℝ :=
    1 / 2 * C.CF6_012 * N.B * N.B * s6 1
  + 1 / 2 * C.CF6_021 * N.B * N.W1 * s6 1
  + 1 / 2 * C.CF6_022 * N.B * N.B * s6 1 * s6 1
  + 1 / 2 * C.CF6_030 * N.W1 * N.W1 * s6 1
  + 1 / 2 * C.CF6_031 * N.B * N.W1 * s6 1 * s6 1
  + 1 / 2 * C.CF6_032 * N.B * N.B * s6 1 * s6 1 * s6 1
  + 1 / 2 * C.CF6_102 * N.B * N.B * s6 0
  + 1 / 2 * C.CF6_111 * N.B * N.W1 * s6 0
  + 1 / 2 * C.CF6_112 * N.B * N.B * s6 1 * s6 0
  + 1 / 2 * C.CF6_120 * N.W1 * N.W1 * s6 0
  + 1 / 2 * C.CF6_121 * N.B * N.W1 * s6 1 * s6 0
  + 1 / 2 * C.CF6_122 * N.B * N.B * s6 1 * s6 1 * s6 0
  + 1 / 2 * C.CF6_201 * N.B * N.A * s6 0
  + 1 / 2 * C.CF6_202 * N.B * N.B * s6 0 * s6 0
  + 1 / 2 * C.CF6_210 * N.W1 * N.A * s6 0
  + 1 / 2 * C.CF6_211 * N.B * N.W1 * s6 0 * s6 0
  + 1 / 2 * C.CF6_212 * N.B * N.B * s6 1 * s6 0 * s6 0
  + 1 / 2 * C.CF6_300 * N.A * N.A * s6 0
  + 1 / 2 * C.CF6_301 * N.B * N.A * s6 0 * s6 0
  + 1 / 2 * C.CF6_302 * N.B * N.B * s6 0 * s6 0 * s6 0
