import CWFlow.Hairclip.P2W2.Cells
import CWFlow.Hairclip.P2.Arith4
import CWFlow.Hairclip.P2.Time4

/-!
# P2W2 2: the rational numbers of one slab

`Row`: rational constants of one slab.  `Row.OK`: a decidable list of rational inequalities.  `Row.C`, `Row.Q`, `Row.J`: the parameter records of the late phase.
From `Row.OK` follow `C0.Pos`, `C4.Pos`, `Maj.OK`, `Arith0`, `FullNum`, `Arith4` and the inequalities for `μb`, `Λb`, the slack and `L0, L1, δ`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip P2K P2W
open CWFlow.Hairclip.P2 hiding sg_cont

/-- Numbers of one slab. -/
structure Row where
  /-- range of `l` -/
  l0 : ℚ
  l1 : ℚ
  A1 : ℚ
  A3 : ℚ
  A4 : ℚ
  /-- part of `A4` with `k` -/
  Ak : ℚ
  d1 : ℚ
  kz : ℚ
  K3 : ℚ
  K3z : ℚ
  e1 : ℚ
  e2 : ℚ
  H0 : ℚ
  H1 : ℚ
  H2 : ℚ
  gk : ℚ
  kw : ℚ
  s1 : ℚ
  s2 : ℚ
  m : ℚ
  rm : ℚ
  f : ℚ
  /-- free parameters of level 0 -/
  s : ℚ
  s5 : ℚ
  t : ℚ
  y0 : ℚ
  y1 : ℚ
  q1 : ℚ
  /-- `μb`, `Λb`, bound of `Uc 1` near `l` -/
  mu : ℚ
  Lb : ℚ
  uk : ℚ
  /-- `‖2 th 2 / w‖`, and the same for `U 2` -/
  j1 : ℚ
  j2 : ℚ
  g1 : ℚ
  g2 : ℚ
  g3 : ℚ
  g4 : ℚ
  a2 : ℚ
  kk2 : ℚ
  gx : ℚ
  R2 : ℚ
  kF : ℚ
  dF : ℚ
  r3 : ℚ
  r4 : ℚ
  r5 : ℚ
  h1 : ℚ
  h2 : ℚ
  h3 : ℚ
  /-- `sup (2 |th 2| U 2 + (U 2)²)` -/
  dX : ℚ

/-! ### Common numbers -/

def qA0 : ℚ := 11 / 10 ^ 13
def qA1 : ℚ := 4123281 / 10 ^ 17
def qA2 : ℚ := 739593 / (5 * 10 ^ 14)
def qA3 : ℚ := 310477 / (625 * 10 ^ 10)
def qA4 : ℚ := 14 / 10 ^ 7
def qW : ℚ := 5 / 10 ^ 5
def qde : ℚ := 35 / 10 ^ 15
def CU1 : ℚ := 195 / 100 * qA1 ^ 2 + 2 * (qA1 * qA2)
def CU2 : ℚ := 263 / 100 * qA2 ^ 2 + 2 * (qA2 * qA3)
def CU3 : ℚ := 292 / 100 * qA3 ^ 2 + 2 * (qA3 * qA4)
/-- bounds of the zone polynomials in `ρ = x / l` (`ZetaCert`) -/
def qa1 : ℚ := 268 / 10
def qa3 : ℚ := 66
def qa4 : ℚ := 1200
def qad : ℚ := 216 / 100
def qdl : ℚ := 101 * (8 / 10 ^ 8) * (1000 * qde) ^ 2
def qElo : ℚ := 8579398 / 100000000
def qEhi : ℚ := 8579399 / 100000000

namespace Row
variable (r : Row)

def kap : ℚ := 189 / 10 / r.l1
def Gm : ℚ := 10 * r.gk * qA0
def q : ℚ := 7 / 10 + 2 * r.d1
def L0 : ℚ := 101 / 100 * (2 / r.l0 + r.t)
def L1 : ℚ := 101 / 100 / r.t

/-! Level 0 -/
def G0 : ℚ := r.A1 * r.s / 4 + r.A3 / 2 + r.A4 + r.kz * r.K3z / r.s5
def G1 : ℚ := r.A1 + r.A3 / 2
def G2 : ℚ := r.A1 / (4 * r.s)
def F0 : ℚ := 10 * r.gk * (69 / 10) * qA0 / 2
def cn : ℚ := 561 / 100 * r.m + r.m ^ 2 / 3
def F1 : ℚ := r.cn * (1 + r.q / 2) + r.rm / 2
def P : ℚ := 40 * (2 * r.e1 ^ 2) + 2 * r.G0 + r.kz * (2 * r.K3 + r.K3z * r.s5) + 3 * r.F0 + r.cn * r.q / 2 + r.rm / 2
def R : ℚ := 2 * r.G1 + 3 * r.F1
def Lq : ℚ := 40 * (2 * r.e2 ^ 2) + 2 * r.H0 ^ 2 * (r.G0 + r.F0) + 2 * r.H1 ^ 2 * (r.G1 + r.F1) + 2 * r.H2 ^ 2 * r.G2
def t2 : ℚ := r.s2 + r.f + r.d1 * r.s1
def R1 : ℚ := r.R + r.Lq * r.L1 + r.y1

/-! Level 4 -/
def e5 : ℚ := 1 / r.r5
def f5 : ℚ := (r.r5 + 94 / 100 + 3 / 2 + 22 / 10) * (r.r5 + 3 / 2 + 22 / 10) * (r.r5 + 22 / 10)
def e4 : ℚ := r.e5 / r.r4
def f4 : ℚ := r.f5 / r.r4 + (r.r4 + 94 / 100 + 3 / 2) * (r.r4 + 3 / 2)
def e3 : ℚ := r.e4 / r.r3
def f3 : ℚ := r.f4 / r.r3 + (r.r3 + 94 / 100)
def uD : ℚ := 1 + 2 * (29 / 10) * r.e5 + 73 / 10 * r.e4
def uF : ℚ := 2 * (29 / 10) * r.f5 + 73 / 10 * r.f4
def hD : ℚ := r.g4 * r.e4 + r.g3 * r.e3
def hF : ℚ := r.g4 * r.f4 + r.g3 * r.f3 + (r.g2 + r.kk2 * (r.j1 + r.j2)) + r.g1
def cDD : ℚ := 73 / 10 * r.e5 ^ 2 + 73 / 10 * r.e4 + r.uD * r.hD + 3 * r.a2 * (r.e4 * r.e3) + 9 / 20 * r.e4 ^ 2
def cDF : ℚ := 2 * (73 / 10) * r.e5 * r.f5 + 73 / 10 * r.f4 + r.uD * r.hF + r.uF * r.hD + 2 * r.a2 * (r.e5 + 29 / 10 * r.e4)
    + 3 * r.a2 * (r.e4 * r.f3 + r.f4 * r.e3) + 2 * (9 / 20) * r.e4 * r.f4
def cFF : ℚ := 73 / 10 * r.f5 ^ 2 + r.uF * r.hF + 2 * r.a2 * (r.f5 + 29 / 10 * r.f4) + 3 * r.a2 * (r.f4 * r.f3) + 9 / 20 * r.f4 ^ 2
def Kf : ℚ := r.cDF ^ 2 / (4 * r.h1) + r.cFF + r.h3 * r.uF ^ 2
def Ks : ℚ := r.uD ^ 2 / (4 * r.h2) + 1 / (4 * r.h3)

/-! ### The list -/

/-- Signs. -/
def OKs : Prop := 444 ≤ r.l0 ∧ r.l0 ≤ r.l1 ∧ r.l1 ≤ 371000 ∧ 0 ≤ r.kz ∧ 0 ≤ r.K3 ∧ 0 ≤ r.K3z ∧ 0 ≤ r.e1 ∧ 0 ≤ r.e2 ∧ 0 ≤ r.gk ∧ r.gk ≤ 19 / 10 ∧ 0 ≤ r.kw ∧ 0 ≤ r.m ∧ r.m ≤ 1
  ∧ 0 ≤ r.rm ∧ 0 ≤ r.f ∧ 0 < r.s ∧ 0 < r.s5 ∧ 0 < r.t ∧ 0 < r.y0 ∧ 0 < r.y1 ∧ 0 < r.q1 ∧ 0 ≤ r.mu ∧ 0 ≤ r.Lb ∧ 0 ≤ r.uk ∧ 0 ≤ r.j1 ∧ 0 ≤ r.j2 ∧ 0 ≤ r.g1 ∧ 0 ≤ r.g2
  ∧ 0 ≤ r.g3 ∧ 0 ≤ r.g4 ∧ 0 ≤ r.a2 ∧ 0 ≤ r.kk2 ∧ 0 ≤ r.gx ∧ 0 ≤ r.R2 ∧ 0 < r.r3 ∧ 0 < r.r4 ∧ 0 < r.r5 ∧ 0 < r.h1 ∧ 0 < r.h2 ∧ 0 < r.h3 ∧ 0 ≤ r.Ak ∧ 0 ≤ r.s1 ∧ 0 ≤ r.s2
/-- `A1, A3, A4, d1` from the zone polynomials. -/
def OKz : Prop := qa1 ≤ r.A1 * r.l0 ^ 2 ∧ qa3 ≤ r.A3 * r.l0 ^ 3 ∧ qa4 ≤ (r.A4 - r.Ak) * r.l0 ^ 4 ∧ qad ≤ r.d1 * r.l0
/-- `μb`, `Λb`, `Uc 1` near `l`, slack, `pos`. -/
def OKu : Prop := (2 / r.l0 * qA0 ^ 2 + 2 * (qA0 * qA1)) ^ 2 * r.l1 ^ 5 ≤ qElo * r.mu ^ 4 ∧ qEhi * (r.mu + 1000 * qde) ^ 4 ≤ r.Lb ^ 4 * r.l0 ^ 5
  ∧ CU1 ^ 2 * (r.l1 * (1 + qW)) ^ 5 ≤ qElo * (1 + (r.l0 * (1 - qW)) ^ 2 / 64) ^ 3 * r.uk ^ 4
  ∧ CU1 ^ 2 * 64 ^ 3 * r.l1 ^ 3 ≤ qElo * (999 / 10000) * (11 / 10000) ^ 4
  ∧ CU2 ^ 2 * 64 ^ 5 * r.l1 ^ 3 ≤ qElo * (999 / 10000) ^ 5 * (5 / 2) ^ 4
  ∧ CU3 ^ 2 * 64 ^ 7 * r.l1 ^ 3 ≤ qElo * (999 / 10000) ^ 9 * 7000 ^ 4
  ∧ qde + r.mu < r.kap * (qW / 2 * r.l0)
/-- `Arith0`, `FullNum`. -/
def OK0 : Prop := r.P + r.Lq * r.L0 + r.y0 + r.R1 * (27 / 100 + 1 / (2 * r.q1)) ≤ 1 / 50 ∧ 2 * r.G2 + r.R1 * (r.q1 / 2) ≤ 1 / 40 ∧ 0 ≤ r.R1
  ∧ r.s1 ^ 2 / (4 * r.y1) + r.t2 ^ 2 / (4 * r.y0) + r.Lq * qdl ≤ 412 / 10 ^ 28
  ∧ (3 + 2 * r.H1 ^ 2 * r.L1) / 2 ≤ r.kF ∧ (3 + 2 * r.H1 ^ 2 * r.L1) * (1 / 2 + 27 / 100) + 2 * r.H1 ^ 2 * r.L0 ≤ r.kF ∧ 3 + r.H2 ^ 2 * r.L1 ≤ r.kF
  ∧ 2 * r.H2 ^ 2 * (r.L0 + r.L1 * (1 / 2 + 27 / 100)) ≤ r.kF ∧ 2 * r.H1 ^ 2 * qdl ≤ r.dF ∧ 2 * r.H2 ^ 2 * qdl ≤ r.dF
/-- `Arith4`, damping, `cut`. -/
def OK4 : Prop := r.cDD + r.h1 + r.h2 ≤ 1 ∧ r.Kf * r.kF + (10 * r.gk * r.gx) ^ 2 / (2 * (1 / 10)) ≤ 24 * 10 ^ 9 ∧ r.Kf * r.kF ≤ 24 * 10 ^ 9
  ∧ r.Kf * r.dF + 2 * r.Ks * r.R2 ^ 2 ≤ 7 / 10 ^ 15
  ∧ 7 / 2 * (r.dX + r.Gm) + (121 / 100 * r.rm + 20 * r.Gm) / 2 ≤ 1 / 100 ∧ r.rm + r.Gm * (19 / 10 * r.l1) ≤ 1 / 100
def OK : Prop := r.OKs ∧ r.OKz ∧ r.OKu ∧ r.OK0 ∧ r.OK4

instance : Decidable r.OKs := by unfold OKs; infer_instance
instance : Decidable r.OKz := by unfold OKz; infer_instance
instance : Decidable r.OKu := by unfold OKu; infer_instance
instance : Decidable r.OK0 := by unfold OK0; infer_instance
instance : Decidable r.OK4 := by unfold OK4; infer_instance
instance : Decidable r.OK := by unfold OK; infer_instance

/-! ### The records -/

def C : P2.C0 where
  A1 := r.A1
  A3 := r.A3
  A4 := r.A4
  H0 := (r.H0 : ℝ) ^ 2
  H1 := (r.H1 : ℝ) ^ 2
  H2 := (r.H2 : ℝ) ^ 2
  kz := r.kz
  K3 := r.K3
  K3z := r.K3z
  e1 := r.e1
  e2 := r.e2
  s := r.s
  s5 := r.s5
  gk := r.gk
  Cx := 69 / 10
  kw := r.kw
  km := 561 / 100
  q := r.q
  d1 := r.d1
  κ := 27 / 100
  s1 := r.s1
  s2 := r.s2
  Nb := qA0
  m := r.m
  rm := r.rm
  f := r.f
  r0 := 3 / 50
  th0 := 1 / 20
  K := 8
  K' := 10
  L0 := r.L0
  L1 := r.L1
  δ := qdl

def Q : P2.C4 where
  p1 := 29 / 10
  p2 := 73 / 10
  s3 := 94 / 100
  s4 := 3 / 2
  s5 := 22 / 10
  g1 := r.g1
  g2 := r.g2
  g3 := r.g3
  g4 := r.g4
  a2 := r.a2
  qJ := r.j1 + r.j2
  kk2 := r.kk2
  gx := r.gx
  R2 := r.R2
  m := 17 / 100
  n := 9 / 20
  kF := r.kF
  δF := r.dF
  r3 := r.r3
  r4 := r.r4
  r5 := r.r5
  η1 := r.h1
  η2 := r.h2
  η3 := r.h3
  η4 := 1 / 10

def J : P2.Maj where
  s1 := 1.61
  s2 := 2.29
  s3 := 5.4
  κ1 := 195 / 100
  κ2 := 263 / 100
  κ3 := 292 / 100
  A0 := qA0
  A1 := qA1
  A2 := qA2
  A3 := qA3
  A4 := qA4
  W := qW
  de := qde
  μb := r.mu
  Λb := r.Lb
  κm := r.kap
  Gm := r.Gm
  q1 := r.j1
  q2 := r.j2

variable {r}

theorem OK.l0pos (h : r.OK) : 0 < r.l0 := lt_of_lt_of_le (by norm_num) h.1.1
theorem OK.l1pos (h : r.OK) : 0 < r.l1 := h.l0pos.trans_le h.1.2.1
theorem OK.d1 (h : r.OK) : 0 ≤ r.d1 := by
  have := h.2.1.2.2.2
  have h0 := h.l0pos
  by_contra hc
  push Not at hc
  have : r.d1 * r.l0 < 0 := mul_neg_of_neg_of_pos hc h0
  norm_num [qad] at *; linarith
theorem nn_of {a b c : ℚ} (hb : 0 < b) (hc : 0 ≤ c) (h : c ≤ a * b) : 0 ≤ a := by
  by_contra hn; push Not at hn; nlinarith [mul_neg_of_neg_of_pos hn hb]
theorem OK.pos (h : r.OK) : r.C.Pos := by
  have l0 := h.l0pos
  obtain ⟨hs, hz, -, -, -⟩ := h
  have a1 : 0 ≤ r.A1 := nn_of (pow_pos l0 2) (by norm_num [qa1]) hz.1
  have a3 : 0 ≤ r.A3 := nn_of (pow_pos l0 3) (by norm_num [qa3]) hz.2.1
  have a4 : 0 ≤ r.A4 - r.Ak := nn_of (pow_pos l0 4) (by norm_num [qa4]) hz.2.2.1
  have d1 : 0 ≤ r.d1 := nn_of l0 (by norm_num [qad]) hz.2.2.2
  obtain ⟨-, -, -, h1, h2, h3, h4, -, h5, -, -, h6, -, h7, -, h8, h9, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ak, -, -⟩ := hs
  have a4' : 0 ≤ r.A4 := by linarith
  have q0 : (0 : ℝ) ≤ qA0 := by norm_num [qA0]
  have qq : 0 ≤ r.q := by unfold Row.q; linarith
  exact
    { A1 := by simp only [C]; exact_mod_cast a1
      A3 := by simp only [C]; exact_mod_cast a3
      A4 := by simp only [C]; exact_mod_cast a4'
      H0 := sq_nonneg _
      H1 := sq_nonneg _
      H2 := sq_nonneg _
      kz := by simp only [C]; exact_mod_cast h1
      K3 := by simp only [C]; exact_mod_cast h2
      K3z := by simp only [C]; exact_mod_cast h3
      e1 := by simp only [C]; exact_mod_cast h4
      s := by simp only [C]; exact_mod_cast h8
      s5 := by simp only [C]; exact_mod_cast h9
      gk := by simp only [C]; exact_mod_cast h5
      Cx := by simp only [C]; norm_num
      q := by simp only [C]; exact_mod_cast qq
      km := by simp only [C]; norm_num
      m := by simp only [C]; exact_mod_cast h6
      rm := by simp only [C]; exact_mod_cast h7
      K0 := by simp only [C]; norm_num
      hK := by simp only [C]; norm_num
      Nb := q0 }

theorem OK.posQ (h : r.OK) : r.Q.Pos := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, j1, j2, g1, g2, g3, g4, a2, kk2, gx, R2, r3, r4, r5, h1, h2, h3, -⟩ := h.1
  exact
    { p1 := by simp only [Q]; norm_num
      p2 := by simp only [Q]; norm_num
      s3 := by simp only [Q]; norm_num
      s4 := by simp only [Q]; norm_num
      s5 := by simp only [Q]; norm_num
      g1 := by simp only [Q]; exact_mod_cast g1
      g2 := by simp only [Q]; exact_mod_cast g2
      g3 := by simp only [Q]; exact_mod_cast g3
      g4 := by simp only [Q]; exact_mod_cast g4
      a2 := by simp only [Q]; exact_mod_cast a2
      qJ := by simp only [Q]; exact_mod_cast add_nonneg j1 j2
      kk2 := by simp only [Q]; exact_mod_cast kk2
      gx := by simp only [Q]; exact_mod_cast gx
      R2 := by simp only [Q]; exact_mod_cast R2
      n := by simp only [Q]; norm_num
      r3 := by simp only [Q]; exact_mod_cast r3
      r4 := by simp only [Q]; exact_mod_cast r4
      r5 := by simp only [Q]; exact_mod_cast r5
      η1 := by simp only [Q]; exact_mod_cast h1
      η2 := by simp only [Q]; exact_mod_cast h2
      η3 := by simp only [Q]; exact_mod_cast h3
      η4 := by simp only [Q]; norm_num }

theorem OK.majOK (h : r.OK) : r.J.OK := by
  have l1 := h.l1pos
  have mu : 0 ≤ r.mu := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have k0 : 0 < r.kap := by unfold kap; positivity
  exact
    { s1 := by norm_num [J]
      s2 := by norm_num [J]
      s3 := by norm_num [J]
      κ1 := by norm_num [J]
      κ2 := by norm_num [J]
      κ3 := by norm_num [J]
      A0 := by norm_num [J, qA0]
      A1 := by norm_num [J, qA1]
      A2 := by norm_num [J, qA2]
      A3 := by norm_num [J, qA3]
      A4 := by norm_num [J, qA4]
      S1 := by norm_num [J, qA0, qA1, qA2]
      S2 := by norm_num [J, qA1, qA2, qA3]
      S3 := by norm_num [J, qA2, qA3, qA4]
      W0 := by norm_num [J, qW]
      W1 := by norm_num [J, qW]
      μ0 := by simp only [J]; exact_mod_cast mu
      κ0 := by simp only [J]; exact_mod_cast k0 }

theorem s1_nn (h : r.OK) : 0 ≤ r.s1 := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem s2_nn (h : r.OK) : 0 ≤ r.s2 := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem j1_nn (h : r.OK) : 0 ≤ r.j1 := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem j2_nn (h : r.OK) : 0 ≤ r.j2 := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem C_P : r.C.P = r.P := by
  simp only [P2.C0.P, P2.C0.KK, P2.C0.G0, P2.C0.F0, P2.C0.cn, C, P, G0, F0, cn]; push_cast; ring
theorem C_R : r.C.R = r.R := by
  simp only [P2.C0.R, P2.C0.G1, P2.C0.F1, P2.C0.cn, C, R, G1, F1, cn]; push_cast; ring
theorem C_Q : r.C.Q = ((2 * r.G2 : ℚ) : ℝ) := by
  simp only [P2.C0.Q, P2.C0.G2, C, G2]; push_cast; ring
theorem C_L : r.C.L = r.Lq := by
  simp only [P2.C0.L, P2.C0.KK, P2.C0.G0, P2.C0.G1, P2.C0.G2, P2.C0.F0, P2.C0.F1, P2.C0.cn, C, Lq, G0, G1, G2, F0, F1, cn]; push_cast; ring
theorem C_t2 : r.C.t2 = r.t2 := by simp only [P2.C0.t2, C, t2]; push_cast; ring

/-- The arithmetic of level 0. -/
theorem OK.arith0 (h : r.OK) : P2.Arith0 r.C (8 / 100) (5 / 100) 4.12e-26 r.y0 r.y1 r.q1 := by
  obtain ⟨hP, hQ, hR, hΦ, -⟩ := h.2.2.2.1
  have hs := h.1
  have y0 : 0 < r.y0 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have y1 : 0 < r.y1 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have q1 : 0 < r.q1 := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : r.C.R + r.C.L * r.C.L1 + r.y1 = r.R1 := by rw [C_R, C_L, R1]; simp only [C]; push_cast; ring
  have hP' : ((r.P + r.Lq * r.L0 + r.y0 + r.R1 * (27 / 100 + 1 / (2 * r.q1)) : ℚ) : ℝ) ≤ ((1 / 50 : ℚ) : ℝ) := by exact_mod_cast hP
  have hQ' : ((2 * r.G2 + r.R1 * (r.q1 / 2) : ℚ) : ℝ) ≤ ((1 / 40 : ℚ) : ℝ) := by exact_mod_cast hQ
  have hΦ' : ((r.s1 ^ 2 / (4 * r.y1) + r.t2 ^ 2 / (4 * r.y0) + r.Lq * qdl : ℚ) : ℝ) ≤ ((412 / 10 ^ 28 : ℚ) : ℝ) := by exact_mod_cast hΦ
  refine
    { y0p := by exact_mod_cast y0
      y1p := by exact_mod_cast y1
      q1p := by exact_mod_cast q1
      RL := by rw [e1]; exact_mod_cast hR
      hP := ?_
      hQ := ?_
      hΦ := ?_ }
  · rw [e1, C_P, C_L]
    push_cast at hP'
    simp only [C]
    norm_num at hP' ⊢
    linarith
  · rw [e1, C_Q]
    push_cast at hQ'
    simp only [C]
    norm_num at hQ' ⊢
    linarith
  · rw [C_L, C_t2]
    push_cast at hΦ'
    simp only [C]
    norm_num at hΦ' ⊢
    linarith

theorem OK.full (h : r.OK) : P2.FullNum r.C r.Q.kF r.Q.δF := by
  obtain ⟨-, -, -, -, a1, a2, b1, b2, d1, d2⟩ := h.2.2.2.1
  have t0 : 0 < r.t := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have L1 : 0 ≤ r.L1 := by unfold Row.L1; positivity
  have a2' : (((3 + 2 * r.H1 ^ 2 * r.L1) * (1 / 2 + 27 / 100) + 2 * r.H1 ^ 2 * r.L0 : ℚ) : ℝ) ≤ (r.kF : ℝ) := by exact_mod_cast a2
  have b2' : ((2 * r.H2 ^ 2 * (r.L0 + r.L1 * (1 / 2 + 27 / 100)) : ℚ) : ℝ) ≤ (r.kF : ℝ) := by exact_mod_cast b2
  push_cast at a2' b2'
  exact
    { a1 := by simp only [C, Q]; exact_mod_cast a1
      a2 := a2'
      b1 := by simp only [C, Q]; exact_mod_cast b1
      b2 := b2'
      d1 := by simp only [C, Q]; exact_mod_cast d1
      d2 := by simp only [C, Q]; exact_mod_cast d2
      L1 := by simp only [C]; exact_mod_cast L1 }

theorem Q_e5 : r.Q.e5 = r.e5 := by simp only [P2.C4.e5, Q, e5]; push_cast; ring
theorem Q_f5 : r.Q.f5 = r.f5 := by simp only [P2.C4.f5, Q, f5]; push_cast; ring
theorem Q_e4 : r.Q.e4 = r.e4 := by rw [P2.C4.e4, Q_e5]; simp only [Q, e4]; push_cast; ring
theorem Q_f4 : r.Q.f4 = r.f4 := by rw [P2.C4.f4, Q_f5]; simp only [Q, f4]; push_cast; ring
theorem Q_e3 : r.Q.e3 = r.e3 := by rw [P2.C4.e3, Q_e4]; simp only [Q, e3]; push_cast; ring
theorem Q_f3 : r.Q.f3 = r.f3 := by rw [P2.C4.f3, Q_f4]; simp only [Q, f3]; push_cast; ring
theorem Q_uD : r.Q.uD = r.uD := by rw [P2.C4.uD, Q_e5, Q_e4]; simp only [Q, uD]; push_cast; ring
theorem Q_uF : r.Q.uF = r.uF := by rw [P2.C4.uF, Q_f5, Q_f4]; simp only [Q, uF]; push_cast; ring
theorem Q_hD : r.Q.hD = r.hD := by rw [P2.C4.hD, Q_e4, Q_e3]; simp only [Q, hD]; push_cast; ring
theorem Q_hF : r.Q.hF = r.hF := by rw [P2.C4.hF, Q_f4, Q_f3]; simp only [Q, hF]; push_cast; ring
theorem Q_cDD : r.Q.cDD = r.cDD := by rw [P2.C4.cDD, Q_e5, Q_e4, Q_e3, Q_uD, Q_hD]; simp only [Q, cDD]; push_cast; ring
theorem Q_cDF : r.Q.cDF = r.cDF := by
  rw [P2.C4.cDF, Q_e5, Q_f5, Q_e4, Q_f4, Q_e3, Q_f3, Q_uD, Q_uF, Q_hD, Q_hF]; simp only [Q, cDF]; push_cast; ring
theorem Q_cFF : r.Q.cFF = r.cFF := by rw [P2.C4.cFF, Q_f5, Q_f4, Q_f3, Q_uF, Q_hF]; simp only [Q, cFF]; push_cast; ring
theorem Q_Kf : r.Q.Kf = r.Kf := by rw [P2.C4.Kf, Q_cDF, Q_cFF, Q_uF]; simp only [Q, Kf]; push_cast; ring
theorem Q_Ks : r.Q.Ks = r.Ks := by rw [P2.C4.Ks, Q_uD]; simp only [Q, Ks]; push_cast; ring

/-- The arithmetic of level 4. -/
theorem OK.arith4 (h : r.OK) : P2.Arith4 r.Q (10 * r.C.gk) (8 / 100) 4.8e10 7e-15 := by
  obtain ⟨hD, hC, hB, hΦ, -⟩ := h.2.2.2.2
  have hD' : ((r.cDD + r.h1 + r.h2 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast hD
  have hC' : ((r.Kf * r.kF + (10 * r.gk * r.gx) ^ 2 / (2 * (1 / 10)) : ℚ) : ℝ) ≤ ((24 * 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast hC
  have hB' : ((r.Kf * r.kF : ℚ) : ℝ) ≤ ((24 * 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast hB
  have hΦ' : ((r.Kf * r.dF + 2 * r.Ks * r.R2 ^ 2 : ℚ) : ℝ) ≤ ((7 / 10 ^ 15 : ℚ) : ℝ) := by exact_mod_cast hΦ
  push_cast at hD' hC' hB' hΦ'
  refine { hD := ?_, hm := by norm_num [Q], hC := ?_, hB := ?_, hΦ := ?_ }
  · rw [Q_cDD]; simp only [Q]; exact hD'
  · rw [Q_Kf]; simp only [Q, C]; refine hC'.trans (by norm_num)
  · rw [Q_Kf]; simp only [Q]; exact hB'.trans (by norm_num)
  · rw [Q_Kf, Q_Ks]; simp only [Q]; exact hΦ'.trans (by norm_num)

/-- info: 'CWFlow.Hairclip.P2W2.Row.OK.arith0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OK.arith0
/-- info: 'CWFlow.Hairclip.P2W2.Row.OK.arith4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OK.arith4

end Row

end CWFlow.Hairclip.P2W2
