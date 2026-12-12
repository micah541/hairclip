import CWFlow.Hairclip.LemmaU.PUForm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma U, unit G-PU (1/2): the certificate theorem for `centreB`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_PU/` (gate `GPU_REPORT.md`, generator `tools/gen_puarith.py`).

`centreB U j` (`PUForm.lean`, a transcription of `u_exact.py:87–122` with exact `Real.sqrt` and `Real.log 2`) is bounded
by a **certificate** `C : PUCert`: one rational upper value per intermediate quantity of `UX` (`E^k_j`, `J`, `𝒟_k`, `𝒳_k`,
`J_F`, `J_G`, `P₂`, `𝒮₃₃`, `𝒯₂₂₃`, `tot_j`, `B_j`) and one square-root witness per `√` (`r ≥ 0`, `x ≤ r²`), together with
a lower witness `rl ≤ √(log 2)` (from `Real.log_two_gt_d9`, as `UX:67`). `PUCert.Valid L C` lists the local closed-arithmetic
conditions; each is one `norm_num` check on decimals when `L` and `C` are concrete.

* `centreB_le_cert`: for every `U` whose inputs are nonnegative (`UNn U`) and below the literal inputs `L` (`ULe U L`), and
  every valid certificate for `L`, `centreB U j ≤ C.B j` (`j = 0, 1, 2`). This contains **`centreB_mono`** (true data ≤
  literal data ⇒ `𝔅` ≤): `ULe` covers the cell data (sweeps, launch, `Φ`), the field constants of `PUConsts` used by
  `centreB`, and `Ê, C0, C1`.
* The `𝒳₂ = min(·,·)` is bounded through its first branch (`min_le_left`); the gate found branch `a` active in all 19
  cells (`GPU_REPORT.md` §3).
-/

open Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

/-- The index pairs `(j, k)` of `K_jk` read by `centreB` (`UX:107–108`). -/
def KIdx : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)]

/-- `U`'s inputs are below `L`'s (every input `centreB` reads). -/
structure ULe (U L : UData) : Prop where
  K : ∀ j k, (j, k) ∈ KIdx → U.P.K j k ≤ L.P.K j k
  footw1 : U.P.footw 1 ≤ L.P.footw 1
  footw2 : U.P.footw 2 ≤ L.P.footw 2
  c33 : U.P.c33 ≤ L.P.c33
  c223 : U.P.c223 ≤ L.P.c223
  Lmax : U.P.Lmax ≤ L.P.Lmax
  R : U.P.R ≤ L.P.R
  outer : ∀ j < 3, U.P.outer j ≤ L.P.outer j
  dU : ∀ j < 3, U.P.dU j ≤ L.P.dU j
  Eh : ∀ j < 3, U.Eh j ≤ L.Eh j
  C0 : ∀ k < 2, U.C0 k ≤ L.C0 k
  C1 : ∀ k < 2, U.C1 k ≤ L.C1 k
  SigIn : U.c.SigIn ≤ L.c.SigIn
  SigE : U.c.SigE ≤ L.c.SigE
  SigX : U.c.SigX ≤ L.c.SigX
  SigRs : U.c.SigRs ≤ L.c.SigRs
  SX : U.c.SX ≤ L.c.SX
  launch : ∀ j < 3, U.c.launch j ≤ L.c.launch j
  Phi : ∀ j < 3, U.c.Phi j ≤ L.c.Phi j

/-- `U`'s inputs are nonnegative (every input `centreB` reads). -/
structure UNn (U : UData) : Prop where
  K : ∀ j k, (j, k) ∈ KIdx → 0 ≤ U.P.K j k
  footw1 : 0 ≤ U.P.footw 1
  footw2 : 0 ≤ U.P.footw 2
  c33 : 0 ≤ U.P.c33
  c223 : 0 ≤ U.P.c223
  Lmax : 0 ≤ U.P.Lmax
  R : 0 ≤ U.P.R
  outer : ∀ j < 3, 0 ≤ U.P.outer j
  dU : ∀ j < 3, 0 ≤ U.P.dU j
  Eh : ∀ j < 3, 0 ≤ U.Eh j
  C0 : ∀ k < 2, 0 ≤ U.C0 k
  C1 : ∀ k < 2, 0 ≤ U.C1 k
  SigIn : 0 ≤ U.c.SigIn
  SigE : 0 ≤ U.c.SigE
  SigX : 0 ≤ U.c.SigX
  SigRs : 0 ≤ U.c.SigRs
  SX : 0 ≤ U.c.SX
  launch : ∀ j < 3, 0 ≤ U.c.launch j
  Phi : ∀ j < 3, 0 ≤ U.c.Phi j

theorem ULe.refl (U : UData) : ULe U U :=
  ⟨fun _ _ _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, fun _ _ => le_rfl,
    fun _ _ => le_rfl⟩

/-- A certificate: upper values of the `UX` intermediates and the square-root witnesses. -/
structure PUCert where
  ek : ℕ → ℝ
  we : ℕ → ℝ
  J : ℝ
  d0 : ℝ
  d1 : ℝ
  x1 : ℝ
  x2 : ℝ
  wx3 : ℝ
  x3 : ℝ
  jf : ℝ
  jg : ℝ
  p2 : ℝ
  wp2 : ℝ
  wqa : ℝ
  wqb : ℝ
  rl : ℝ
  rt2 : ℝ
  s33 : ℝ
  wjg : ℝ
  wt1 : ℝ
  wsx : ℝ
  t223 : ℝ
  tot : ℕ → ℝ
  wt : ℕ → ℝ
  B : ℕ → ℝ

/-- The local closed-arithmetic conditions of a certificate `C` at literal inputs `L` (`UX:74–114`). -/
structure PUCert.Valid (L : UData) (C : PUCert) : Prop where
  we0 : ∀ j < 3, 0 ≤ C.we j
  we : ∀ j < 3, L.Eh j * L.P.dU j ≤ C.we j ^ 2
  ek : ∀ j < 3, L.Eh j + L.P.dU j + 2 * C.we j ≤ C.ek j
  J : eps28 * L.c.SigE ≤ C.J
  d0 : L.c.SX * L.C0 0 + L.C1 0 * L.c.SigX ≤ C.d0
  d1 : L.c.SX * L.C0 1 + L.C1 1 * L.c.SigX ≤ C.d1
  x1 : C.J * C.ek 1 ≤ C.x1
  x2 : C.J * C.ek 2 ≤ C.x2
  wx30 : 0 ≤ C.wx3
  wx3 : C.d1 * (C.J * pExp ^ 6 * L.P.dU 0) ≤ C.wx3 ^ 2
  x3 : C.d1 + C.J * pExp ^ 6 * L.P.dU 0 + 2 * C.wx3 ≤ C.x3
  jf : C.J * C.ek 2 ≤ C.jf
  jg : 2 * (C.x3 + L.P.Lmax ^ 2 * C.jf / 4) ≤ C.jg
  p2 : 2 * L.P.R * D28pL * C.ek 2 ≤ C.p2
  wp20 : 0 ≤ C.wp2
  wp2 : C.p2 ≤ C.wp2 ^ 2
  wqa0 : 0 ≤ C.wqa
  wqa : C.jf ^ 3 * C.jg ≤ C.wqa ^ 2
  wqb0 : 0 ≤ C.wqb
  wqb : C.wqa ≤ C.wqb ^ 2
  rl0 : 0 < C.rl
  rl : C.rl ^ 2 ≤ 0.6931471803
  rt20 : 0 ≤ C.rt2
  rt2 : 2 ≤ C.rt2 ^ 2
  s33 : L.P.c33 * C.wp2 * (C.jf / C.rl + C.rt2 * C.wqb) ≤ C.s33
  wjg0 : 0 ≤ C.wjg
  wjg : C.jf * C.jg ≤ C.wjg ^ 2
  wt10 : 0 ≤ C.wt1
  wt1 : C.p2 * (C.jf / 0.6931471803 + 2 * C.wjg) ≤ C.wt1 ^ 2
  wsx0 : 0 ≤ C.wsx
  wsx : C.x3 ≤ C.wsx ^ 2
  t223 : L.P.c223 * C.wt1 * C.wsx ≤ C.t223
  tot0 : L.c.launch 0 + cplusB * L.c.SigIn * C.ek 0 + L.P.K 0 0 * C.J * C.ek 0 + L.P.K 0 1 * C.x1
      + L.P.outer 0 ≤ C.tot 0
  tot1 : L.c.launch 1 + cplusB * L.c.SigIn * C.ek 1
      + (L.P.K 1 0 * C.J * C.ek 0 + L.P.K 1 1 * C.J * C.ek 1) + (L.P.K 1 2 * C.x2 + L.P.K 1 3 * C.x3)
      + L.P.footw 1 * C.jf + GhL 1 0 * (C.J * C.ek 0 + D28pL * C.B 0 / surp 0) + L.P.outer 1 ≤ C.tot 1
  tot2 : L.c.launch 2 + cplusB * L.c.SigIn * C.ek 2
      + (L.P.K 2 0 * C.J * C.ek 0 + L.P.K 2 1 * C.J * C.ek 1 + L.P.K 2 2 * C.J * C.ek 2) + L.P.K 2 3 * C.x3
      + L.c.SigRs * C.ek 2 + L.P.footw 2 * C.jf + C.s33 + C.t223
      + (GhL 2 0 * (C.J * C.ek 0 + D28pL * C.B 0 / surp 0) + GhL 2 1 * (C.J * C.ek 1 + D28pL * C.B 1 / surp 1))
      + SA.abar * C.B 1 / bden + L.P.outer 2 ≤ C.tot 2
  wt0 : ∀ j < 3, 0 ≤ C.wt j
  wt : ∀ j < 3, C.tot j ≤ C.wt j ^ 2
  B : ∀ j < 3, (C.wt j + L.c.Phi j) ^ 2 ≤ C.B j

/-- `√x ≤ r` from `x ≤ y ≤ r²`, `0 ≤ r`. -/
theorem sqrt_le_wit {x y r : ℝ} (hxy : x ≤ y) (hy : y ≤ r ^ 2) (hr : 0 ≤ r) : √x ≤ r :=
  (Real.sqrt_le_sqrt hxy).trans ((Real.sqrt_le_left hr).2 hy)

theorem eps28_pos : 0 < eps28 := by norm_num [eps28]
theorem pExp_pos : 0 < pExp := by norm_num [pExp]
theorem surp_zero_pos' : 0 < surp 0 := surp_zero_pos
theorem log_two_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9


theorem mul2_le {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (na : 0 ≤ a) (nb : 0 ≤ b) : a * b ≤ a' * b' :=
  mul_le_mul ha hb nb (na.trans ha)

theorem mul3_le {a b c a' b' c' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) :
    a * b * c ≤ a' * b' * c' :=
  mul2_le (mul2_le ha hb na nb) hc (mul_nonneg na nb) nc

/-- The bounds of the cell-level intermediates (`UX:89–103`). -/
structure Inter (U : UData) (C : PUCert) : Prop where
  J : U.J ≤ C.J
  nJ : 0 ≤ U.J
  ek : ∀ j < 3, U.Ek j ≤ C.ek j
  nek : ∀ j < 3, 0 ≤ U.Ek j
  X1 : U.X1 ≤ C.x1
  nX1 : 0 ≤ U.X1
  X2 : U.X2 ≤ C.x2
  nX2 : 0 ≤ U.X2
  X3 : U.X3 ≤ C.x3
  nX3 : 0 ≤ U.X3
  JF : U.JF ≤ C.jf
  nJF : 0 ≤ U.JF
  S33 : U.S33 ≤ C.s33
  nS33 : 0 ≤ U.S33
  T223 : U.T223 ≤ C.t223
  nT223 : 0 ≤ U.T223

section
variable {U L : UData} {C : PUCert}

theorem inter_JEk (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) :
    U.J ≤ C.J ∧ 0 ≤ U.J ∧ (∀ j < 3, U.Ek j ≤ C.ek j) ∧ (∀ j < 3, 0 ≤ U.Ek j) := by
  have e28 := eps28_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold UData.J; exact (mul_le_mul_of_nonneg_left hUL.SigE e28.le).trans hC.J
  · unfold UData.J; have := hU.SigE; positivity
  · intro j hj
    unfold UData.Ek
    have h1 : U.Eh j * U.P.dU j ≤ L.Eh j * L.P.dU j := mul2_le (hUL.Eh j hj) (hUL.dU j hj) (hU.Eh j hj) (hU.dU j hj)
    have h2 := sqrt_le_wit h1 (hC.we j hj) (hC.we0 j hj)
    have := hC.ek j hj
    linarith [hUL.Eh j hj, hUL.dU j hj]
  · intro j hj; unfold UData.Ek; have := hU.Eh j hj; have := hU.dU j hj; positivity

theorem inter_X (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) :
    U.X1 ≤ C.x1 ∧ 0 ≤ U.X1 ∧ U.X2 ≤ C.x2 ∧ 0 ≤ U.X2 ∧ U.X3 ≤ C.x3 ∧ 0 ≤ U.X3 ∧ U.JF ≤ C.jf ∧ 0 ≤ U.JF := by
  obtain ⟨hJ, nJ, hE, nE⟩ := inter_JEk hUL hU hC
  have hp := pExp_pos
  have hdu0 := hUL.dU 0 (by norm_num); have ndu0 := hU.dU 0 (by norm_num)
  have nD : ∀ k < 2, 0 ≤ U.Dk k := fun k hk => by
    unfold UData.Dk; have := hU.SX; have := hU.C0 k hk; have := hU.C1 k hk; have := hU.SigX; positivity
  have hD1 : U.Dk 1 ≤ C.d1 := by
    unfold UData.Dk
    have h1 := mul2_le hUL.SX (hUL.C0 1 (by norm_num)) hU.SX (hU.C0 1 (by norm_num))
    have h2 := mul2_le (hUL.C1 1 (by norm_num)) hUL.SigX (hU.C1 1 (by norm_num)) hU.SigX
    linarith [hC.d1]
  have nD1 := nD 1 (by norm_num); have nD0 := nD 0 (by norm_num)
  have e1 := hE 1 (by norm_num); have e2 := hE 2 (by norm_num)
  have n1 := nE 1 (by norm_num); have n2 := nE 2 (by norm_num)
  refine ⟨(mul2_le hJ e1 nJ n1).trans hC.x1, by unfold UData.X1; positivity, ?_, ?_, ?_, ?_,
    (mul2_le hJ e2 nJ n2).trans hC.jf, by unfold UData.JF; positivity⟩
  · unfold UData.X2 UData.x2a; exact (min_le_left _ _).trans ((mul2_le hJ e2 nJ n2).trans hC.x2)
  · unfold UData.X2 UData.x2a UData.x2b; exact le_min (by positivity) (by positivity)
  · unfold UData.X3
    have ha : U.J * pExp ^ 6 * U.P.dU 0 ≤ C.J * pExp ^ 6 * L.P.dU 0 :=
      mul3_le hJ le_rfl hdu0 nJ (by positivity) ndu0
    have hw := sqrt_le_wit (mul2_le hD1 ha nD1 (by positivity)) hC.wx3 hC.wx30
    linarith [hC.x3]
  · unfold UData.X3; positivity

theorem inter_ST (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) :
    U.S33 ≤ C.s33 ∧ 0 ≤ U.S33 ∧ U.T223 ≤ C.t223 ∧ 0 ≤ U.T223 := by
  obtain ⟨hJ, nJ, hE, nE⟩ := inter_JEk hUL hU hC
  obtain ⟨-, -, -, -, hX3, nX3, hJF, nJF⟩ := inter_X hUL hU hC
  have e2 := hE 2 (by norm_num); have n2 := nE 2 (by norm_num)
  have hD := D28pL_pos
  have nJG : 0 ≤ U.JG := by unfold UData.JG; have := hU.Lmax; positivity
  have hJG : U.JG ≤ C.jg := by
    unfold UData.JG
    have h1 : U.P.Lmax ^ 2 ≤ L.P.Lmax ^ 2 := pow_le_pow_left₀ hU.Lmax hUL.Lmax 2
    have h2 := mul2_le h1 hJF (by positivity) nJF
    linarith [hC.jg]
  have hP2 : U.P2 ≤ C.p2 := by
    unfold UData.P2
    have h1 : 2 * U.P.R * D28pL ≤ 2 * L.P.R * D28pL := by have := hUL.R; nlinarith
    exact (mul2_le h1 e2 (by have := hU.R; positivity) n2).trans hC.p2
  have nP2 : 0 ≤ U.P2 := by unfold UData.P2; have := hU.R; positivity
  have nCjf : 0 ≤ C.jf := nJF.trans hJF
  have hl2 : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) log_two_lo
  refine ⟨?_, by unfold UData.S33; have := hU.c33; positivity, ?_, by unfold UData.T223; have := hU.c223; positivity⟩
  · unfold UData.S33
    have hsP : √U.P2 ≤ C.wp2 := sqrt_le_wit hP2 hC.wp2 hC.wp20
    have hrl : C.rl ≤ √(Real.log 2) := (Real.le_sqrt' hC.rl0).2 (hC.rl.trans log_two_lo.le)
    have hdiv : U.JF / √(Real.log 2) ≤ C.jf / C.rl := div_le_div₀ nCjf hJF hC.rl0 hrl
    have hr2 : √2 ≤ C.rt2 := sqrt_le_wit le_rfl hC.rt2 hC.rt20
    have hq1 : √(U.JF ^ 3 * U.JG) ≤ C.wqa :=
      sqrt_le_wit (mul2_le (pow_le_pow_left₀ nJF hJF 3) hJG (by positivity) nJG) hC.wqa hC.wqa0
    have hq2 : √(√(U.JF ^ 3 * U.JG)) ≤ C.wqb := sqrt_le_wit hq1 hC.wqb hC.wqb0
    have hin : U.JF / √(Real.log 2) + √2 * √(√(U.JF ^ 3 * U.JG)) ≤ C.jf / C.rl + C.rt2 * C.wqb := by
      have := mul2_le hr2 hq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _); linarith
    have h3 := mul3_le hUL.c33 hsP hin hU.c33 (Real.sqrt_nonneg _) (by positivity)
    exact h3.trans hC.s33
  · unfold UData.T223
    have hinv : U.JF / Real.log 2 ≤ C.jf / 0.6931471803 := div_le_div₀ nCjf hJF (by norm_num) log_two_lo.le
    have hg : √(U.JF * U.JG) ≤ C.wjg := sqrt_le_wit (mul2_le hJF hJG nJF nJG) hC.wjg hC.wjg0
    have h1 : √(U.P2 * (U.JF / Real.log 2 + 2 * √(U.JF * U.JG))) ≤ C.wt1 := by
      refine sqrt_le_wit ?_ hC.wt1 hC.wt10
      exact mul2_le hP2 (by linarith) nP2 (by positivity)
    have h2 : √U.X3 ≤ C.wsx := sqrt_le_wit hX3 hC.wsx hC.wsx0
    exact (mul3_le hUL.c223 h1 h2 hU.c223 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hC.t223

theorem inter_of (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) : Inter U C := by
  obtain ⟨a1, a2, a3, a4⟩ := inter_JEk hUL hU hC
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := inter_X hUL hU hC
  obtain ⟨c1, c2, c3, c4⟩ := inter_ST hUL hU hC
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, b8, c1, c2, c3, c4⟩

theorem Bj_le (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) (Bp : ℕ → ℝ) (j : ℕ) (hj : j < 3)
    (ht : U.tot Bp j ≤ C.tot j) : U.Bj Bp j ≤ C.B j := by
  unfold UData.Bj
  have hw : √(U.tot Bp j) ≤ C.wt j := sqrt_le_wit ht (hC.wt j hj) (hC.wt0 j hj)
  have h := add_le_add hw (hUL.Phi j hj)
  have n : 0 ≤ √(U.tot Bp j) + U.c.Phi j := add_nonneg (Real.sqrt_nonneg _) (hU.Phi j hj)
  exact (pow_le_pow_left₀ n h 2).trans (hC.B j hj)

theorem Bj_nonneg (Bp : ℕ → ℝ) (j : ℕ) (hU : UNn U) (hj : j < 3) : 0 ≤ U.Bj Bp j := by
  unfold UData.Bj; positivity

theorem tot0_le (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) (Bp : ℕ → ℝ) : U.tot Bp 0 ≤ C.tot 0 := by
  have I := inter_of hUL hU hC
  have e0 := I.ek 0 (by norm_num); have n0 := I.nek 0 (by norm_num)
  have hcp := cplusB_pos
  unfold UData.tot
  simp only [UData.inflowT, UData.rampET, UData.rampXT, UData.rsT, UData.footT, UData.S33T, UData.T223T,
    UData.coupT, UData.bT]
  have t1 := mul3_le le_rfl hUL.SigIn e0 hcp.le hU.SigIn n0
  have t2 := mul3_le (hUL.K 0 0 (by decide)) I.J e0 (hU.K 0 0 (by decide)) I.nJ n0
  have t3 := mul2_le (hUL.K 0 1 (by decide)) I.X1 (hU.K 0 1 (by decide)) I.nX1
  linarith [hC.tot0, hUL.launch 0 (by norm_num), hUL.outer 0 (by norm_num)]

theorem tot1_le (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) (Bp : ℕ → ℝ) (h0 : Bp 0 ≤ C.B 0) (n0 : 0 ≤ Bp 0) :
    U.tot Bp 1 ≤ C.tot 1 := by
  have I := inter_of hUL hU hC
  have e0 := I.ek 0 (by norm_num); have ne0 := I.nek 0 (by norm_num)
  have e1 := I.ek 1 (by norm_num); have ne1 := I.nek 1 (by norm_num)
  have hcp := cplusB_pos; have hs0 := surp_zero_pos; have hD := D28pL_pos; have hG := GhL_nonneg 1 0
  unfold UData.tot
  simp only [UData.inflowT, UData.rampET, UData.rampXT, UData.rsT, UData.footT, UData.S33T, UData.T223T,
    UData.coupT, UData.bT]
  have t1 := mul3_le le_rfl hUL.SigIn e1 hcp.le hU.SigIn ne1
  have t2 := mul3_le (hUL.K 1 0 (by decide)) I.J e0 (hU.K 1 0 (by decide)) I.nJ ne0
  have t3 := mul3_le (hUL.K 1 1 (by decide)) I.J e1 (hU.K 1 1 (by decide)) I.nJ ne1
  have t4 := mul2_le (hUL.K 1 2 (by decide)) I.X2 (hU.K 1 2 (by decide)) I.nX2
  have t5 := mul2_le (hUL.K 1 3 (by decide)) I.X3 (hU.K 1 3 (by decide)) I.nX3
  have t6 := mul2_le hUL.footw1 I.JF hU.footw1 I.nJF
  have c0 : D28pL * Bp 0 / surp 0 ≤ D28pL * C.B 0 / surp 0 := by gcongr
  have c1 : U.J * U.Ek 0 ≤ C.J * C.ek 0 := mul2_le I.J e0 I.nJ ne0
  have t7 : GhL 1 0 * (U.J * U.Ek 0 + D28pL * Bp 0 / surp 0) ≤ GhL 1 0 * (C.J * C.ek 0 + D28pL * C.B 0 / surp 0) :=
    mul_le_mul_of_nonneg_left (add_le_add c1 c0) hG
  linarith [hC.tot1, hUL.launch 1 (by norm_num), hUL.outer 1 (by norm_num)]

theorem tot2_le (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) (Bp : ℕ → ℝ) (h0 : Bp 0 ≤ C.B 0) (n0 : 0 ≤ Bp 0)
    (h1 : Bp 1 ≤ C.B 1) (n1 : 0 ≤ Bp 1) : U.tot Bp 2 ≤ C.tot 2 := by
  have I := inter_of hUL hU hC
  have e0 := I.ek 0 (by norm_num); have ne0 := I.nek 0 (by norm_num)
  have e1 := I.ek 1 (by norm_num); have ne1 := I.nek 1 (by norm_num)
  have e2 := I.ek 2 (by norm_num); have ne2 := I.nek 2 (by norm_num)
  have hcp := cplusB_pos; have hs0 := surp_zero_pos; have hs1 := surp_one_pos; have hD := D28pL_pos
  have hG0 := GhL_nonneg 2 0; have hG1 := GhL_nonneg 2 1; have hbd := bden_pos; have hab := abar_pos
  unfold UData.tot
  simp only [UData.inflowT, UData.rampET, UData.rampXT, UData.rsT, UData.footT, UData.S33T, UData.T223T,
    UData.coupT, UData.bT]
  have t1 := mul3_le le_rfl hUL.SigIn e2 hcp.le hU.SigIn ne2
  have t2 := mul3_le (hUL.K 2 0 (by decide)) I.J e0 (hU.K 2 0 (by decide)) I.nJ ne0
  have t3 := mul3_le (hUL.K 2 1 (by decide)) I.J e1 (hU.K 2 1 (by decide)) I.nJ ne1
  have t4 := mul3_le (hUL.K 2 2 (by decide)) I.J e2 (hU.K 2 2 (by decide)) I.nJ ne2
  have t5 := mul2_le (hUL.K 2 3 (by decide)) I.X3 (hU.K 2 3 (by decide)) I.nX3
  have t6 := mul2_le hUL.SigRs e2 hU.SigRs ne2
  have t7 := mul2_le hUL.footw2 I.JF hU.footw2 I.nJF
  have c0 : D28pL * Bp 0 / surp 0 ≤ D28pL * C.B 0 / surp 0 := by gcongr
  have c1 : D28pL * Bp 1 / surp 1 ≤ D28pL * C.B 1 / surp 1 := by gcongr
  have d0 : U.J * U.Ek 0 ≤ C.J * C.ek 0 := mul2_le I.J e0 I.nJ ne0
  have d1 : U.J * U.Ek 1 ≤ C.J * C.ek 1 := mul2_le I.J e1 I.nJ ne1
  have t8 : GhL 2 0 * (U.J * U.Ek 0 + D28pL * Bp 0 / surp 0) ≤ GhL 2 0 * (C.J * C.ek 0 + D28pL * C.B 0 / surp 0) :=
    mul_le_mul_of_nonneg_left (add_le_add d0 c0) hG0
  have t9 : GhL 2 1 * (U.J * U.Ek 1 + D28pL * Bp 1 / surp 1) ≤ GhL 2 1 * (C.J * C.ek 1 + D28pL * C.B 1 / surp 1) :=
    mul_le_mul_of_nonneg_left (add_le_add d1 c1) hG1
  have t10 : SA.abar * Bp 1 / bden ≤ SA.abar * C.B 1 / bden := by gcongr
  linarith [hC.tot2, hUL.launch 2 (by norm_num), hUL.outer 2 (by norm_num), I.S33, I.T223]

/-- **The certificate theorem** (contains `centreB_mono`). -/
theorem centreB_le_cert (hUL : ULe U L) (hU : UNn U) (hC : C.Valid L) :
    centreB U 0 ≤ C.B 0 ∧ centreB U 1 ≤ C.B 1 ∧ centreB U 2 ≤ C.B 2 := by
  have hB0 : U.B0 ≤ C.B 0 := Bj_le hUL hU hC _ 0 (by norm_num) (tot0_le hUL hU hC _)
  have nB0 : 0 ≤ U.B0 := Bj_nonneg _ 0 hU (by norm_num)
  have hB1 : U.B1 ≤ C.B 1 := Bj_le hUL hU hC _ 1 (by norm_num) (tot1_le hUL hU hC _ hB0 nB0)
  have nB1 : 0 ≤ U.B1 := Bj_nonneg _ 1 hU (by norm_num)
  have hB2 : U.B2 ≤ C.B 2 :=
    Bj_le hUL hU hC _ 2 (by norm_num) (tot2_le hUL hU hC (fun k => match k with | 0 => U.B0 | _ => U.B1) hB0 nB0 hB1 nB1)
  exact ⟨hB0, hB1, hB2⟩

end

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.centreB_le_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms centreB_le_cert

set_option pp.parens true in
#print PUCert.Valid
set_option pp.parens true in
#check @centreB_le_cert

end CWFlow.Hairclip.Step3.LemmaU.PU
