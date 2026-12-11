import CWFlow.Hairclip.LemmaU.QHLink

/-!
# Lemma U, unit PU-S (1/3): the closed form `centreB` of Prop. U (the per-centre bound `𝔅_j`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_PUS/` (plan `TAKEOVER/LU_PLAN/LU_PLAN.md` §2, unit PU-S).
`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`;
`UX:n` = `s1spec/step3nl_v4c_uexport/tools/u_exact.py`, line `n` (the exact closure that `replay_v2` runs, sha256
`5de89d72…`); `RP:n` = `s1spec/step3nl_v4c_uexport/tools/replay_v2.py`, line `n`.

**`centreB U j` is a term-by-term transcription of `UX:87–122`** (Prop. U, `LU:259–276`), with exact real arithmetic:

* every rational square-root witness `sq_up(x)` of `UX` is `Real.sqrt x` here (`UX` proves `r ≥ √x` for its witness `r`,
  so the Lean value is `≤` the gate value node by node);
* the two occurrences of `ln 2` (`UX:100`, `UX:103`, there the lower bound `LN2lo = 0.6931471803`) are the exact
  `Real.log 2` here (Lemma S on `I = [ln 28, ln 56]`, `ℓ = ln 2`, `LU:329`);
* the witness form of the Minkowski squares is kept literally: `E^k_j = Ê_j + δU_j + 2√(Ê_j δU_j)` (`UX:74`), the two
  `𝒳` squares (`UX:94`, `UX:97`) and the late launch (`UX:118`), not `(√a + √b)²`;
* the terms are summed in the order of the `UX` dict `d` (`UX:106–112`): launch, inflow, rampE, rampX, rs, foot, S33,
  T223, coupling, b, outer; then `B_j = (√tot_j + Φ_j)²` (`UX:114`).

**Fixed literals** (G-PU request, `TAKEOVER/LU_PU/GPU_REPORT.md` §4): `Ĝ_jk` (`GhL`, = `NumUHair.lit_Ghat_jk`),
`D(28)φ(28)` (`D28pL`), `Γ₁(Θ)` (`Gam1L`), `φ(28)` (`phi28L`) are fixed numbers, so the denominators `s₀, s₁` (`surp`)
and `b_den` are fixed positive literals (`surp_zero_pos`, `surp_one_pos`, `bden_pos`, proved below). **`s₂ < 0`**
(`surp_two_neg`): level 2 never divides by it and keeps no damping term (`retS 2 = 0`, `LU:263` `[j ≤ 1]`).
The remaining field constants (`K_jk`, `footw`, `c33`, `c223`, `L_max`, `R`, `Δ_j`, `δU_j`, `C_A^D`, `q^D`, `Δ^in_j`,
`∫We^{-2σ}`, `e^{0.6}`, `c′_j`) are the record `PUConsts`; `puLit` is the record of their `NumUHair` literals.
The per-centre data (sweeps, launch, `Φ`) are the record `CellData`; the Lemma S(A)/Lemma D constants are
`Eh, C0, C1 : ℕ → ℝ` (`K.Eh, K.C0, K.C1` of `BSConsts`).

No proof obligations here besides sign facts of fixed literals. Monotonicity in `CellData` (`centreB_mono`) and the
per-cell arithmetic are unit G-PU (`PUArith`).
-/

open Real

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### Fixed literals (field literals of `NumUHair` / `QHair`) -/

/-- `Ĝ_jk`, `k ≤ j` (`UX:71` `GH = F['GH']`, `RP:105` `L['Ghat_jk']`): the derived literals `NumUHair.lit_Ghat_jk`
(`LU:313`, merged Young route at level 2). Entries with `k > j` are never used (`0`). -/
def GhL : ℕ → ℕ → ℝ
  | 0, 0 => lit_Ghat_00
  | 1, 0 => lit_Ghat_10
  | 1, 1 => lit_Ghat_11
  | 2, 0 => lit_Ghat_20
  | 2, 1 => lit_Ghat_21
  | 2, 2 => lit_Ghat_22
  | _, _ => 0

/-- `D(28)φ(28) ≤ 1.58762` (`UX:71` `D28p`; field `D28phi28`). -/
def D28pL : ℝ := 1.58762e0

/-- `Γ₁(Θ) ≤ 4.00000000000000000000054` (`UX:77` `F['Gam1']`; field `Gamma1_Theta`). -/
def Gam1L : ℝ := 4.00000000000000000000054e0

/-- `φ(28) ≤ 1.0000358` (`UX:83`, node (R2); field `phi28`). -/
def phi28L : ℝ := 1.0000358e0

theorem D28pL_eq : D28pL = QHair.D28phi28 := rfl
theorem Gam1L_eq : Gam1L = QHair.Gamma1_Theta := rfl
theorem phi28L_eq : phi28L = QHair.phi28 := rfl

/-! ### Fixed constants of the closure (`UX:66–70`) -/

/-- `U_max = 0.09` (`RP:97`, `LU:107`). -/
def UmaxU : ℝ := 9 / 100

/-- `ε(28) = 28⁻⁴` (`UX:68`). -/
def eps28 : ℝ := 1 / 28 ^ 4

/-- `c⁻ = ¼ − ā` (`UX:70`; `ā = SA.abar`, `UX:66`). -/
def cminU : ℝ := 1 / 4 - SA.abar

/-- `c⁺_b = ¼ + ā + b̄/28`, `b̄ = ā` (`UX:66`, `UX:70`; `LU:126`). -/
def cplusB : ℝ := 1 / 4 + SA.abar + SA.abar / 28

/-- `s_k = (1 − 4ā)g − Ĝ_kk D(28)φ(28)` (`UX:75` `surp`; `LU:256`). Positive for `k = 0, 1`, negative for `k = 2`. -/
def surp (k : ℕ) : ℝ := (1 - 4 * SA.abar) * gU - GhL k k * D28pL

/-- `C_j = Γ₁(Θ) + |2j − 1| + δ_{j2}` (`LU:118`; `UX:77` `C1b = Γ₁ + 1`, `C2b = Γ₁ + 4`). -/
def CjU : ℕ → ℝ
  | 0 => Gam1L + 1
  | 1 => Gam1L + 1
  | _ => Gam1L + 4

/-- The retained absorber coefficient `c⁻K_b − b̄(C_j + K_b/28)` (`LU:263`, Lemma T(iii) `LU:122`). -/
def absCoef (j : ℕ) : ℝ := cminU * Kb - SA.abar * (CjU j + Kb / 28)

/-- `b_den = c⁻K_b − b̄(C₁ + K_b/28)` (`UX:78`, verbatim). -/
def bden : ℝ := cminU * Kb - SA.abar * ((Gam1L + 1) + Kb / 28)

/-- The b-absorber factor `c⁻K_b / (2b̄(C₂ + K_b/28))` (`UX:79`; node `≥ 71`, `UX:82`). -/
def babs : ℝ := cminU * Kb / (2 * SA.abar * ((Gam1L + 4) + Kb / 28))

/-- The retained damping coefficient `s_j [j ≤ 1]` (`LU:263`). -/
def retS : ℕ → ℝ
  | 0 => surp 0
  | 1 => surp 1
  | _ => 0

theorem absCoef_one : absCoef 1 = bden := rfl

/-! ### Variable field constants -/

/-- The field constants of the closure other than the fixed literals (`UX:71–72`, `RP:104–107`, `RP:98–100`). -/
structure PUConsts where
  /-- `K_jk` (`UX:107–108`; `lit_K_jk`): keys `(0,0),(0,1),(1,0..3),(2,0..3)`. -/
  K : ℕ → ℕ → ℝ
  /-- `footw_j` (`UX:110`; `footw_0 = 0`). -/
  footw : ℕ → ℝ
  /-- `c₃₃` (`UX:102`). -/
  c33 : ℝ
  /-- `c₂₂₃` (`UX:103`). -/
  c223 : ℝ
  /-- `L_max` (`UX:98`). -/
  Lmax : ℝ
  /-- `R` (`UX:98`, `R_ratio`). -/
  R : ℝ
  /-- `Δ_j` (`UX:112` `outer`; fields `outer_j`). -/
  outer : ℕ → ℝ
  /-- `δU_j` (`UX:72`; fields `deltaU_j`). -/
  dU : ℕ → ℝ
  /-- `C_A^D` (`UX:118`). -/
  CAD : ℝ
  /-- `q^D` (`UX:118`). -/
  qD : ℝ
  /-- `Δ^in_j` (`UX:118`). -/
  Din : ℕ → ℝ
  /-- `∫W(σ)e^{−2σ}dσ` (`RP:99`). -/
  intW : ℝ
  /-- `e^{0.6}` (`RP:100`). -/
  exp06 : ℝ
  /-- `c′_j` (`RP:100`). -/
  cprime : ℕ → ℝ

/-- **The literal record** (`NumUHair` literals; `RP:104–107`). -/
def puLit : PUConsts where
  K := fun j k => match j, k with
    | 0, 0 => lit_K_00 | 0, 1 => lit_K_01
    | 1, 0 => lit_K_10 | 1, 1 => lit_K_11 | 1, 2 => lit_K_12 | 1, 3 => lit_K_13
    | 2, 0 => lit_K_20 | 2, 1 => lit_K_21 | 2, 2 => lit_K_22 | 2, 3 => lit_K_23
    | _, _ => 0
  footw := fun j => match j with | 0 => 0 | 1 => lit_footw_1 | _ => lit_footw_2
  c33 := lit_c33
  c223 := lit_c223
  Lmax := QHair.L_max
  R := QHair.R_ratio
  outer := fun j => match j with | 0 => QHair.outer_0 | 1 => QHair.outer_1 | _ => QHair.outer_2
  dU := fun j => match j with | 0 => QHair.deltaU_0 | 1 => QHair.deltaU_1 | _ => QHair.deltaU_2
  CAD := QHair.CA_D
  qD := QHair.qD
  Din := fun j => match j with | 0 => QHair.Delta_in_0 | 1 => QHair.Delta_in_1 | _ => QHair.Delta_in_2
  intW := QHair.int_W_em2s
  exp06 := QHair.exp_0p6
  cprime := fun j => match j with | 0 => QHair.cprime_0 | 1 => QHair.cprime_1 | _ => QHair.cprime_2

/-! ### Per-centre data -/

/-- The per-centre (per-cell) data of the closure (`UX:88` sweeps `s = sw[swk]`, `UX:87` `launch`, `Ph`). -/
structure CellData where
  /-- `Σ_in` (`LU:204`). -/
  SigIn : ℝ
  /-- `Σ_E` (`LU:204`). -/
  SigE : ℝ
  /-- `Σ_X` (`LU:203`). -/
  SigX : ℝ
  /-- `Σ^{(2)}_rs` (`LU:205`). -/
  SigRs : ℝ
  /-- `S_X = m̄(0)` (`LU:203`). -/
  SX : ℝ
  /-- `𝓛_j` (`LU:265`, Lemma launch). -/
  launch : ℕ → ℝ
  /-- `Φ_j` (`LU:275`). -/
  Phi : ℕ → ℝ

/-- Lemma launch (a), present centres: `c₂H_{2,j} + c₃H_{3,j}` (`UX:121`; `LU:145`). -/
def launchPresent (c2 c3 : ℝ) (j : ℕ) : ℝ := c2 * H2thr j + c3 * H3thr j

/-- Lemma launch (b), late centres, witness form (`UX:118`, verbatim):
`Ê_j C_A^D + Δ^in_j + 2√(C_A^D Ê_j Δ^in_j) + q^D·2B̂_j` (`LU:151`, `B̂′ = 2B̂`). -/
def launchLate (P : PUConsts) (Eh Bh : ℕ → ℝ) (j : ℕ) : ℝ :=
  Eh j * P.CAD + P.Din j + 2 * √(P.CAD * Eh j * P.Din j) + P.qD * 2 * Bh j

/-- `Φ_j(y_c)` (`RP:98–100`, verbatim; `LU:275`):
`[ā·1.0246·U_max/y_c·√(D28φ28·∫We^{−2σ}) + c′_j U_max e^{0.6} √(D28φ28)/(4·28⁴)·(28/y_c)²] / (¼ − ā)`. -/
def PhiOf (P : PUConsts) (yc : ℝ) (j : ℕ) : ℝ :=
  (SA.abar * pExp * UmaxU / yc * √(D28pL * P.intW)
      + P.cprime j * UmaxU * P.exp06 * √D28pL / (4 * 28 ^ 4) * (28 / yc) ^ 2) / cminU

/-- All inputs of one centre's closure. -/
structure UData where
  P : PUConsts
  Eh : ℕ → ℝ
  C0 : ℕ → ℝ
  C1 : ℕ → ℝ
  c : CellData

namespace UData

variable (U : UData)

/-- `E^k_j = Ê_j + δU_j + 2√(Ê_j δU_j)` (`UX:74`). -/
def Ek (j : ℕ) : ℝ := U.Eh j + U.P.dU j + 2 * √(U.Eh j * U.P.dU j)

/-- `J = ε(28) Σ_E` (`UX:89`). -/
def J : ℝ := eps28 * U.c.SigE

/-- `𝒟_k = S_X C0_k + C1_k Σ_X`, `k = 0, 1` (`UX:90`; Prop. Xterm `LU:213`). -/
def Dk (k : ℕ) : ℝ := U.c.SX * U.C0 k + U.C1 k * U.c.SigX

/-- `𝒳₁ = J E^k_1` (`UX:91`). -/
def X1 : ℝ := U.J * U.Ek 1

/-- First branch of `𝒳₂`: `J E^k_2` (`UX:92`). -/
def x2a : ℝ := U.J * U.Ek 2

/-- Second branch of `𝒳₂`: `𝒟₀ + J p⁴δU₀ + 2√(𝒟₀ · J p⁴δU₀)` (`UX:93–94`). -/
def x2b : ℝ := U.Dk 0 + U.J * pExp ^ 4 * U.P.dU 0 + 2 * √(U.Dk 0 * (U.J * pExp ^ 4 * U.P.dU 0))

/-- `𝒳₂ = min(·,·)` (`UX:95`). -/
def X2 : ℝ := min U.x2a U.x2b

/-- `𝒳₃ = 𝒟₁ + J p⁶δU₀ + 2√(𝒟₁ · J p⁶δU₀)` (`UX:96–97`). -/
def X3 : ℝ := U.Dk 1 + U.J * pExp ^ 6 * U.P.dU 0 + 2 * √(U.Dk 1 * (U.J * pExp ^ 6 * U.P.dU 0))

/-- `J_F = J E^k_2` (`UX:98`). -/
def JF : ℝ := U.J * U.Ek 2

/-- `J_G = 2(𝒳₃ + L_max² J_F/4)` (`UX:98`). -/
def JG : ℝ := 2 * (U.X3 + U.P.Lmax ^ 2 * U.JF / 4)

/-- `P₂ = 2R D(28)φ(28) E^k_2` (`UX:98`). -/
def P2 : ℝ := 2 * U.P.R * D28pL * U.Ek 2

/-- `𝒮₃₃ = c₃₃ √P₂ (J_F/√ln2 + √2 (J_F³J_G)^{1/4})` (`UX:99–102`; `(·)^{1/4} = √√·`). -/
def S33 : ℝ := U.P.c33 * √U.P2 * (U.JF / √(Real.log 2) + √2 * √(√(U.JF ^ 3 * U.JG)))

/-- `𝒯₂₂₃ = c₂₂₃ √(P₂(J_F/ln2 + 2√(J_F J_G))) √𝒳₃` (`UX:103`). -/
def T223 : ℝ := U.P.c223 * √(U.P2 * (U.JF / Real.log 2 + 2 * √(U.JF * U.JG))) * √U.X3

/-- inflow `c⁺_b Σ_in E^k_j` (`UX:106`). -/
def inflowT (j : ℕ) : ℝ := cplusB * U.c.SigIn * U.Ek j

/-- `rampE_j = Σ_{k ≤ j} K_jk J E^k_k` (`UX:107`; keys of `K[j]`). -/
def rampET : ℕ → ℝ
  | 0 => U.P.K 0 0 * U.J * U.Ek 0
  | 1 => U.P.K 1 0 * U.J * U.Ek 0 + U.P.K 1 1 * U.J * U.Ek 1
  | _ => U.P.K 2 0 * U.J * U.Ek 0 + U.P.K 2 1 * U.J * U.Ek 1 + U.P.K 2 2 * U.J * U.Ek 2

/-- `rampX_j = Σ_{k > j} K_jk 𝒳_k` (`UX:108`). -/
def rampXT : ℕ → ℝ
  | 0 => U.P.K 0 1 * U.X1
  | 1 => U.P.K 1 2 * U.X2 + U.P.K 1 3 * U.X3
  | _ => U.P.K 2 3 * U.X3

/-- `rs_j = [j = 2] Σ_rs E^k_2` (`UX:109`). -/
def rsT : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => U.c.SigRs * U.Ek 2

/-- `foot_j = [j ≥ 1] footw_j J_F` (`UX:110`). -/
def footT : ℕ → ℝ
  | 0 => 0
  | j => U.P.footw j * U.JF

/-- `S33_j = [j = 2] 𝒮₃₃` (`UX:110`). -/
def S33T : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => U.S33

/-- `T223_j = [j = 2] 𝒯₂₂₃` (`UX:110`). -/
def T223T : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => U.T223

/-- `coupling_j = Σ_{k<j} Ĝ_jk (J E^k_k + D28φ28 B_k/s_k)` (`UX:111`), `Bp` = the lower levels' `B_k`. -/
def coupT (Bp : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => GhL 1 0 * (U.J * U.Ek 0 + D28pL * Bp 0 / surp 0)
  | _ => GhL 2 0 * (U.J * U.Ek 0 + D28pL * Bp 0 / surp 0) + GhL 2 1 * (U.J * U.Ek 1 + D28pL * Bp 1 / surp 1)

/-- `b_j = [j = 2] b̄ B₁/b_den` (`UX:112`). -/
def bT (_U : UData) (Bp : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | _ => SA.abar * Bp 1 / bden

/-- `tot_j` (`UX:113`), the sum of the `d` dict in its order. -/
def tot (Bp : ℕ → ℝ) (j : ℕ) : ℝ :=
  U.c.launch j + U.inflowT j + U.rampET j + U.rampXT j + U.rsT j + U.footT j + U.S33T j + U.T223T j
    + U.coupT Bp j + U.bT Bp j + U.P.outer j

/-- `B_j = (√tot_j + Φ_j)²` (`UX:114`). -/
def Bj (Bp : ℕ → ℝ) (j : ℕ) : ℝ := (√(U.tot Bp j) + U.c.Phi j) ^ 2

/-- `B₀`. -/
def B0 : ℝ := U.Bj (fun _ => 0) 0
/-- `B₁` (uses `B₀`). -/
def B1 : ℝ := U.Bj (fun _ => U.B0) 1
/-- `B₂` (uses `B₀`, `B₁`). -/
def B2 : ℝ := U.Bj (fun k => match k with | 0 => U.B0 | _ => U.B1) 2

end UData

/-- **`centreB U j`** = `B_j` of `UX:87–122` at the inputs `U` (Prop. U `𝔅_j`, `LU:259`). -/
def centreB (U : UData) : ℕ → ℝ
  | 0 => U.B0
  | 1 => U.B1
  | _ => U.B2

/-! ### Sign facts of the fixed literals (`UX:80–84`) -/

theorem surp_zero_pos : 0 < surp 0 := by
  norm_num [surp, GhL, D28pL, lit_Ghat_00, SA.abar, gU]

theorem surp_one_pos : 0 < surp 1 := by
  norm_num [surp, GhL, D28pL, lit_Ghat_11, SA.abar, gU]

/-- `s₂ < 0` (G-PU: `−183039`): never divided by, never retained. -/
theorem surp_two_neg : surp 2 < 0 := by
  norm_num [surp, GhL, D28pL, lit_Ghat_22, SA.abar, gU]

theorem bden_pos : 0 < bden := by
  norm_num [bden, cminU, Gam1L, Kb, SA.abar]

theorem absCoef_pos (j : ℕ) : 0 < absCoef j := by
  rcases j with _ | _ | j <;> norm_num [absCoef, CjU, cminU, Gam1L, Kb, SA.abar]

theorem retS_nonneg (j : ℕ) : 0 ≤ retS j := by
  rcases j with _ | _ | j
  · exact surp_zero_pos.le
  · exact surp_one_pos.le
  · simp [retS]

theorem GhL_nonneg (j k : ℕ) : 0 ≤ GhL j k := by
  unfold GhL
  split <;> norm_num [lit_Ghat_00, lit_Ghat_10, lit_Ghat_11, lit_Ghat_20, lit_Ghat_21, lit_Ghat_22]

theorem cplusB_pos : 0 < cplusB := by norm_num [cplusB, SA.abar]
theorem cminU_pos : 0 < cminU := by norm_num [cminU, SA.abar]
theorem D28pL_pos : 0 < D28pL := by norm_num [D28pL]
theorem abar_pos : 0 < SA.abar := by norm_num [SA.abar]

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.absCoef_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms absCoef_pos
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.surp_two_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms surp_two_neg
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.GhL_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GhL_nonneg

set_option pp.parens true in
#print UData.tot
set_option pp.parens true in
#print UData.Bj
set_option pp.parens true in
#print centreB

end CWFlow.Hairclip.Step3.LemmaU.PU
