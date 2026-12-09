import CWFlow.Hairclip.H6.EndFace
import CWFlow.Hairclip.Zone3V2.Lit

/-!
# Zone III v2, N1 and N5: the restated H6 closure numbers

`Z0/Z0_REVIEW.md` §2.1–2.2 with the final choices of gate GZ-H6 (`GZ_H6/GZ_H6_REPORT.md`, `out/LITERAL_TABLE.md`).

* The closure formulas `coneSlope2`, `coneK2_2`, `coneK3_2`, `farSlope2`, `farK2_2`, `farK3_2`: those of
  `H6/EndFace.lean` (drift `1.6·10⁻⁵`, `8·10⁻⁵`; `sCovDrift`, `kCovCDrift`, `kCovFDrift` unchanged) with the
  **restated `K₃` pieces**: cone `100 / 85 / 115` (members 300, 380, far 490), far `100 / 85` (cone members),
  `232` (own member) and **two side members of length `120` each** (Z0 finding D1: two far pieces of length 226
  cannot cover a far base).
* N1 `h6_numbers_v2`: at `devC`, `devF` and the strip literals `(sS, kS, nS) = (0.163, 0.051, 0.0589)`, the six
  closure outputs are `≤ (0.163, 0.07074, 0.07549)` (cone), `≤ (0.08756, 0.1315, 0.1662)` (far).
* N5 `h6_strict_v2`: the margin factors `×1.53, ×2.54, ×2.38, ×2.85, ×2.28, ×1.80` (decoration; only
  `σ ≤ ¼`, `κ₂, κ₃ ≤ K` are consumed, `H6.OBounds.oApriori`).

All proofs are closed arithmetic (`norm_num` on the reused bounds of `H6/Numbers.lean`, `H6/EndFace.lean`).
-/

open Real

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open Step3 H6

/-! ### The restated closure formulas -/

/-- Cone slope: covered points (`sCovDrift`) and the strip (`sS`). Same as `H6.coneSlopeDrift`. -/
def coneSlope2 (dc df : Dev) (sS : ℝ) : ℝ := coneSlopeDrift dc df dAng sS

/-- Cone `K₂`. Same as `H6.coneK2Drift`. -/
def coneK2_2 (dc df : Dev) (kS : ℝ) : ℝ := coneK2Drift dc df dAng dCurv kS

/-- Cone `K₃`: the strip `nS`, the pieces of members 300 (length `100`), 380 (`85`) and far 490 (`115`). -/
def coneK3_2 (dc df : Dev) (nS : ℝ) : ℝ :=
  √(nS ^ 2
    + piece 50 (sCovDrift dc df dAng) (kCovCDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1)
        lenC300 ^ 2
    + piece 50 (sCovDrift dc df dAng) (kCovCDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1)
        lenC380 ^ 2
    + piece 50 (sCovDrift dc df dAng) (kCovCDrift dc df dCurv) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1)
        lenC490 ^ 2)

/-- Far slope. Same as `H6.farSlopeDrift`. -/
def farSlope2 (dc df : Dev) : ℝ := farSlopeDrift dc df dAng

/-- Far `K₂`. Same as `H6.farK2Drift`. -/
def farK2_2 (dc df : Dev) : ℝ := farK2Drift dc df dAng dCurv

/-- Far `K₃`: cone pieces `100`, `85`, the own piece `232` and two side pieces `120`. -/
def farK3_2 (dc df : Dev) : ℝ :=
  √(piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1)
        lenF300 ^ 2
    + piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1)
        lenF380 ^ 2
    + piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1)
        lenFown ^ 2
    + 2 * piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1)
        lenFside ^ 2)

/-! ### N1 -/

private lemma sq1_sCovD : sq1 (sCovDrift devC devF 1.6e-5) ≤ 1.007667 :=
  (sq1_le sCovDrift_bounds.1 sCovDrift_bounds.2).trans (by norm_num)

private lemma pieceB {Lx kx Lm len K R P Q Sm sm g3m : ℝ} (hk0 : 0 ≤ kx) (hk : kx ≤ K)
    (hsm0 : 0 ≤ sm) (hsm : sm ≤ Sm) (hR : √(√(sq1 sm)) ≤ R) (hL : 0 ≤ Lx / Lm) (hP : p32 (Lx / Lm) ≤ P)
    (hQ : √(len / Lx) ≤ Q) (hg : 0 ≤ g3m) :
    0 ≤ piece Lx (sCovDrift devC devF 1.6e-5) kx Lm (4 / 1000) g3m sm len ∧
      piece Lx (sCovDrift devC devF 1.6e-5) kx Lm (4 / 1000) g3m sm len ≤
        1.007667 ^ 2 * (R * P * (4 / 1000 + g3m) + 3 * (0.08756 + Sm) * K ^ 2 * Q) :=
  ⟨piece_nonneg hL (by linarith [sCovDrift_bounds.1]) (by linarith),
    piece_le sCovDrift_bounds.1 sCovDrift_bounds.2 hsm0 hsm hk0 hk sq1_sCovD hR hL hP hQ (by linarith)⟩

private lemma kC0 : 0 ≤ kCovCDrift devC devF 8e-5 := by unfold kCovCDrift; linarith [kCovC_le.1]
private lemma kC1 : kCovCDrift devC devF 8e-5 ≤ 0.06993 := by unfold kCovCDrift; linarith [kCovC_le.2]
private lemma kF0 : 0 ≤ kCovFDrift devC devF 8e-5 := by
  unfold kCovFDrift; norm_num [coneFam, farFam]; linarith [kCovF_le.1]
private lemma kF1 : kCovFDrift devC devF 8e-5 ≤ 0.12999 := by
  unfold kCovFDrift; norm_num [coneFam, farFam]; linarith [kCovF_le.2]

theorem coneK3_2_le : coneK3_2 devC devF nSLit ≤ coneK3Lit := by
  unfold coneK3_2 dAng dCurv lenC300 lenC380 lenC490 nSLit coneK3Lit
  rw [n3_eq, n3f_eq]
  obtain ⟨a0, a1⟩ := pieceB (Lx := 50) (Lm := 50) (len := 100) (Q := 1.41422) (P := 1)
    (g3m := devC.d3) kC0 kC1 smc_bounds.1 smc_bounds.2 R_c (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨b0, b1⟩ := pieceB (Lx := 50) (Lm := 50) (len := 85) (Q := 1.30385) (P := 1)
    (g3m := devC.d3) kC0 kC1 smc_bounds.1 smc_bounds.2 R_c (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨c0, c1⟩ := pieceB (Lx := 50) (Lm := 113) (len := 115) (Q := 1.51658)
    (P := 50 / 113 * 0.6652) (g3m := devF.d3) kC0 kC1 smf_bounds.1 smf_bounds.2 R_f (by norm_num) P_cf
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  have a2 := a1.trans (show _ ≤ (0.032088 : ℝ) by norm_num [devC])
  have b2 := b1.trans (show _ ≤ (0.031801 : ℝ) by norm_num [devC])
  have c2 := c1.trans (show _ ≤ (0.013697 : ℝ) by norm_num [devF])
  apply sqrt_le_q (by norm_num)
  have := pow_le_pow_left₀ a0 a2 2
  have := pow_le_pow_left₀ b0 b2 2
  have := pow_le_pow_left₀ c0 c2 2
  nlinarith

theorem farK3_2_le : farK3_2 devC devF ≤ farK3Lit := by
  unfold farK3_2 dAng dCurv lenF300 lenF380 lenFown lenFside farK3Lit
  rw [n3_eq, n3f_eq]
  obtain ⟨a0, a1⟩ := pieceB (Lx := 113) (Lm := 50) (len := 100) (Q := 0.94073)
    (P := 113 / 50 * 1.50334) (g3m := devC.d3) kF0 kF1 smc_bounds.1 smc_bounds.2 R_c (by norm_num) P_fc
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨b0, b1⟩ := pieceB (Lx := 113) (Lm := 50) (len := 85) (Q := 0.86731)
    (P := 113 / 50 * 1.50334) (g3m := devC.d3) kF0 kF1 smc_bounds.1 smc_bounds.2 R_c (by norm_num) P_fc
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨c0, c1⟩ := pieceB (Lx := 113) (Lm := 113) (len := 232) (Q := 1.43287) (P := 1)
    (g3m := devF.d3) kF0 kF1 smf_bounds.1 smf_bounds.2 R_f (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  obtain ⟨d0, d1⟩ := pieceB (Lx := 113) (Lm := 113) (len := 120) (Q := 1.03051) (P := 1)
    (g3m := devF.d3) kF0 kF1 smf_bounds.1 smf_bounds.2 R_f (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  have a2 := a1.trans (show _ ≤ (0.104966 : ℝ) by norm_num [devC])
  have b2 := b1.trans (show _ ≤ (0.104305 : ℝ) by norm_num [devC])
  have c2 := c1.trans (show _ ≤ (0.046019 : ℝ) by norm_num [devF])
  have d2 := d1.trans (show _ ≤ (0.042457 : ℝ) by norm_num [devF])
  apply sqrt_le_q (by norm_num)
  have := pow_le_pow_left₀ a0 a2 2
  have := pow_le_pow_left₀ b0 b2 2
  have := pow_le_pow_left₀ c0 c2 2
  have := pow_le_pow_left₀ d0 d2 2
  nlinarith

theorem coneK2_2_le : coneK2_2 devC devF kSLit ≤ coneK2Lit := by
  unfold coneK2_2 coneK2Drift dAng dCurv kSLit coneK2Lit
  refine max_le ?_ (by norm_num)
  have hp32 : p32 (sq1 (sCovDrift devC devF 1.6e-5)) ≤ 1.007667 * 1.003835 :=
    (p32_mono (sq1_nonneg _) sq1_sCovD).trans
      (p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num)))
  calc p32 (sq1 (sCovDrift devC devF 1.6e-5)) * kCovCDrift devC devF 8e-5
      ≤ (1.007667 * 1.003835) * 0.06993 := mul_le_mul hp32 kC1 kC0 (by norm_num)
    _ ≤ 0.07074 := by norm_num

theorem farK2_2_le : farK2_2 devC devF ≤ farK2Lit := by
  unfold farK2_2 farK2Drift dAng dCurv farK2Lit
  have hp32 : p32 (sq1 (sCovDrift devC devF 1.6e-5)) ≤ 1.007667 * 1.003835 :=
    (p32_mono (sq1_nonneg _) sq1_sCovD).trans
      (p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num)))
  calc p32 (sq1 (sCovDrift devC devF 1.6e-5)) * kCovFDrift devC devF 8e-5
      ≤ (1.007667 * 1.003835) * 0.12999 := mul_le_mul hp32 kF1 kF0 (by norm_num)
    _ ≤ 0.1315 := by norm_num

theorem coneSlope2_le : coneSlope2 devC devF sSLit ≤ coneSlopeLit := by
  unfold coneSlope2 coneSlopeDrift dAng sSLit coneSlopeLit
  exact max_le (sCovDrift_bounds.2.trans (by norm_num)) le_rfl

theorem farSlope2_le : farSlope2 devC devF ≤ farSlopeLit := by
  unfold farSlope2 farSlopeDrift dAng farSlopeLit
  exact sCovDrift_bounds.2

/-- The closure ingredient `s_cov ≤ 0.087552` of the literal table is sharper than `sCovDrift_bounds` (`0.08756`);
the closure above uses the latter, which suffices. -/
theorem sCov_le_lit : sCovDrift devC devF dAng ≤ sCovLit := by
  unfold sCovDrift dAng sCovLit
  rw [maxd1, s0_eq]
  obtain ⟨-, h1⟩ := tanAdd_bounds (s := 8 / 100) (d := 0.007481 + 1.6e-5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h1.trans (by norm_num)

/-- **N1: the restated H6 closure numbers** at `devC`, `devF` and the strip literals `(0.163, 0.051, 0.0589)`. -/
theorem h6_numbers_v2 :
    (coneSlope2 devC devF sSLit ≤ coneSlopeLit ∧ coneK2_2 devC devF kSLit ≤ coneK2Lit ∧
      coneK3_2 devC devF nSLit ≤ coneK3Lit) ∧
    (farSlope2 devC devF ≤ farSlopeLit ∧ farK2_2 devC devF ≤ farK2Lit ∧ farK3_2 devC devF ≤ farK3Lit) :=
  ⟨⟨coneSlope2_le, coneK2_2_le, coneK3_2_le⟩, ⟨farSlope2_le, farK2_2_le, farK3_2_le⟩⟩

/-! ### N5 -/

/-- **N5: margin factors** of the restated closure (exact arithmetic). Minimum `×1.53` (cone slope, route B), then
far `K₃` `×1.80`. -/
theorem h6_strict_v2 :
    coneSlopeLit * 1.53 ≤ 1 / 4 ∧ coneK2Lit * 2.54 ≤ coneFam.K ∧ coneK3Lit * 2.38 ≤ coneFam.K ∧
      farSlopeLit * 2.85 ≤ 1 / 4 ∧ farK2Lit * 2.28 ≤ farFam.K ∧ farK3Lit * 1.80 ≤ farFam.K := by
  norm_num [coneSlopeLit, coneK2Lit, coneK3Lit, farSlopeLit, farK2Lit, farK3Lit, coneFam, farFam]

/-- What `H6.OBounds.oApriori` consumes: `σ ≤ ¼`, `0 ≤ κ₃`, `κ₂, κ₃ ≤ K`, for both families. -/
theorem h6_consumed_v2 :
    (coneSlopeLit ≤ 1 / 4 ∧ coneK2Lit ≤ coneFam.K ∧ 0 ≤ coneK3Lit ∧ coneK3Lit ≤ coneFam.K) ∧
      (farSlopeLit ≤ 1 / 4 ∧ farK2Lit ≤ farFam.K ∧ 0 ≤ farK3Lit ∧ farK3Lit ≤ farFam.K) := by
  norm_num [coneSlopeLit, coneK2Lit, coneK3Lit, farSlopeLit, farK2Lit, farK3Lit, coneFam, farFam]

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Zone3V2.h6_numbers_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6_numbers_v2
/-- info: 'CWFlow.Hairclip.Zone3V2.h6_strict_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6_strict_v2
/-- info: 'CWFlow.Hairclip.Zone3V2.h6_consumed_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6_consumed_v2
/-- info: 'CWFlow.Hairclip.Zone3V2.sCov_le_lit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sCov_le_lit

end CWFlow.Hairclip.Zone3V2
