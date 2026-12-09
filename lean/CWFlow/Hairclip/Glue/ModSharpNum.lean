import Mathlib.Tactic
import CWFlow.Hairclip.TipRay.RampSupNum

/-!
# A1 (numeric part): the joint sups of the modulation rows and of the `.b1c` IR row on the `Λ`-ellipse (pure reals)

Track A1 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.2–2.3; gate `TAKEOVER/G_ELL` (`G_ELL_REPORT.md`, `out/g_ell.json`
sha256 `8071f7c4…`, all four rows PASS in exact rationals). Same technique as `TipRay/RampSupNum.lean`.

Region: `A, W₁, B ≥ 0`, `W₁² ≤ AB + c₁A²` (`c₁ = 0.5804000000000001`), `A² + εB² ≤ peak²` (`ε = 10⁻⁵`,
`peak = 5.3085·10⁻⁸`), `0 ≤ al ≤ α₁ = 3/20000`.

* `ell_row` (generic): `(c₀ + c_α al)A + Q(A+W₁+B)² ≤ λR² + L u/2`, `L = c₀ + c_α α₁`, by
  (1) `2(A+B)W₁ ≤ s(A+B)² + W₁²/s`, (2) `L A ≤ (L/(2u))A² + Lu/2`, (3) `TipRay.quad_le_lam`.
* `ab_sharp_num`: the `(a,b)` right-hand side of `ModM.modBoundsR2_2_statement` `≤ SA.abar = 2.140390000000001e-7`
  (witness `s = 3429/5000, u = 1327/25000000000, λ = 35811000`; room ×1.0552).
* `beta_sharp_num`: the `β` right-hand side `≤ SA.betabar = 2.354880000000001e-9`
  (witness `s = 2901/100000, u = 1367/100000000000, λ = 577410`; room ×1.2428).
* `sset0_num09`, `sset1_num09` (`0 ≤ K ≤ 30300`): `≤ (9·10⁻⁴)²` (witnesses `t = 236/3125, λ = 639930` and
  `t = 1167/50, λ = 198830000`), via `TipRay.row_u`, `TipRay.row_v`. `RampSupNum.lean` is not edited.

All literals are those of `eiC`, `ModM.modC`, `SA` (`EIS/Const.lean`, `ModM/Const.lean`, `SA/Consts.lean`); the
link `eiC.X = literal` is `rfl` in `ModSharp.lean`. Every side condition is closed by `norm_num`.
Records `writeup/lean_wp/TAKEOVER/A1/`.
-/

noncomputable section

namespace CWFlow.Hairclip.Glue.ModSharp

open CWFlow.Hairclip.TipRay

/-- AM–GM with a tangent parameter. -/
theorem amgm_tan {p q t : ℝ} (ht : 0 < t) : 2 * p * q ≤ t * p ^ 2 + q ^ 2 / t := by
  have e : t * p ^ 2 + q ^ 2 / t - 2 * p * q = (t * p - q) ^ 2 / t := by field_simp; ring
  have : 0 ≤ (t * p - q) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  linarith

/-- **The generic ellipse row** (two AM–GM steps and one Lagrange multiplier). -/
theorem ell_row {A W1 B al al1 c0 cal Q c1 eps R2 s u lam : ℝ}
    (hA : 0 ≤ A) (hal1 : al ≤ al1)
    (hcal : 0 ≤ cal) (hQ : 0 ≤ Q) (hs : 0 < s) (hu : 0 < u) (hL : 0 ≤ c0 + cal * al1)
    (hI : W1 ^ 2 ≤ A * B + c1 * A ^ 2) (hE : A ^ 2 + eps * B ^ 2 ≤ R2)
    (hm : Q * ((1 + s) + (1 + 1 / s) * c1) + (c0 + cal * al1) / (2 * u) < lam)
    (hdisc : (Q * (2 * (1 + s) + (1 + 1 / s))) ^ 2 ≤
      4 * (lam - (Q * ((1 + s) + (1 + 1 / s) * c1) + (c0 + cal * al1) / (2 * u))) * (lam * eps - Q * (1 + s)))
    (hlam : 0 ≤ lam) :
    (c0 + cal * al) * A + Q * (A + W1 + B) ^ 2 ≤ lam * R2 + (c0 + cal * al1) * u / 2 := by
  set L := c0 + cal * al1 with hLdef
  have h1 : (c0 + cal * al) * A ≤ L * A := by
    have : c0 + cal * al ≤ L := by
      rw [hLdef]; have := mul_le_mul_of_nonneg_left hal1 hcal; linarith
    exact mul_le_mul_of_nonneg_right this hA
  have h2 : L * A ≤ L / (2 * u) * A ^ 2 + L * u / 2 := by
    have e : L / (2 * u) * A ^ 2 + L * u / 2 - L * A = L * (A - u) ^ 2 / (2 * u) := by field_simp; ring
    have : 0 ≤ L * (A - u) ^ 2 / (2 * u) := div_nonneg (mul_nonneg hL (sq_nonneg _)) (by linarith)
    linarith
  have h3 : (A + W1 + B) ^ 2 ≤ (1 + s) * (A + B) ^ 2 + (1 + 1 / s) * (A * B + c1 * A ^ 2) := by
    have hg := amgm_tan (p := A + B) (q := W1) hs
    have hs' : 0 ≤ 1 + 1 / s := by positivity
    have hI' := mul_le_mul_of_nonneg_left hI hs'
    have e2 : (A + W1 + B) ^ 2 = (A + B) ^ 2 + 2 * (A + B) * W1 + W1 ^ 2 := by ring
    have e3 : (1 + 1 / s) * W1 ^ 2 = W1 ^ 2 + W1 ^ 2 / s := by ring
    have e4 : (1 + s) * (A + B) ^ 2 = (A + B) ^ 2 + s * (A + B) ^ 2 := by ring
    linarith
  have h4 : Q * (A + W1 + B) ^ 2 ≤ Q * ((1 + s) * (A + B) ^ 2 + (1 + 1 / s) * (A * B + c1 * A ^ 2)) :=
    mul_le_mul_of_nonneg_left h3 hQ
  have e5 : Q * ((1 + s) * (A + B) ^ 2 + (1 + 1 / s) * (A * B + c1 * A ^ 2)) + L / (2 * u) * A ^ 2 =
      (Q * ((1 + s) + (1 + 1 / s) * c1) + L / (2 * u)) * A ^ 2 + Q * (2 * (1 + s) + (1 + 1 / s)) * A * B
        + Q * (1 + s) * B ^ 2 := by ring
  have h5 := quad_le_lam (x := A) (y := B) hm hdisc
  have h6 : lam * (A ^ 2 + eps * B ^ 2) ≤ lam * R2 := mul_le_mul_of_nonneg_left hE hlam
  linarith

/-- The cubic `F_n` is monotone on `[0, α₁]` (nonnegative coefficients). -/
theorem cubic_mono {f0 f1 f3 al al1 : ℝ} (h0 : 0 ≤ f0) (h1 : 0 ≤ f1) (h3 : 0 ≤ f3) (hal : 0 ≤ al)
    (hal1 : al ≤ al1) : f0 * al + f1 * al ^ 2 + f3 * al ^ 3 ≤ f0 * al1 + f1 * al1 ^ 2 + f3 * al1 ^ 3 := by
  have a1 := mul_le_mul_of_nonneg_left hal1 h0
  have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hal hal1 2) h1
  have a3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hal hal1 3) h3
  linarith

/-- **The `(a, b)` row** of `ModM.modBoundsR2_2_statement` on the ellipse: `≤ SA.abar`. -/
theorem ab_sharp_num {A W1 B al : ℝ} (hA : 0 ≤ A) (_hW : 0 ≤ W1) (_hB : 0 ≤ B) (hal : 0 ≤ al)
    (hal1 : al ≤ 3 / 20000) (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    (3.7082570984670693 + 3.755800455235845e-9 + 622.3776876536726 * al) * A
        + 51.33973980536242 * (A + W1 + B) ^ 2
        + 3.840305712393176 * (7.932501281596601e-7 * al + 2.7693212788311077e-6 * al ^ 2
          + 12.104385241866114 * al ^ 3)
        + 4.2271317801911515446e-10 ≤ (2.140390000000001e-7 : ℝ) := by
  have h := ell_row (c0 := 3.7082570984670693 + 3.755800455235845e-9) (cal := 622.3776876536726)
    (Q := 51.33973980536242) (c1 := 0.5804000000000001) (eps := 1 / 100000) (R2 := (5.3085e-8 : ℝ) ^ 2)
    (s := 3429 / 5000) (u := 1327 / 25000000000) (lam := 35811000) (al1 := 3 / 20000)
    hA hal1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hI hE
    (by norm_num) (by norm_num) (by norm_num)
  have hF := cubic_mono (f0 := 7.932501281596601e-7) (f1 := 2.7693212788311077e-6) (f3 := 12.104385241866114)
    (by norm_num) (by norm_num) (by norm_num) hal hal1
  have hF' := mul_le_mul_of_nonneg_left hF (show (0 : ℝ) ≤ 3.840305712393176 by norm_num)
  have hT : (35811000 : ℝ) * (5.3085e-8 : ℝ) ^ 2
      + (3.7082570984670693 + 3.755800455235845e-9 + 622.3776876536726 * (3 / 20000)) * (1327 / 25000000000) / 2
      + 3.840305712393176 * (7.932501281596601e-7 * (3 / 20000) + 2.7693212788311077e-6 * (3 / 20000) ^ 2
          + 12.104385241866114 * (3 / 20000) ^ 3)
      + 4.2271317801911515446e-10 ≤ 2.140390000000001e-7 := by norm_num
  linarith

/-- **The `β` row** of `ModM.modBoundsR2_2_statement` on the ellipse: `≤ SA.betabar`. -/
theorem beta_sharp_num {A W1 B al : ℝ} (hA : 0 ≤ A) (_hW : 0 ≤ W1) (_hB : 0 ≤ B) (hal : 0 ≤ al)
    (hal1 : al ≤ 3 / 20000) (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    (0.0024397688740427663 + 7.100283929173144e-10 + 66.52383270616748 * al) * A
        + 5.526373957889095 * (A + W1 + B) ^ 2
        + 0.6565275306344319 * (7.932501281596601e-7 * al + 2.7693212788311077e-6 * al ^ 2
          + 12.104385241866114 * al ^ 3)
        + 7.7866336896566245e-11 ≤ (2.354880000000001e-9 : ℝ) := by
  have h := ell_row (c0 := 0.0024397688740427663 + 7.100283929173144e-10) (cal := 66.52383270616748)
    (Q := 5.526373957889095) (c1 := 0.5804000000000001) (eps := 1 / 100000) (R2 := (5.3085e-8 : ℝ) ^ 2)
    (s := 2901 / 100000) (u := 1367 / 100000000000) (lam := 577410) (al1 := 3 / 20000)
    hA hal1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hI hE
    (by norm_num) (by norm_num) (by norm_num)
  have hF := cubic_mono (f0 := 7.932501281596601e-7) (f1 := 2.7693212788311077e-6) (f3 := 12.104385241866114)
    (by norm_num) (by norm_num) (by norm_num) hal hal1
  have hF' := mul_le_mul_of_nonneg_left hF (show (0 : ℝ) ≤ 0.6565275306344319 by norm_num)
  have hT : (577410 : ℝ) * (5.3085e-8 : ℝ) ^ 2
      + (0.0024397688740427663 + 7.100283929173144e-10 + 66.52383270616748 * (3 / 20000))
          * (1367 / 100000000000) / 2
      + 0.6565275306344319 * (7.932501281596601e-7 * (3 / 20000) + 2.7693212788311077e-6 * (3 / 20000) ^ 2
          + 12.104385241866114 * (3 / 20000) ^ 3)
      + 7.7866336896566245e-11 ≤ 2.354880000000001e-9 := by norm_num
  linarith

/-- `sset0` (any `0 ≤ K ≤ 30300`) at the peak: `A K (Φ₁A + 2W₁) ≤ (9·10⁻⁴)²` (gate G_ELL row IR0). -/
theorem sset0_num09 {A W1 B K : ℝ} (h0 : 0 ≤ A) (h1 : 0 ≤ W1) (_hK0 : 0 ≤ K) (hK : K ≤ 30300)
    (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    A * (K * (1.0830000000000002 * A + 2 * W1)) ≤ (9e-4 : ℝ) ^ 2 := by
  have h := row_u (y := B) (K := 30300) (Ψ := 1.0830000000000002) (c := 0.5804000000000001) (eps := 1 / 100000)
    (t := 236 / 3125) (lam := 639930) (T := 9e-4) h0 h1 (by norm_num) (by norm_num) hI hE (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hp : 0 ≤ A * (1.0830000000000002 * A + 2 * W1) := by positivity
  have := mul_le_mul_of_nonneg_right hK hp
  linarith [show A * (K * (1.0830000000000002 * A + 2 * W1)) = K * (A * (1.0830000000000002 * A + 2 * W1)) by ring,
    show A * (30300 * (1.0830000000000002 * A + 2 * W1)) = 30300 * (A * (1.0830000000000002 * A + 2 * W1)) by ring]

/-- `sset1` (any `0 ≤ K ≤ 30300`) at the peak: `W₁ K (Φ₁W₁ + 2B) ≤ (9·10⁻⁴)²` (gate G_ELL row IR1). -/
theorem sset1_num09 {A W1 B K : ℝ} (h0 : 0 ≤ A) (h1 : 0 ≤ W1) (h2 : 0 ≤ B) (_hK0 : 0 ≤ K) (hK : K ≤ 30300)
    (hI : W1 ^ 2 ≤ A * B + 0.5804000000000001 * A ^ 2)
    (hE : A ^ 2 + 1 / 100000 * B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) :
    W1 * (K * (1.0830000000000002 * W1 + 2 * B)) ≤ (9e-4 : ℝ) ^ 2 := by
  have h := row_v (x := A) (y := B) (z := W1) (K := 30300) (Ψ := 1.0830000000000002) (c := 0.5804000000000001)
    (eps := 1 / 100000) (t := 1167 / 50) (lam := 198830000) (T := 9e-4) h0 h2 h1 (by norm_num) (by norm_num)
    (by norm_num) hI hE (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : 0 ≤ W1 * (1.0830000000000002 * W1 + 2 * B) := by positivity
  have := mul_le_mul_of_nonneg_right hK hp
  linarith [show W1 * (K * (1.0830000000000002 * W1 + 2 * B)) = K * (W1 * (1.0830000000000002 * W1 + 2 * B)) by ring,
    show W1 * (30300 * (1.0830000000000002 * W1 + 2 * B)) = 30300 * (W1 * (1.0830000000000002 * W1 + 2 * B)) by ring]

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.ab_sharp_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ab_sharp_num

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.beta_sharp_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beta_sharp_num

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.sset0_num09' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sset0_num09

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.sset1_num09' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sset1_num09

end CWFlow.Hairclip.Glue.ModSharp
