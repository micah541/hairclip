import CWFlow.Hairclip.HJW.Defs

/-!
# HJW (2/5): the `L`-part bound `L − δ(NEG − θ·NEGV) ≤ Φ(α)` and the scaling `a²Φ(α) ≤ α²Φ(a)`

`G_HJW_REPORT.md` §3 ("the `L`-part … proved in Lean (AM–GM with `κ = (32, 1, 8)`, then completing the square)");
verifier `unc.py` / `hjw_stage.py:122–140` (`nk_exact`, `lk_exact`, `phi_exact`).

`Cells.totS_L α N` is linear in the nine norms `A, B, D₄, W₃, V₀, …, V₄` with nonnegative coefficients that are
polynomials in `α` without constant term (every one carries `F_n`, `F_{nW}` or `F^{(2)}_{nW}`). With the verifier's
interpolated norms (`normsOfVState`: `W₃ = √(B(D₄ + c₁B))`, `V₁ = √(V₀(V₂ + C_{1W}V₀))`,
`V₃ = √(V₂(V₄ + C_{1W}V₂))`) and AM–GM `√(pq) ≤ (κp + q/κ)/2` at `κ = (32, 1, 8)` (for `W₃, V₁, V₃`) this gives
`L ≤ Σ_k l_k(α) x_k` over the six state components; with `NEG − θNEGV = Σ_k n_k x_k²` and
`l x − δ n x² ≤ l²/(4δn)`: `L − δ(NEG − θ·NEGV) ≤ Φ(α) := Σ_k l_k(α)²/(4δ n_k)`.

Checked in exact rationals against the stage (`HJW_L/tools/lean_arith.py`): the Lean `l_k` equal the stage's to
`≤ 6·10⁻¹⁷` relative (the Lean constants are the safe-side literals).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJW

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells

/-! ### The coefficients -/

/-- `κ` for `W₃` (`hjw_export.json` `kappa[0]`). -/
def k3 : ℝ := 32
/-- `κ` for `V₁` (`kappa[1]`). -/
def k1 : ℝ := 1
/-- `κ` for `V₃` (`kappa[2]`). -/
def k2 : ℝ := 8

/-- `F_n` (`EIS.Fn eiC`). -/
abbrev fn (al : ℝ) : ℝ := Fn eiC al
/-- The `V₀`-coefficient of the `Φ_{AB}`, `β_F` modulation terms: `AB_c α N_{AB} + BT_c np₃ + AB_c N_{P12}`. -/
def gV0 (al : ℝ) : ℝ := ABc eiC al * al * eiC.NAB + BTc eiC al * np3 eiC al + ABc eiC al * eiC.NP12
/-- `f F_n(α)` (E0 forcing, coefficient of `A`). -/
def cA (al : ℝ) : ℝ := e02C.f572 * fn al
/-- `ε F_{E2} F_n(α)` (E2 forcing, coefficient of `D_q = D₄ + 2.2W₃ + 1.2B`). -/
def cD (al : ℝ) : ℝ := (epsQ : ℝ) * (FE2 e02C eiC al * fn al)
/-- `μ F_{nW}(α)` (coefficient of `V₁`). -/
def cV1 (al : ℝ) : ℝ := (muQ : ℝ) * FnW eiC al
/-- `μ(F_{nW}(α)K + g_{V0})` (coefficient of `V₀`). -/
def cV0 (al : ℝ) : ℝ := (muQ : ℝ) * (FnW eiC al * eiC.KAP + gV0 al)
/-- `μ ε_I (F^{(2)}_{nW}(α) + g_{V0})` (coefficient of `𝒟_V = V₄ + 2ψ₁V₃ + ψ₂V₂`). -/
def cG2 (al : ℝ) : ℝ := (muQ : ℝ) * (epsIQ : ℝ) * (FnWd eiC al + gV0 al)

/-- `l_A`. -/
def lA (al : ℝ) : ℝ := cA al
/-- `l_B` (`1.2 c_D` and the `B`-half of `2.2 c_D W₃`). -/
def lB (al : ℝ) : ℝ := cD al * e02C.t12 + cD al * e02C.t22 * (k3 + eiC.c1 / k3) / 2
/-- `l_{D4}`. -/
def lD (al : ℝ) : ℝ := cD al + cD al * e02C.t22 / (2 * k3)
/-- `l_{V0}`. -/
def lV0 (al : ℝ) : ℝ := cV0 al + cV1 al * (k1 + eiC.C1W / k1) / 2
/-- `l_{V2}`. -/
def lV2 (al : ℝ) : ℝ :=
  cG2 al * eiC.PSI2 + cV1 al / (2 * k1) + cG2 al * eiC.two_PSI1 * (k2 + eiC.C1W / k2) / 2
/-- `l_{V4}`. -/
def lV4 (al : ℝ) : ℝ := cG2 al + cG2 al * eiC.two_PSI1 / (2 * k2)

/-- `n_A = ω − Π₃` (`neg0`). -/
def nA : ℝ := e02C.thOmega - e02C.PI3
/-- `n_B = 1 − 1/θ_FM` (`neg0`). -/
def nB : ℝ := 1 - 1 / e02C.thFM
/-- `n_{D4} = ε/2` (`ε·neg2`). -/
def nD : ℝ := (epsQ : ℝ) / 2
/-- `n_{V0} = (1 − θ)μ MU1`. -/
def nV0 : ℝ := (1 - thetaH) * ((muQ : ℝ) * eiC.MU1)
/-- `n_{V2} = (1 − θ)μ(½ + ε_I MU2)`. -/
def nV2 : ℝ := (1 - thetaH) * ((muQ : ℝ) * (1 / 2 + (epsIQ : ℝ) * eiC.MU2))
/-- `n_{V4} = (1 − θ)μ ε_I/2`. -/
def nV4 : ℝ := (1 - thetaH) * ((muQ : ℝ) * (epsIQ : ℝ) / 2)

/-- **`Φ(α) = Σ_k l_k(α)²/(4δ n_k)`** (`unc.py`; `hjw_stage.py:136`). -/
def PhiL (al : ℝ) : ℝ :=
  lA al ^ 2 / (4 * deltaH * nA) + lB al ^ 2 / (4 * deltaH * nB) + lD al ^ 2 / (4 * deltaH * nD)
    + lV0 al ^ 2 / (4 * deltaH * nV0) + lV2 al ^ 2 / (4 * deltaH * nV2) + lV4 al ^ 2 / (4 * deltaH * nV4)

/-! ### Signs -/

theorem nA_pos : 0 < nA := by norm_num [nA, e02C]
theorem nB_pos : 0 < nB := by norm_num [nB, e02C]
theorem nD_pos : 0 < nD := by norm_num [nD, epsQ]
theorem nV0_pos : 0 < nV0 := by norm_num [nV0, thetaH, muQ, eiC]
theorem nV2_pos : 0 < nV2 := by norm_num [nV2, thetaH, muQ, epsIQ, eiC]
theorem nV4_pos : 0 < nV4 := by norm_num [nV4, thetaH, muQ, epsIQ]

theorem negTh_eq (N : EINorms) :
    negTh N = nA * N.A ^ 2 + nB * N.B ^ 2 + nD * N.D4 ^ 2 + nV0 * N.V0 ^ 2 + nV2 * N.V2 ^ 2 + nV4 * N.V4 ^ 2 := by
  simp only [negTh, totS_NEG, neg0, neg2, NEGV, nA, nB, nD, nV0, nV2, nV4]
  ring

section signs

variable {al : ℝ}

private theorem e02_f572 : 0 ≤ e02C.f572 := by norm_num [e02C]
private theorem e02_t22 : 0 ≤ e02C.t22 := by norm_num [e02C]
private theorem e02_t12 : 0 ≤ e02C.t12 := by norm_num [e02C]

theorem FE2_nonneg (hal : 0 ≤ al) : 0 ≤ FE2 e02C eiC al := by
  have h1 : 0 ≤ e02C.N3E2 := by norm_num [e02C]
  have h2 : 0 ≤ e02C.NH2R := by norm_num [e02C]
  have h3 : 0 ≤ e02C.NF12 := by norm_num [e02C]
  have h4 : 0 ≤ e02C.GABN := by norm_num [e02C]
  have h5 : 0 ≤ e02C.RA2 + e02C.RB2 := by norm_num [e02C]
  have h6 : 0 ≤ eiC.BETAF := by norm_num [eiC]
  have h7 : 0 ≤ eiC.PHIAB := by norm_num [eiC]
  unfold FE2
  positivity

theorem np3_nonneg (hal : 0 ≤ al) : 0 ≤ np3 eiC al := by
  have h1 : 0 ≤ eiC.NP3 := by norm_num [eiC]
  have h2 : 0 ≤ eiC.NH2 := by norm_num [eiC]
  unfold np3; positivity

theorem gV0_nonneg (hal : 0 ≤ al) : 0 ≤ gV0 al := by
  have hF := Fn_nonneg (al := al) hal
  have h1 : 0 ≤ eiC.PHIAB := by norm_num [eiC]
  have h2 : 0 ≤ eiC.BETAF := by norm_num [eiC]
  have h3 : 0 ≤ eiC.NAB := by norm_num [eiC]
  have h4 : 0 ≤ eiC.NP12 := by norm_num [eiC]
  have h5 := np3_nonneg hal
  unfold gV0 ABc BTc; positivity

theorem cA_nonneg (hal : 0 ≤ al) : 0 ≤ cA al := mul_nonneg e02_f572 (Fn_nonneg hal)
theorem cD_nonneg (hal : 0 ≤ al) : 0 ≤ cD al :=
  mul_nonneg (by norm_num [epsQ]) (mul_nonneg (FE2_nonneg hal) (Fn_nonneg hal))
theorem cV1_nonneg (hal : 0 ≤ al) : 0 ≤ cV1 al := mul_nonneg (by norm_num [muQ]) (FnW_nonneg hal)
theorem cV0_nonneg (hal : 0 ≤ al) : 0 ≤ cV0 al := by
  have hK : 0 ≤ eiC.KAP := by norm_num [eiC]
  exact mul_nonneg (by norm_num [muQ]) (add_nonneg (mul_nonneg (FnW_nonneg hal) hK) (gV0_nonneg hal))
theorem cG2_nonneg (hal : 0 ≤ al) : 0 ≤ cG2 al :=
  mul_nonneg (by norm_num [muQ, epsIQ]) (add_nonneg (FnWd_nonneg hal) (gV0_nonneg hal))

end signs

/-! ### The `L`-part bound -/

/-- AM–GM: `√(pq) ≤ (κp + q/κ)/2` for `κ > 0`, `p, q ≥ 0`. -/
theorem sqrt_mul_le_amgm {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 < k) :
    Real.sqrt (p * q) ≤ (k * p + q / k) / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hkq : k * (q / k) = q := by field_simp
  nlinarith [sq_nonneg (k * p - q / k)]

/-- `l x − d x² ≤ l²/(4d)` for `d > 0`. -/
theorem lin_sub_quad_le {l x d : ℝ} (hd : 0 < d) : l * x - d * x ^ 2 ≤ l ^ 2 / (4 * d) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (l - 2 * d * x)]

/-- `totS_L` written in the six coefficients (exact). -/
theorem totS_L_eq (al : ℝ) (N : EINorms) :
    totS_L al N = cA al * N.A + cD al * (N.D4 + e02C.t22 * N.W3 + e02C.t12 * N.B) + cV1 al * N.V1
      + cV0 al * N.V0 + cG2 al * (N.V4 + eiC.two_PSI1 * N.V3 + eiC.PSI2 * N.V2) := by
  simp only [totS_L, forcE0, forcE2, Dq, L0, L2, DV, cA, cD, cV1, cV0, cG2, gV0, fn]
  ring

/-- **`L ≤ Σ l_k x_k`** at the interpolated norms of a state `x ≥ 0`, `α ≥ 0`. -/
theorem totS_L_le {al : ℝ} (hal : 0 ≤ al) {x : VState} (hx : x.Nonneg) :
    totS_L al (normsOfVState x) ≤
      lA al * x.A + lB al * x.B + lD al * x.D4 + lV0 al * x.V0 + lV2 al * x.V2 + lV4 al * x.V4 := by
  obtain ⟨hA, hB, hD, h0, h2, h4⟩ := hx
  rw [totS_L_eq]
  have hc1 : 0 ≤ eiC.c1 := by norm_num [eiC]
  have hC1W : 0 ≤ eiC.C1W := by norm_num [eiC]
  have hP1 : 0 ≤ eiC.two_PSI1 := by norm_num [eiC]
  have hW3 : Real.sqrt (x.B * (x.D4 + eiC.c1 * x.B)) ≤ (k3 * x.B + (x.D4 + eiC.c1 * x.B) / k3) / 2 :=
    sqrt_mul_le_amgm hB (by positivity) (by norm_num [k3])
  have hV1 : Real.sqrt (x.V0 * (x.V2 + eiC.C1W * x.V0)) ≤ (k1 * x.V0 + (x.V2 + eiC.C1W * x.V0) / k1) / 2 :=
    sqrt_mul_le_amgm h0 (by positivity) (by norm_num [k1])
  have hV3 : Real.sqrt (x.V2 * (x.V4 + eiC.C1W * x.V2)) ≤ (k2 * x.V2 + (x.V4 + eiC.C1W * x.V2) / k2) / 2 :=
    sqrt_mul_le_amgm h2 (by positivity) (by norm_num [k2])
  have e1 := mul_le_mul_of_nonneg_left hW3 (mul_nonneg (cD_nonneg hal) e02_t22)
  have e2 := mul_le_mul_of_nonneg_left hV1 (cV1_nonneg hal)
  have e3 := mul_le_mul_of_nonneg_left hV3 (mul_nonneg (cG2_nonneg hal) hP1)
  simp only [normsOfVState]
  have hk3 : k3 ≠ 0 := by norm_num [k3]
  have hk1 : k1 ≠ 0 := by norm_num [k1]
  have hk2 : k2 ≠ 0 := by norm_num [k2]
  have key : cA al * x.A + cD al * (x.D4 + e02C.t22 * Real.sqrt (x.B * (x.D4 + eiC.c1 * x.B)) + e02C.t12 * x.B)
      + cV1 al * Real.sqrt (x.V0 * (x.V2 + eiC.C1W * x.V0)) + cV0 al * x.V0
      + cG2 al * (x.V4 + eiC.two_PSI1 * Real.sqrt (x.V2 * (x.V4 + eiC.C1W * x.V2)) + eiC.PSI2 * x.V2)
      = cA al * x.A + cD al * x.D4 + cD al * e02C.t12 * x.B + cV0 al * x.V0 + cG2 al * x.V4
        + cG2 al * eiC.PSI2 * x.V2
        + cD al * e02C.t22 * Real.sqrt (x.B * (x.D4 + eiC.c1 * x.B))
        + cV1 al * Real.sqrt (x.V0 * (x.V2 + eiC.C1W * x.V0))
        + cG2 al * eiC.two_PSI1 * Real.sqrt (x.V2 * (x.V4 + eiC.C1W * x.V2)) := by ring
  rw [key]
  have rhs : lA al * x.A + lB al * x.B + lD al * x.D4 + lV0 al * x.V0 + lV2 al * x.V2 + lV4 al * x.V4
      = cA al * x.A + cD al * x.D4 + cD al * e02C.t12 * x.B + cV0 al * x.V0 + cG2 al * x.V4
        + cG2 al * eiC.PSI2 * x.V2
        + cD al * e02C.t22 * ((k3 * x.B + (x.D4 + eiC.c1 * x.B) / k3) / 2)
        + cV1 al * ((k1 * x.V0 + (x.V2 + eiC.C1W * x.V0) / k1) / 2)
        + cG2 al * eiC.two_PSI1 * ((k2 * x.V2 + (x.V4 + eiC.C1W * x.V2) / k2) / 2) := by
    simp only [lA, lB, lD, lV0, lV2, lV4]
    field_simp
    ring
  rw [rhs]
  linarith

/-- **The `L`-part bound** `L − δ(NEG − θ·NEGV) ≤ Φ(α)` for `α ≥ 0`, `x ≥ 0`. -/
theorem lPart_le {al : ℝ} (hal : 0 ≤ al) {x : VState} (hx : x.Nonneg) : lPart al x ≤ PhiL al := by
  have hL := totS_L_le hal hx
  simp only [lPart]
  rw [negTh_eq]
  simp only [normsOfVState]
  have hd : (0 : ℝ) < deltaH := by norm_num [deltaH]
  have q1 := lin_sub_quad_le (l := lA al) (x := x.A) (mul_pos hd nA_pos)
  have q2 := lin_sub_quad_le (l := lB al) (x := x.B) (mul_pos hd nB_pos)
  have q3 := lin_sub_quad_le (l := lD al) (x := x.D4) (mul_pos hd nD_pos)
  have q4 := lin_sub_quad_le (l := lV0 al) (x := x.V0) (mul_pos hd nV0_pos)
  have q5 := lin_sub_quad_le (l := lV2 al) (x := x.V2) (mul_pos hd nV2_pos)
  have q6 := lin_sub_quad_le (l := lV4 al) (x := x.V4) (mul_pos hd nV4_pos)
  simp only [normsOfVState] at hL
  simp only [PhiL]
  rw [show 4 * deltaH * nA = 4 * (deltaH * nA) by ring, show 4 * deltaH * nB = 4 * (deltaH * nB) by ring,
    show 4 * deltaH * nD = 4 * (deltaH * nD) by ring, show 4 * deltaH * nV0 = 4 * (deltaH * nV0) by ring,
    show 4 * deltaH * nV2 = 4 * (deltaH * nV2) by ring, show 4 * deltaH * nV4 = 4 * (deltaH * nV4) by ring]
  nlinarith

/-- **Pointwise split**: `tot + θ·NEGV ≤ H-part + Φ(α)`. -/
theorem totS_add_theta_le {al : ℝ} (hal : 0 ≤ al) {x : VState} (hx : x.Nonneg) :
    totS al x + thetaH * NEGV (normsOfVState x) ≤ hPart al x + PhiL al := by
  rw [totS_add_theta]; linarith [lPart_le hal hx]

/-! ### Scaling `a²Φ(α) ≤ α²Φ(a)` for `0 ≤ α ≤ a` -/

section scaling

variable {al a : ℝ}

/-- A cubic `c₀α + c₁α² + c₂α³` with `c_i ≥ 0`: `a·f(α) ≤ α·f(a)` for `0 ≤ α ≤ a`. -/
theorem cubic_scale {c0 c1 c2 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (hal : 0 ≤ al) (ha : al ≤ a) :
    a * (c0 * al + c1 * al ^ 2 + c2 * al ^ 3) ≤ al * (c0 * a + c1 * a ^ 2 + c2 * a ^ 3) := by
  have hq : al * (c1 * al + c2 * al ^ 2) ≤ al * (c1 * a + c2 * a ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hal
    have : al ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hal ha 2
    nlinarith
  nlinarith

theorem fn_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * Fn eiC al ≤ al * Fn eiC a := by
  have hm := eiC_signsMod
  exact cubic_scale hm.FN1 hm.C3 hal ha
theorem fnW_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * FnW eiC al ≤ al * FnW eiC a := by
  have hm := eiC_signsMod
  exact cubic_scale hm.FNW1 hm.FNW2 hal ha
theorem fnWd_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * FnWd eiC al ≤ al * FnWd eiC a := by
  have hm := eiC_signsMod
  exact cubic_scale hm.FNWd1 hm.FNWd2 hal ha

theorem FE2_mono (hal : 0 ≤ al) (ha : al ≤ a) : FE2 e02C eiC al ≤ FE2 e02C eiC a := by
  have h2 : 0 ≤ e02C.NH2R := by norm_num [e02C]
  have h4 : 0 ≤ e02C.GABN := by norm_num [e02C]
  have h5 : 0 ≤ e02C.RA2 + e02C.RB2 := by norm_num [e02C]
  have h6 : 0 ≤ eiC.BETAF := by norm_num [eiC]
  have h7 : 0 ≤ eiC.PHIAB := by norm_num [eiC]
  unfold FE2
  have hA : al * (e02C.GABN + al * (e02C.RA2 + e02C.RB2)) ≤ a * (e02C.GABN + a * (e02C.RA2 + e02C.RB2)) := by
    apply mul_le_mul ha _ (by positivity) (hal.trans ha)
    nlinarith
  have hB : 2 * al * e02C.NH2R ≤ 2 * a * e02C.NH2R := by nlinarith
  nlinarith

theorem np3_mono (ha : al ≤ a) : np3 eiC al ≤ np3 eiC a := by
  have h2 : 0 ≤ eiC.NH2 := by norm_num [eiC]
  unfold np3; nlinarith

/-- Product rule for the scaling: `a f(α) ≤ α f(a)`, `0 ≤ g(α) ≤ g(a)`, `f(α) ≥ 0` give
`a (f g)(α) ≤ α (f g)(a)`. -/
theorem scale_mul_mono {fa fA ga gA : ℝ} (hal : 0 ≤ al) (hf : a * fa ≤ al * fA) (hg0 : 0 ≤ ga)
    (hg : ga ≤ gA) (hfA : 0 ≤ fA) : a * (fa * ga) ≤ al * (fA * gA) := by
  calc a * (fa * ga) = (a * fa) * ga := by ring
    _ ≤ (al * fA) * ga := mul_le_mul_of_nonneg_right hf hg0
    _ ≤ (al * fA) * gA := mul_le_mul_of_nonneg_left hg (mul_nonneg hal hfA)
    _ = al * (fA * gA) := by ring

theorem gV0_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * gV0 al ≤ al * gV0 a := by
  have h0a : 0 ≤ a := hal.trans ha
  have hF := fn_scale hal ha
  have hFal := Fn_nonneg (al := al) hal
  have hFa := Fn_nonneg (al := a) h0a
  have h1 : 0 ≤ eiC.PHIAB := by norm_num [eiC]
  have h2 : 0 ≤ eiC.BETAF := by norm_num [eiC]
  have h3 : 0 ≤ eiC.NAB := by norm_num [eiC]
  have h4 : 0 ≤ eiC.NP12 := by norm_num [eiC]
  -- three terms
  have t1 : a * (Fn eiC al * (al * eiC.NAB)) ≤ al * (Fn eiC a * (a * eiC.NAB)) :=
    scale_mul_mono hal hF (mul_nonneg hal h3) (mul_le_mul_of_nonneg_right ha h3) hFa
  have t2 : a * (Fn eiC al * np3 eiC al) ≤ al * (Fn eiC a * np3 eiC a) :=
    scale_mul_mono hal hF (np3_nonneg hal) (np3_mono ha) hFa
  have t3 : a * Fn eiC al ≤ al * Fn eiC a := hF
  unfold gV0 ABc BTc
  have e1 : a * (eiC.PHIAB * Fn eiC al * al * eiC.NAB + eiC.BETAF * Fn eiC al * np3 eiC al
      + eiC.PHIAB * Fn eiC al * eiC.NP12)
      = eiC.PHIAB * (a * (Fn eiC al * (al * eiC.NAB))) + eiC.BETAF * (a * (Fn eiC al * np3 eiC al))
        + eiC.PHIAB * eiC.NP12 * (a * Fn eiC al) := by ring
  have e2 : al * (eiC.PHIAB * Fn eiC a * a * eiC.NAB + eiC.BETAF * Fn eiC a * np3 eiC a
      + eiC.PHIAB * Fn eiC a * eiC.NP12)
      = eiC.PHIAB * (al * (Fn eiC a * (a * eiC.NAB))) + eiC.BETAF * (al * (Fn eiC a * np3 eiC a))
        + eiC.PHIAB * eiC.NP12 * (al * Fn eiC a) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left t1 h1
  have := mul_le_mul_of_nonneg_left t2 h2
  have := mul_le_mul_of_nonneg_left t3 (mul_nonneg h1 h4)
  linarith

theorem cA_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * cA al ≤ al * cA a := by
  have := mul_le_mul_of_nonneg_left (fn_scale hal ha) e02_f572
  unfold cA fn; nlinarith

theorem cD_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * cD al ≤ al * cD a := by
  have h0a : 0 ≤ a := hal.trans ha
  have t : a * (Fn eiC al * FE2 e02C eiC al) ≤ al * (Fn eiC a * FE2 e02C eiC a) :=
    scale_mul_mono hal (fn_scale hal ha) (FE2_nonneg hal) (FE2_mono hal ha) (Fn_nonneg h0a)
  have he : (0 : ℝ) ≤ epsQ := by norm_num [epsQ]
  have := mul_le_mul_of_nonneg_left t he
  unfold cD fn; nlinarith

theorem cV1_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * cV1 al ≤ al * cV1 a := by
  have hm : (0 : ℝ) ≤ muQ := by norm_num [muQ]
  have := mul_le_mul_of_nonneg_left (fnW_scale hal ha) hm
  unfold cV1; nlinarith

theorem cV0_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * cV0 al ≤ al * cV0 a := by
  have hm : (0 : ℝ) ≤ muQ := by norm_num [muQ]
  have hK : 0 ≤ eiC.KAP := by norm_num [eiC]
  have t1 := mul_le_mul_of_nonneg_left (fnW_scale hal ha) hK
  have t2 := gV0_scale hal ha
  have : a * (FnW eiC al * eiC.KAP + gV0 al) ≤ al * (FnW eiC a * eiC.KAP + gV0 a) := by nlinarith
  have := mul_le_mul_of_nonneg_left this hm
  unfold cV0; nlinarith

theorem cG2_scale (hal : 0 ≤ al) (ha : al ≤ a) : a * cG2 al ≤ al * cG2 a := by
  have hm : (0 : ℝ) ≤ (muQ : ℝ) * (epsIQ : ℝ) := by norm_num [muQ, epsIQ]
  have t1 := fnWd_scale hal ha
  have t2 := gV0_scale hal ha
  have : a * (FnWd eiC al + gV0 al) ≤ al * (FnWd eiC a + gV0 a) := by nlinarith
  have := mul_le_mul_of_nonneg_left this hm
  unfold cG2; nlinarith

/-- One coefficient: `a l(α) ≤ α l(a)` and `l(α) ≥ 0` give `a² l(α)² ≤ α² l(a)²`. -/
theorem sq_scale {la lA' : ℝ} (hl : a * la ≤ al * lA') (h0 : 0 ≤ la) (ha0 : 0 ≤ a) :
    a ^ 2 * la ^ 2 ≤ al ^ 2 * lA' ^ 2 := by
  have h1 : 0 ≤ a * la := mul_nonneg ha0 h0
  have := pow_le_pow_left₀ h1 hl 2
  nlinarith

/-- **Scaling of `Φ`**: `a²Φ(α) ≤ α²Φ(a)` for `0 ≤ α ≤ a`. -/
theorem PhiL_scale (hal : 0 ≤ al) (ha : al ≤ a) : a ^ 2 * PhiL al ≤ al ^ 2 * PhiL a := by
  have h0a : 0 ≤ a := hal.trans ha
  have hc1 : 0 ≤ eiC.c1 := by norm_num [eiC]
  have hC1W : 0 ≤ eiC.C1W := by norm_num [eiC]
  have hP1 : 0 ≤ eiC.two_PSI1 := by norm_num [eiC]
  have hP2 : 0 ≤ eiC.PSI2 := by norm_num [eiC]
  have hk3 : 0 ≤ (k3 + eiC.c1 / k3) / 2 := by unfold k3; positivity
  have hk3' : 0 ≤ e02C.t22 / (2 * k3) := div_nonneg e02_t22 (by norm_num [k3])
  have hk1 : 0 ≤ (k1 + eiC.C1W / k1) / 2 := by unfold k1; positivity
  have hk2 : 0 ≤ (k2 + eiC.C1W / k2) / 2 := by unfold k2; positivity
  have hk2' : 0 ≤ eiC.two_PSI1 / (2 * k2) := div_nonneg hP1 (by norm_num [k2])
  have hk1' : (0 : ℝ) ≤ 1 / (2 * k1) := by unfold k1; positivity
  -- each `l_k` scales
  have sA : a * lA al ≤ al * lA a := cA_scale hal ha
  have sB : a * lB al ≤ al * lB a := by
    have d := cD_scale hal ha
    have : lB al = cD al * (e02C.t12 + e02C.t22 * ((k3 + eiC.c1 / k3) / 2)) := by unfold lB; ring
    have : lB a = cD a * (e02C.t12 + e02C.t22 * ((k3 + eiC.c1 / k3) / 2)) := by unfold lB; ring
    have hc : 0 ≤ e02C.t12 + e02C.t22 * ((k3 + eiC.c1 / k3) / 2) := add_nonneg e02_t12 (mul_nonneg e02_t22 hk3)
    have := mul_le_mul_of_nonneg_right d hc
    rw [‹lB al = _›, ‹lB a = _›]; nlinarith
  have sD : a * lD al ≤ al * lD a := by
    have d := cD_scale hal ha
    have e1 : lD al = cD al * (1 + e02C.t22 / (2 * k3)) := by unfold lD; ring
    have e2 : lD a = cD a * (1 + e02C.t22 / (2 * k3)) := by unfold lD; ring
    have := mul_le_mul_of_nonneg_right d (by linarith : (0 : ℝ) ≤ 1 + e02C.t22 / (2 * k3))
    rw [e1, e2]; nlinarith
  have sV0 : a * lV0 al ≤ al * lV0 a := by
    have d0 := cV0_scale hal ha
    have d1 := mul_le_mul_of_nonneg_right (cV1_scale hal ha) hk1
    unfold lV0; nlinarith
  have sV2 : a * lV2 al ≤ al * lV2 a := by
    have dG := cG2_scale hal ha
    have d1 := mul_le_mul_of_nonneg_right (cV1_scale hal ha) hk1'
    have e1 : lV2 al = cG2 al * (eiC.PSI2 + eiC.two_PSI1 * ((k2 + eiC.C1W / k2) / 2)) + cV1 al * (1 / (2 * k1)) := by
      unfold lV2; ring
    have e2 : lV2 a = cG2 a * (eiC.PSI2 + eiC.two_PSI1 * ((k2 + eiC.C1W / k2) / 2)) + cV1 a * (1 / (2 * k1)) := by
      unfold lV2; ring
    have hc : 0 ≤ eiC.PSI2 + eiC.two_PSI1 * ((k2 + eiC.C1W / k2) / 2) := add_nonneg hP2 (mul_nonneg hP1 hk2)
    have := mul_le_mul_of_nonneg_right dG hc
    rw [e1, e2]; nlinarith
  have sV4 : a * lV4 al ≤ al * lV4 a := by
    have dG := cG2_scale hal ha
    have e1 : lV4 al = cG2 al * (1 + eiC.two_PSI1 / (2 * k2)) := by unfold lV4; ring
    have e2 : lV4 a = cG2 a * (1 + eiC.two_PSI1 / (2 * k2)) := by unfold lV4; ring
    have := mul_le_mul_of_nonneg_right dG (by linarith : (0 : ℝ) ≤ 1 + eiC.two_PSI1 / (2 * k2))
    rw [e1, e2]; nlinarith
  -- nonnegativity of the `l_k(α)`
  have nA' : 0 ≤ lA al := cA_nonneg hal
  have nB' : 0 ≤ lB al := by
    rw [show lB al = cD al * (e02C.t12 + e02C.t22 * ((k3 + eiC.c1 / k3) / 2)) by unfold lB; ring]
    exact mul_nonneg (cD_nonneg hal) (add_nonneg e02_t12 (mul_nonneg e02_t22 hk3))
  have nD' : 0 ≤ lD al := by
    rw [show lD al = cD al * (1 + e02C.t22 / (2 * k3)) by unfold lD; ring]
    exact mul_nonneg (cD_nonneg hal) (by linarith)
  have nV0' : 0 ≤ lV0 al := by
    rw [show lV0 al = cV0 al + cV1 al * ((k1 + eiC.C1W / k1) / 2) by unfold lV0; ring]
    exact add_nonneg (cV0_nonneg hal) (mul_nonneg (cV1_nonneg hal) hk1)
  have nV2' : 0 ≤ lV2 al := by
    rw [show lV2 al = cG2 al * (eiC.PSI2 + eiC.two_PSI1 * ((k2 + eiC.C1W / k2) / 2)) + cV1 al * (1 / (2 * k1)) by
      unfold lV2; ring]
    exact add_nonneg (mul_nonneg (cG2_nonneg hal) (add_nonneg hP2 (mul_nonneg hP1 hk2)))
      (mul_nonneg (cV1_nonneg hal) hk1')
  have nV4' : 0 ≤ lV4 al := by
    rw [show lV4 al = cG2 al * (1 + eiC.two_PSI1 / (2 * k2)) by unfold lV4; ring]
    exact mul_nonneg (cG2_nonneg hal) (by linarith)
  have qA := sq_scale sA nA' h0a
  have qB := sq_scale sB nB' h0a
  have qD := sq_scale sD nD' h0a
  have qV0 := sq_scale sV0 nV0' h0a
  have qV2 := sq_scale sV2 nV2' h0a
  have qV4 := sq_scale sV4 nV4' h0a
  have hd : (0 : ℝ) < deltaH := by norm_num [deltaH]
  have dA : 0 < 4 * deltaH * nA := by have := nA_pos; positivity
  have dB : 0 < 4 * deltaH * nB := by have := nB_pos; positivity
  have dD : 0 < 4 * deltaH * nD := by have := nD_pos; positivity
  have d0 : 0 < 4 * deltaH * nV0 := by have := nV0_pos; positivity
  have d2 : 0 < 4 * deltaH * nV2 := by have := nV2_pos; positivity
  have d4 : 0 < 4 * deltaH * nV4 := by have := nV4_pos; positivity
  have hdiv : ∀ {u v d : ℝ}, 0 < d → u ≤ v → u / d ≤ v / d := fun hd h => div_le_div_of_nonneg_right h hd.le
  have eq1 : a ^ 2 * PhiL al = a ^ 2 * lA al ^ 2 / (4 * deltaH * nA) + a ^ 2 * lB al ^ 2 / (4 * deltaH * nB)
      + a ^ 2 * lD al ^ 2 / (4 * deltaH * nD) + a ^ 2 * lV0 al ^ 2 / (4 * deltaH * nV0)
      + a ^ 2 * lV2 al ^ 2 / (4 * deltaH * nV2) + a ^ 2 * lV4 al ^ 2 / (4 * deltaH * nV4) := by
    unfold PhiL; ring
  have eq2 : al ^ 2 * PhiL a = al ^ 2 * lA a ^ 2 / (4 * deltaH * nA) + al ^ 2 * lB a ^ 2 / (4 * deltaH * nB)
      + al ^ 2 * lD a ^ 2 / (4 * deltaH * nD) + al ^ 2 * lV0 a ^ 2 / (4 * deltaH * nV0)
      + al ^ 2 * lV2 a ^ 2 / (4 * deltaH * nV2) + al ^ 2 * lV4 a ^ 2 / (4 * deltaH * nV4) := by
    unfold PhiL; ring
  rw [eq1, eq2]
  linarith [hdiv dA qA, hdiv dB qB, hdiv dD qD, hdiv d0 qV0, hdiv d2 qV2, hdiv d4 qV4]

end scaling

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.HJW.lPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lPart_le
/-- info: 'CWFlow.Hairclip.HJW.totS_add_theta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms totS_add_theta_le
/-- info: 'CWFlow.Hairclip.HJW.PhiL_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhiL_scale

end CWFlow.Hairclip.HJW
