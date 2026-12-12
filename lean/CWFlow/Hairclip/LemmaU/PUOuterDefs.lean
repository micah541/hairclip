import CWFlow.Hairclip.LemmaU.PUTerms
import CWFlow.Hairclip.LemmaU.QOuterConsumer

/-!
# Lemma U, unit M7 (1/3): the outer density `Sd.o := oPU` and the pair-domination premise `OuterCoefPt`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M7/`. `LU:n` = `lemmaU_v44.tex` line `n` (Step 8, `LU:337–357`;
Lemma T(iv), `LU:127–137`). New file; nothing existing is edited.

Notation at time `t`: outer ramp `[outLo, supTop] = [ln(253λ₁/λ), ln(379.5λ₁/λ)]` (length `ℓ₁`), `z_k = zU B k t`,
`v = vSh B t = ln(λ₁/λ)`, outer centre coordinate `wO = ln(253λ₁/ρ)`, `ε = e^{−4s} = ε_e · decO`,
`ε_e(t) = (λ(t)/(253λ₁))⁴` (`LU:337`).

* `Zo k t = ∫_{outLo}^{supTop} z_k²` (the per-time ramp norms; D5a / `rampNorms_input` bounds them by `N_k²`).
* `sobT t = (Z₂/ℓ₁ + 2√Z₂√Z₃)^{1/2}` (Lemma S with `Ξ = 1`: `sup_ramp |z₂| ≤ sobT`).
* `oPU j t = ε_e·DP·bracketM_j(Z, Z₂·sob, √Z₂·sob·√Z₃)·DP + (2b̄ sup|χ′|/253)(λ/λ₁)·DP·Z_j`: the time-pointwise
  version of `QOuterDelta.DeltaOTrue` (same coefficients `cfO`, same double count of `DP = D(253)φ(253)`), with
  `b̄ := SA.abar` (R_QHO F-2(g)). It does not depend on the centre `ρ`. It is continuous and `≥ 0` whenever the
  `Zo k` are (`PUOuterTime`), which is what `UReg.o_cont/o_nonneg` ask (R_PUT N-4).
* `OuterCoefPt B ρ t j` — **the remaining premise** (G-K gate + A-jet box content, `LU_PLAN` F-5/F-6): on the open
  outer ramp, the outer-cutoff divergence-form integrand `czSum j (ε, XOut, A-jets, z)` is bounded by
  `εΘφ · Σ_c kS(comps_c)·mono_c(z)`, `kS cs = Σ_{(m,c)∈cs} c|rem_m|` (the kernels of `QLinkOuter` without `decO` and
  without the `Y|ρ̂|` term, at the frame point `(s, wO, gU, v)`), with the class monomials
  `z_k²` (`Ko_jk`) and `|z_a|·|z_b z_c|` (`Kzo_j_abc`). The class lists per level are those of `QOuterDelta.bracketO`
  (structural zeros of levels 0, 1: R_QHO F-2(f) is *encoded* in this premise and must be verified by the G-K gate).
  It uses the **literal** comps (the weakest form); a true-coefficient version (`tcomps_*`) implies it by
  `sum_comps_mono` and `tcomps_*_le`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

/-! ### Per-time ramp quantities -/

/-- `Z_k(t) = ∫_{ln(253λ₁/λ)}^{ln(379.5λ₁/λ)} z_k²`. -/
def Zo (B : BSData) (k : ℕ) (t : ℝ) : ℝ := ∫ s in outLo B t..supTop B t, zU B k t s ^ 2

/-- `ε_e(t) = (λ(t)/(253λ₁))⁴`, the value of `ε` at the outer ramp entry (`LU:337`). -/
def epsE (B : BSData) (t : ℝ) : ℝ := (B.lam t / (253 * B.lam1)) ^ 4

/-- `sob(t) = (Z₂/ℓ₁ + 2√Z₂√Z₃)^{1/2}` (Lemma S, `Ξ = 1`, `ℓ = ℓ₁`). -/
def sobT (B : BSData) (t : ℝ) : ℝ := √(Zo B 2 t / ell1 + 2 * √(Zo B 2 t) * √(Zo B 3 t))

/-- The pad value of `b_z` (`OuterPad`, `zoneIIIBox_input`). -/
def bzP : ℝ := 0.014306

/-- The pad value of the `z₁` bound (`Spec.Z1R`, `uBox_zone3_Z1R`). -/
def z1P : ℝ := 0.508289

/-! ### The bracket as a linear form -/

/-- Coefficients of `bracketO` (at the pad `b_z`, `z₁`): column `0..3` multiply `N_k²`, `4` multiplies `C₂₂₂`, `5`
multiplies `C₂₂₃`. -/
def cfO : ℕ → ℕ → ℝ
  | 0, 0 => QoTrue.Ko_00
  | 0, 1 => QoTrue.Ko_01
  | 0, _ => 0
  | 1, 0 => QoTrue.Ko_10
  | 1, 1 => KfO11 bzP z1P
  | 1, 2 => KfO12 bzP z1P + footwOut1
  | 1, 3 => KfO13 z1P
  | 1, _ => 0
  | _ + 2, 0 => QoTrue.Ko_20
  | _ + 2, 1 => QoTrue.Ko_21
  | _ + 2, 2 => KfO22 bzP z1P + footwOut2
  | _ + 2, 3 => KfO23 bzP z1P
  | _ + 2, 4 => QoTrue.Kzo_2_222 + 1 / 3 * W33Out * QoTrue.CXI
  | _ + 2, 5 => QoTrue.Kzo_2_223
  | _ + 2, _ => 0

/-- The bracket of level `j` as a linear form in `(M₀..M₃, c₂₂₂, c₂₂₃)`. -/
def bracketM (j : ℕ) (M : ℕ → ℝ) (c2 c3 : ℝ) : ℝ :=
  cfO j 0 * M 0 + cfO j 1 * M 1 + cfO j 2 * M 2 + cfO j 3 * M 3 + cfO j 4 * c2 + cfO j 5 * c3

theorem bracketO_eq_M {j : ℕ} (hj : j < 3) (N : ℕ → ℝ) :
    bracketO j N bzP z1P = bracketM j N (C222O N) (C223O N) := by
  interval_cases j <;> simp only [bracketO, bracketM, cfO] <;> ring

/-! ### The outer density -/

/-- The Lemma T(iv) coefficient `2b̄ sup|χ′|/253` (`b̄ := SA.abar`). -/
def kTO : ℝ := 2 * SA.abar * chipO / 253

/-- **The outer density `Sd.o`** (time-pointwise Step 8 majorant). -/
def oPU (B : BSData) (j : ℕ) (t : ℝ) : ℝ :=
  epsE B t * DPO * bracketM j (fun k => Zo B k t) (Zo B 2 t * sobT B t)
      (√(Zo B 2 t) * sobT B t * √(Zo B 3 t)) * DPO
    + kTO * (B.lam t / B.lam1) * DPO * Zo B j t

/-! ### The pair-domination premise -/

/-- `kS cs = Σ_{(m,c)∈cs} c|rem_m|` (`kerKO cs 0 = decO · kS cs`). -/
def kS (cs : UComps) (w g v s : ℝ) : ℝ := (cs.map fun mc => mc.2 * |remOut mc.1 w g v s|).sum

/-- The outer centre coordinate `ln(253λ₁/ρ)`. -/
def wO (B : BSData) (ρ : ℝ) : ℝ := Real.log (253 * B.lam1 / ρ)

/-- The class sum `Σ_c kS(comps_c)·mono_c(z)` of level `j` at the frame point `(s, wO, gU, v)`. -/
def coefRhs (j : ℕ) (B : BSData) (ρ t s : ℝ) : ℝ :=
  let k := fun cs => kS cs (wO B ρ) gU (vSh B t) s
  let z := fun i => zU B i t s
  match j with
  | 0 => k comps_Ko_00 * z 0 ^ 2 + k comps_Ko_01 * z 1 ^ 2
  | 1 => k comps_Ko_10 * z 0 ^ 2 + k comps_Ko_11 * z 1 ^ 2 + k comps_Ko_12 * z 2 ^ 2
      + k comps_Kzo_1_012 * (|z 0| * |z 1| * |z 2|) + k comps_Kzo_1_112 * (|z 1| * |z 1| * |z 2|)
      + k comps_Kzo_1_113 * (|z 1| * |z 1| * |z 3|) + k comps_Kzo_1_122 * (|z 1| * z 2 ^ 2)
  | _ => k comps_Ko_20 * z 0 ^ 2 + k comps_Ko_21 * z 1 ^ 2 + k comps_Ko_22 * z 2 ^ 2 + k comps_Ko_23 * z 3 ^ 2
      + k comps_Kzo_2_022 * (|z 0| * z 2 ^ 2) + k comps_Kzo_2_023 * (|z 0| * |z 2| * |z 3|)
      + k comps_Kzo_2_122 * (|z 1| * z 2 ^ 2) + k comps_Kzo_2_123 * (|z 1| * |z 2| * |z 3|)
      + k comps_Kzo_2_133 * (|z 1| * z 3 ^ 2) + k comps_Kzo_2_222 * (|z 2| * z 2 ^ 2)
      + k comps_Kzo_2_223 * (|z 2| * |z 2| * |z 3|)

/-- **The remaining premise of M7** (G-K gate + A-jet box, OPEN): on the open outer ramp the outer-cutoff
divergence-form integrand is bounded by the class sum, per unit `εΘφ`. -/
def OuterCoefPt (B : BSData) (ρ t : ℝ) (j : ℕ) : Prop :=
  ∀ s ∈ Ioo (outLo B t) (supTop B t),
    czSum j (epsU s) (fun m => XOut B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
      ≤ epsU s * thPhi B ρ t s * coefRhs j B ρ t s

/-! ### Nonnegativity of the coefficients -/

theorem footwOut1_nonneg (hQ : QLink QHair) : 0 ≤ footwOut1 :=
  PE.eval_nonneg (fun i => (xBaseO_bnd hQ i).1) _

theorem footwOut2_nonneg (hQ : QLink QHair) : 0 ≤ footwOut2 :=
  PE.eval_nonneg (fun i => (xBaseO_bnd hQ i).1) _

theorem W33Out_nonneg (hQ : QLink QHair) : 0 ≤ W33Out :=
  PE.eval_nonneg (fun i => (xBaseO_bnd hQ i).1) _

theorem cfO_nonneg (hQ : QLink QHair) (hO : QLinkOuter QoHair) (j i : ℕ) : 0 ≤ cfO j i := by
  obtain ⟨⟨a00, -⟩, ⟨a01, -⟩, ⟨a10, -⟩, ⟨a11, -⟩, ⟨a12, -⟩, ⟨b012, -⟩, ⟨b112, -⟩, ⟨b113, -⟩, ⟨b122, -⟩,
    ⟨a20, -⟩, ⟨a21, -⟩, ⟨a22, -⟩, ⟨a23, -⟩, ⟨b022, -⟩, ⟨b023, -⟩, ⟨b122', -⟩, ⟨b123, -⟩, ⟨b133, -⟩, ⟨b222, -⟩,
    ⟨b223, -⟩, ⟨cxi, -⟩⟩ := qoTrue_bounds hO
  have f1 := footwOut1_nonneg hQ
  have f2 := footwOut2_nonneg hQ
  have w3 := W33Out_nonneg hQ
  have hb : (0 : ℝ) ≤ bzP := by norm_num [bzP]
  have hz : (0 : ℝ) ≤ z1P := by norm_num [z1P]
  match j, i with
  | 0, 0 => exact a00
  | 0, 1 => exact a01
  | 0, _ + 2 => exact le_rfl
  | 1, 0 => exact a10
  | 1, 1 => show 0 ≤ KfO11 bzP z1P; unfold KfO11; nlinarith [mul_nonneg hb b012, mul_nonneg hz b112, mul_nonneg hz b113, mul_nonneg hz b122, mul_nonneg hb b022, mul_nonneg hb b023, mul_nonneg hz b122', mul_nonneg hz b123, mul_nonneg hz b133, mul_nonneg w3 cxi]
  | 1, 2 => show 0 ≤ KfO12 bzP z1P + footwOut1; unfold KfO12; nlinarith [mul_nonneg hb b012, mul_nonneg hz b112, mul_nonneg hz b113, mul_nonneg hz b122, mul_nonneg hb b022, mul_nonneg hb b023, mul_nonneg hz b122', mul_nonneg hz b123, mul_nonneg hz b133, mul_nonneg w3 cxi]
  | 1, 3 => show 0 ≤ KfO13 z1P; unfold KfO13; nlinarith [mul_nonneg hb b012, mul_nonneg hz b112, mul_nonneg hz b113, mul_nonneg hz b122, mul_nonneg hb b022, mul_nonneg hb b023, mul_nonneg hz b122', mul_nonneg hz b123, mul_nonneg hz b133, mul_nonneg w3 cxi]
  | 1, _ + 4 => exact le_rfl
  | _ + 2, 0 => exact a20
  | _ + 2, 1 => exact a21
  | _ + 2, 2 => show 0 ≤ KfO22 bzP z1P + footwOut2; unfold KfO22; nlinarith [mul_nonneg hb b012, mul_nonneg hz b112, mul_nonneg hz b113, mul_nonneg hz b122, mul_nonneg hb b022, mul_nonneg hb b023, mul_nonneg hz b122', mul_nonneg hz b123, mul_nonneg hz b133, mul_nonneg w3 cxi]
  | _ + 2, 3 => show 0 ≤ KfO23 bzP z1P; unfold KfO23; nlinarith [mul_nonneg hb b012, mul_nonneg hz b112, mul_nonneg hz b113, mul_nonneg hz b122, mul_nonneg hb b022, mul_nonneg hb b023, mul_nonneg hz b122', mul_nonneg hz b123, mul_nonneg hz b133, mul_nonneg w3 cxi]
  | _ + 2, 4 => show 0 ≤ QoTrue.Kzo_2_222 + 1 / 3 * W33Out * QoTrue.CXI; nlinarith [mul_nonneg hb b012, mul_nonneg hz b112, mul_nonneg hz b113, mul_nonneg hz b122, mul_nonneg hb b022, mul_nonneg hb b023, mul_nonneg hz b122', mul_nonneg hz b123, mul_nonneg hz b133, mul_nonneg w3 cxi]
  | _ + 2, 5 => exact b223
  | _ + 2, _ + 6 => exact le_rfl

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.bracketO_eq_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bracketO_eq_M

end CWFlow.Hairclip.Step3.LemmaU.PU
