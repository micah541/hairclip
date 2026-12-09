import CWFlow.Hairclip.TipRay.ChartNum
import CWFlow.Hairclip.Flux3.Window
import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.U1.Defs

/-!
# W3B (1): the shell-profile premise `ShellProfNum` and the closed arithmetic `MDataArith` of `F:lem:data`

`TAKEOVER/R_W2A/REVIEW_W2A.md` §4.4; literals and node shapes from `TAKEOVER/W3P/W3P_REPORT.md` §2–§3
(`W3P/tools/pf1_spn.py`, outputs `spn_literals.json` 9392561f…, `pf1_exact.json` 028e0a04…).

* `ShellProfNum S D`: **fixed-number premise** (statement about `S`, `D` only): the profile integrals of `F:lem:data` on
  the shell at every `|α| ≤ 2.5·10⁻⁴` — `∫_S (Dᵏ d)² ds ≤ dShI k` (`k ≤ 4`), `∫ (P⁽ⁱ⁾)² ds ≤ PShI` (`i = 2, 3, 4`),
  `∫ (P″)⁴ ds ≤ P2sqSh`. Certificate `chart4_shell.json` (pinned v39). Text of W3P §2, verbatim.
* `MDataWit`: square-root witnesses (`r ≥ 0`, `r² ≥ x`); `MDataWit.ok K r`.
* `MDataArith K r`: the seven nodes `M0, M1, M2, m3c, m3s, m4c, m4s` of W3P §3 (the s₂ nodes are `DataArith`),
  in exact rational form (window entries `(w², a, b)` with the θ weights of `flux2_data.json`).
* `hairWit`, `hairWit_ok`, `mDataArith_hair`: the instance at `hairK`, `flux2Consts_hairR` (by `norm_num`).

No sorry/admit/axiom/native_decide. New fixed-number facts: only the nine `ShellProfNum` literals (certificate tags on the defs).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.FluxM

open CWFlow.Hairclip Step3 TipRay Flux3

/-! ### The shell-profile literals (W3P §2; smallest 6-digit decimals `≥` the pinned upper doubles) -/

/-- `∫_S (Dᵏd)² ds`, k = 0..4.
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json key=res.Dd_int_ds.{0,1,2,3,4} raw=(8.31164748075727e-10,2.8476146582333994e-09,1.0724950179496799e-08,4.2680710607747685e-08,1.7587912661832774e-07) lit=(8.31165e-10,2.84762e-9,1.0725e-8,4.26808e-8,1.7588e-7) dir=up kind=c -/
def dShI : Fin 5 → ℝ := ![8.31165e-10, 2.84762e-9, 1.0725e-8, 4.26808e-8, 1.7588e-7]

/-- `∫_S (P⁽ⁱ⁾)² ds`, i = 2, 3, 4.
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json key=res.P_int_ds.{2,3,4} raw=(2.825713982828264e-15,4.404963516603203e-19,5.33759294743449e-22) lit=(2.82572e-15,4.40497e-19,5.3376e-22) dir=up kind=c -/
def PShI : Fin 3 → ℝ := ![2.82572e-15, 4.40497e-19, 5.3376e-22]

/-- `∫_S (P″)⁴ ds`.
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/chart4_shell.json key=res.P2sq_int_ds raw=1.4925701878374877e-28 lit=1.49258e-28 dir=up kind=c -/
def P2sqSh : ℝ := 1.49258e-28

/-- **Fixed-number premise: the profile part of F:lem:data on the shell** (W3P SPN; REVIEW_W2A §4.4).
`d = d_c(α, ·)` at `c = −σ_tip`, `P⁽ⁱ⁾ = Pj D α i` (x-derivatives of `αψ̂₃′ + α²ĥ₂′`), `ds = dσ/σ`, `σ = x + σ_tip`, at every
`|α| ≤ 2.5·10⁻⁴`. Certificate: `chart4_shell.json` (pinned v39), integrals over the whole shell `σ ∈ [54.75, 57.76]`. Only the fields
the Lean-shaped replay PF1 uses. `P⁽⁴⁾` and `D⁴d` need `ψ̂₃⁽⁵⁾`, `ĥ₂⁽⁵⁾` (far-field piece, `SlowData5`). -/
structure ShellProfNum (S : Shrinker) (D : U1.SlowData5) : Prop where
  dDint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ k : Fin 5,
    ∫ σ in (57 + S.sigmaTip)..(60 + S.sigmaTip),
      sDer k (SA.D1.TR.dProfC D.toSlowData α (-S.sigmaTip)) (Real.log σ) ^ 2 / σ ≤ dShI k
  Pint : ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ i : Fin 3,
    ∫ x in (57 : ℝ)..60, Pj D.toSlowData α ((i : ℕ) + 2) x ^ 2 / (x + S.sigmaTip) ≤ PShI i
  P2sq : ∀ α : ℝ, |α| ≤ 2.5e-4 →
    ∫ x in (57 : ℝ)..60, Pj D.toSlowData α 2 x ^ 4 / (x + S.sigmaTip) ≤ P2sqSh

/-! ### Constants of the data stage -/

/-- `σ_min = 54.75` (lower end of the shell). -/
def smin : ℝ := 54.75
/-- `σ_max = 57.76` (upper end of the shell). -/
def smax : ℝ := 57.76
/-- `y_max = 57.76 + e` (`|Y − σ| ≤ e` on the shell). -/
def ymax : ℝ := 57.76 + eSh
/-- `|S|_s ≤ 3/54.75 = 4/73`. -/
def Sds : ℝ := 4 / 73
/-- `(1 + ρ)(y_max/28)·2Ê_k`: the bound of `∫_S (z^A_k∘Y)² ds`, `k ≤ 2`. -/
def QE (K : BSConsts) (k : ℕ) : ℝ := (1 + rhoSh) * (ymax / 28) * 2 * K.Eh k
/-- `F = 2 y_max⁵/28` (the (BΦ) window factor). -/
def Fw : ℝ := ymax ^ 5 / 28 * 2
/-- absorption factors -/
def d22 : ℝ := 1 - Bsh22 / smin ^ 2
def d33 : ℝ := 1 - Bsh33 / smin ^ 3
def d44 : ℝ := 1 - Bsh44 / smin ^ 4
/-- `s₃² = σ_min⁻⁵ d₃₃⁻²`, `s₄² = σ_min⁻⁷ d₄₄⁻²`. -/
def s3sq : ℝ := 1 / (smin ^ 5 * d33 ^ 2)
def s4sq : ℝ := 1 / (smin ^ 7 * d44 ^ 2)

/-- The θ weights of `flux2_data.json` (level 3: 4 entries; level 4: 15 entries). -/
def th3 : Fin 4 → ℝ := ![982975891 / 1000000004, 2323 / 1000000004, 8276789 / 500000002, 234103 / 500000002]
def th4 : Fin 15 → ℝ := ![198561828 / 200000003, 1 / 200000003, 1 / 1000000015, 1 / 1000000015, 1 / 1000000015,
  1 / 1000000015, 1 / 1000000015, 1423182 / 200000003, 16 / 1000000015, 1 / 1000000015, 1 / 1000000015,
  1 / 1000000015, 1 / 1000000015, 73231 / 1000000015, 242 / 142857145]

/-! ### Witnesses -/

/-- Square-root witnesses of PF1 (`r ≥ 0`, `r² ≥ x`). -/
structure MDataWit where
  zq : Fin 3 → ℝ
  rD : Fin 5 → ℝ
  rS : ℝ
  rP2 : ℝ
  rP3 : ℝ
  rP4 : ℝ
  rP2sq : ℝ
  isq : ℝ

/-- The witness conditions. -/
structure MDataWit.ok (K : BSConsts) (r : MDataWit) : Prop where
  zq : ∀ k : Fin 3, 0 ≤ r.zq k ∧ QE K k ≤ r.zq k ^ 2
  rD : ∀ k : Fin 5, 0 ≤ r.rD k ∧ dShI k ≤ r.rD k ^ 2
  rS : 0 ≤ r.rS ∧ Sds ≤ r.rS ^ 2
  rP2 : 0 ≤ r.rP2 ∧ PShI 0 ≤ r.rP2 ^ 2
  rP3 : 0 ≤ r.rP3 ∧ PShI 1 ≤ r.rP3 ^ 2
  rP4 : 0 ≤ r.rP4 ∧ PShI 2 ≤ r.rP4 ^ 2
  rP2sq : 0 ≤ r.rP2sq ∧ P2sqSh ≤ r.rP2sq ^ 2
  isq : 0 ≤ r.isq ∧ 1 ≤ r.isq ^ 2 * smin

namespace MDataWit

variable (r : MDataWit)

/-- `y₀ = zq₀ + rD₀ + A₀ rS` -/
def y0 : ℝ := r.zq 0 + r.rD 0 + AshK 0 * r.rS
/-- `y₁ = zq₁ + rD₁ + A₁ rS` -/
def y1 : ℝ := r.zq 1 + r.rD 1 + AshK 1 * r.rS
/-- `r₂ = zq₂ + rD₂ + A₂ rS + B₂₂ rP₂` -/
def r2 : ℝ := r.zq 2 + r.rD 2 + AshK 2 * r.rS + Bsh22 * r.rP2
/-- `y₂ = r₂ + B₂₂ isq M̄₂` -/
def y2 : ℝ := r.r2 + Bsh22 * r.isq * FWL.M2
/-- `c₃` -/
def c3 : ℝ := r.rD 3 + AshK 3 * r.rS + Bsh32 * (FWL.M2 * r.isq + r.rP2) + Bsh33 * r.rP3
/-- `c₄` -/
def c4 : ℝ := r.rD 4 + AshK 4 * r.rS + Bsh42 * (FWL.M2 * r.isq + r.rP2) + Bsh43 * r.rP3 + Bsh44 * r.rP4 +
  2 * Bsh422 * r.rP2sq

end MDataWit

/-! ### The window lists (entries `(w², a, b)`: summand `w·e`, `∫_I e² ≤ a + bT`) -/

/-- Level 3: `[z₃ window, c₃, 3y₂, 2y₁]`, all times `s₃²`. -/
def L3w : Fin 4 → ℝ := ![s3sq * (1 + rhoSh), s3sq, s3sq * 9, s3sq * 4]
def L3a (K : BSConsts) : Fin 4 → ℝ := ![Fw * K.C0 1, 0, 0, 0]
def L3b (K : BSConsts) (r : MDataWit) : Fin 4 → ℝ := ![Fw * K.C1 1, r.c3 ^ 2, r.y2 ^ 2, r.y1 ^ 2]

/-- Level 4 (`s₄²·[L₄ ++ 36·Y₃ ++ (121, y₂) ++ (36, y₁)]`, W3P §3), entries in the order of `th4`. -/
def L4w : Fin 15 → ℝ :=
  ![s4sq * (1 + rhoSh), s4sq,
    s4sq * (Bsh43 ^ 2 / smin) * (s3sq * (1 + rhoSh)), s4sq * (Bsh43 ^ 2 / smin) * s3sq,
    s4sq * (Bsh43 ^ 2 / smin) * (s3sq * 9), s4sq * (Bsh43 ^ 2 / smin) * (s3sq * 4),
    s4sq * (4 * Bsh422 ^ 2 * FWL.M2 ^ 2 / smin),
    s4sq * 36 * (1 + rhoSh), s4sq * 36,
    s4sq * 36 * (Bsh33 ^ 2 / smin) * (s3sq * (1 + rhoSh)), s4sq * 36 * (Bsh33 ^ 2 / smin) * s3sq,
    s4sq * 36 * (Bsh33 ^ 2 / smin) * (s3sq * 9), s4sq * 36 * (Bsh33 ^ 2 / smin) * (s3sq * 4),
    s4sq * 121, s4sq * 36]
def L4a (K : BSConsts) (FC : Flux2.Flux2Consts) : Fin 15 → ℝ :=
  ![Fw * K.C0 2, 0, Fw * K.C0 1, 0, 0, 0, FC.sig2c, Fw * K.C0 1, 0, Fw * K.C0 1, 0, 0, 0, 0, 0]
def L4b (K : BSConsts) (FC : Flux2.Flux2Consts) (r : MDataWit) : Fin 15 → ℝ :=
  ![Fw * K.C1 2, r.c4 ^ 2, Fw * K.C1 1, r.c3 ^ 2, r.y2 ^ 2, r.y1 ^ 2, FC.sig2s, Fw * K.C1 1, r.c3 ^ 2,
    Fw * K.C1 1, r.c3 ^ 2, r.y2 ^ 2, r.y1 ^ 2, r.y2 ^ 2, r.y1 ^ 2]

/-- **The closed arithmetic of `F:lem:data` (a), (b)** (W3P §3, gate PF1): pointwise `M̄₀, M̄₁, M̄₂` and the windows
`m₃`, `m₄` (the `s₂` window is `Flux3.DataArith`). -/
structure MDataArith (K : BSConsts) (FC : Flux2.Flux2Consts) (r : MDataWit) : Prop where
  M0 : smax * r.y0 ^ 2 ≤ FWL.M0 ^ 2
  M1 : r.y1 ^ 2 ≤ smin * FWL.M1 ^ 2
  M2 : (r.r2 + r.y1) ^ 2 ≤ smin ^ 3 * d22 ^ 2 * FWL.M2 ^ 2
  m3c : ∑ i, L3w i * L3a K i / th3 i ≤ FWL.m3c
  m3s : ∑ i, L3w i * L3b K r i / th3 i ≤ FWL.m3s
  m4c : ∑ i, L4w i * L4a K FC i / th4 i ≤ FWL.m4c
  m4s : ∑ i, L4w i * L4b K FC r i / th4 i ≤ FWL.m4s

/-! ### Fixed facts -/

theorem th3_pos : ∀ i, 0 < th3 i := by
  intro i; fin_cases i <;> norm_num [th3]
theorem th4_pos : ∀ i, 0 < th4 i := by
  intro i; fin_cases i <;> norm_num [th4]
theorem th3_sum : ∑ i, th3 i ≤ 1 := by
  simp [th3, Fin.sum_univ_succ]; norm_num
theorem th4_sum : ∑ i, th4 i ≤ 1 := by
  simp [th4, Fin.sum_univ_succ]; norm_num

theorem consts_pos : 0 < smin ∧ 0 < d22 ∧ 0 < d33 ∧ 0 < d44 ∧ 0 ≤ rhoSh ∧ 0 < ymax ∧ 0 ≤ Bsh22 ∧ 0 ≤ Bsh32 ∧
    0 ≤ Bsh33 ∧ 0 ≤ Bsh42 ∧ 0 ≤ Bsh43 ∧ 0 ≤ Bsh44 ∧ 0 ≤ Bsh422 ∧ (∀ k, 0 ≤ AshK k) := by
  refine ⟨by norm_num [smin], by norm_num [d22, Bsh22, smin], by norm_num [d33, Bsh33, smin],
    by norm_num [d44, Bsh44, smin], by norm_num [rhoSh], by norm_num [ymax, eSh], by norm_num [Bsh22],
    by norm_num [Bsh32], by norm_num [Bsh33], by norm_num [Bsh42], by norm_num [Bsh43], by norm_num [Bsh44],
    by norm_num [Bsh422], ?_⟩
  intro k; fin_cases k <;> simp [AshK] <;> norm_num

/-! ### The instance at `hairK` (W3P `pf1_exact.json`, `witnesses`) -/

/-- The 12-digit witnesses of `pf1_exact.json`. -/
def hairWit : MDataWit where
  zq := ![0.00222542297746, 0.020755892795, 0.484046448775]
  rD := ![0.0000288299323621, 0.0000533630958623, 0.000103561575887, 0.000206593320318, 0.000419380495494]
  rS := 0.234082294393
  rP2 := 5.31575018225e-8
  rP3 := 6.63699480187e-10
  rP4 := 2.31032465252e-11
  rP2sq := 1.22171191367e-14
  isq := 0.13514747568

theorem hairWit_ok : hairWit.ok Glue.hairK := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;>
      simp [hairWit, QE, ymax, eSh, rhoSh, Glue.hairK] <;> norm_num
  · intro k; fin_cases k <;> simp [hairWit, dShI] <;> norm_num
  · simp [hairWit, Sds]; norm_num
  · simp [hairWit, PShI]; norm_num
  · simp [hairWit, PShI]; norm_num
  · simp [hairWit, PShI]; norm_num
  · simp [hairWit, P2sqSh]; norm_num
  · simp [hairWit, smin]; norm_num

/-- **PF1 at `hairK`, `flux2Consts_hairR`** (exact rationals; rooms W3P §3). -/
theorem mDataArith_hair : MDataArith Glue.hairK Flux2.flux2Consts_hairR hairWit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val, smax, MDataWit.y0, hairWit, AshK, FWL.M0]; norm_num
  · simp only [Matrix.cons_val, smin, MDataWit.y1, hairWit, AshK, FWL.M1]; norm_num
  · simp only [Matrix.cons_val, smin, d22, MDataWit.r2, MDataWit.y1, hairWit, AshK, FWL.M2, Bsh22]; norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, L3w, L3a, th3, Fw, ymax, eSh, s3sq, d33, smin, Bsh33,
      rhoSh, FWL.m3c, Glue.hairK]
    norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, L3w, L3b, th3, Fw, ymax, eSh, s3sq, d33, smin, Bsh33,
      rhoSh, FWL.m3s, Glue.hairK, MDataWit.c3, MDataWit.y2, MDataWit.r2, MDataWit.y1, hairWit, AshK, FWL.M2,
      Bsh22, Bsh32]
    norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, L4w, L4a, th4, Fw, ymax, eSh, s3sq, s4sq, d33, d44, smin,
      Bsh33, Bsh43, Bsh44, Bsh422, rhoSh, FWL.m4c, FWL.M2, Glue.hairK, Flux2.flux2Consts_hairR,
      Flux2.HairLitR.sig2c, Flux2.HairLitR.sig2s]
    norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, L4w, L4b, th4, Fw, ymax, eSh, s3sq, s4sq, d33, d44, smin,
      Bsh33, Bsh43, Bsh44, Bsh422, rhoSh, FWL.m4s, FWL.M2, Glue.hairK, Flux2.flux2Consts_hairR,
      Flux2.HairLitR.sig2c, Flux2.HairLitR.sig2s, MDataWit.c3, MDataWit.c4, MDataWit.y2, MDataWit.r2,
      MDataWit.y1, hairWit, AshK, Bsh22, Bsh32, Bsh42]
    norm_num

/-- info: 'CWFlow.Hairclip.FluxM.hairWit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairWit_ok
/-- info: 'CWFlow.Hairclip.FluxM.mDataArith_hair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mDataArith_hair

end CWFlow.Hairclip.FluxM
