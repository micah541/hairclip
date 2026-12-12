import CWFlow.Hairclip.LemmaU.PUSpec
import CWFlow.Hairclip.LemmaU.QOuterDelta
import CWFlow.Hairclip.LemmaU.VEqZ
import CWFlow.Hairclip.LemmaU.WJ.WeightJets
import CWFlow.Hairclip.SAD1.DivAlg2

/-!
# Lemma U, PU-S fix round F-1: the concrete term record `puTerms` (instantiates `PUSpec.UTerms`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_PUS/` (fix round; review `TAKEOVER/R_PUS/REVIEW_PUS.md` F-1).
`LU:n` = `lemmaU_v44.tex` line `n`. New file; `PUForm/PUSpec/PUAssembly` are not edited.

Notation at time `t`: `z_k = sDer k (B.v t)`, `s_ρ = ln(ρ/λ(t))`, `v = ln(λ₁/λ(t))`, support `[ln 28, supTop]`,
inner ramp `[ln 28, ln 56]`, outer ramp `[ln(253λ₁/λ), supTop]`; `ε = e^{−4s}`, `Θφ = thPhi`.

| field | definition | source |
|---|---|---|
| `trans j` | `∫∂_tΨ z_j² + 2∫Ψ z_j(−∂_s^j(c z₁))`, `c = SA.D1.cOf a b cθ s = ¼ − a − b cθ e^{−s}` | M2 `vRHS` first term; Lemma T (`LU:112`) |
| `qB j` | `∫ Σ_i CZ_{j,i}(ε, η²χ²(Θφ)^{(m)}, A_i^{(r)}, z)` | divForm (`SAD1/DivAlg*`) with M1 `psiJ_split`, base part |
| `qI j` | same with `X_m = χ²·remEtaJ m` | inner cutoff part (`LU:289`) |
| `qO j` | same with `X_m = η²·remChiJ m` | outer cutoff part |
| `rIn j` | `Y_{j+1}∫_in εΘφ|ρ̂_in|z_j² + footw_j∫_in εΘφ z₂² + [j=2](W₃₃/3)∫_in εΘφ|c_η||z₂|³` | Step 1 remainders on the inner ramp (`LU:296–311`, Step 5) |
| `rOut j` | `Y_{j+1}∫_out εΘφ|ρ̂_out|z_j² + footw^out_j∫_out εΘφ z₂² + [j=2](W₃₃^out/3)∫_out εΘφ|c_ξ||z₂|³` | Step 8 analogues |
| `oT j` | `b̄∫e^{−s}|(χ²)′|η²Θφ z_j²` | Lemma T(iv) outer b-cut |
| `forc j` | `2∫Ψ z_j ∂_s^j R̂` | M2 `Rhat`; Step 9 |

The `A_i` are M2's `A0U, A1U, A2U` (`calG_decompU`: `G(V) − G(U₁) = A₂z₂ + A₁z₁ + A₀z₀`), their jets `aJ` are
`iteratedDeriv r`; the divergence-form quadratic forms are `SA.D1.Div.CZ_j_i` (level 2: `DivAlg2`), whose integrand
`T_j_i = −2Ψz_jD^j(ε(D² − 5D + 6)(A_iz_i))` is the `A_i` share of `2Ψz_j∂_s^j(−εL[G(V) − G(U₁)])`
(`L = SA.D1.Lop = D² − 5D + 6`), with `X = psiJ` (jets of `Ψ`, `e = ε` separate; LU_M1 F-a).
Inner kernels: `NumUHair.rhoIn`, `cetaIn` at `(s_ρ − ln 56, gU)` (the same kernels as the `K_jj`, `C_η` certificates);
outer: `NumUHair.rhoOut`, `cxiOut` at `(ln(253λ₁/ρ), gU, v)` (as `K^o_jj`, `C_ξ`). `Y_{j+1} = lit_Ynext_j` (the `Y` of
`T_K`/`T_KO` for `K_jj`, `K^o_jj`); `footw_j = P.footw j` (inner, literal record); `footw^out_j = footwOut1/2`,
`W₃₃^out = W33Out` (`QOuterDelta`, closed forms of the true base inputs); `W₃₃ = lit_W33`.
The level-2 L⁴ foot uses the merged reserve step (`LU:303–310`: `c_in²F_in/(4δ_r) + c_out²F_out/(4δ_r)`, one
`δ_r N₄²`); levels ≤ 1 the separate Young steps; in both cases the data coefficient is `footw_j` / `footw^out_j` on
`F_in = ∫_in εΘφ z₂²`, `F_out = ∫_out εΘφ z₂²`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair WJ

/-! ### Coefficient jets and the divergence-form sum -/

/-- `A_i(t, ·)`, `i = 0, 1, 2` (M2 `A0U, A1U, A2U`). -/
def AU (B : BSData) (t : ℝ) : ℕ → ℝ → ℝ
  | 0 => A0U B t
  | 1 => A1U B t
  | _ => A2U B t

/-- `A_i^{(r)}(t, s)`. -/
def aJ (B : BSData) (t : ℝ) (i r : ℕ) (s : ℝ) : ℝ := iteratedDeriv r (AU B t i) s

/-- `Σ_{i<3} CZ_{j,i}(e, X, A_i-jets, z)` (`SAD1/DivAlg.lean`, `DivAlg2.lean`). -/
def czSum (j : ℕ) (e : ℝ) (X : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) : ℝ :=
  match j with
  | 0 => SA.D1.Div.CZ_0_0 e X (a 0) z + SA.D1.Div.CZ_0_1 e X (a 1) z + SA.D1.Div.CZ_0_2 e X (a 2) z
  | 1 => SA.D1.Div.CZ_1_0 e X (a 0) z + SA.D1.Div.CZ_1_1 e X (a 1) z + SA.D1.Div.CZ_1_2 e X (a 2) z
  | _ => SA.D1.Div.CZ_2_0 e X (a 0) z + SA.D1.Div.CZ_2_1 e X (a 1) z + SA.D1.Div.CZ_2_2 e X (a 2) z

/-- `s_ρ(t) = ln(ρ/λ(t))`. -/
def sRho (B : BSData) (ρ t : ℝ) : ℝ := Real.log (ρ / B.lam t)

/-- `v(t) = ln(λ₁/λ(t))` (the outer-cutoff shift of M1's `chiJ`). -/
def vSh (B : BSData) (t : ℝ) : ℝ := Real.log (B.lam1 / B.lam t)

/-- The quadratic-form integral with weight jets `X` (functions of `s`). -/
def qGen (B : BSData) (j : ℕ) (t : ℝ) (X : ℕ → ℝ → ℝ) : ℝ :=
  ∫ s in Real.log 28..supTop B t,
    czSum j (epsU s) (fun m => X m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)

/-- Base weight jets `η²χ²(Θφ)^{(m)}` (first term of `psiJ_split`). -/
def XBase (B : BSData) (ρ t : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  etaSqJ 0 s * chiSqJ (vSh B t) 0 s * thJ (sRho B ρ t) m s

/-- Inner-cutoff weight jets `χ²·rem^η_m Θφ`. -/
def XIn (B : BSData) (ρ t : ℝ) (m : ℕ) (s : ℝ) : ℝ := chiSqJ (vSh B t) 0 s * remEtaJ (sRho B ρ t) m s

/-- Outer-cutoff weight jets `η²·rem^χ_m Θφ`. -/
def XOut (B : BSData) (ρ t : ℝ) (m : ℕ) (s : ℝ) : ℝ := etaSqJ 0 s * remChiJ (vSh B t) (sRho B ρ t) m s

/-! ### Literal multipliers of the remainders -/

/-- `Y_{j+1}` of the interpolation remainder (`lit_Ynext_j`, the `Y` of `T_K`/`T_KO` for `K_jj`, `K^o_jj`). -/
def YnL : ℕ → ℝ
  | 0 => lit_Ynext_0
  | 1 => lit_Ynext_1
  | _ => lit_Ynext_2

/-- `footw^out_j` (`QOuterDelta.footwOut1/2`; `0` at level 0). -/
def footwOutL : ℕ → ℝ
  | 0 => 0
  | 1 => footwOut1
  | _ => footwOut2

/-! ### Remainder densities -/

/-- Inner remainder `rIn j`. -/
def rInPU (P : PUConsts) (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  YnL j * (∫ s in Real.log 28..Real.log 56,
      epsU s * thPhi B ρ t s * |rhoIn (sRho B ρ t - Real.log 56) gU s| * zU B j t s ^ 2)
    + P.footw j * dRamp B ρ 2 t
    + (match j with
      | 0 => 0
      | 1 => 0
      | _ => lit_W33 / 3 * ∫ s in Real.log 28..Real.log 56,
          epsU s * thPhi B ρ t s * |cetaIn (sRho B ρ t - Real.log 56) gU s| * |zU B 2 t s| ^ 3)

/-- The outer ramp start `ln(253λ₁/λ(t))`. -/
def outLo (B : BSData) (t : ℝ) : ℝ := Real.log (253 * B.lam1 / B.lam t)

/-- Outer remainder `rOut j`. -/
def rOutPU (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  YnL j * (∫ s in outLo B t..supTop B t,
      epsU s * thPhi B ρ t s * |rhoOut (Real.log (253 * B.lam1 / ρ)) gU (vSh B t) s| * zU B j t s ^ 2)
    + footwOutL j * (∫ s in outLo B t..supTop B t, epsU s * thPhi B ρ t s * zU B 2 t s ^ 2)
    + (match j with
      | 0 => 0
      | 1 => 0
      | _ => W33Out / 3 * ∫ s in outLo B t..supTop B t,
          epsU s * thPhi B ρ t s * |cxiOut (Real.log (253 * B.lam1 / ρ)) gU (vSh B t) s| * |zU B 2 t s| ^ 3)

/-- Outer cutoff part of the b-term, `b̄∫e^{−s}|(χ²)′|η²Θφ z_j²` (Lemma T(iv)). -/
def oTPU (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  SA.abar * ∫ s in Real.log 28..supTop B t,
    Real.exp (-s) * |deriv (fun s' => chiU B.lam1 (B.lam t * Real.exp s') ^ 2) s|
      * etaU (Real.exp s) ^ 2 * thPhi B ρ t s * zU B j t s ^ 2

/-- Transport terms `∫∂_tΨ z_j² + 2∫Ψ z_j(−∂_s^j(c z₁))`. -/
def transPU (B : BSData) (ρ cθ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (∫ s in Real.log 28..supTop B t, deriv (fun t' => PsiU B.lam1 (B.lam t') ρ s) t * zU B j t s ^ 2)
    + 2 * ∫ s in Real.log 28..supTop B t, PsiU B.lam1 (B.lam t) ρ s * zU B j t s *
        -iteratedDeriv j (fun s' => SA.D1.cOf (B.a t) (B.b t) cθ s' * sDer 1 (B.v t) s') s

/-- Forcing pairing `2∫Ψ z_j ∂_s^j R̂`. -/
def forcPU (B : BSData) (ρ cθ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  2 * ∫ s in Real.log 28..supTop B t, PsiU B.lam1 (B.lam t) ρ s * sDer j (B.v t) s * iteratedDeriv j (Rhat B cθ t) s

/-- **The concrete term record.** -/
def puTerms (P : PUConsts) (B : BSData) (ρ cθ : ℝ) : UTerms where
  trans := transPU B ρ cθ
  qB := fun j t => qGen B j t (XBase B ρ t)
  qI := fun j t => qGen B j t (XIn B ρ t)
  qO := fun j t => qGen B j t (XOut B ρ t)
  rIn := rInPU P B ρ
  rOut := rOutPU B ρ
  oT := oTPU B ρ
  forc := forcPU B ρ cθ

/-- Linearity of `czSum` in the weight jets: the three parts add up to the `psiJ` form (pointwise in `s`). -/
theorem czSum_add3 (j : ℕ) (e : ℝ) (X1 X2 X3 : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) :
    czSum j e (fun m => X1 m + X2 m + X3 m) a z = czSum j e X1 a z + czSum j e X2 a z + czSum j e X3 a z := by
  rcases j with _ | _ | j <;>
    simp only [czSum, SA.D1.Div.CZ_0_0, SA.D1.Div.CZ_0_1, SA.D1.Div.CZ_0_2, SA.D1.Div.CZ_1_0,
      SA.D1.Div.CZ_1_1, SA.D1.Div.CZ_1_2, SA.D1.Div.CZ_2_0, SA.D1.Div.CZ_2_1, SA.D1.Div.CZ_2_2] <;> ring

/-- `psiJ_split` in the `XBase + XIn + XOut` form. -/
theorem psiJ_eq_parts {B : BSData} {ρ t : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hle : B.lam t ≤ B.lam1)
    {m : ℕ} (hm : m ≤ 3) (s : ℝ) :
    psiJ B.lam1 (B.lam t) ρ m s = XBase B ρ t m s + XIn B ρ t m s + XOut B ρ t m s :=
  psiJ_split ρ h1 hl hle hm s

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.czSum_add3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms czSum_add3
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.psiJ_eq_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psiJ_eq_parts

set_option pp.parens true in
#print czSum
set_option pp.parens true in
#print qGen
set_option pp.parens true in
#print XBase
set_option pp.parens true in
#print XIn
set_option pp.parens true in
#print XOut
set_option pp.parens true in
#print rInPU
set_option pp.parens true in
#print rOutPU
set_option pp.parens true in
#print oTPU
set_option pp.parens true in
#print transPU
set_option pp.parens true in
#print forcPU
set_option pp.parens true in
#print puTerms

end CWFlow.Hairclip.Step3.LemmaU.PU
