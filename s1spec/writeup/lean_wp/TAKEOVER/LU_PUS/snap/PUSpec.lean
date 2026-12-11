import CWFlow.Hairclip.LemmaU.PUForm

/-!
# Lemma U, unit PU-S (2/3): densities, fork specs and the level conclusion `PropULevel`

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_PUS/`. `LU:n` = `lemmaU_v44.tex` line `n`; `UX:n` = `u_exact.py` line `n`.

Fix a trajectory `B`, a centre `ρ` (physical radius), its launch time `τρ` and the end `σ` of the bootstrap interval.
Write `z_k(t, s) = ∂_s^k v(t, e^s)` (`sDer k (B.v t) s`), `ε = e^{−4s}`, `Θφ = W(s − s_ρ(t)) D(s) φ(s)`
(`s_ρ(t) = ln(ρ/λ(t))`), `Ψ = PsiU` (`LU:97`), and let the full support be `s ∈ [ln 28, ln(379.5λ₁/λ(t))]` (as in
`energyU`), the inner ramp `s ∈ [ln 28, ln 56]`.

## The densities (all concrete; functions of `t`)

| name | density | consumed by (closure term, `UX`) |
|---|---|---|
| `dInfl j` | `∫_ramp (η²)′ Θφ z_j²` | inflow `c⁺_b Σ_in E^k_j` (`UX:106`) |
| `dRamp k` | `∫_ramp εΘφ z_k²`, `k ≤ 3` | rampE/rampX (`UX:107–108`), foot (`UX:110`) |
| `dRs` | `∫_ramp ε[Ĝ₂₂D − (1−4ā)g]₊ η²Wφ z₂²` | rs (`UX:109`) |
| `dS33`, `dT223` | `∫_ramp εΘφ|z₂|³`, `∫_ramp εΘφ z₂²|z₃|` | `𝒮₃₃`, `𝒯₂₂₃` (`UX:102–103`) |
| `dCoup k` | `∫_supp εΨ z_k²` | coupling (`UX:111`) |
| `dAbs k` | `∫_supp e^{−s}Ψ z_k²` | retained absorber; b-coupling `k = 1` (`UX:112`) |
| `dDamp k` | `∫_supp εη²χ²Wφ z_k²` (`= εΨ/D`) | retained damping `s_k` (`LU:263`) |
| `Sd.o j` | the outer-ramp density (abstract) | outer `Δ_j` (`UX:112`) |
| `Sd.phi j` | `‖∂^j_s R̂‖_Ψ` (abstract) | forcing `Φ_j` (`UX:114`) |

## The specs (what the forks prove; `LU_PLAN.md` §2)

* `UReg` (M1/M2/M4b): continuity of `𝔈_j` on `[τρ, σ]`, `HasDerivAt` inside, continuity and nonnegativity of every
  density on `[τρ, σ]` (densities are integrals of the jointly smooth flow, `LU_PLAN` F-8).
* `PointSpec j` (Steps 0–5, 8, 9 pointwise, `LU:395`): the master inequality
  `𝔈′_j + [j≤1]s_j·dDamp_j + absCoef_j·dAbs_j ≤ sDens_j + 2φ_j√𝔈_j`. It follows (`pointSpec_of_parts`) from the split
  specs `EnergyIdSpec` (M4b), `TransportSpec` (M4a), `BaseSpec` (M5), `InnerSpec` (M6a), `OuterPtSpec` (M7),
  `ForcPairSpec` (M3), stated over a term record `UTerms` (to be instantiated concretely by M4b).
* time integrals: `ConvSpec` (M6b, Step 6), `CubicSpec` (M6a, Lemma S at Step 4), `CoupSpec` (Step 7 pointwise),
  `OuterSpec` (M7, Step 8), `ForcSpec` (M3, Step 9), `LaunchSpec` (M8, Lemma launch).
* nonnegativity of the variable inputs: `UPos` (closed arithmetic).

The conclusion `PropULevel U B ρ τρ τ j` is Prop. U at level `j` **with the retained terms** (`LU:263`):
`𝔈_j(τ) + [j≤1]s_j∫dDamp_j + (c⁻K_b − b̄(C_j + K_b/28))∫dAbs_j ≤ centreB U j`.
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-! ### Pointwise objects -/

/-- `z_k(t, s) = ∂_s^k v(t, e^s)`. -/
def zU (B : BSData) (k : ℕ) (t s : ℝ) : ℝ := sDer k (B.v t) s

/-- The upper end `ln(379.5λ₁/λ(t))` of the support (as in `energyU`). -/
def supTop (B : BSData) (t : ℝ) : ℝ := Real.log (379.5 * B.lam1 / B.lam t)

/-- `ε = e^{−4s}`. -/
def epsU (s : ℝ) : ℝ := Real.exp (-(4 * s))

/-- `Θφ = W(s − ln(ρ/λ(t))) D(s) φ(s)` (cutoff-free, `LU:97`). -/
def thPhi (B : BSData) (ρ t s : ℝ) : ℝ := WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s

/-- `𝔈^ρ_j(t)` (`energyU`). -/
def EU (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ := energyU B.lam1 (B.lam t) ρ (B.v t) j

/-! ### Densities -/

/-- Inflow density `∫_{ln28}^{ln56} (η²)′ Θφ z_j²` (Lemma T(i),(ii),(iv), `LU:112–126`). -/
def dInfl (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56,
    deriv (fun s => etaU (Real.exp s) ^ 2) s * thPhi B ρ t s * zU B j t s ^ 2

/-- Inner-ramp column density `∫_{ln28}^{ln56} εΘφ z_k²` (Step 3, `LU:320`). -/
def dRamp (B : BSData) (ρ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56, epsU s * thPhi B ρ t s * zU B k t s ^ 2

/-- Rate-share density at level 2, `∫_{ln28}^{ln56} ε[Ĝ₂₂D − (1−4ā)g]₊ η² W φ z₂²` (Step 2, `LU:317`). -/
def dRs (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56,
    epsU s * max 0 (GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU) * etaU (Real.exp s) ^ 2
      * WU (s - Real.log (ρ / B.lam t)) * phiU s * zU B 2 t s ^ 2

/-- Cubic `(2,2,2)` density `∫_{ln28}^{ln56} εΘφ |z₂|³` (Step 4). -/
def dS33 (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56, epsU s * thPhi B ρ t s * |zU B 2 t s| ^ 3

/-- Cubic `(2,2,3)` density `∫_{ln28}^{ln56} εΘφ z₂²|z₃|` (Step 4). -/
def dT223 (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56, epsU s * thPhi B ρ t s * (zU B 2 t s ^ 2 * |zU B 3 t s|)

/-- Coupling density `∫_supp εΨ z_k²` (Step 7). -/
def dCoup (B : BSData) (ρ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Real.log 28..supTop B t, epsU s * PsiU B.lam1 (B.lam t) ρ s * zU B k t s ^ 2

/-- Absorber density `∫_supp e^{−s}Ψ z_k²` (Lemma T(ii),(iii)). -/
def dAbs (B : BSData) (ρ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Real.log 28..supTop B t, Real.exp (-s) * PsiU B.lam1 (B.lam t) ρ s * zU B k t s ^ 2

/-- Damping density `∫_supp εη²χ²Wφ z_k²` (Lemma T(ii), `LU:263`). -/
def dDamp (B : BSData) (ρ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in Real.log 28..supTop B t,
    epsU s * etaU (Real.exp s) ^ 2 * chiU B.lam1 (B.lam t * Real.exp s) ^ 2
      * WU (s - Real.log (ρ / B.lam t)) * phiU s * zU B k t s ^ 2

/-- The abstract side functions: the energy derivatives `Ed`, the outer densities `o`, the forcing norms `phi`. -/
structure USide where
  Ed : ℕ → ℝ → ℝ
  o : ℕ → ℝ → ℝ
  phi : ℕ → ℝ → ℝ

/-! ### Grouped source densities (the `UX:106–112` terms, as densities) -/

/-- K-column density (rampE + rampX). -/
def colD (U : UData) (B : BSData) (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => U.P.K 0 0 * dRamp B ρ 0 t + U.P.K 0 1 * dRamp B ρ 1 t
  | 1, t => U.P.K 1 0 * dRamp B ρ 0 t + U.P.K 1 1 * dRamp B ρ 1 t + U.P.K 1 2 * dRamp B ρ 2 t
      + U.P.K 1 3 * dRamp B ρ 3 t
  | _, t => U.P.K 2 0 * dRamp B ρ 0 t + U.P.K 2 1 * dRamp B ρ 1 t + U.P.K 2 2 * dRamp B ρ 2 t
      + U.P.K 2 3 * dRamp B ρ 3 t

/-- rate-share density (`j = 2` only). -/
def rsD (B : BSData) (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | _, t => dRs B ρ t

/-- foot density `footw_j · dRamp 2` (`j ≥ 1`). -/
def footD (U : UData) (B : BSData) (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j, t => U.P.footw j * dRamp B ρ 2 t

/-- cubic density `c₃₃ dS33 + c₂₂₃ dT223` (`j = 2` only). -/
def cubD (U : UData) (B : BSData) (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | _, t => U.P.c33 * dS33 B ρ t + U.P.c223 * dT223 B ρ t

/-- coupling density `Σ_{k<j} Ĝ_jk dCoup_k`. -/
def cpD (B : BSData) (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, t => GhL 1 0 * dCoup B ρ 0 t
  | _, t => GhL 2 0 * dCoup B ρ 0 t + GhL 2 1 * dCoup B ρ 1 t

/-- b-coupling density `b̄ dAbs₁` (`j = 2` only; Lemma T(iii) `C₂₁ = 1`). -/
def bcD (B : BSData) (ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | _, t => SA.abar * dAbs B ρ 1 t

/-- **The source density** `σ_j` of Step 10 (`LU:395`). -/
def sDens (U : UData) (B : BSData) (ρ : ℝ) (Sd : USide) (j : ℕ) (t : ℝ) : ℝ :=
  cplusB * dInfl B ρ j t + colD U B ρ j t + rsD B ρ j t + footD U B ρ j t + cubD U B ρ j t
    + cpD B ρ j t + bcD B ρ j t + Sd.o j t

/-- **The retained density** `h_j = [j≤1]s_j dDamp_j + absCoef_j dAbs_j` (`LU:263`, `LU:395`). -/
def hDens (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  retS j * dDamp B ρ j t + absCoef j * dAbs B ρ j t

/-! ### The conclusion -/

/-- **Prop. U at level `j`, with the retained terms** (`LU:263`):
`𝔈^ρ_j(τ) + [j≤1] s_j ∫_{τρ}^τ dDamp_j + (c⁻K_b − b̄(C_j + K_b/28)) ∫_{τρ}^τ dAbs_j ≤ 𝔅_j = centreB U j`. -/
def PropULevel (U : UData) (B : BSData) (ρ τρ τ : ℝ) (j : ℕ) : Prop :=
  EU B ρ j τ + retS j * (∫ t in τρ..τ, dDamp B ρ j t) + absCoef j * (∫ t in τρ..τ, dAbs B ρ j t)
    ≤ centreB U j

/-! ### Specs -/

/-- Nonnegativity of the variable inputs (closed arithmetic at the literal data). -/
structure UPos (U : UData) : Prop where
  K : ∀ j k, 0 ≤ U.P.K j k
  footw : ∀ j, 0 ≤ U.P.footw j
  c33 : 0 ≤ U.P.c33
  c223 : 0 ≤ U.P.c223
  Eh : ∀ j, 0 ≤ U.Eh j
  dU : ∀ j, 0 ≤ U.P.dU j
  SigE : 0 ≤ U.c.SigE

/-- **Regularity** on `[τρ, σ]` (M1/M2/M4b; `LU_PLAN` F-8). -/
structure UReg (B : BSData) (ρ τρ σ : ℝ) (Sd : USide) : Prop where
  le : τρ ≤ σ
  E_cont : ∀ j < 3, ContinuousOn (EU B ρ j) (Icc τρ σ)
  E_deriv : ∀ j < 3, ∀ t ∈ Ioo τρ σ, HasDerivAt (EU B ρ j) (Sd.Ed j t) t
  E_nonneg : ∀ j < 3, ∀ t ∈ Icc τρ σ, 0 ≤ EU B ρ j t
  infl_cont : ∀ j < 3, ContinuousOn (dInfl B ρ j) (Icc τρ σ)
  ramp_cont : ∀ k < 4, ContinuousOn (dRamp B ρ k) (Icc τρ σ)
  rs_cont : ContinuousOn (dRs B ρ) (Icc τρ σ)
  s33_cont : ContinuousOn (dS33 B ρ) (Icc τρ σ)
  t223_cont : ContinuousOn (dT223 B ρ) (Icc τρ σ)
  coup_cont : ∀ k < 2, ContinuousOn (dCoup B ρ k) (Icc τρ σ)
  abs_cont : ∀ k < 3, ContinuousOn (dAbs B ρ k) (Icc τρ σ)
  damp_cont : ∀ k < 3, ContinuousOn (dDamp B ρ k) (Icc τρ σ)
  o_cont : ∀ j < 3, ContinuousOn (Sd.o j) (Icc τρ σ)
  phi_cont : ∀ j < 3, ContinuousOn (Sd.phi j) (Icc τρ σ)
  infl_nonneg : ∀ j < 3, ∀ t ∈ Icc τρ σ, 0 ≤ dInfl B ρ j t
  ramp_nonneg : ∀ k < 4, ∀ t ∈ Icc τρ σ, 0 ≤ dRamp B ρ k t
  rs_nonneg : ∀ t ∈ Icc τρ σ, 0 ≤ dRs B ρ t
  s33_nonneg : ∀ t ∈ Icc τρ σ, 0 ≤ dS33 B ρ t
  t223_nonneg : ∀ t ∈ Icc τρ σ, 0 ≤ dT223 B ρ t
  coup_nonneg : ∀ k < 2, ∀ t ∈ Icc τρ σ, 0 ≤ dCoup B ρ k t
  abs_nonneg : ∀ k < 3, ∀ t ∈ Icc τρ σ, 0 ≤ dAbs B ρ k t
  damp_nonneg : ∀ k < 3, ∀ t ∈ Icc τρ σ, 0 ≤ dDamp B ρ k t
  o_nonneg : ∀ j < 3, ∀ t ∈ Icc τρ σ, 0 ≤ Sd.o j t
  phi_nonneg : ∀ j < 3, ∀ t ∈ Icc τρ σ, 0 ≤ Sd.phi j t

/-- **The master pointwise inequality** at level `j` (Steps 0–5, 8, 9; `LU:395`). -/
def PointSpec (U : UData) (B : BSData) (ρ τρ σ : ℝ) (Sd : USide) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Sd.Ed j t + hDens B ρ j t ≤ sDens U B ρ Sd j t + 2 * Sd.phi j t * √(EU B ρ j t)

/-- **Step 6 (conversion to (A)'s data)**, M6b (`LU:333`): for every `τ ∈ [τρ, σ]`,
`∫dInfl_j ≤ Σ_in E^k_j`, `∫dRamp_k ≤ J E^k_k` (`k ≤ 2`), `∫dRamp₂ ≤ 𝒳₂`'s second branch, `∫dRamp₃ ≤ 𝒳₃`,
`∫dRs ≤ Σ_rs E^k_2`. -/
structure ConvSpec (U : UData) (B : BSData) (ρ τρ σ : ℝ) : Prop where
  infl : ∀ τ ∈ Icc τρ σ, ∀ j < 3, (∫ t in τρ..τ, dInfl B ρ j t) ≤ U.c.SigIn * U.Ek j
  rampE : ∀ τ ∈ Icc τρ σ, ∀ k < 3, (∫ t in τρ..τ, dRamp B ρ k t) ≤ U.J * U.Ek k
  ramp2X : ∀ τ ∈ Icc τρ σ, (∫ t in τρ..τ, dRamp B ρ 2 t) ≤ U.x2b
  ramp3X : ∀ τ ∈ Icc τρ σ, (∫ t in τρ..τ, dRamp B ρ 3 t) ≤ U.X3
  rs : ∀ τ ∈ Icc τρ σ, (∫ t in τρ..τ, dRs B ρ t) ≤ U.c.SigRs * U.Ek 2

/-- **Step 4, Lemma S** (M6a, `LU:329`): the cubic densities' time integrals. -/
structure CubicSpec (U : UData) (B : BSData) (ρ τρ σ : ℝ) : Prop where
  s33 : ∀ τ ∈ Icc τρ σ, (∫ t in τρ..τ, dS33 B ρ t)
    ≤ √U.P2 * (U.JF / √(Real.log 2) + √2 * √(√(U.JF ^ 3 * U.JG)))
  t223 : ∀ τ ∈ Icc τρ σ, (∫ t in τρ..τ, dT223 B ρ t)
    ≤ √(U.P2 * (U.JF / Real.log 2 + 2 * √(U.JF * U.JG))) * √U.X3

/-- **Step 7, pointwise** (`LU:335`): `εΨ ≤ D(28)φ(28)·εη²χ²Wφ`, so `dCoup_k ≤ D28φ28 · dDamp_k` (`k = 0, 1`). -/
def CoupSpec (B : BSData) (ρ τρ σ : ℝ) : Prop :=
  ∀ k < 2, ∀ t ∈ Icc τρ σ, dCoup B ρ k t ≤ D28pL * dDamp B ρ k t

/-- **Step 8, time integral** (M7): `∫ o_j ≤ Δ_j`. -/
def OuterSpec (U : UData) (τρ σ : ℝ) (Sd : USide) : Prop :=
  ∀ τ ∈ Icc τρ σ, ∀ j < 3, (∫ t in τρ..τ, Sd.o j t) ≤ U.P.outer j

/-- **Step 9, time integral** (M3): `∫ φ_j ≤ Φ_j`. -/
def ForcSpec (U : UData) (τρ σ : ℝ) (Sd : USide) : Prop :=
  ∀ τ ∈ Icc τρ σ, ∀ j < 3, (∫ t in τρ..τ, Sd.phi j t) ≤ U.c.Phi j

/-- **Lemma launch** (M8; `LU:143–155`): `𝔈_j(τρ) ≤ 𝓛_j`. -/
def LaunchSpec (U : UData) (B : BSData) (ρ τρ : ℝ) : Prop :=
  ∀ j < 3, EU B ρ j τρ ≤ U.c.launch j

/-! ### The split of `PointSpec` (forks M4a, M4b, M5, M6a, M7, M3) -/

/-- The terms of the energy identity (to be instantiated concretely by M4b):
`trans` = `∫∂_τΨ z_j² + 2∫Ψz_j(−cz_{j+1} + ∂^j(β_s z₁))` (Lemma T); `qB, qI, qO` = the base / inner-cutoff /
outer-cutoff parts of the fourth-order pairing `2∫Ψz_j∂^j𝒬` after `divForm` (`LU:289`, split of `Ψ^{(m)}`);
`rIn, rOut` = the cutoff remainders of Step 1's global identities on the inner / outer ramp; `oT` = the outer
cutoff part of the b-term (Lemma T(iv)); `forc` = `2∫Ψz_j∂^jR̂`. -/
structure UTerms where
  trans : ℕ → ℝ → ℝ
  qB : ℕ → ℝ → ℝ
  qI : ℕ → ℝ → ℝ
  qO : ℕ → ℝ → ℝ
  rIn : ℕ → ℝ → ℝ
  rOut : ℕ → ℝ → ℝ
  oT : ℕ → ℝ → ℝ
  forc : ℕ → ℝ → ℝ

/-- **Step 0** (M4b): the energy identity, `𝔈′_j = trans + qB + qI + qO + forc`. -/
def EnergyIdSpec (B : BSData) (ρ τρ σ : ℝ) (Sd : USide) (Tm : UTerms) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Sd.Ed j t = Tm.trans j t + Tm.qB j t + Tm.qI j t + Tm.qO j t + Tm.forc j t

/-- **Lemma T** (M4a, `LU:110–126`): inflow, damping, absorber, b-term (`C₂₁ = 1` coupling), outer b-cut. -/
def TransportSpec (B : BSData) (ρ τρ σ : ℝ) (Tm : UTerms) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Tm.trans j t ≤ cplusB * dInfl B ρ j t - (1 - 4 * SA.abar) * gU * dDamp B ρ j t
    - absCoef j * dAbs B ρ j t + bcD B ρ j t + Tm.oT j t

/-- **Steps 1–2** (M5): base terms with the rates: `qB − (1−4ā)g dDamp_j ≤ Σ_{k<j}Ĝ_jk dCoup_k − [j≤1]s_j dDamp_j
+ [j=2]dRs + rIn + rOut` (the used dissipation is absorbed inside). -/
def BaseSpec (B : BSData) (ρ τρ σ : ℝ) (Tm : UTerms) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Tm.qB j t - (1 - 4 * SA.abar) * gU * dDamp B ρ j t
    ≤ cpD B ρ j t - retS j * dDamp B ρ j t + rsD B ρ j t + Tm.rIn j t + Tm.rOut j t

/-- **Steps 3–5** (M6a): inner cutoff parts and inner remainders `≤` K columns + foot + cubic. -/
def InnerSpec (U : UData) (B : BSData) (ρ τρ σ : ℝ) (Tm : UTerms) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Tm.qI j t + Tm.rIn j t ≤ colD U B ρ j t + footD U B ρ j t + cubD U B ρ j t

/-- **Step 8, pointwise** (M7): outer parts `≤ o_j`. -/
def OuterPtSpec (B : BSData) (ρ τρ σ : ℝ) (Sd : USide) (Tm : UTerms) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Tm.qO j t + Tm.rOut j t + Tm.oT j t ≤ Sd.o j t

/-- **Step 9, pairing** (M3): `2∫Ψz_j∂^jR̂ ≤ 2φ_j√𝔈_j`. -/
def ForcPairSpec (B : BSData) (ρ τρ σ : ℝ) (Sd : USide) (Tm : UTerms) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo τρ σ, Tm.forc j t ≤ 2 * Sd.phi j t * √(EU B ρ j t)

/-- The split specs imply the master inequality (linear arithmetic). -/
theorem pointSpec_of_parts {U : UData} {B : BSData} {ρ τρ σ : ℝ} {Sd : USide} {Tm : UTerms} {j : ℕ}
    (hE : EnergyIdSpec B ρ τρ σ Sd Tm j) (hT : TransportSpec B ρ τρ σ Tm j) (hB : BaseSpec B ρ τρ σ Tm j)
    (hI : InnerSpec U B ρ τρ σ Tm j) (hO : OuterPtSpec B ρ τρ σ Sd Tm j) (hF : ForcPairSpec B ρ τρ σ Sd Tm j) :
    PointSpec U B ρ τρ σ Sd j := by
  intro t ht
  have e := hE t ht; have a := hT t ht; have b := hB t ht; have c := hI t ht; have d := hO t ht
  have f := hF t ht
  unfold hDens sDens
  rw [e]
  linarith

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.pointSpec_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pointSpec_of_parts

set_option pp.parens true in
#print PropULevel
set_option pp.parens true in
#print sDens
set_option pp.parens true in
#print hDens
set_option pp.parens true in
#print PointSpec
set_option pp.parens true in
#print ConvSpec
set_option pp.parens true in
#print CubicSpec
set_option pp.parens true in
#print CoupSpec
set_option pp.parens true in
#print TransportSpec
set_option pp.parens true in
#print BaseSpec
set_option pp.parens true in
#print InnerSpec
set_option pp.parens true in
#print UReg

end CWFlow.Hairclip.Step3.LemmaU.PU
