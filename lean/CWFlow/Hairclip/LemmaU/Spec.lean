import CWFlow.Hairclip.LemmaU.B3bcStrict
import CWFlow.Hairclip.Glue.BootstrapLate
import CWFlow.Hairclip.SA.Consts

/-!
# Lemma U, M4: the corrected target statements (`SCOPE_LEMMA_U.md` §4, M4)

Replaces `LemmaU.LemmaUHyp` (`LemmaU/Closure.lean:110`, known to be the wrong statement: it concludes `≤ 2B̂`,
carries a P3 premise the paper does not use, and hides every trajectory input).
`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`.

## Open obligations (statement `def`s; nothing here assumes them)

* `uCrude_statement`: Prop. U + (K2) (`LU:247–278, 447, 456, 458`): under `BS(σ)` and the inputs `UInputs`,
  `𝔈^ρ_j(τ) ≤ B̂_j` for every launched centre and `τ ∈ [τ₁, σ]`. Uniform `B̂` (level `B̂`, not `2B̂`). The paper's
  per-cell bound `𝔅(cell) ≤ B̂` is only needed for `c' = 0.45`; with `c' = 0.48` (GAPS, "Correction after M3") the
  uniform form plus U-fine suffices (`qB3bc_le_048`). The retained dissipation on the left of Prop. U is dropped
  (no consumer reads it).
* `uFine_statement`: Prop. U-fine (`LU:474–477`): same premises, `𝔈^ρ_j ≤ B̂^fine_j` on `ρ ∈ [150, 168.67]λ₁`.
* `launch_statement`: Lemma launch (a) + (K2) at `τ₁` (`LU:143–148, 460`): `𝔈^ρ_j(τ₁) ≤ B̂_j`, `ρ ∈ [56, 253]λ₁`.

`NumU : Prop` is the conjunction of the Lemma U certificate facts (CERT-U `U_cert_v36_pass2.json`, CERT-Z
`zone3_interface.json`: `Ĝ`, `K`, sweeps, launch `c₂, c₃`, `Δ^R`, (K2) `𝒰(2) ≤ B̂` at the instantiated `K`, …). It
is a parameter until M10 defines it; by GAPS rule 1 it may contain **only** statements about fixed numbers.

## Proved glue (the targets have the shape the consumers need)

1. `b3bc_improve_of_uCrude`: `uCrude_statement` + `uFine_statement` ⟹ the `.b3bc` part of `improve_statement`.
2. `memB3Ua_eventually_of_uCrude`: U-crude at `σ` + joint continuity ⟹ B3U(a) on a right neighbourhood of `σ`
   (the B3U(a) part of `late_open_statement`).
3. `init_late_of_launch`: `launch_statement` ⟹ hypothesis `hU` of `Glue.init_late_of`, hence `init_late_statement`.
-/

open Set Real MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

namespace LemmaU

/-! ### Certified constants (fixed numbers) -/

/-- `B̂^fine = (4.87165e-6, 2.62614e-4, 0.02582)`: the certified per-cell maxima (re-tune bhat101,
`s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json` `facts.ufine`; was `(4.8722e-6, 2.6267e-4,
0.025848)`, `LU:475`). Same values as `LemmaU.Bfine` (`LemmaU/Closure.lean:34`, not imported: heavy imports).
@cert file=s1spec/step3nl_v4c_lemmaU_bhat101/out/lemmaU_bhat101_cert.json key=facts.ufine.{0,1,2} raw=(4.8716452883806515617e-6,0.00026261304598309062738,0.025819965621368158593) lit=(4.87165e-6,2.62614e-4,0.02582) dir=up kind=c -/
def BhFine : ℕ → ℝ
  | 0 => 4.87165e-6
  | 1 => 2.62614e-4
  | _ => 0.02582

/-- Outer-ramp norms `N² ≤ (8.289e-5, 0.1016, 1.35806, 25350)` (u_export minimal pad of CERT-Z `DeltaR_detail.N_sq` = (8.280e-5, 0.10149,
1.3567, 25350), `LU:341`). -/
def rampN2 : ℕ → ℝ
  | 0 => 8.289e-5
  | 1 => 0.1016
  | 2 => 1.35806
  | _ => 25350

/-- Zone III `|z₁| ≤ b₁ + p U₁(379.5) ≤ Z1R` at `b₁ = 0.42016` (u_export; replaces the 0.50786 of the gate, which is below
`b₁ + pU₁` already at `b₁ = 0.41974`).
@cert file=s1spec/step3nl_v4c_uexport/out/u_export.json key=zone3_pad/Z1R raw=5.08289e-1 lit=0.508289 dir=up kind=c (closed arithmetic: b1 + fields/pU1_3795) -/
def Z1R : ℝ := 0.508289

/-- Field-route `Ĝ_jk` (closed arithmetic from the A-sup / Γ / κ fields and the exact tables; level 2 with the merged Young
steps, ε = 1/10). Replaces NumU `Ĝ₂₂ = 348342`, which violates (R2) (threshold 348341.82).
@cert file=s1spec/step3nl_v4c_uexport/out/u_export.json key=fields/Ghat_22/raw raw=342768.3499253145 lit=3.4276835e5 dir=up kind=c -/
def GhatU : ℕ → ℕ → ℝ
  | 0, _ => 51321.6889
  | 1, 0 => 4.93710231
  | 1, _ => 33960.0394
  | _, 0 => 27.9779538
  | _, 1 => 458.488411
  | _, _ => 342768.35

/-- `q = (1 − 4ā)⁻¹` (`LU:59`). -/
def qU : ℝ := (1 - 4 * SA.abar)⁻¹

/-! ### Trajectory inputs of Prop. U (`SCOPE_LEMMA_U.md` §3). Every one is OPEN unless stated. -/

/-- `λ₁ > 0`. Producer: `HandOffWith.lam_pos` (`HandOff.lean:165`) once `B.P τ₁` is identified with the hand-off
frame (OPEN: G6b). -/
def lam1Pos_input (B : BSData) : Prop := 0 < B.lam1

/-- (U6)/(H1) `|α(τ₁)| ≤ α₁ = 1.5e-4` (`LU:255`). Producer: `HandOffWith.h1_alpha` (`HandOff.lean:168`) + frame
identification (OPEN: G6b). -/
def alpha1_input (B : BSData) : Prop := |B.alpha B.τ₁| ≤ alpha1

/-- `λ > 0` on `[τ₁, σ]`. Producer: the modulation path of (P2′) (`U1P.modulation_bc`, path in `OMod`); OPEN: G4/G5. -/
def lamPos_input (B : BSData) (σ : ℝ) : Prop := ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ

/-- FrameLaw on `[τ₁, σ]` (P-c; `LU:59`: `d ln λ/dτ = −c`). Producer: none (OPEN: G4; two-sided at `τ₁` needs G4a). -/
def frame_input (B : BSData) (σ : ℝ) : Prop := ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ

/-- (U6) `|a|, |b| ≤ ā = b̄ = 2.14039e-7` (`LU:59, 255`; D1 `mod_sups`). Same as `SAHypT.ab`
(`SAD1/HypT.lean:41`). Producer: none (OPEN: P-d, D1 verifier bridge; F2 member gives only `1e-6`). -/
def modAB_input (B : BSData) (σ : ℝ) : Prop := ∀ τ ∈ Icc B.τ₁ σ, |B.a τ| ≤ SA.abar ∧ |B.b τ| ≤ SA.abar

/-- (U6) and the premises of Lemma dU (`LU:78`): `α` smooth, `|α| ≤ α₁` on `[τ₁, σ]`, `α_τ = λ̃α + β` with
`|λ̃ + p/4| ≤ D_L`, `|β| ≤ β̄ = 2.35488e-9`. Same as `SAHypT.alpha_smooth/alpha_le/alpha_mod`
(`SAD1/HypT.lean:37–40`). Producers: D1 `sup_beta` (OPEN: P-d); `|α| ≤ α₁` from member B1(a) and the barrier table
`K.alphaBar ≤ α₁` (OPEN: Cells table fact). -/
def alphaMod_input (B : BSData) (σ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ σ) ∧ (∀ τ ∈ Icc B.τ₁ σ, |B.alpha τ| ≤ alpha1) ∧
    ∃ lt : ℝ, |lt + pExp / 4| ≤ SA.DL ∧ ∀ τ ∈ Ioo B.τ₁ σ, |deriv B.alpha τ - lt * B.alpha τ| ≤ SA.betabar

/-- (P1) joint smoothness of `f` on the moving region `{τ ∈ [τ₁, σ], s ∈ [ln 14, ln Ymax(τ)]}` (`LU:281, 390`).
Producer: third conjunct of `U1P.f_smoothV_of_U1dV` (`U1P/U1DV.lean:114`) with `U1P.U1dV_holds` (`U1DV.lean:29`) and
MemGS/MemG from `BS σ`; OPEN: its frame hypotheses (G4/G5). -/
def smooth_input (B : BSData) (σ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2))
    {q : ℝ × ℝ | q.1 ∈ Icc B.τ₁ σ ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))}

/-- The far-field slope equation (`LU:61–64`, eq. `V`) on the **moving** support `s ∈ (ln 28, ln(379.5λ₁/λ(τ)))`.
Same form as `SAHypT.slope` (`SAD1/HypT.lean:42`, which only covers `(ln 14, ln 700)`; sign of `b` as there).
Producer: none (OPEN: P-a, module M6). -/
def slopeEq_input (B : BSData) (σ : ℝ) : Prop :=
  ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ τ ∈ Ioo B.τ₁ σ, ∀ s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)),
    SA.SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s

/-- (U3) (A) at the **conclusion** level (D3′, `LU:252, 425`): `E^A_j ≤ Ê_j` on `[τ₁, σ]` and Lemma D windows
`∫ X_k ≤ C0_k + C1_k T`, `k = 0, 1` (`X_k = XA B k`, `SA/Hyp.lean:104`). Producer: conjuncts (a), (b) of
`SA.D1.SA_theorem_holdsT` (`SAD1/CoreChartProof.lean:158`) given `SAHypT` (OPEN: P-e/G1, 28 fields), (H2), (H2f) at
`τ₁` (G6b) and `K.Eh = EhVec`, `K.C0/C1 = C0of/C1of` (numbers). -/
def saData_input (B : BSData) (K : BSConsts) (σ : ℝ) : Prop :=
  (∀ τ ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA τ) j ≤ K.Eh j) ∧
    ∀ k : ℕ, k = 0 ∨ k = 1 → ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      ∫ τ' in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
          Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA τ') s ^ 2
        ≤ K.C0 k + K.C1 k * T

/-- (U1) on zone III, the box Z1 (`LU:341`; CERT-Z `box_III_380`): on `r ∈ [r_χλ₁, 379.5λ₁]`, `|f| ≤ 0.10032`,
`|y f_y| ≤ 0.42016`, `|z₀| ≤ 0.014306` (u_export minimal pad +0.1 %, was 0.41974 / 0.014291; b0 unchanged). Producer: none
(OPEN: P-f, D5a from B4 + (H5), module M15). -/
def zoneIIIBox_input (B : BSData) (σ : ℝ) : Prop :=
  ∀ τ ∈ Icc B.τ₁ σ, ∀ y : ℝ, rChi * B.lam1 ≤ B.lam τ * y → B.lam τ * y ≤ 379.5 * B.lam1 →
    |B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 0.42016 ∧ |B.v τ y| ≤ 0.014306

/-- (U5) outer-ramp norms (`LU:254, 341`): `sup_τ ∫_ramp z_k² ≤ N_k²` (`k ≤ 2`) and
`∫ λ⁴ ∫_ramp z₃² dτ ≤ λ₁⁴ q N₃²` (`dt = λ⁴ dτ`). Producer: none (OPEN: P-f, module M15). -/
def rampNorms_input (B : BSData) (σ : ℝ) : Prop :=
  (∀ τ ∈ Icc B.τ₁ σ, ∀ k ≤ 2,
      ∫ s in Real.log (rChi * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer k (B.v τ) s ^ 2
        ≤ rampN2 k) ∧
    ∫ τ in B.τ₁..σ, B.lam τ ^ 4 *
        ∫ s in Real.log (rChi * B.lam1 / B.lam τ)..Real.log (379.5 * B.lam1 / B.lam τ), sDer 3 (B.v τ) s ^ 2
      ≤ B.lam1 ^ 4 * qU * rampN2 3

/-- (H2) at `τ₁` for `v = f − U₁` (`LU:148`; `step3_v44_main.tex:44`). Producer: `HandOffWith.h2`
(`HandOff.lean:170`) + `BSData.v_τ₁` (`BSMembers.lean:111`) + identification of the hand-off chart witnesses with
`B.h` at `τ₁` (OPEN: G6b). -/
def handoffH2_input (B : BSData) : Prop := ∀ j < 3, shellE (B.v B.τ₁) j 14 60 ≤ H2thr j

/-- (H3) at `τ₁` on the windows `[y_w, 1.5y_w]`, `y_w ∈ [50, 253.125]` (`LU:148`; `step3_v44_main.tex:47`).
Producer: `HandOffWith.h3` (`HandOff.lean:172`) + identification as for (H2) (OPEN: G6b). -/
def handoffH3_input (B : BSData) : Prop :=
  ∀ yw ∈ Icc yWin0 yWin1, ∀ j < 3, shellE (B.v B.τ₁) j yw (3 / 2 * yw) ≤ H3thr j

/-- **All trajectory inputs of Prop. U on `[τ₁, σ]`** besides `BS(σ)` (which supplies (U1) on core and zones I/II
via B2′, B3U(b,c), B3U(a) + Lemma W, and (U4) via B3U(a)). Each conjunct is OPEN (see its docstring); none is,
or implies, an energy bound `𝔈 ≤ B̂`. -/
def UInputs (B : BSData) (K : BSConsts) (σ : ℝ) : Prop :=
  lam1Pos_input B ∧ alpha1_input B ∧ handoffH2_input B ∧ handoffH3_input B ∧ lamPos_input B σ ∧
    frame_input B σ ∧ modAB_input B σ ∧ alphaMod_input B σ ∧ smooth_input B σ ∧ slopeEq_input B σ ∧
    saData_input B K σ ∧ zoneIIIBox_input B σ ∧ rampNorms_input B σ

/-- Joint continuity of `(τ, ρ) ↦ 𝔈^ρ_j(τ)` on `[τ₁, σ'] × (0, r_χλ₁]` (`LU:462`). Not an input of Prop. U; used
by the open step (`late_open`). Producer: none (OPEN: G8 / module M20, from (P1) and dominated convergence). -/
def energyCont_input (B : BSData) (σ' : ℝ) : Prop :=
  ∀ j < 3, ContinuousOn (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j)
    (Icc B.τ₁ σ' ×ˢ Ioc 0 (rChi * B.lam1))

/-! ### The target statements (OPEN obligations) -/

/-- **OPEN (G2): Prop. U (U-crude)** with (K2) (`LU:247–278, 456, 458`). -/
def uCrude_statement (NumU : Prop) (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData)
    (K : BSConsts) : Prop :=
  NumU → ∀ σ : ℝ, Step3.BS S Ds γ θ₀ B K σ → UInputs B K σ →
    ∀ τ ∈ Icc B.τ₁ σ, ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ K.Bh j

/-- **OPEN (G2): Prop. U-fine** (`LU:474–477`), "under the hypotheses of Prop. U". -/
def uFine_statement (NumU : Prop) (S : Shrinker) (Ds : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData)
    (K : BSConsts) : Prop :=
  NumU → ∀ σ : ℝ, Step3.BS S Ds γ θ₀ B K σ → UInputs B K σ → UFine B BhFine σ

/-- **OPEN (G2): Lemma launch (a) + (K2) at `τ₁`** (`LU:143–148, 159, 460`). -/
def launch_statement (NumU : Prop) (B : BSData) (K : BSConsts) : Prop :=
  NumU → lam1Pos_input B → smooth_input B B.τ₁ → handoffH2_input B → handoffH3_input B →
    ∀ ρ ∈ Icc (56 * B.lam1) (rChi * B.lam1), ∀ j < 3, energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ K.Bh j

/-! ### Consequences of the inputs -/

section lemmas

variable {B : BSData} {σ : ℝ}

theorem lam_continuousOn (hF : frame_input B σ) : ContinuousOn B.lam (Icc B.τ₁ σ) :=
  fun τ hτ => (hF τ hτ).lam_deriv.continuousAt.continuousWithinAt

/-- `λ` is nonincreasing on `[τ₁, σ]`: `λ′ = −(¼ − a)λ ≤ 0`. -/
theorem lam_antitoneOn (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ) :
    AntitoneOn B.lam (Icc B.τ₁ σ) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (lam_continuousOn hF) ?_ ?_
  · intro τ hτ
    rw [interior_Icc] at hτ
    exact (hF τ (Ioo_subset_Icc_self hτ)).lam_deriv.differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hτ' := Ioo_subset_Icc_self hτ
    rw [(hF τ hτ').lam_deriv.deriv]
    have ha : B.a τ ≤ 1 / 4 := by
      have := (abs_le.1 (hab τ hτ').1).2; unfold SA.abar at this; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (hpos τ hτ').le]

theorem lam_le_lam1 (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) : B.lam τ ≤ B.lam1 :=
  lam_antitoneOn hF hpos hab ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1

theorem fexp_contDiffOn (hsm : smooth_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) :
    ContDiffOn ℝ ∞ (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log (B.Ymax τ))) :=
  hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs => ⟨hτ, hs⟩

theorem U1exp_contDiff {α₁ lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) :
    ContDiff ℝ ∞ (fun s => U1At α₁ lam1 lam (Real.exp s)) := by
  unfold U1At U1
  exact contDiff_const.mul (((contDiff_const.mul Real.contDiff_exp).div_const lam1).rpow contDiff_const
    fun s => (div_pos (mul_pos hl (Real.exp_pos s)) h1).ne')

/-- `v ∘ exp` is smooth on the open chart interval. -/
theorem vexp_contDiffOn (hsm : smooth_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (h1 : 0 < B.lam1)
    (hl : 0 < B.lam τ) :
    ContDiffOn ℝ ∞ (fun s => B.v τ (Real.exp s)) (Ioo (Real.log 14) (Real.log (B.Ymax τ))) :=
  ((fexp_contDiffOn hsm hτ).mono Ioo_subset_Icc_self).sub
    (U1exp_contDiff (α₁ := B.alpha B.τ₁) h1 hl).contDiffOn

theorem continuous_PsiU {lam1 lam ρ : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) : Continuous (PsiU lam1 lam ρ) := by
  have hss : Continuous LemmaO.sstep := LemmaO.contDiff_sstep.continuous
  have he : Continuous fun s : ℝ => etaU (Real.exp s) := by
    unfold etaU
    exact hss.comp (((Real.continuous_exp.div_const 28).log fun s => (by positivity)).div_const _)
  have hc : Continuous fun s : ℝ => chiU lam1 (lam * Real.exp s) := by
    unfold chiU
    exact continuous_const.sub (hss.comp ((((continuous_const.mul Real.continuous_exp).div_const _).log
      fun s => (div_pos (mul_pos hl (Real.exp_pos s)) (mul_pos (by norm_num [rChi]) h1)).ne').div_const _))
  have hW : Continuous fun s : ℝ => WU (s - Real.log (ρ / lam)) := by
    unfold WU
    exact Continuous.inv₀ (by fun_prop) fun s => (by positivity)
  have hD : Continuous DU := by unfold DU; fun_prop
  have hp : Continuous phiU := by unfold phiU; fun_prop
  exact ((((he.pow 2).mul (hc.pow 2)).mul hW).mul hD).mul hp

theorem sDer_v_continuousOn (hsm : smooth_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (h1 : 0 < B.lam1)
    (hl : 0 < B.lam τ) (j : ℕ) :
    ContinuousOn (sDer j (B.v τ)) (Ioo (Real.log 14) (Real.log (B.Ymax τ))) := by
  have hc := (vexp_contDiffOn hsm hτ h1 hl).continuousOn_iteratedDerivWithin (m := j)
    (by exact_mod_cast le_top) isOpen_Ioo.uniqueDiffOn
  exact hc.congr fun s hs => (iteratedDerivWithin_of_isOpen isOpen_Ioo hs).symm

/-- The regularity premises `hv`, `hint` of `qB3bc_le_048` from `smooth_input`. -/
theorem regularity_of_smooth (hsm : smooth_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (h1 : 0 < B.lam1)
    (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1) :
    (∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s) ∧
    (∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) := by
  have hY : ∀ c : ℝ, 0 < c → c < 700 → Real.log (c * B.lam1 / B.lam τ) < Real.log (B.Ymax τ) :=
    fun c hc0 hc => by
      unfold BSData.Ymax
      exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by nlinarith) hl)
  constructor
  · intro s hs
    have hsU : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)) :=
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
        lt_of_le_of_lt hs.2 (hY rChi (by norm_num [rChi]) (by norm_num [rChi]))⟩
    exact ((vexp_contDiffOn hsm hτ h1 hl).contDiffAt (isOpen_Ioo.mem_nhds hsU)).of_le
      (WithTop.coe_le_coe.2 le_top)
  · intro ρ _ j _
    have h28 : Real.log 28 ≤ Real.log (379.5 * B.lam1 / B.lam τ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)
    have hsub : Icc (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)) ⊆
        Ioo (Real.log 14) (Real.log (B.Ymax τ)) := fun s hs =>
      ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
        lt_of_le_of_lt hs.2 (hY 379.5 (by norm_num) (by norm_num))⟩
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h28]
    exact (continuous_PsiU h1 hl).continuousOn.mul
      (((sDer_v_continuousOn hsm hτ h1 hl j).mono hsub).pow 2)

end lemmas

/-! ### Glue 1: U-crude + U-fine ⟹ the `.b3bc` part of `improve` -/

/-- **Glue 1.** `uCrude_statement` and `uFine_statement` (with their premises) give
`Q .b3bc τ ≤ 0.48 ≤ c' .b3bc = 0.52` on `[τ₁, σ]`, via `qB3bc_le_048`. `hBh` is the certified value of `B̂` at the
instantiated `K` (fixed numbers). -/
theorem b3bc_improve_of_uCrude {NumU : Prop} {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {σ : ℝ}
    (hUc : uCrude_statement NumU S Ds γ θ₀ B K) (hUf : uFine_statement NumU S Ds γ θ₀ B K) (hNum : NumU)
    (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787) :
    ∀ τ ∈ Icc B.τ₁ σ, Glue.bsQ S Ds B .b3bc τ ≤ Glue.bsC' K .b3bc := by
  obtain ⟨h1, hα, -, -, hpos, hF, hab, -, hsm, -⟩ := id hIn
  intro τ hτ
  have hl := hpos τ hτ
  have hle := lam_le_lam1 hF hpos hab hτ
  obtain ⟨hv, hint⟩ := regularity_of_smooth hsm hτ h1 hl hle
  refine (qB3bc_le_048 (S := S) (Ds := Ds) (Bf := BhFine) h1 hl hle hτ.1
    ((lam_continuousOn hF).mono (Icc_subset_Icc_right hτ.2))
    (le_of_le_of_eq hα (by norm_num [alpha1])) hBh (by norm_num [BhFine]) (hUc hNum σ hBS hIn τ hτ)
    (hUf hNum σ hBS hIn τ hτ) hv hint).trans ?_
  show (0.48 : ℝ) ≤ 0.52
  norm_num

/-! ### Glue 2: U-crude at `σ` ⟹ B3U(a) on `[σ, σ + δ)` (the B3U(a) part of `late_open`) -/

/-- **Glue 2, core.** If every centre launched by `σ` has `𝔈 ≤ B̂` at `σ`, `B̂ > 0`, and the energies are jointly
continuous on `[τ₁, σ'] × (0, r_χλ₁]` (`σ' > σ`), then B3U(a) (`𝔈 ≤ 2B̂`) holds on a right neighbourhood of `σ`,
including the centres launched after `σ` (`LU:464`). -/
theorem memB3Ua_eventually_of_le {B : BSData} {K : BSConsts} {σ σ' : ℝ} (hσ1 : B.τ₁ ≤ σ) (hσσ' : σ < σ')
    (hF : frame_input B σ') (hpos : lamPos_input B σ') (hab : modAB_input B σ')
    (hC : energyCont_input B σ') (hBpos : ∀ j < 3, 0 < K.Bh j)
    (hU : ∀ ρ, Launched B.lam1 B.lam B.τ₁ σ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam σ) ρ (B.v σ) j ≤ K.Bh j) :
    ∀ᶠ τ in 𝓝[≥] σ, MemB3Ua B K τ := by
  have hσI : σ ∈ Icc B.τ₁ σ' := ⟨hσ1, hσσ'.le⟩
  have hσ'I : σ' ∈ Icc B.τ₁ σ' := ⟨hσ1.trans hσσ'.le, le_rfl⟩
  have hanti := lam_antitoneOn hF hpos hab
  have hl1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hσ1.trans hσσ'.le⟩
  set a := 56 * B.lam σ' with ha
  have ha0 : 0 < a := by have := hpos σ' hσ'I; positivity
  have hlow : ∀ τ ∈ Icc B.τ₁ σ', ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → a ≤ ρ := by
    rintro τ hτ ρ ⟨-, -, hp | ⟨τρ, hτρ, rfl⟩⟩
    · have := lam_le_lam1 hF hpos hab hσ'I; linarith
    · have := hanti ⟨hτρ.1, hτρ.2.trans hτ.2⟩ hσ'I (hτρ.2.trans hτ.2); linarith
  set C : Set (ℝ × ℝ) := Icc σ σ' ×ˢ Icc a (rChi * B.lam1) with hCdef
  have hmemC : ∀ τ ∈ Icc σ σ', ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → (τ, ρ) ∈ C := fun τ hτ ρ hL =>
    ⟨hτ, hlow τ ⟨hσ1.trans hτ.1, hτ.2⟩ ρ hL, hL.2.1⟩
  -- one level at a time
  have hj : ∀ j ∈ Finset.range 3, ∀ᶠ τ in 𝓝[≥] σ, ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ →
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j := by
    intro j hj3
    have hj3' : j < 3 := Finset.mem_range.1 hj3
    have hcont : ContinuousOn (fun p : ℝ × ℝ => energyU B.lam1 (B.lam p.1) p.2 (B.v p.1) j) C :=
      (hC j hj3').mono fun p hp => ⟨⟨hσ1.trans hp.1.1, hp.1.2⟩, ha0.trans_le hp.2.1, hp.2.2⟩
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) (K.Bh j) (hBpos j hj3')
    obtain ⟨δ', hδ', hlam⟩ := Metric.continuousAt_iff.1 (hF σ hσI).lam_deriv.continuousAt (δ / 56)
      (by positivity)
    set m := min δ (min δ' (σ' - σ)) with hm
    have hm0 : 0 < m := lt_min hδ (lt_min hδ' (by linarith))
    filter_upwards [Ico_mem_nhdsGE (show σ < σ + m by linarith)] with τ hτ ρ hL
    have hτσ : τ - σ < m := by linarith [hτ.2]
    have hτC : τ ∈ Icc σ σ' := ⟨hτ.1, by linarith [min_le_right δ' (σ' - σ), min_le_right δ (min δ' (σ' - σ))]⟩
    have hmδ : m ≤ δ := min_le_left _ _
    have hmδ' : m ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
    -- a comparison centre launched by `σ`, close to `(τ, ρ)`
    have key : ∃ ρ0, Launched B.lam1 B.lam B.τ₁ σ ρ0 ∧ (σ, ρ0) ∈ C ∧ dist (τ, ρ) (σ, ρ0) < δ := by
      have hdist : ∀ ρ0, |ρ - ρ0| < δ → dist (τ, ρ) (σ, ρ0) < δ := fun ρ0 h => by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
        exact max_lt (by linarith) h
      have hsame : Launched B.lam1 B.lam B.τ₁ σ ρ → ∃ ρ0, Launched B.lam1 B.lam B.τ₁ σ ρ0 ∧ (σ, ρ0) ∈ C ∧
          dist (τ, ρ) (σ, ρ0) < δ := fun hLσ =>
        ⟨ρ, hLσ, hmemC σ ⟨le_rfl, hσσ'.le⟩ ρ hLσ, hdist ρ (by simpa using hδ)⟩
      obtain ⟨h0, h1, hp | ⟨τρ, hτρ, rfl⟩⟩ := hL
      · exact hsame ⟨h0, h1, Or.inl hp⟩
      by_cases hle : τρ ≤ σ
      · exact hsame ⟨h0, h1, Or.inr ⟨τρ, ⟨hτρ.1, hle⟩, rfl⟩⟩
      replace hle := lt_of_not_ge hle
      have hLσ : Launched B.lam1 B.lam B.τ₁ σ (56 * B.lam σ) := by
        refine ⟨by have := hpos σ hσI; positivity, ?_, Or.inr ⟨σ, ⟨hσ1, le_rfl⟩, rfl⟩⟩
        have := lam_le_lam1 hF hpos hab hσI; unfold rChi; linarith
      refine ⟨_, hLσ, hmemC σ ⟨le_rfl, hσσ'.le⟩ _ hLσ, hdist _ ?_⟩
      have hd : dist τρ σ < δ' := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hτρ.2]
      have := hlam hd
      rw [Real.dist_eq] at this
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 56)]
      linarith
    obtain ⟨ρ0, hL0, hC0, hd⟩ := key
    have hE := hunif (τ, ρ) (hmemC τ hτC ρ hL) (σ, ρ0) hC0 hd
    rw [Real.dist_eq] at hE
    have := hU ρ0 hL0 j hj3'
    simp only at hE
    linarith [(abs_lt.1 hE).2]
  filter_upwards [(Filter.eventually_all_finset (Finset.range 3)).2 hj] with τ hτ ρ hL j hj3
  exact hτ j (Finset.mem_range.2 hj3) ρ hL

/-- **Glue 2.** `uCrude_statement` at `σ` (from `BS(σ)` and the inputs on `[τ₁, σ]`) plus the frame data and joint
continuity on `[τ₁, σ']` give B3U(a) on a right neighbourhood of `σ`: the B3U(a) component of
`late_open_statement`. -/
theorem memB3Ua_eventually_of_uCrude {NumU : Prop} {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {σ σ' : ℝ}
    (hUc : uCrude_statement NumU S Ds γ θ₀ B K) (hNum : NumU) (hσ1 : B.τ₁ ≤ σ) (hσσ' : σ < σ')
    (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hF : frame_input B σ') (hpos : lamPos_input B σ') (hab : modAB_input B σ')
    (hC : energyCont_input B σ') (hBpos : ∀ j < 3, 0 < K.Bh j) :
    ∀ᶠ τ in 𝓝[≥] σ, MemB3Ua B K τ :=
  memB3Ua_eventually_of_le hσ1 hσσ' hF hpos hab hC hBpos (hUc hNum σ hBS hIn σ ⟨hσ1, le_rfl⟩)

/-! ### Glue 3: the launch bound ⟹ hypothesis 2 of `Glue.init_late_of` -/

/-- **Glue 3, the bound.** `launch_statement` (`≤ B̂`) gives the B3U(a) bound at `τ₁` (`≤ 2B̂`) for
`ρ ∈ [56λ₁, r_χλ₁]`, i.e. hypothesis `hU` of `Glue.init_late_of` (`B̂ ≥ 0` from `𝔈 ≥ 0`). -/
theorem init_late_hU_of_launch {NumU : Prop} {B : BSData} {K : BSConsts}
    (hL : launch_statement NumU B K) (hNum : NumU) (h1 : lam1Pos_input B) (hsm : smooth_input B B.τ₁)
    (h2 : handoffH2_input B) (h3 : handoffH3_input B) :
    ∀ ρ ∈ Icc (56 * B.lam1) (rChi * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j ≤ 2 * K.Bh j := by
  intro ρ hρ j hj
  have hE := hL hNum h1 hsm h2 h3 ρ hρ j hj
  have hl : B.lam B.τ₁ = B.lam1 := rfl
  have h0 : 0 ≤ energyU B.lam1 (B.lam B.τ₁) ρ (B.v B.τ₁) j :=
    energyU_nonneg (by rw [hl]; have : (0 : ℝ) < B.lam1 := h1; linarith) (by rw [hl]; exact h1)
  linarith

/-- **Glue 3.** `launch_statement` and the remaining hand-off data give `init_late_statement`
(via `Glue.init_late_of`). -/
theorem init_late_of_launch {NumU : Prop} {γ : ℝ × ℝ → ℂ} {B : BSData} {K : BSConsts}
    (hL : launch_statement NumU B K) (hNum : NumU) (h1 : lam1Pos_input B) (hsm : smooth_input B B.τ₁)
    (h2 : handoffH2_input B) (h3 : handoffH3_input B) (hC0 : 0 ≤ K.C0 1 ∧ 0 ≤ K.C0 2)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) : Glue.init_late_statement γ B K :=
  Glue.init_late_of hC0 (init_late_hU_of_launch hL hNum h1 hsm h2 h3) h5

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.lam_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_antitoneOn

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.regularity_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regularity_of_smooth

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.b3bc_improve_of_uCrude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b3bc_improve_of_uCrude

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.memB3Ua_eventually_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB3Ua_eventually_of_le

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.memB3Ua_eventually_of_uCrude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB3Ua_eventually_of_uCrude

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.init_late_of_launch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_late_of_launch

end LemmaU

end Step3

end CWFlow.Hairclip
