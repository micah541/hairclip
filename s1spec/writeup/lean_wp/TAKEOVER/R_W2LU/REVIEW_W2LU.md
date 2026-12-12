# R_W2LU: adversarial statement-fidelity review of Lemma U wave 2 (M4a, M4b, M6b, M7) + LU_GK

Dec 11, 2026. Read-only review. Nothing was compiled and no repo file was edited outside `TAKEOVER/R_W2LU/`.
- Repo `/mnt/c/Users/micahw/hairclip`, HEAD `da2533f` (units committed in `04d8a71`, records and `All10` in `da2533f`).
- One Python run: the LU_GK gate, rerun into this directory (`gk_rerun.json`). Peak RSS 23 MB, nice 19, `python3 -I`.
  The output is **byte-identical** to the committed `LU_GK/out/gk_gate.json` (sha256 `adba0ba9…bb026`). The input
  hashes recorded in `LU_GK/SOURCES_SHA256.txt` match the committed `NumUHair`, `NumUHairComps`, `NumUOuter` and
  `PUOuterDefs`.
- References: `PUSpec.lean`, `PUAssembly.lean:355` (`propU_of_specs`), `PUTerms.lean`, `PUForm.lean`, `LU_PLAN.md`,
  `R_PUS/REVIEW_PUS.md`, `R_PUT/REVIEW_PUT.md`, `LU_M2/COEFF_LIST.md`, `U_GATE/U_GATE_REPORT.md` (row TAB).

## 0. Verdicts

| unit | main theorem(s) | verdict |
|---|---|---|
| M4a (PUFix, PUTransportPw/Core, PUTransport, PUCoup) | `transportSpec_puTerms(U)`, `coupSpec_holds` | **OK** |
| M4b (PUEnergyTools/Leib/Alg/Id) | `energyIdSpec_puTerms`, `EU_hasDerivAt_EdPU`, `E_deriv_EdSide`, `EU_nonneg` | **OK** |
| M6b (ConvSweepData, ConvAbel, ConvStep, ConvSweepLink, ConvGeom, ConvU) | `convSpec_of_cell`, `convSpec_late`, `convSpec_c56_60` … `convSpec_c220_253` | **OK** (records nits) |
| M7 (PUOuterDefs/Time/Pt) | `outerSpec_oPU`, `outerPtSpec_puTerms`, `oPU_continuousOn`, `oPU_nonneg` | **OK WITH FIXES** (open-list completeness; `OuterCoefPt` needs a provability pre-check) |
| LU_GK gate | `gk_gate.json` PASS | **OK WITH FIXES** (item (iii) of the LU_PLAN gate is missing) |

**There are no blocking findings.** No statement is false, vacuous or weaker than its spec. No junk-value trick does
real work: the one `integral_undef` branch in `PUCoup` and the "qO not integrable ⇒ 0" branch in `PUOuterPt` both
compare junk with junk or with a nonnegative right side. Every main theorem's conclusion is *literally* the
`PUSpec` predicate that `propU_of_specs` consumes.

**Forbidden tokens.** I scanned the 18 unit files myself for `sorry|admit|axiom|native_decide|implemented_by|maxHeartbeats|sorryAx|unsafe|opaque|@[extern`
and found 0 hits. All 54 `#guard_msgs in #print axioms` guards in these files show exactly
`[propext, Classical.choice, Quot.sound]`. `set_option maxRecDepth 100000` appears in `ConvSweepData`/`ConvSweepLink`.
It is not forbidden; see N-6. `decide +kernel` is used for the sweep certificates. It is allowed, and it is kernel
checked.

## 1. M4a: Lemma T and Step 7 (OK)

**Statement and plug-in.** `PUTransport.lean:259`:

    theorem transportSpec_puTerms {P} {B} {ρ τρ σ cθ} {j} (hj : j < 3) (h1 : 0 < B.lam1) (hρ : 0 < ρ) (hcθ : |cθ| ≤ 1)
      (hΓ : PwLe kGam1Theta WtDom Gam1L) (hfr : ∀ t ∈ Ioo τρ σ, FrameLaw B t) (hl : …, 0 < B.lam t)
      (hle : …, B.lam t ≤ B.lam1) (hs56 : …, Real.log 56 ≤ Real.log (ρ / B.lam t))
      (hab : …, |B.a t| ≤ SA.abar ∧ |B.b t| ≤ SA.abar) (hsm : …, ContDiffOn ℝ ∞ (fun s => B.v t (exp s)) (Ioo (log 14) (log (B.Ymax t)))) :
      TransportSpec B ρ τρ σ (puTerms P B ρ cθ) j

The conclusion is `PUSpec.TransportSpec` verbatim. `transportSpec_puTermsU` gives the `P = U.P` form (R_PUT F-3).

**Fidelity of the pointwise core** (`PUTransportPw.pw_main`). I re-derived it by hand:
- `∂^j(c z₁)`, with `c = ¼ − a − bcθe^{−s}` and `c′ = bcθe^{−s} = β`, `c″ = −β`, equals `c z_{j+1} + β(j z_j − δ_{j2} z₁)`.
  That is `itD0/1/2`, kernel-proved, and it is the `m_j` of the pointwise lemma.
- IBP of `−2cΨ z_j z_{j+1}` gives `(cΨ′ + βΨ)z_j²`. The boundary terms vanish: `η(28) = 0` and `χ(379.5λ₁) = 0` are
  both proved inside `transport_at`.
- `∂_τΨ = −c₀ η²(χ²′W + χ²W′)Dφ` follows from `FrameLaw.lam_deriv : λ′ = −(¼ − a)λ` (`hasDerivAt_PsiU_tau`).
- The right side matches `cplusB`, `−(1−4ā)g·dDamp`, `absCoef j = c⁻K_b − ā(C_j + K_b/28)` with `CjU = Γ₁+1, Γ₁+1, Γ₁+4`,
  then `bcD` (`C₂₁ = 1`) and `oTPU`. This is LU:110–126 with `b̄ = ā`.

**Premises.** All are listed in R_PUT N-2 and are dischargeable:
- `FrameLaw`, `λ > 0` and `|a|, |b| ≤ ā` come from `frame/lamPos/modAB_input`. `modAB_input` is on `Icc τ₁ σ`, which
  contains `Ioo τρ σ`.
- `λ ≤ λ₁` is `lam_le_lam1`.
- `s_ρ ≥ ln 56` is `rho_ge56_of_launched` (M1).
- `|cθ| ≤ 1` is the `∃` of `slopeEq_input`.
- Smoothness of the slice is `vsl_contDiffOn` (M4b).
- `Γ₁(Θ)` is `QLink.Gamma1_Theta` (`gam1_of_qlink`).
- The `WtDom` use (`hΓ (s, s_ρ) ⟨ln28 ≤ s, ln56 ≤ s_ρ⟩`) needs nothing beyond these.

**`coupSpec_holds`** (`PUCoup.lean:83`) concludes `CoupSpec` verbatim from `λ > 0` and `λ ≤ λ₁` on `Icc τρ σ`.
- It proves `dCoup ≤ D(28)·dDamp ≤ D28pL·dDamp`. That is stronger than the spec's `D(28)φ(28)` reading, because
  `dDamp` already carries `φ`.
- `D(ln 28) ≤ 1.58762` is closed by `norm_num`.

**Literals.** None are new. `D28pL = QHair.D28phi28` by `rfl`.

- **N-1.** PUTerms N-5 (R_PUT) is now moot, since `transPU` uses `SA.D1.cOf`, which contains the b-part. The R_PUT
  documentation item can be closed.

## 2. M4b: energy identity (OK)

**Statement.** `PUEnergyId.lean:342`:

    theorem energyIdSpec_puTerms (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
      (hab : modAB_input B σ) {cθ} (hsl : SlopeOn B σ cθ) (hρ : 0 < ρ) (P : PUConsts) {τρ} (hτρ : B.τ₁ ≤ τρ)
      {Sd : USide} {j} (hj : j < 3) (hEd : ∀ t ∈ Ioo τρ σ, HasDerivAt (EU B ρ j) (Sd.Ed j t) t) :
      EnergyIdSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j

**Soundness by construction.**
- `EU_hasDerivAt_EdPU` proves `HasDerivAt (EU B ρ j) (trans + qB + qI + qO + forc)` for the **true** `EU = energyU`.
- `energyIdSpec_puTerms` then follows by `HasDerivAt.unique`.
- So the decomposition is kernel-locked to the real derivative. Even if M2's `vRHS`/`Rhat` were mis-stated (M2 has
  had no unit review), the identity cannot be false. A mis-statement could only make the later bounds on `trans` or
  `forc` unprovable, and `trans` is already bounded by M4a.
- The moving upper limit is handled on the fixed interval `[ln 28, supTop(t₀) + δ]`, using `PsiU_eq_zero_of_ge`/`PG_eq_zero_of_gt`.
- The `psiJ = XBase + XIn + XOut` split uses `czSum_congr` + `czSum_add3`, with separate integrability of the three
  parts. That closes R_PUT F-2(a),(b).

**Premises.** They are exactly the UInputs fields `lamPos/frame/smooth/modAB` plus `SlopeOn` (from `slopeEq_input`)
and `τ₁ ≤ τρ`. There are no hidden extras.

- **N-2.** M4b produces `UReg.E_deriv` (`E_deriv_EdSide`) and `UReg.E_nonneg` (`EU_nonneg`), but not
  `UReg.E_cont` on `Icc τρ σ`. That needs one-sided continuity at `τρ = τ₁`. It is still open (see §6).

## 3. M6b: conversion (OK)

**Statement.** The generic theorem is `ConvU.lean:804`, `convSpec_of_cell … : PU.ConvSpec U B ρ τρ σ`. Its premises are:
- the trajectory premises `frame/lamPos/modAB/alphaMod/smooth_input` and `τ₁ ≤ τρ`;
- `0 < ρ` and `yc ≤ ρ/λ(τρ)`;
- `hEh` = `saData_input`.1 and `hXA` = `saData_input`.2, the latter with `k < 2` in place of `k = 0 ∨ k = 1`, which
  is trivial glue;
- `0 ≤ C1`, `T_deltaU ≤ dU` (from `QLink`);
- three `UReg` continuity fields (`infl/ramp/rs_cont`);
- `SweepCert` (from `NumUHair QHair`);
- closed sweep-sum premises.

The 19 cell theorems (`convSpec_late`, `convSpec_c56_60` … `convSpec_c220_253`) discharge every numeric premise by
`decide +kernel`/`norm_num`. Each concludes `PU.ConvSpec PU.uLit_* B ρ τρ σ`, which is the exact
`propU_of_specs` input at `U = uLit_*` (`P = puLit`, `Eh/C0/C1 = hairK`).

**What I checked against the paper and UX.**
- **Pointwise sweep majorant** (`sweepM_pw_le`):
  - `λ(t) ≤ λ(τρ)e^{−c⁻(t−τρ)}` (`lam_le_exp`) gives `Y(t) ≥ Ylo = y_c e^{c⁻u}`;
  - `W` increasing on `(−∞, 0]` then gives `f(y)W(ln(y/Y)) ≤ f(y)W(ln(y/Ylo))`;
  - the `SweepList` cell containing `Ylo`, or the `SweepTail` term `T(Y_N/Ylo)⁴ = T·e^{−4c⁻(u−s_N)}`, completes it.
  - This is the paper's m̄(y_c e^{c⁻(τ−τ_ρ)}) (LU:213–223) as a step-plus-tail majorant, as LU_PLAN M6b asked.
- **Integral of the majorant.** `int_Mhat` (discrete Abel) with `ln(b/a) ≤ (b/a − a/b)/2` (`log_le_half_sub_inv`)
  gives exactly the closed sums `Σ G_i·wt_i + T/4`, all divided by `c⁻`.
- **Sweep functions vs the densities.** The integrand identities `thPhi_mul_epsU_eq_fE/fX` and `dInfl_integrand_eq`
  are kernel-proved. The `fRs` sweep uses `G = 3.4276835e5`, which equals `lit_Ghat_22` (`NumUHair.lean:603`), so
  `SW_rs` matches `dRs` (`GhL 2 2`).
- **Abel/layer cake for the Lemma-D windows** (`abel_antitone`, `ConvAbel.lean:107`): `∫Mx ≤ M(a)C0 + C1∫M`, with
  windows starting at `a = τρ ≥ τ₁`. This gives `𝒟_k = S_X C0_k + C1_k Σ_X` with `S_X ≥ SW_X[i0] = M(τρ)`
  (`sweepM_at_left`).
- **Rational data.** The generated `ℚ` lists are kernel-linked to the `NumUHair` real lists (`link_uGrid`, `link_inn`,
  …; `simp` with `Rat.cast_ofScientific`). So the generators `gen_sweeplink.py`/`gen_sweepq.py` are not trusted
  code: a generator error would make the file fail to compile, not prove something false.
- **Cell indices.** Checked by `decide`: `uGridQ.getD i0 = y_c` for `(0,56), (28,60), …, (455,168.67), …, (564,220)`.
  `closedSum ≤ q` is checked by `checkTargetsQ` (`decide +kernel`) and `q ≤ cellLit.Sig*` by `norm_num`.
  `cminUQ_cast` ties `abarQ` to `SA.abar` exactly.

**Literals.**
- The tail literals `5.731717e-12`, `2.983111e-13`, `4.760586e-12`, `3.302128e-15` are the same tokens as in
  `SweepCert.ST_*`.
- The targets are compared exactly in `ℚ` and then against `cellLit`. The safe direction is enforced by the kernel.

- **N-3.** Only 4 of the 21 exported theorems in `ConvU` carry axiom guards (`convSpec_of_cell`, `convSpec_late`,
  `convSpec_c150_159`, `convSpec_c220_253`; `ConvU.lean:1615–1622`). The other 16 cell theorems have the same proof
  shape and are covered transitively, but a one-line guard each would make the record complete. This is cheap and
  optional.
- **N-4.** The cell theorems take `hyc_le : y_c ≤ ρ/λ(τρ)`. The cell-assignment glue (M9) must supply it:
  - present centres: `τρ = τ₁` and `λ(τ₁) = λ₁`, so `ρ/λ₁ ∈ [y_c, y_c⁺]`;
  - late centres: `ρ = 56λ(τρ)`.
- **N-5.** `convSpec_late` and `convSpec_c56_60` are literally the same cell (`i0 = 0`, `y_c = 56`). This is correct,
  since late centres launch at `Y = 56`.
- **N-6.** `set_option maxRecDepth 100000` (`ConvSweepData`, `ConvSweepLink:369–392`) is allowed by the project
  rules, which forbid only `maxHeartbeats`. It is recorded here because the HK10 Gate B description does not mention it.

## 4. M7: outer ramp, Step 8 (OK WITH FIXES)

**Statements.**

    theorem outerSpec_oPU {U} {Sd} {τρ} (H : OuterTimeHyp B τρ σ) (hQ : QLink QHair) (hO : QLinkOuter QoHair)
      (hSd : ∀ j t, Sd.o j t = oPU B j t) (hU : U.P.outer = puLit.outer) : OuterSpec U τρ σ Sd      -- PUOuterTime.lean:351
    theorem outerPtSpec_puTerms {B ρ τρ σ Sd j} (hj : j < 3) (hQ) (hO) (hSd : ∀ j t, Sd.o j t = oPU B j t)
      (H : OuterPtHyps B ρ τρ σ j) (P) (cθ) : OuterPtSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j           -- PUOuterPt.lean:716

Both conclude the `PUSpec` predicates verbatim. Both fix `Sd.o := oPU`. `oPU` is independent of `ρ`, continuous and
nonnegative (`oPU_continuousOn`, `oPU_nonneg`), as R_PUT N-4 asked.

**Fidelity.** These were checked against `QOuterDelta.DeltaOTrue` (itself reviewed in R_QHO as the paper's Step 8):
- `int_oPU_le` ends at `DeltaOTrue j rampN2 bzP z1P` (same `cfO`, same double `DP`). `qLinkDelta_QHair` then gives
  `≤ outer_j`. The pad `bzP = 0.014306` and `z1P = 0.508289` equal `Spec` (`zoneIIIBox_input`, `Z1R`); `rampN2_pad`
  is closed by `norm_num`.
- The pointwise step uses:
  - `ε = ε_e·decO` with `decO ≤ 1`, and `Θφ = ThPhiOut ≤ DP`;
  - `ThPhiOut(w, gU, v, s) = thPhi` at `w = ln(253λ₁/ρ)`, `v = ln(λ₁/λ)`; I checked the algebra: both arguments are
    `s − ln(ρ/λ)`;
  - the `Y|ρ̂|` part of `rOut` absorbed into the diagonal `K^o_jj`;
  - `|z₂| ≤ sob` (Lemma S with Ξ = 1 on a ramp of length ℓ₁), C–S for `∫|z₂||z₃|`;
  - Lemma T(iv): `e^{−s} ≤ λ/(253λ₁)` and `|(χ²)′| ≤ 2 sup|χ′|`.
- `XOut ≡ 0` for `s ≤ outLo` (`XOut_zero_of_le`), so `qO` really lives on the outer ramp.
- `remChiJ 0 = 0` (an empty sum), so the top-order `X₀·z_{j+2}²` terms of `CZ_j_i` drop out of `qO`.
- I checked the `DivAlg/DivAlg2` tables:
  - with `X₁..X₃` only `a`-jets of order ≤ 2 occur;
  - `z₄` occurs only in `X₀ z₄²`.
- `A₂ = a(V)` (COEFF_LIST), so `A₂″` involves at most `z₂`. The class lists of `coefRhs` are therefore structurally
  complete. This agrees with the LU_GK `puouterdefs_keys_match`.

**Findings.**
- **F-1 (open list completeness, `LU_M7/REPORT.md`, `STATUS_TAKEOVER.md` §All10).** Both say the *only* open premise of
  M7 is `OuterCoefPt`. The theorems also carry the following assembly obligations, which must be on the open list:
  - `OuterPtHyp` (`PUOuterPt.lean:96`):
    - `ρ ≤ 253λ₁` (`hρ253`, l.101; true for all launched centres, but it needs a glue lemma);
    - `ContDiffAt ℝ 3` of the slice on `[ln 28, supTop]` (from `smooth_input`);
    - `box` on the outer ramp: `|z₀| ≤ bzP` and `|z₁| ≤ z1P`, from `zoneIIIBox_input` + `uBox_zone3_Z1R`.
  - `OuterTimeHyp` (`PUOuterTime.lean:86`):
    - `Zcont : ∀ k < 4, ContinuousOn (Zo B k) (Icc τρ σ)`;
    - `Z3int : IntervalIntegrable (λ⁴ Zo 3) volume τ₁ σ`.
    - These are UReg-type regularity facts with no producer yet. Note that `oPU_continuousOn` (the `UReg.o_cont`
      producer) itself consumes `Zcont`.
- **F-2 (`OuterCoefPt`, `PUOuterDefs.lean:120`) is not pure numerics.** The statement is:

      ∀ s ∈ Ioo (outLo B t) (supTop B t),
        czSum j (epsU s) (fun m => XOut B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s)
          ≤ epsU s * thPhi B ρ t s * coefRhs j B ρ t s

  It is not false or vacuous: I found no structural obstruction (no z₄, no higher `a`-jets).
  - Its proof needs the outer A-jet box (`|f| ≤ M0 = 0.15`, `|V₁| ≤ M1 = 0.52`, `|U| ≤ 9/100` on the outer ramp,
    i.e. `uBox_zone3` + `U1` bound + the `dqA` integral representation, COEFF_LIST item 2).
  - It also needs Lean-side Young splits of every cross monomial `z_a z_b` that reproduce **exactly** the chain's
    `classify` convention. The G-K gate checks the chain's coefficients against the literal comps; it does not check
    that the Lean pointwise bound with the `coefRhs` monomial set is provable.
  - It also needs the fold of `a`-jets that depend on `z_k` into the cubic classes.
  - Recommendation: before writing the Lean proof (the PUOuterCoef unit), run an exact Python pre-check in Lean shape
    (as G2/PW0 did for D1): for each level, the Lean term list → Young split → coefficient ≤ `kS(comps_c)`.
    Then state `OuterCoefPt` as a generic theorem over box hypotheses, so the trajectory part is one `box` premise.
    The same applies to the inner analogue (M6a InnerSpec).
- **N-7.** `oPU` keeps the double `DP` factor of `DeltaOTrue` (`hDD` uses `DP ≥ 1`). This is safe-side and consistent
  with the certified `outer_j`.

## 5. LU_GK gate (OK WITH FIXES)

- **What it does.** It works in exact `Fraction`. It rebuilds the chain's `At` (Faà di Bruno with the `Fa/Fb` fields
  of `NumUHair`) at the inner box `(U = 1/80, M1 = 0.52)` and the outer box `(U = 9/100, M1 = 0.52)`. It contracts
  them with `tables_exact.pkl` and checks:
  - all 20 inner and 20 outer `comps_*` lists (m-keys equal, `exact ≤ lit`, 70 entries);
  - the outer foot/`W33` values, including the structural zeros at levels 0 and 1;
  - that the comps set referenced in `PUOuterDefs.coefRhs` equals the expected set.
  - The link from `tables_exact.pkl` to the Lean `DivAlg/DivAlg2` tables is U_GATE row TAB (both directions, 123
    entries).
  - I reran it and the result is byte-identical.
- **F-3 (missing scope vs LU_PLAN §2 G-K row).** The plan asked for domination by:
  - (i) the inner comps — done;
  - (ii) the outer comps — done;
  - (iii) **the 25 inputs of the Ĝ DAG (`PE.inputNames`)** — absent; `gk_gate.py` has no Ĝ/`inputNames` code, and
    `gk_gate.json` has no such section.
  - (iii) is what M5 (BaseSpec, `E_Ghat_jk`/`E_Ynext_j`) relies on. It must be added (or run as a separate gate)
    before M5 starts. Until then, "G-K PASS" in `HK10/REPORT.md` and `STATUS_TAKEOVER.md` should read "G-K (i), (ii)
    and outer structure PASS".
- **N-8.** The gate re-derives the chain's own coefficient pipeline. It is an independent exact replay of the
  certification and the class structure, not a check of a Lean-produced majorant. See F-2 for the consequence.
- **N-9.** `TABLES_DEFAULT` points at `/home/claude/s1spec/.../tables_exact.pkl`, outside the repo. The hash is
  recorded (`861e3ac8…`). The table should be copied or pinned into the repo, or into the next pin stage, for
  outside reproduction.

## 6. What `da2533f` added beyond `04d8a71`

- `All10.lean` imports `All9` plus the 28 modules (the units above, PUArith*, PUFacts, PUTerms, PUBridge). No
  `*Print` file is included.
- The `HK10` records cover the build log (4281 jobs), the forbidden-token scan, guards, and `numerics_table`
  (3 FAIL + 3 UNREADABLE, all the known `RampBoxDefs wR0..wR2`).
- There are also `LU_GK`, the unit REPORT/LOG/SHA records, `LU_PU` snapshots, and synced `R_PUS`/`R_PUT`.
- The `STATUS_TAKEOVER.md` §All10 text correctly says step 3 is not closed. Its "What remains" list omits the items
  in F-1 and F-3 and the `UReg` producer.

## 7. Remaining open premises for `uCrude_holds` / `uFine_holds` after these units

Proved and usable now:
- `TransportSpec`, `CoupSpec` (M4a);
- `EnergyIdSpec`, `UReg.E_deriv/E_nonneg` (M4b);
- `ConvSpec` for all 19 cells (M6b);
- `OuterSpec`, and `OuterPtSpec` modulo `OuterCoefPt` (M7);
- `ForcPairSpec`/`ForcSpec` (M3, `PUBridge`);
- `propU_of_specs` (PU-S);
- `centreB ≤ Bh/BhFine` (PUArith);
- launch (a) (`launch_of_canonO`).

Still open:
1. **BaseSpec j**, j = 0, 1, 2 (M5). This needs LU_GK item (iii) first (F-3).
2. **InnerSpec j** and **CubicSpec** (M6a). They have the same Young-split/A-box provability risk as F-2, so a
   Lean-shaped pre-check is recommended.
3. **OuterCoefPt B ρ t j** for all `t ∈ (τρ, σ)` and `j < 3` (the PUOuterCoef unit).
4. **The UReg producer**:
   - `E_cont` on `Icc τρ σ`, including `τρ = τ₁`;
   - continuity and nonnegativity of `dInfl, dRamp (k<4), dRs, dS33, dT223, dCoup, dAbs, dDamp`;
   - `phi_cont/phi_nonneg`;
   - and, for M7, `OuterTimeHyp.Zcont` (k < 4) and `Z3int` (F-1).
5. **LaunchSpec for late centres** (M8b, R_PUS F-2), plus the IVT for late launch times.
6. **Assembly/glue (M8, M9, M11)**:
   - `Sd := edSide P B ρ cθ oPU phi`, with one `cθ` from `slopeEq_input`;
   - centre → cell assignment with `y_c ≤ ρ/λ(τρ)` (N-4);
   - `UPos` at `uLit_*`;
   - `ρ ≤ 253λ₁`, `s_ρ ≥ ln 56`, `λ ≤ λ₁` for every launched centre;
   - `OuterPtHyp.box` from `zoneIIIBox_input` + `uBox_zone3_Z1R`;
   - `hK` (K = `hairK` by `rfl` at `bsConsts`);
   - `saData_input` k-form glue;
   - the `uCrude_statement`/`uFine_statement` wrappers.
7. **Trajectory and certificate premises that stay outside Lemma U.** These belong to `UInputs`:
   - `zoneIIIBox_input`, `rampNorms_input` (ZoneIIIData/D5a);
   - `saData_input` (S(A) theorem);
   - `slopeEq_input`;
   - `smooth_input`;
   - `alphaMod_input`.
   - The certificate side is `NumUCanonO` (`SweepCert`, `QLink`, `QLinkOuter`).
