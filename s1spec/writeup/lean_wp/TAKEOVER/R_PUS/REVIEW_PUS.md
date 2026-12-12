# R-S review: PU-S statement layer of Prop. U (Dec 11, 2026)

**What was reviewed.**
- Files (hashes equal to `LU_PUS/snap`):
  - `lean/CWFlow/Hairclip/LemmaU/PUForm.lean` (8888383639d78498…);
  - `PUSpec.lean` (ccf039ba282fc095…);
  - `PUAssembly.lean` (35a92c6d31c606be…).
- They were reviewed against:
  - `lemmaU_v44.tex` (LU) Lemma T, Prop. U and Steps 0–10;
  - `u_exact.py` (UX) and `replay_v2.py`;
  - `LU_PLAN.md`; `LU_PUS/REPORT.md` and `PRINTS.md`; `LU_PU/GPU_REPORT.md`;
  - `Spec.lean` (patched), `Defs2Far.lean`, `BSMembers.lean`, `EndgameCanon5`, `ZGlueB4`, `LOMain`/`LOB3`, `QOuterDelta`;
  - the new unit outputs `LU_M1/REPORT.md` (WJ/*) and `LU_M2/REPORT.md` (VEq*, Forcing*, UBox).
- How: read-only. No compiles. No Python was needed (G-PU already reruns the closure exactly).

## Verdict: **GO WITH FIXES**
- There are no BLOCKING findings. No statement is false, vacuous or weaker than its targets.
- Fixes F-1 and F-2 must land before wave 3 (M5/M6a/M7 forks).

## Checks performed

**(1) `centreB` matches UX:87–122 node by node.**
- Every node matches: Ek; J; Dk; X1; x2a and x2b with `min`; X3; JF, JG, P2; S33; T223; inflow; rampE and rampX (K keys = UX `Kq`, including K_13, which comes only from the fold); rs; foot (`footw_0 = 0`); S33 and T223 only at j = 2; coupling Ĝ_jk(J·E^k_k + D28φ28·B_k/s_k); b̄B₁/b_den at j = 2; outer; B_j = (√tot + Φ_j)².
- The late launch (UX:118), the present launch (UX:121) and Φ (RP:98) match verbatim.
- Constants agree with `u_export.lean_constants`: ā = 2.140390000000001e-7, b̄ = ā (conservative against β̄), g = 361147, K_b = 1/1000, p = 5123/5000, H2/H3 thresholds.
- Replacing the witnesses by exact values is safe-side:
  - √x ≤ sq_up(x);
  - 1/√ln2 ≤ 1/sq_lo(LN2lo) and JF/ln2 ≤ JF/LN2lo, since LN2lo < ln2;
  - every composition is monotone: +, × by nonnegatives, √, min, division by the fixed positive s₀, s₁, b_den, and (·+Φ)² with Φ ≥ 0.
- Fixed literals: D28pL = 1.58762 ≥ D(28)φ(28) = 1.587616; s₂ < 0 (−1.83e5) is proved and never used.

**(2) `PropULevel` is at least as strong as the Spec targets.**
- It keeps the retained damping s_j∫dDamp (j ≤ 1) and the absorber absCoef_j∫dAbs (all j).
- absCoef uses C_j = Γ₁ + |2j−1| + δ_{j2}, and absCoef 1 = b_den. This is exactly what Step 7 and Lemma T(iii) consume.
- `energyU_le_of_propULevel` drops the retained terms (they are ≥ 0).
- s₂ < 0 is handled correctly: retS 2 = 0, and nothing is divided by s₂.

**(3) Truth and provability of the specs.** Each spec was re-derived from LU.

- **TransportSpec (Lemma T):**
  - (i) cancellation, with c₀ = ¼ − a = −λ′/λ (FrameLaw);
  - (ii) 4c₀θD = (1−4a)gε, so damping ≥ (1−4ā)g·dDamp (since |a| ≤ ā and dDamp ≥ 0), and absorber ≥ c⁻K_b·dAbs;
  - inflow coefficient ≤ c⁺ + b̄/28 = c⁺_b, since dInfl ≥ 0 and χ = 1 on [28,56] because λ ≤ λ₁;
  - (iii) C_j as in absCoef; C₂₁ = 1 gives `bcD`; (iv) the outer cut part gives `oT`.
  - **True.**
- **BaseSpec:**
  - Ĝ_jj∫εΨz² − (1−4ā)g·dDamp = ∫εη²χ²Wφ[Ĝ_jj D − (1−4ā)g]z².
  - j ≤ 1: D ≤ D(28) ≤ D28pL gives bracket ≤ −s_j.
  - j = 2: (R2) gives bracket ≤ 0 for y ≥ 56. On [28,56], χ = 1 and the positive part is `dRs`, which uses the same literal Ĝ₂₂ as the certified Σ_rs (`fRs`).
  - **True,** given the M5 coefficients ≤ the literals (QHGhat).
- **CoupSpec:** εΨ = D·εη²χ²Wφ with the same arguments as `dDamp`, and D ≤ D28pL on s ≥ ln 28. **True.**
- **ConvSpec:**
  - `rampE` for k = 2 uses (A)'s level-2 energy (saData j < 3);
  - `ramp2X`/`ramp3X` use Prop. Xterm (Lemma D windows, k = 0, 1, τ_a = τ_ρ ≥ τ₁) plus Minkowski with ∫_ramp εΘφ ≤ J ln2 (since ∫ω = ½);
  - the sweep profiles `fInn`, `fE`, `fRs` match the densities (η² = uS(tU)², (η²)′ = 2SS′/ln2, ε·y/28 = ε(28)(28/y)³);
  - present centres have s_ρ(τ₁) = ln y_c (λ(τ₁) = λ₁ by definition); late centres have s_ρ(τ_ρ) = ln 56;
  - the W argument is ≤ 0, where W is increasing.
  - **True.**
- **CubicSpec (Lemma S):** ‖G‖² ≤ R·infΞ·2∫ω z₂² ≤ P₂·infΞ (the D28pL ≥ 1 factor is conservative); J_G ≤ 2(X₃ + L²J_F/4); T223 by space-time Cauchy–Schwarz; both bounds are monotone in J_F and J_G. **True.**
- **OuterSpec / ForcSpec / LaunchSpec:** all integrands are nonnegative, so integrating over [τ_ρ, τ] ⊆ [τ₁, σ] is covered. **True** (ForcSpec: see F-3).
- **Regularity (UReg):**
  - HasDerivAt of 𝔈_j on (τ_ρ, σ) ⊆ (τ₁, σ): `smooth_input` on the closed region, with supTop < ln Ymax;
  - the upper limit moves, but Ψ = 0 there;
  - the densities are continuous on [τ_ρ, σ].
  - Provable.
- **Junk values:**
  - the logs are guarded by λ > 0 (`lamPos`);
  - `sDer` at interior s of the smooth slice is fine;
  - `deriv(etaU∘exp)²` exists everywhere, since S′(0) = S′(1) = 0 (N-4).
- **η vs uS:** sstep = sPoly∘clamp01 = uS on [0,1] (trivial).

**(4) `propU_of_specs` is sound.**
- It is linear bookkeeping plus `Toolkit2.cmp`. Levels are proved in the order 0, 1, 2.
- Step 7 uses exactly `damp_le_of_level` (k = 0, 1), `abs1_le_of_level` and `CoupSpec`.
- Every hypothesis is consumed. None is contradictory: Sd.Ed is pinned by HasDerivAt.

**(5) HairKEq and the consumers.**
- `bsConsts` changes only alphaBar, Lbar and twoC (`Cells/BSBridge.lean:44`), so HairKEq (bsConsts A15 τ₁ hairK) holds by rfl.
- EndgameCanon5:105 and LOMain:67 use hairK. LOB3:163 and A4Wire:320 keep K₀ generic, and it is instantiated as hairK upstream.
- `uFineHolds` → `UFine B BhFine σ`; UFineObl uses `Zone3V2.Lit.Bf`, which has the same literals (funext).
- HairKEq also supplies M2's `uBox` premise `K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787`.

**(6) Fit with the work split and the new units M1, M2, M3, M10.** See F-1, F-3, N-5, N-6.
- M2's `zT_hasDerivAt` (τ ∈ (τ₁,σ), s ∈ (ln28, supTop)) and M1's `psiJ_divForm` (Bk per τ, ends null) give exactly what UReg.E_deriv and EnergyIdSpec need.
- `psiJ_split` (rem = text rem × Θφ) matches the "per unit εΘφ" densities `dRamp` of InnerSpec.

## Findings

**BLOCKING:** none.

**FIX**

- **F-1: `UTerms` is abstract, and three fields are shared between parallel forks** (PUSpec:252–287).
  - `rIn` appears in BaseSpec (M5) and InnerSpec (M6a). `rOut` appears in BaseSpec and OuterPtSpec (M7). `oT` appears in TransportSpec (M4a) and OuterPtSpec.
  - If the forks define these independently, the specs need not compose. Likewise, M5/M6a/M7 cannot prove anything about `qB/qI/qO` until those are concrete.
  - Before wave 3, write `PUTerms.lean`, which instantiates `UTerms` concretely:
    - `trans`, `qB/qI/qO` (divForm with X = `psiJ`, e = ε, split by `psiJ_split`) and `forc` (= 2∫Ψz_j∂ʲR̂);
    - the remainders, explicitly:
      - `rIn` = the inner interpolation remainder ρ̂Y_{j+1}, plus the L⁴ foot data term (level 2: c_in²F_in/(4δ_r), with δ_r = a_min/10 merged; levels ≤ 1: the separate Young), plus the S33 foot ⅓∫(Ξηη′)′|z₂|³;
      - `rOut` = the outer analogues (c_out²F_out/(4δ_r), ρ̂Y outer, foot);
      - `oT` = b̄∫e^{−s}|(χ²)′|η²Θφz_j².
  - Then get a short review of the definitions.
- **F-2: the late launch has no producer.**
  - `LaunchSpec` (PUSpec:242) for late centres is Lemma launch (b): (√(C_A^D Ê) + √Δ^in)² + q^D·2B̂.
  - It needs IVT on λ for the window centres, MemB3Ua at τ_ρ, and the `T_qD` summability.
  - U12's `launch_statement` covers only present centres at τ₁ (Spec.lean:191).
  - LU_PLAN listed it under M8, but `propU_of_specs` (which is M8's assembly) is now done. Assign it to a unit (M8b), or it will be lost. The same goes for the producer of `UReg` (M4b plus continuity lemmas).
- **F-3: bridges for M2/M3/M10 (LU_M2 flag 6).** PU-S has no `BoxSpec`, and M2's names differ. Adopt M2's objects instead of new defs:
  - **`Sd.phi j t := phiForc SA.abar (cprime j) (9/100) D28pL intW exp06 (B.lam t / ρ)`.**
    - It is explicit and continuous in t (λ is continuous), and nonnegative. This discharges `UReg.phi_cont/phi_nonneg` with no continuity requirement on a, b or R̂.
    - ForcPairSpec follows from `forc_pair_le` + `forc_wl2_le`, with b = supTop and U_m = 9/100 from `uBox`, and the factor 2.
    - ForcSpec follows from `forc_time_le` at t₀ = τ_ρ, plus a one-line lemma `PhiForc (cprime j) (9/100) D28pL intW exp06 yc = PhiOf puLit yc j`. The terms are identical up to commutativity; prove it by `ring`/`rfl`.
    - Then use antitonicity of PhiOf in y_c, from the cell left end a ≤ y_c = ρ/λ₁ for present centres (y_c = 56 for late centres).
  - **Box.** Use `uBox`/`uBox_core`/`uBox_zone12`/`uBox_zone3(_Z1R)` directly as the forks' box premise. Drop "BoxSpec" from LU_PLAN M10, and add a two-line `hairKEq → uBox premise` lemma.
- **F-4: side conditions on fixed literals belong in PUForm** (PUForm:320–351; REPORT §2, row 80–84).
  - These are (R2) `GhL 2 2·(1+g/56⁴)·phi28L ≤ (1−4ā)g`, θ(28) ≤ 3/5 and babs ≥ 71.
  - (R2) is consumed by M5 (BaseSpec j = 2), and θ(28) by the validity of the Γ_m enclosures.
  - Prove them by `norm_num` in PUForm, next to `surp_*`, rather than only in the generated PUArith. That keeps M5 independent of the generator.

**NOTE**

- **N-1: UPos is minimal.** It lacks nonnegativity of R, L_max, Σ_in, Σ_X, Σ_rs, S_X, C0, C1, launch, Φ, outer, Δ^in, C_A^D, q^D, ∫We^{−2σ}, e^{0.6} and c′.
  - `propU_of_specs` doesn't need them, so it is sound.
  - `centreB_mono` (M9) will. Add a `CellPos`/`UPos2` then.
- **N-2: InnerSpec's column structure.**
  - Level 1 has column 3 (K_13); level 2 has no column 4 (z₄).
  - This must be confirmed by the G-K exact class list (plan F-5). If the true divForm produces an inner-cutoff (·,4) pair at level 2, InnerSpec j = 2 is false as typed, and a z₄ data term from (A) would be needed. That term is not available: Prop. U uses k ∈ {0,1} only.
- **N-3: EC5 has a single `NumU`** for both `launch_statement` (EndgameCanon5:117) and `uCrude_statement`.
  - With NumU := NumUCanonO, U12's launch (stated with LaunchLink/NumUCanon) needs the weakening via `h.1`. This is trivial glue for M11.
- **N-4: `dInfl` uses `deriv (etaU∘exp)²`.**
  - It is differentiable everywhere (`Smoothstep.lean` sstep1). M1's η-bridges are proved on the open ramp only (M1 F-e).
  - The endpoints have measure zero in the s-integral, so this is harmless, but whoever proves TransportSpec needs the everywhere-derivative lemma or an a.e. argument.
- **N-5: transport-coefficient split.**
  - M2's `vRHS` uses c(s) = ¼ − a − b cθ e^{−s}. M1's `hasDerivAt_PsiU_tau` uses c₀ from λ′ = −c₀λ, which is ¼ − a.
  - M4a must split c(s) = c₀ − β_s with β_s = b cθ e^{−s}. Then β_s′ = −β_s, since cθ is constant in `slopeEq_input`, and |β_s| ≤ ā e^{−s}.
  - The signs match Lemma T (checked).
  - The PUSpec:248 docstring should say c = c₀(t) = ¼ − a(t).
  - The b-part of R̂ is b cθ p (p−1)^j e^{−s}U₁; the text's β_s∂^{j+1}U₁ wording is for the text round (M2 flag 2).
- **N-6: LU_M1 F-a.** divForm's X is the jets of Ψ (`psiJ`), with e = ε separate. This is consistent with PU-S, which fixes no X; only LU_PLAN M4b's wording ("jets of εΨ") needs correcting.
  - LU_M2 flag 1 (A₀ jets majorant through `dqA = ∫a′(W_t)`) is a route constraint for M5/M6a and G-K, not a PU-S issue.
- **N-7: Step 7 is slightly conservative.** The coupling adds J·E^k_k, which the derivation does not need, as UX does. This is harmless; keep it for exactness with the gate.
- **N-8: the X₂ `min` takes branch a in all 19 cells** (G-PU). The `min` is still needed in the closure form; `int_colD_le` already uses `le_min`.
- **N-9: records.** The PUSpec lint shows 10 unused-variable warnings (uniform signatures), which are harmless. Nothing is aggregated or committed yet.

## Remaining work split, as checked against these interfaces

| unit | status | gives | note |
|---|---|---|---|
| M1 | done | `psiJ_divForm`, `psiJ_split`, the bridges, `wtDom_of_launched` | — |
| M2/M3/M10 | done | `zT_hasDerivAt`, `calG_decompU`, the forcing pieces, `uBox` | thin bridges (F-3) |
| **PUTerms** | **new** | concrete `UTerms` | must come first (F-1) |
| M4a | open | TransportSpec | — |
| M4b | open | EnergyIdSpec, plus UReg (E_cont, E_deriv, density continuity) | — |
| M5 | open | BaseSpec, using the F-4 lemmas | — |
| M6a | open | InnerSpec and CubicSpec | — |
| M6b | open | ConvSpec | — |
| M7 | open | OuterPtSpec and OuterSpec (`QLinkDelta`) | — |
| **M8b** | **new** | late LaunchSpec | F-2 |
| M9 | open | PUArith, `centreB_mono` (N-1), cell assignment | — |
| M11 | open | glue (N-3, BhFine = Bf) | — |

These are consistent with the PU-S interfaces once F-1 to F-4 are done.
