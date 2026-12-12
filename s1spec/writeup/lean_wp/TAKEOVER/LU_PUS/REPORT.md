# LU_PUS report: unit PU-S (statement layer of Prop. U) — Dec 10, 2026

**Status: done, stopped for the R-S review.** Three new files, all compiled rc=0 via `lq_hc.sh` (1 thread), axiom guards
`[propext, Classical.choice, Quot.sound]`, no forbidden tokens, nothing committed, no existing file edited.

| file | sha256 (snap/) | content |
|---|---|---|
| `lean/CWFlow/Hairclip/LemmaU/PUForm.lean` | 8888383639d7… | `centreB` = UX:87–122; launch, Φ; fixed literals + sign facts |
| `lean/CWFlow/Hairclip/LemmaU/PUSpec.lean` | ccf039ba282f… | densities, `PropULevel`, all fork specs, `pointSpec_of_parts` (proved) |
| `lean/CWFlow/Hairclip/LemmaU/PUAssembly.lean` | 35a92c6d31c6… | `propU_of_specs` (**proved**, cmp + Step 7), `energyU_le_of_propULevel`, target statements `uCrudeHolds`/`uFineHolds` |

Every new statement is printed (`#print`/`#check`, pp.parens) in `logs/compile_*.log`, collected in `PRINTS.md`.

## 1. Design decisions
1. **Fixed literals** (G-PU request): `GhL j k` = `NumUHair.lit_Ghat_jk`; `D28pL = 1.58762` (`= QHair.D28phi28`, rfl);
   `Gam1L = 4.00000000000000000000054` (`= QHair.Gamma1_Theta`); `phi28L`. Hence `surp 0, surp 1, bden` are fixed
   positive literals (theorems `surp_zero_pos`, `surp_one_pos`, `bden_pos`, `absCoef_pos j`). **`surp_two_neg : surp 2 < 0`**
   is proved; `retS 2 = 0` (no level-2 damping retained; never divided by s₂).
2. Variable field constants in `PUConsts` (K, footw, c33, c223, Lmax, R, outer, dU, CAD, qD, Din, intW, exp06, cprime), with
   the literal record `puLit` (NumUHair lit_* / QHair fields). Per-centre data `CellData` (SigIn, SigE, SigX, SigRs, SX,
   launch j, Phi j). Bundle `UData = (P, Eh, C0, C1, c)`; `Eh/C0/C1` are `K.Eh/K.C0/K.C1` at instantiation.
3. `centreB` uses exact `Real.sqrt` for every UX witness `sq_up`, and exact `Real.log 2` where UX uses the lower bound
   `LN2lo` (UX:100, 103): Lean value ≤ gate value node by node (G-PU then needs `log_two_gt_d9` for the two `ln 2`).
   Witness forms kept literally (`a + b + 2√(ab)`, not `(√a+√b)²`). Terms summed in UX dict order.
4. **PropULevel keeps the retained terms** (LU:263, LU_PLAN F-2):
   `𝔈_j(τ) + retS j·∫_{τρ}^τ dDamp_j + absCoef j·∫_{τρ}^τ dAbs_j ≤ centreB U j`, `absCoef j = c⁻K_b − b̄(C_j + K_b/28)`,
   `C_j = Γ₁ + |2j−1| + δ_{j2}`; `absCoef 1 = bden` (rfl). Not weaker than Spec's targets: `energyU_le_of_propULevel`
   gives `𝔈_j ≤ c` from `centreB U j ≤ c`.
5. **Specs**: concrete densities (dInfl, dRamp k≤3, dRs, dS33, dT223, dCoup, dAbs, dDamp — all integrals of `zU = sDer k (B.v t)`
   against the true weights `thPhi`, `PsiU`, `etaU`, `chiU`, `WU`, `DU`, `phiU`); abstract `USide` (energy derivative
   `Ed`, outer density `o`, forcing norm `phi`). `PointSpec j` = master Step-10 inequality
   `Ed + hDens ≤ sDens + 2φ√𝔈`. Split specs over an abstract term record `UTerms` (EnergyIdSpec M4b, TransportSpec M4a,
   BaseSpec M5, InnerSpec M6a, OuterPtSpec M7, ForcPairSpec M3) with `pointSpec_of_parts` proved (linarith). `UTerms`
   is to be instantiated concretely by M4b (its fields depend on M2's calG/divForm representation, which PU-S does not fix).
   Time-integral specs: `ConvSpec` (M6b), `CubicSpec` (Lemma S, M6a), `CoupSpec` (pointwise εΨ ≤ D28φ28·εη²χ²Wφ),
   `OuterSpec` (M7), `ForcSpec` (M3), `LaunchSpec` (M8). Regularity `UReg` (continuity/derivative/nonnegativity on [τρ, σ],
   F-8). Signs of variable inputs `UPos`.
6. `propU_of_specs` (proved): levels 0, 1, 2 in order; level k's retained damping gives `∫dDamp_k ≤ B_k/s_k` (k = 0, 1),
   level 1's retained absorber gives `∫dAbs₁ ≤ B₁/b_den`; `CoupSpec` + these give exactly the UX coupling/b terms; Step 10
   by `Toolkit2.cmp`. Hypotheses: `UPos, UReg, PointSpec (j<3), ConvSpec, CubicSpec, CoupSpec, OuterSpec, ForcSpec, LaunchSpec`.
7. Targets (statements only): `HairKEq K` (Eh, Bh, C0, C1 equal to `Glue.hairK`), `uCrudeHolds`, `uFineHolds` =
   `uCrude_statement / uFine_statement NumUHair.NumUCanonO … B K` under `HairKEq K` (LU_PLAN §1.1, F-1).

## 2. UX line map (centreB ↔ u_exact.py / replay_v2.py)
| UX | Lean (`PU.`) |
|---|---|
| 66 p, abar=bbar, g, KB | `pExp`, `SA.abar`, `gU`, `Kb` |
| 68 eps28 | `eps28 = 1/28^4` |
| 70 cminus, cplus_b | `cminU`, `cplusB` |
| 71 GH, K, D28p | `GhL` (fixed), `P.K`, `D28pL` (fixed) |
| 72 dU | `P.dU` |
| 74 Ek | `UData.Ek` |
| 75 surp | `surp` |
| 77 C1b, C2b | `CjU 1 = Gam1L+1`, `CjU 2 = Gam1L+4` |
| 78 bden | `bden` (= `absCoef 1`) |
| 79 babs | `babs` |
| 80–84 nodes (R<2), b-absorber, (R2), θ(28) | `surp_*_pos` proved here; `babs ≥ 71`, (R2) with `phi28L`, θ(28) left to PUArith |
| 89 J | `UData.J` |
| 90 Dk | `UData.Dk` |
| 91 X1 | `UData.X1` |
| 92–95 x2a, a_, x2b, X2=min | `x2a`, `x2b`, `X2` |
| 96–97 b_, X3 | `X3` |
| 98 JF, JG, P2 | `JF`, `JG`, `P2` |
| 99–102 rP2, inv_sqrt_ln2, q34, S33 | `S33` (exact √, `Real.log 2`) |
| 103 T223 | `T223` |
| 106 launch, inflow | `c.launch`, `inflowT` |
| 107 rampE | `rampET` |
| 108 rampX | `rampXT` |
| 109 rs | `rsT` |
| 110 foot, S33, T223 | `footT`, `S33T`, `T223T` |
| 111 coupling | `coupT Bp` |
| 112 b, outer | `bT Bp`, `P.outer` |
| 113 tot | `UData.tot` |
| 114 B_j = (√tot + Ph)² | `UData.Bj`, `B0/B1/B2`, `centreB` |
| 118 late_launch | `launchLate P Eh Bh` |
| 121 present launch | `launchPresent c2 c3` |
| RP:98–100 Φ_j | `PhiOf P yc j` |
| RP:104–107 F literals | `puLit` |

## 3. Names for G-PU (`gen_puarith.py` NAMES)
Namespace `CWFlow.Hairclip.Step3.LemmaU.PU`: `GhL D28pL Gam1L phi28L UmaxU eps28 cminU cplusB surp CjU absCoef bden babs retS
PUConsts{K footw c33 c223 Lmax R outer dU CAD qD Din intW exp06 cprime} puLit CellData{SigIn SigE SigX SigRs SX launch Phi}
launchPresent launchLate PhiOf UData{P Eh C0 C1 c} UData.{Ek J Dk X1 x2a x2b X2 X3 JF JG P2 S33 T223 inflowT rampET rampXT rsT
footT S33T T223T coupT bT tot Bj B0 B1 B2} centreB`; facts `surp_zero_pos surp_one_pos surp_two_neg bden_pos absCoef_pos
retS_nonneg GhL_nonneg cplusB_pos cminU_pos D28pL_pos abar_pos`. Cell literal record: `{P := puLit, Eh := hairK.Eh,
C0 := hairK.C0, C1 := hairK.C1, c := ⟨Σ_in, Σ_E, Σ_X, Σ_rs², S_X, launch, PhiOf puLit yc⟩}`.

## 4. Points for the R-S review
- R-1 `UTerms` is abstract: the split specs are only as meaningful as M4b's concrete instantiation; `PointSpec` (concrete
  densities, abstract `o`, `phi`, `Ed`) is the binding interface for `propU_of_specs`.
- R-2 TransportSpec/BaseSpec both use `(1−4ā)g·dDamp` (the actual `(1−4a(t))` is weakened in Transport; dDamp ≥ 0).
  BaseSpec j=2 relies on (R2) to confine the positive part of the rate bracket to the ramp (dRs, η² with χ = 1 there).
- R-3 Inner-ramp densities are cutoff-free (`thPhi`, no χ): the forks must use χ = 1 on [28, 56] (λ ≤ λ₁).
  `dInfl` uses `deriv (fun s => etaU (exp s)^2)`; `dRs`/`dDamp` use `etaU`; sweeps use the polynomial `uS` (agreement
  lemma owed by M1/M6b, as noted in QH).
- R-4 `UReg` requires `HasDerivAt` of 𝔈_j at every interior time and continuity of all densities on [τρ, σ] (F-8).
- R-5 `ConvSpec.rampE` for k ≤ 2 is stated for all levels (also k = 2 at level 1, the 𝒳₂ first branch).
- R-6 `CoupSpec` uses `D28pL ≥ D(s)` on the support (φ ≥ 1, D antitone); provable, trivial unit.
- R-7 `centreB` vs gate: exact √ and exact `ln 2` make Lean ≤ gate; PUArith must bound `1/√(log 2)` and `1/log 2` from
  `log_two_gt_d9` (as UX does).
- Lint: 10 unused-variable warnings in PUSpec (uniform spec signatures); harmless.

## Fix round (Dec 11; review R_PUS/REVIEW_PUS.md: GO WITH FIXES)
Three new files: PUTerms.lean (0a95878d…), PUFacts.lean (6e845b18…), PUBridge.lean (e2c6fb32…). All compile rc=0 via lq_hc.sh, and the guards are std. The grep for forbidden tokens is clean. PUForm, PUSpec and PUAssembly were **not edited**: their hashes are unchanged (they are in the All9 build). The new statements are printed in `PRINTS_fix.md`, and the logs are `logs/compile_{PUTerms,PUFacts,PUBridge}.log`.

- **F-1 `PUTerms.lean`: the concrete `puTerms P B ρ cθ : UTerms`.**
  - `trans`: ∫∂_tΨ z_j² + 2∫Ψ z_j·(−∂_s^j(c z₁)). Here c = `SA.D1.cOf a b cθ s` = ¼ − a − b cθ e^{−s}, M2's `vRHS` first term.
  - `qB/qI/qO`: `qGen` = ∫_supp `czSum j` (ε, X, A_i-jets, z). `czSum` is Σ_i `SA.D1.Div.CZ_j_i` (DivAlg, DivAlg2). The A_i are M2's `A0U/A1U/A2U`, with jets `aJ` = `iteratedDeriv`. X is split as in M1's `psiJ_split`:
    - `XBase` = η²χ²·thJ;
    - `XIn` = χ²·remEtaJ;
    - `XOut` = η²·remChiJ.
  - Proved: `czSum_add3` (CZ is linear in X) and `psiJ_eq_parts` (psiJ = XBase + XIn + XOut).
  - `rIn j`:
    - `lit_Ynext_j` ∫_in εΘφ|rhoIn| z_j²;
    - + `P.footw j` · dRamp₂;
    - + [j = 2] (`lit_W33`/3) ∫_in εΘφ|cetaIn||z₂|³.
    - The kernels are QHDefs `rhoIn`/`cetaIn` at (s_ρ − ln 56, gU), the same kernels as the certified K_jj and C_η.
  - `rOut j`:
    - `lit_Ynext_j` ∫_out εΘφ|rhoOut| z_j²;
    - + `footwOut_j` ∫_out εΘφ z₂²;
    - + [j = 2] (`W33Out`/3) ∫_out εΘφ|cxiOut||z₂|³.
    - The kernels are at (ln(253λ₁/ρ), gU, ln(λ₁/λ)), as for K^o and C_ξ.
    - The outer ramp is [ln(253λ₁/λ), supTop].
  - `oT j` = ā ∫_supp e^{−s}|(χ²)′|η²Θφ z_j².
  - `forc j` = 2∫Ψ z_j ∂_s^j R̂, using M2's `Rhat`. This is the integrand form of `forc_pair_le`.
  - The level-2 L⁴ foot follows the merged reserve route. In every case its data coefficient is footw_j / footw^out_j, on F_in = ∫_in εΘφ z₂² and F_out = ∫_out εΘφ z₂².
  - **A short review of these definitions is still owed**, as F-1 asks.
- **F-3 `PUBridge.lean`.**
  - `phiPU B ρ j t` = `phiForc ā c′_j (9/100) D28pL intW exp06 (λ(t)/ρ)`.
  - `phiPU_cont` and `phiPU_nonneg` discharge UReg.phi_cont / phi_nonneg.
  - `forcPairSpec_of` gives `ForcPairSpec … (puTerms P B ρ cθ) j`. Its premises are `QLink QHair`, the UInputs pieces (lam1Pos, |α(τ₁)| ≤ α₁, lamPos, frame, modAB, smooth), τ₁ ≤ τρ, 0 < ρ, |cθ| ≤ 1, and Sd.phi = phiPU. The proof is `forc_pair_le` + `forc_wl2_le` with b = supTop and U_m = 9/100 (`U1s_abs_le`).
  - `forcSpec_of` uses `forc_time_le` at t₀ = τρ and `PhiForc_eq_PhiOf` (rfl). It takes the premise `PhiOf puLit (ρ/λ(τρ)) j ≤ U.c.Phi j`.
  - `PhiOf_anti` lets that premise be met from the cell's left end, using y_c = ρ/λ(τρ) ≥ a.
  - Box: `uBoxBh_of_hairKEq` gives HairKEq K → `K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787`. The forks use `uBox`/`uBox_*` directly; LU_PLAN M10's "BoxSpec" is dropped.
- **F-4 `PUFacts.lean`.** These are proved by norm_num:
  - `R2_PU`: GhL 2 2·(1 + g/56⁴)·phi28L ≤ (1 − 4ā)g;
  - `theta28_PU`: g/(28⁴ + g) ≤ 3/5;
  - `babs_ge71`: 71 ≤ babs.
- **N-3.** `launch_of_canonO B (hK : HairKEq K) : launch_statement NumUCanonO B K`. It is U12's `launch_holds QHair` through h.1.2.launch and h.1.1.
- **N-4.** `hasDerivAt_etaSqExp`: s ↦ η(eˢ)² has the classical derivative 2η·S′((s − ln 28)/ln 2)/ln 2 everywhere.
- **Not done here (by instruction):**
  - **F-2 (unit M8b, late LaunchSpec)** needs:
    1. Lemma launch (b): 𝔈_j(τρ) ≤ `launchLate puLit Eh (2·Bh)`, i.e. (√(C_A^D Ê_j) + √Δ^in_j)² + q^D·2B̂_j. The inputs are E^A ≤ Ê (saData) at τρ, Lemma dU (`lemma_dU_num`, Minkowski on [28, 350]), and the window cover beyond 350.
    2. IVT on λ (continuous, antitone): every window centre ρ_i ∈ [350λ(τρ), 253λ₁] is launched by τρ.
    3. MemB3Ua at τρ (from BS σ) for the neighbours, with W ≥ w_min on the windows (`PsiU_window_ge`).
    4. `T_qD` summability (QLink.qD) for Σ_i W(σ₀ + iℓ₁), and the last-window shift.
    5. For present centres: `launch_cell` plus the cell link, i.e. the present LaunchSpec glue, with c.launch = launchPresent c2 c3.
  - Also owed: the producer of `UReg` (M4b, plus continuity lemmas for every density), and N-1 `CellPos` for `centreB_mono` (M9).
