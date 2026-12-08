# SCOPE_TRAJ_OBLIGATION.md — G4 `Cells.TrajObligation` for `bsCanon`, plus what is left before `HairclipMain`

2026-12-08, read-only scoping (no build run, no `.lean` edited). Tags: **V** = verified by reading source,
**D** = inferred, re-check before relying on it.

## 0. Verdict (short)

- `TrajObligation` reduces to ONE pointwise energy-rate inequality, plus flux windows, `α′`, continuity and initial
  data. About half of the parts are already compiled. Two parts are missing outright: the E0/E2 joins and the
  trajectory flux-data lemma. (V)
- **Two defects (§3).** (i) `TrajObligation` cannot be proved non-circularly as stated. The compiled pairing bound
  needs `JetBox16`/`EBox` on x ∈ [8, 10.25], plus `|w″| ≤ 0.02` on the sliver (x_χ₁, 34.25]. `MemOthers` does
  not give these. The tree gets them only from B1(b) (`jet812_of_peak`), and B1(b) is exactly what first touch
  must not assume. (V) (ii) `Flux2.NumFlux2` is filed as a certificate but is false as stated. Its `win_N3`,
  `win_N4` and `win_s2` fields quantify over every `w` that meets only `Flux2Standing` (pointwise boxes plus
  continuity), and that does not bound `N₃`, `N₄` or `s₂`. So `trajHyp_flux_fields` can never be applied. (V)
- Plan for (a): 11 modules, ≈ **4.0–6.5k lines**. The trajectory flux-data lemma (T6, 1.5–3k) dominates. It does
  **not** fall out of Lemma U M7–M19. It shares the S(A) chart-identity inputs (P-e) with Lemma U.

## 1. What `TrajObligation` unfolds to (V: `Cells/BSBridge.lean:62`, `Cells/Statement.lean:116`)

```
TrajObligation S D γ θ₀ B K τmod T totS :=
  ∀ σ, B.τ₁ ≤ σ → ↑σ < τmod → (∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) →
    ∃ φ s Cp Sp, TrajHyp T totS B.τ₁ σ s Cp Sp (trajOf S D B φ)
MemOthers = MemReg (GS ∧ G) ∧ MemScalar (B1c ∧ F2 ∧ B2′ ∧ B3Ubc ∧ B4) ∧ MemLate (F1 ∧ B3Ua)    -- no B1(a,b)
trajOf: Λ τ = LamOf S D (α τ) (uAt τ), al = B.alpha, x τ = stateOf (normsOf S (B.w D τ)), φ
```

In `endgame_handOff'`, `totS` is a free variable (with `hC : CellsCert totS T`, `hJ`). The producer can exist
only for the concrete `Cells.totS` (`Cells/TotS.lean:629`), and `T` must be `A15.table`: `HandOffWith` gives
`|α₁| ≤ 1.5e-4`, and A125 needs 1.25e-4 (`BSBridge.lean:119`). (V)

| `TrajHyp` field | Producer status | Where / what is missing |
|---|---|---|
| `le` | trivial | — |
| `lyap_eq`, `x_nonneg` | **DONE** (V) | `Cells.lyap_stateOf` (needs `σ_tip ≤ 32`), `stateOf_nonneg` |
| `Λ_cont` | PARTIAL (D) | `U1Concl.Lam_deriv` (`U1/U1Statement.lean:172`) ⇒ continuity; `U1Concl` for `bsCanon` is obtained as in `Glue/ContTip.lean`; identification `wFun ↔ B.w` as in `U1P/U1Main.lean:178` |
| `al_cont` | PARTIAL (D) | `U1Concl.path_smooth` or the `modulation_bc` clause (the latter gives right-derivatives only) |
| `G_int` | MISSING (D) | continuity of `τ ↦ totS \|α\| x(τ)`: norms `A,B,D4,V0,V2,V4` continuous (from `U1Concl.w_cont`) + `totS` continuous on `Nonneg` (no lemma; TotS ≈ 600 lines of defs) |
| `φ_nonneg, φ_int, flux_win, s_pos, Sp_le, Cp_nonneg, Cp_le` | **BLOCKED** (V) | `Flux2.trajHyp_flux_fields` (`Flux2/Flux2.lean:274`) takes `NumFlux2` (false, §3); `Flux2Arith` proved (`flux2Arith_hair`); `Flux2Standing` from `flux2Standing_of_U1c` + `EIBox` + F2 |
| `energy` | **MISSING core** (V) | chain below |
| `alpha_ode` | PARTIAL (V) | `Cells.alpha_ode_of_modulation` + `ModM.beta_cells` (`ModM/Bridges.lean:37`) + `modBoundsR2_holds` (`ModM/FromHyp.lean:392`, needs `ModHyp` at the true state) + `qbl_le`; link `D.lamt = −LAMTabs = lamtRes` (`NumSpectral.lamt`, `Cells/E02SLink.lean`) |
| `init_L`, `init_al` | PARTIAL (D) | `HandOffWith.h1_Lam` (`Λ ≤ (5e-8)² = A15.Ly1`), `h1_alpha` (≤ 1.5e-4 = A15.alpha1) + identification `B.uAt τ₁ = u` on [−60,60] (`HandOffInst`) + `Lam_congr_XS` |

**Energy chain (all pointwise at τ ∈ [τ₁,σ], then the fundamental theorem of calculus):**
1. `Λ′ = rhsA + ε·rhsB + μ(rhsV0 + ε_I·rhsV2)`: `U1Concl.Lam_deriv` **DONE** (V).
2. `rhsV0 = 2·pair0`, `rhsV2 = 2·pair2`: `U1P.rhsV0_eq_pair0`, `rhsV2_eq_pair2` (`U1P/Join.lean:59,71`) **DONE** (V).
   `rhsA = 2·pairE0`, `rhsB = 2·pairE2`: **MISSING** (V: no lemma). They need `w_eq` on supp χ ⊂ [0, 34.25], ipRho
   symmetry, and `Drho g = ρ⁻¹(ρg″)″` (`E02S/Defs.lean:37` vs `U1Statement.lean:66`). The graph b is `−Ab`.
3. `pairE0 + ε pairE2 + μ(pair0 + ε_I pair2) ≤ totS|α|x + μ(K0OR + ε_I K2OR)`: `Cells.pairings_le_totS`
   (`Cells/TotSMono.lean:994`) **DONE as a pointwise lemma** (V). Its premises at the true state:
   - certificates: `NumEIW` (in endgame), `NumEIT`/`NumSpectral`/`NlPair`/`NumMod` (inside `ModNum`, in endgame),
     **new**: `E02Num` (`NumGard`, `NumE02T`), `ModHairNum2` extras (`NumNl0`, `NumModE0`, `NumModFF`, `F3Reg`);
   - `EIReg`, `E02Tip`: from the regular extension w̄ (`TipChartExt`, `hreg_BmodM`) plus congruence lemmas
     (`ModM/TipCongr.lean`; pairings/norms/K-terms see `w` on [0,60] only, up to endpoints of measure zero) — D;
   - `Constraints`: c_j = 0 along the path (§49) — DONE (D). `ModEq`: d/dτ c_j = 0 + `w_eq` — MISSING, small (D);
   - `ModBounds`: `ModM.modBounds_holds` from `ModHyp`, which needs `EBox` and `JetBox16` — **BLOCKED by defect (i)**;
   - `EIBox`, `E0Box`, `E2Box`, `H8Box`, `JetBox16` from B1(c): no lemma "B1cBox ⇒ EIBox …" (digest:1932, V by
     grep). `E2Box`/`E0Box`/`EIBox` follow from the current rows. `JetBox16` and `EBox` on [8,10.25], and `H8Box` on
     (x_χ₁, 34.25], do **not** (V, §3);
   - `BeBox` (`|w′| ≤ 0.0153`, `|y w″| ≤ 0.6` on [34.25,60]): the `w″` part is from `MemB2.s1` (`wD2` vs
     `iteratedDeriv`). The `w′` part needs the chart identity at level 1 on the core (B2′.s0 is in ray variables
     `v_A, d`). There is no producer for general τ: `Glue/TipRayCompare.lean` does τ₁ only (V by grep).
4. `μ(K0OR + ε_I K2OR) ≤ μ(FLUX0 + ε_I FLUX2) − s + φ`: `Flux2.flux2_I3p_holds`. **BLOCKED** (`NumFlux2`) (V).
5. `T.F0 = (1−10⁻¹²)·μ(FLUX0+ε_I FLUX2)` (`Cells/Table.lean:97`) is *below* μ(FLUX0+ε_I FLUX2). Use
   `s′ = s − 1.32e-33`; this is fine because `Sp = 1.055e-28 ≪ s = 1.039e-21`. Pure arithmetic (V numbers).
6. Integrate: `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le` (the bound holds at every τ, not a.e.) (D).

## 2. The paper's argument for the missing parts

- **E0/E2 identities** (`E0_LEMMA_v4c_v44.tex:33,115`, `U1_regularity_v44.tex:169`): ½(A²)′ = ⟨w̃, ∂τw̃⟩_ρ,
  ½(B²)′ = ⟨∂τw̃, D_ρw̃⟩_ρ. This is unformalised, not a gap. Small.
- **Flux data, Lemma `F:lem:data`** (`flux2_lemma_v44.tex:71–87`). Under S(A)'s bootstrap hypotheses at
  β_A = 2 (= member B2′) and (BΦ) (= member F1):
  - (a) pointwise `N_l ≤ N̄_l` for l ≤ 2;
  - (b) windows `∫M₃² ≤ m₃c + m₃s T`, `∫M₄² ≤ m₄c + m₄s T`;
  - (c) `s₂² ≤ ⅓M₂² + 2M₂M₃` (Agmon).

  Ingredients: the chart identity `D^k g = z^A_k∘Y − D^k d − χ_k` on the shell [57,60] for k ≤ 4 (k = 4 via
  `F:lem:chart4`, with certified Ā₄, B̄₄ᵢ, B̄₄₂₂), Minkowski in L²(S×I), and Cauchy–Schwarz with fixed weights θᵢ.
  This is a **genuine unformalised analytic block, not a mathematical gap.** It is a trajectory fact, so by
  GAPS rule 1 it cannot be a certificate; `NumFlux2` currently files it as one.
  The S(A) conversion machinery exists in part: `SAD1/ConvCore.lean` `chart_split` and `SAD1/ConvStatement2.lean`
  (general shift). Its chart-identity premise is part of `SAHypT` (Lemma U input P-e). **Overlap:** the same
  chart identity on the core/shell is needed by Lemma U's P-e, but M7–M19 *consume* P-e and do not produce it.
- **`ModEq`/`ModHyp` at the true state:** (P2′) keeps the constraints, and differentiating them gives `ModEq`. This
  is shared with Lemma U input P-d (`modAB_input`/`alphaMod_input` evaluate the same closure-form bounds).
  Building T4 below discharges the state part of P-d; P-d then still needs the fixed-number sup `ā = 2.14039e-7`.
- **[8,10.25] jet box:** the paper (`bootstrap_v44.tex:37`) does not list it in B1(c) either. Its order table row
  GS-2 says the box comes from B1(b). Remark (3) at `:108` and the "Open" step say (F:eq:star) needs only BF, B2′
  and B1(c). So the paper has the same soft spot. The Lean E02 tables (`etaE2`, radius 10⁻³ on (8,16.25]) make
  it a hard requirement.

## 3. Sanity / vacuity check

| Statement | Verdict |
|---|---|
| `Cells.TrajObligation` | **suspicious (V):** not provable non-circularly as stated. Its antecedent `MemOthers` omits B1(a,b), but the only compiled route to the energy inequality needs `JetBox16`/`EBox` on [8,10.25] (`E02S/Hyp.lean:34`, `ModM/Statement.lean:114`, consumed by `pairings_le_totS` and `ModHyp`). `B1cBox` (`BSMembers.lean:181`) has `tip` [0,8] ≤ 1e-4 and `ir` [10.25,16.25] ≤ 1e-3, and only `w34` (0.02) on [8,10.25]. The tree gets those rows from B1(b) (`EndgameCanon.jet812_of_peak`, `TipBoxLam.tipBox_of_Lam`). Same for `H8Box`: it asks `\|w″\| ≤ 0.02` on [31.25, 34.25], but `ValidityBox.strip` ends at x_χ₁ = 32 − σ_tip ∈ [34.249, 34.25] (V). The conclusion is true for the real solution, so this is a provability defect, not falsity. **Fix (needs lead approval, baseline change):** add two gap rows to `B1cBox`: `jet810 : ∀ x ∈ [8,10.25], \|w\| ≤ 1e-3 ∧ \|wD1 w\| ≤ 1e-3`, and `h8tail : ∀ x ∈ [x_χ₁, 34.25], \|wD2 w\| ≤ 0.02`, or shrink `H8Box` to [31.25, x_χ₁] and re-check NlCore region 6. Improvement comes from B1(b) via `jet812_of_peak` (2e-4 ≤ 0.79·1e-3); the τ₁ value from `TipBoxNum` (JetBox16 regions); continuity as the other tip rows. |
| `Flux2.NumFlux2` (input of the flux fields) | **unsatisfiable (V by reading + counterexample):** `win_N3` is quantified over every `τ₁ τ' α a b w` with `Flux2Standing` (boxes on w, w′ plus continuity). Take w(τ) ≡ w₀ with small w₀, w₀′ and large w₀‴ on [57,60]: then ∫N₃² grows like N₃²(τ−σ) > n3c + n3s(τ−σ). The same holds for `win_N4`, `win_s2`. `k0_le` is probably false the same way (K0OR involves N₀..N₂, bounded in the paper by S(A), not by the boxes) — not checked. `k2_le` is a structural inequality, plausible. **Fix:** restate as trajectory hypotheses with a producer (T6). |
| `LemmaU.launch_statement` | **looks sound** (V read). Range ρ ∈ [56, 253]λ₁; the energy support [ln 28, ln 379.5] lies inside the chart domain [14, Ymax(τ₁) = 700]; the premises are τ₁-only. Note: `K.Bh = K₀.Bh` is free in `endgame_handOff'`. The final theorem must instantiate `K₀` with the certified B̂, Ê, C0, C1, or (K2) is unprovable. |
| `improve_statement` | **looks sound** (V read, `BootstrapInst.lean:306`). It holds on all of [τ₁,σ] including τ₁ (hand-off margins: F2 2.06e-7 ≤ 2.141e-7). Scope note: it also contains non-Lemma-U parts. `.b1c ≤ 0.79` comes from B1(b) via Sobolev (`tipBox_of_Lam` covers [0,34.25]; [34.25,60] rows need the B2′/chart route). `.f2 ≤ 2.141e-7` needs the D1 `mod_sups` fixed-number sup. Neither is in M7–M19 (D: +1–2k). |
| `late_open_statement` | **looks sound** (V read, `:355`). It has `τ₁ ≤ σ < ρ`, `MemReg` on [τ₁,ρ], and the conclusion is eventual on 𝓝[≥]σ. Late centres launched in (σ, τ] need launch (b) (in M16). Not checked deeper. |

## 4. Plan for (a): light modules (no `CWFlow.Curve.*` / `HairclipGlue.*` imports)

New files under `lean/CWFlow/Hairclip/Traj/`. Order: T0 first (decision), then T1–T4 in parallel, T6 alongside, then T5, T7–T10.

| # | Module | Main statement (near-Lean) | Lines |
|---|---|---|---|
| T0 | edit `BSMembers.B1cBox` (+ `qB1c`, `ContTip`, `InitGap`/`TipBoxFar`, `scalar_iff`) | add rows `jet810`, `h8tail` (§3). **Baseline change, lead approval.** | 200–350 edits |
| T1 | `Traj/JoinE02.lean` | `rhsA_eq_pairE0 (h : U1Concl …) (hτ) : rhsA S (wFun …) (tauD …) τ = 2 * pairE0 S D (α τ) (Aa P) (-Ab P) (Aβ P) (w τ)`; same for `rhsB`/`pairE2`; `Drho_eq` | 250 |
| T2 | `Traj/StateBoxes.lean` | `stateBoxes_of_mem : MemB1c' S D B τ → MemB2 … → EqOn w̄ (B.w D τ) (Icc (-XS) XS) → EIBox S α w̄ ∧ E0Box α w̄ ∧ E2Box α w̄ ∧ H8Box α w̄ ∧ JetBox16 w̄ ∧ EBox S α w̄ ∧ CoreBoxes S α w̄` + congruence of `normsOf`, `pair*`, `K0OR/K2OR` | 300 |
| T3 | `Traj/BeBox.lean` | `beBox_of_B2 : MemB2 D B K τ → MemReg … τ → … → BeBox eiC w̄` (level-1 chart identity on [34.25,60]; reuse `SAD1.ConvCore.chart_split`, `TipRayCompare` pattern; core sups as cert `def CoreChartNum : Prop`) | 350–500 |
| T4 | `Traj/ModState.lean` | `modEq_of_sol` (c_j ≡ 0 ∧ `w_eq` ⇒ `ModEq`); `modHyp2_state : … → ModHyp2 S D modC eiC e02C B Bf α a b β w̄`; ⇒ `ModBounds`, `ModBoundsR2` at the true state (shared with Lemma U P-d) | 250–350 |
| T5 | `Traj/EnergyRate.lean` | `lamRate_le : HasDerivWithinAt Λ L′ (Icc τ₁ σ) τ ∧ L′ ≤ 2 * (totS \|α τ\| (x τ) + μ * (K0OR … + ε_I * K2OR …))` | 200 |
| T6a–e | `Traj/FluxData{Pt,Chart4,Win,Agmon,K0}.lean` | `fluxData_bsCanon : (∀ τ ∈ Icc τ₁ σ, MemOthers …) → FluxTraj S D FC τ₁ σ (B.w D)` where `def FluxTraj` = the trajectory form of `NumFlux2` (pointwise N̄, windows N₃², N₄², s₂², `K0OR ≤ K0bar`, `K2OR` split) for *this* `w`; new cert `def FluxShellNum : Prop` (Ā₄, B̄₄ᵢ, B̄₄₂₂, χ_k core sups, N̄, M̄, m3c…, W(57), ω_W, θᵢ) — fixed numbers only | 1500–3000 |
| T7 | `Traj/Flux2Traj.lean` | `flux2_I3p_traj (hF : FluxTraj …) (hA : Flux2Arith FC) (hs : Flux2Standing …) : EIS.I3p …` (copy of `flux2_I3p_holds` with `FluxTraj` in place of `NumFlux2`); mark `NumFlux2` deprecated | 150 |
| T8 | `Traj/AlphaODE.lean` | `alphaODE_bsCanon : ∀ τ ∈ Ico τ₁ σ, α τ ≠ 0 → ∃ d, HasDerivWithinAt (\|α ·\|) d (Ici τ) τ ∧ d ≤ -lamtAbs*\|α τ\| + AEq.ac.beta \|α τ\| (Λ τ)` | 150 |
| T9 | `Traj/TrajCont.lean` | `normsOf_contOn` (A,B,D4,V0,V2,V4 along [τ₁,σ]); `totS_continuousOn_nonneg`; ⇒ `Λ_cont`, `al_cont`, `G_int` | 300–450 |
| T10 | `Traj/TrajCanon.lean` | `trajObligation_bsCanon : … → Cells.TrajObligation S D.toSlowData γ θtip (bsCanon …) K₀ (toWithTop τm) A15.table Cells.totS` (F0 slack s′ = s − 1.32e-33, the case σ = τ₁, FTC, init from `HandOffWith`); then `Glue/EndgameCanon3.lean` drops the `TrajObligation` antecedent | 300 + 100 |

**Total (a): ≈ 4.0–6.5k lines, 15–19 files.** New fixed-number premises (plain `def … : Prop`, add to the GAPS open-certificate list):
`E02Num` parts `NumGard`/`NumE02T`, `ModHairNum2` extras (`NumNl0`, `NumModE0`, `NumModFF`, `F3Reg` [hand]),
`FluxShellNum`, `CoreChartNum`, `CellsCert Cells.totS A15.table` (Cert3, branch-and-bound). No new `structure …Hyp`.
`FluxTraj` is a `def` with named producer T6.

## 5. Everything else open before `HairclipMain.lean`

| Item | Status | Size guess |
|---|---|---|
| Lemma U (b)–(d): `launch`, `improve`, `late_open` | scoped, M7–M19 (+M6 done, M20–22) | 22–28k (SCOPE_LEMMA_U) |
| non-Lemma-U parts of `improve` (`.b1c` on [34.25,60], `.f2` via D1 `mod_sups`) | not scoped (D) | 1–2k + 1 cert |
| G4 `TrajObligation` (this file) | plan §4 | 4–6.5k |
| Fixed-number verifiers, existing premises: `ArmEndS`, `ArmRampS`, `ArmCoreS`, `GS2Sups` (one S₁-ODE arb pipeline), `GS2Cells` (reuse `GS_boot_v4c`), `NumEIW`, `ModNum` (spectral/Gram/NlPair), `DProfFacts`, `hK6`, `Num.TipS`, `SigmaTipBox`, `P₁.lam ≤ 6.75e-5` | none wired into `certificates/verify_all.py` for these (GAPS end list; V) | 1.5–3k Python |
| `LbarPeak T` | derivable in Lean (`tableCheck` + `decide +kernel`) | ~100 Lean |
| `NumU` (M10) | `cert5_lemmaU` exists, 44 UNVERIFIED rows, not wired; (K2) slack 1.0000677 (GAPS; D) | large (part of Lemma U) |
| New from (a): `E02Num`, `ModHairNum2` extras, `FluxShellNum`, `CoreChartNum`, `CellsCert` | `certificates/cert3_tables` exists; coverage not checked | 0.5–1.5k Python |
| `K₀` instantiation (Ê, B̂, C0, C1 literals) + `T = A15.table`, `totS = Cells.totS` | trivial defs | ~80 |
| `HandOffWith` from Cert4 + `C1Main` | **no Lean producer (V by grep).** Its fields are trajectory facts at t₁ (H1–H6, chart data), so by GAPS rule 1 they need a step-4 theorem (P2/Galerkin enclosure ⇒ solution bounds at t₁), not a certificate | large, unscoped |
| Heavy-side lift | `HairclipGlue/FlowIend.endgameConclusion_of_L`, `flowIend_of_gamma0` BUILT (V by grep). Left: heavy `HairclipMain.lean` composing `endgame_handOff'` (→ `EndgameCanon3`) with them | 150–300 |
| Housekeeping | `All`, `All2`–`All6`, `Sonnet.EndgameNumbers` stale (recompile only); drop unused `energy_bsCanon` premises | — |

**Grand total still to write (D):** ≈ 30–40k Lean lines (Lemma U ≈ 22–28k, G4 ≈ 4–6.5k, rest ≈ 2–4k) plus
2–5k lines of Python verifiers, *excluding* the step-4 `HandOffWith` theorem, which is unscoped and may be large.

## 6. Not verified

- Whether `NumFlux2.k0_le` is satisfiable (depends on how `K0bar` was certified); whether `E02Num`/`ModHairNum2`
  have verifiers in `certificates/`.
- Exact congruence coverage of `ModM/TipCongr.lean` for `pairE0/pairE2/K0OR/K2OR` (assumed small).
- That `U1Concl` for `bsCanon` on [τ₁,σ] is obtainable exactly as in `ContTip.lean` (read only its use site).
- Whether `totS` (TotS.lean) is continuous without case splits (`max`/division) — T9 risk.
- Whether the paper intends a [8,10.25] jet row inside B1(c)'s "(E2)" box. The text lists only [0,8] and
  [10.25,16.25].
