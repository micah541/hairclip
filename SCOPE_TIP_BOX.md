# SCOPE_TIP_BOX.md — tip-chart block of `bootstrapHyp_bsCanon` (`hB1c`, `hs1`, `hF2` + `det m(P₁)`, `hGS2`)

Read-only scoping, 2026-12-07. No Lean built or edited. Lean paths are relative to `lean/CWFlow/Hairclip/`, TeX paths
`v44/` are relative to `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`, verifier paths relative to `s1spec/step3nl_v4c/`.
Target signature: `Glue/BootstrapCanon.lean:82` (`hB1c` at :105, then `hF2`, `hs1`, `hGS2`).

## 0. Verdict in one paragraph

All four items can be proved with existing machinery plus **three new fixed-number facts** (`ArmCoreS`, `GS2Cells`,
`LbarPeak`) and **one repair of an existing ModM interface** (needed only for `det m(P₁) ≠ 0`). The Λ-Sobolev part
(sups on `x ∈ [0, 34.25]`) is already formalised (`EI.derivedSups_statement_proof`, `E02S.regSups`,
`EI.interp_statement_proof`). With `Λ(τ₁) ≤ 2.5·10⁻¹⁵` the crude bound (each norm bounded separately, not the
verifier's circle sup) clears every box on `[0, 34.25]`, the tightest by 3 % (see §3). The C²/C³ regularity of the tip
chart is **not a gap**. `U1P.local_GSo` (`U1P/Graph.lean:43`) already gives `C^∞` on an open set containing
`[−60, 60]`, from IFT and symmetry. The open work is:

- **A chart-comparison step on `x ∈ [34.25, 60]`.** The tip chart there must be matched to the ray chart, as in
  Lemma C:lem:id. `Λ` does not control `w′` there: `ζ` vanishes on `[57, 60]` and `K_W` only covers `[16.25, 34.25]`.
  This step gives `d1` and `w60` of B1(c), and `hs1`.
- **A cell certificate for GS-2.**
- **The `EIReg`-of-`wAt` defect** (§2.3).

Estimate: ≈ 4.2k Lean lines (range 3–6k) in 11 modules, plus 2 Python verifiers.

## 1. The four items

### 1.1 `hB1c : MemB1c S D (bsCanon …) τ₁`

**Lean statement.** `BSMembers.lean:181–192` defines it as `B1cBox S α w` with `α = P₁.alpha` (`HandOffId.alpha_eq`)
and `w = wOf D α u`, where `u` is the hand-off tip chart (`bsCanon` splices the hand-off charts in at `τ₁`,
`Glue/ChartReg.lean:198`). Its fields:

| field | content |
|---|---|
| `alpha` | `\|α\| ≤ 2.5e-4` |
| `ir` | `[10.25, 16.25]`: `\|w\|, \|wD1 w\| ≤ 1e-3` |
| `d1` | `[16.25, 60]`: `\|wD1\| ≤ 0.02` |
| `w34` | `[0, 34.25]`: `\|w\| ≤ 0.02` |
| `w60` | `[34.25, 60]`: `\|w\| ≤ ½` |
| `tip` | `[0, 8]`: `\|w\|, \|w′\| ≤ 1e-4` |
| `d2a` | `[16.25, 31.25]`: `≤ 0.01`, `\|α\| ≤ 1e-3` |
| `valid` | `ValidityBox`: `A², W₁² ≤ 1e-6`; strip `[xχ0, xχ1]`: `\|w\|, \|w′\|, \|w″\| ≤ 0.02` |

`wD1` and `wD2` are derivatives within `Icc (−60) 60`, so they depend only on the values of `w` on `[−60, 60]`.

**How the paper proves it.**
- `bootstrap_v44.tex:92` ("Nonempty"): "B1(c) by the first cell's box assertion".
- `verifier/closure.py:83–101` `box_assert`, with `sramp_sup` (:34–49) and `farsup` (:51–80). These bound the sups
  for all shapes with `Lyap ≤ Ly_hi` (circle sup), using `K_ρ`, `K12`, `KR16`, `PHX`, `KW`, `PSI1W`, `C1W` and
  `PHI34` from `verifier/constants.py:13–21, 100–102`.
- **Hidden input.** On `[34.25, 60]` the rows `Bc_w1_far_S0V` and `Bd_w_34_60` use `S0V` (closure.py:88–90). `S0V`
  is the B2′ input `S^V_0` (`v44/ei_lemma_v4c_v44.tex:51–53`), not a Λ quantity. So B1(c) at `τ₁` silently depends
  on B2′ at `τ₁`, i.e. on the hand-off ray data through the chart lemma `v44/chart_lemma_body_v44.tex:25–43`
  (C:lem:id) and its core consequence at :44 ff. (iv): `sup|w′| ≤ S^v_0 + sup|d| + sup|χ^add_0| + …`.

**Already in Lean (reusable).**

| need | Lean source |
|---|---|
| Sobolev sup formulas `supsV` (`sset0/1/2`, `sI1V`, `sI2V`, `S0sV`, `Sall34`) | `EIS/DerivedSups.lean:38–64` |
| meaning of the formulas (`SupHyp`), for any `w` with `EIReg D B w`, `NumEIW S C` and `SigmaTipBox` | `EI.derivedSups_statement_proof` (`EI/SupsDerived.lean:138`) |
| `W₁ ≤ √(A(B+c₁A))`, `V₁ ≤ √(V₀(V₂+C1W V₀))` | `EI.interp_statement_proof` (`EI/SupsInterp.lean:105`) |
| region sups on `[0,1] … [8,12], [12,16.25]` | `E02S.regSups` (`E02S/ProofsSups.lean:19`); `ssetSup`, `Kreg` (`E02S/Defs.lean:96–131`) |
| monotonicity in the norms | `Cells/TotSMono.lean` (`sqrt_k_quad_mono`, `sqrt_quad_mono`) |
| `A² ≤ Λ`, `εB² ≤ Λ` | `DefsEnergy.lean:215–224` |
| `B ≤ B̄` | `ModM.B_le_of_Lam` (`ModM/ContSetM.lean:103`) |
| `Λ(τ₁) ≤ 2.5e-15` | `HandOffWith.h1_Lam'` (`HandOff.lean:197`) |
| `α` parts | `b1c_alpha_τ₁_of_handOff` (`Glue/HandOffInst.lean:223`) |
| smooth tip chart near `[−60, 60]`, equal to `gsU` there | `U1P.local_GSo` (`U1P/Graph.lean:43`) |
| `gsU` even | `U1P.gsU_even` (`:126`) |
| hand-off `u = gsU` on `[−60, 60]` | `gsU_eq_of_handOff` (`Glue/HandOffInst.lean:78`) |
| slow-data part of `EIReg` | `U1P.eiReg_of_U1ConclX` (`U1P/U1Main.lean:117`) |
| ray side at `τ₁` | `sup_v_core_τ₁`, `sup_sv_τ₁` (`Glue/InitGapInst.lean:199`), `sup_v_τ₁`, `smooth_input_τ₁_of_handOff` (`Glue/ChartReg.lean:306, 366`), `DProfFacts` (`SA/Hyp.lean:40`; `dC0 = 4.22e-5`, `dC1 = 8.56e-5`, `SA/Consts.lean:276–280`) |
| tip↔ray vector algebra and link/IVT pattern | `rayY_Psi` (`Glue/RegOpenField.lean:91`), `ray_chartvec` (:463), `ramp_slope_curve` (:479) |
| core-chart conversion `(x+σtip)\|wD2\| ≤ S1core + dCore 1 + chiC1`, given `CoreChartT` | `SA.D1.SA_coreChartT_holds` (`SAD1/CoreChartProof.lean:49`); not usable as is, because `CoreChartT` needs the certified 1e-17-level chart constants, which nobody produces |

**Missing.**
1. A smooth global extension `ū` of the hand-off chart (symmetric bump × `local_GSo`'s 𝒰). It is needed because
   `EIReg.w4` asks for `C⁴` on `Ioo (−1) 61` (`EIS/Hyp.lean:34`), but `u` is unconstrained outside `[−60, 60]`.
2. Congruence lemmas: `Lam`, `normsOf`, `wD1`/`wD2`, `Constraints` and `ModEq` are unchanged when `w` is replaced by a
   function equal to it on `[−60, 60]`.
3. The box arithmetic at `s = 5e-8`, including a bound `KR16 ≤ 3.03e4`; no such lemma exists (`KR16 = exp φ(16.25)`,
   `EIS/Defs.lean:51`).
4. The `[34.25, 60]` rows (`d1` there, `w60`) by a tip↔ray chart comparison at `τ₁` (see 1.2). The rows on
   `[16.25, 34.25]` come from `sI1V`.

### 1.2 `hs1 : ∀ x ∈ [34.25, 60], yOf x * |wD2 (B.w D τ₁) x| ≤ 0.6`

**Paper.** This is the B2′ member `S^V_1` (`bootstrap_v44.tex:39`), "certified by Lemma S(A)" (`ei_lemma:53`). At `τ₁`
it comes from (K6)/(H2)/(H2f) (`lemmaU_v44.tex:460`, "B2′ … by (K6)") through the core chart:
C:lem:bd(iv), `chart_lemma_body:51`: `sup|σw″| ≤ S^v_1 + sup|Dd| + sup|χ^add_1| + …`.

**Lean route, no `CoreChartT`.** At a matched point `Y = rayY(Ψ(x, u(x)))` and `y = x − yShift`:
1. `ray_chartvec` gives `u′ = (1−ku)(f(Y)·rayY T − rayH T)/(rayY T + f(Y)·rayH T)`, with `T = S.T x`.
2. Differentiate once (`h` is `C^∞` on `(14, 700)` by `smooth_input_τ₁_of_handOff`, `u` by `local_GSo`). This gives
   `y|u″| ≤ |Y f_y(Y)|·(1+ε) + O(|k|, |k′|, |rayH T|)`.
3. Bounds at `τ₁`: `|Y f_y| ≤ |∂_s v| + p|U| ≤ 0.07 + 0.0128` (`sup_sv_τ₁`, `abs_Uprof_le_lin`). Also
   `y|αψ̂₃″ + α²ĥ₂″| ≤ |Dd| + p|U| ≤ 8.6e-5 + 0.0128`, from `dProf` (`Defs2Far.lean:71`) and `DProfFacts.core`, so no
   new D-fact is needed.
4. Total `≈ 0.11 ≤ 0.6`, a large margin. The same matched-point identity at level 0 gives
   `|w′| ≤ |v_A(Y)| + |U(Y)−U(y)| + |d(y)| + O(|k u| + |rayH T|) ≈ 1.05e-3 ≤ 0.02` (the B1(c) `d1` row on `[34.25, 60]`).
   It also gives `w60`: `|w(x)| ≤ |w(34.25)| + 25.75·sup|w′| ≤ 6.1e-4 + 0.027`.
5. **Locating the matched point.** For `x ≥ 34.25`, show `θ(x) ∈ ϑ([14, 700])` from `IsCharts.link`, `.dir` and
   injectivity, as in `ramp_slope_curve`. The link abscissa `x₀ < 34.25` follows from the `[0, 34.25]` boxes (`|u|`
   small) and `ArmRampS`.

**Needs a new S-only fact `ArmCoreS`** (§3).

### 1.3 `hF2 : MemF2 (bsCanon …) τ₁` (`|a|, |b| ≤ 1e-6`), and `det m(P₁) ≠ 0`

**Paper.** `bootstrap_v44.tex:92`: "`|(a,b)(τ₁)| ≤ ā` by the modulation lemma at the hand-off state (the verifier's
first-cell value)". `verifier/mod_sups.py:20–24` computes
`|(a,b)| ≤ (CAB0+MAB|α|)A + QAB·Q + PHIAB·Fn(α) + STRIP_AB`. The output
`runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json` has `sup_ab = 2.14039e-7` (pinned as `abar`,
`SA/Consts.lean:167`).

**Lean.** `B.a τ₁ = AMod (P τ₁) 0` and `B.b τ₁ = AMod (P τ₁) 1` (`Glue/FrameOfMod.lean:99–100`). The route is
`ModM.modBoundsR2_holds` (`ModM/FromHyp.lean:392`; statement `ModM/Statement.lean:241–247`) applied to a `ModHyp`
for `w̄`:

| `ModHyp` field | source |
|---|---|
| `reg`, `tip` | from 1.1 item 1 |
| `cons` | `H.h1_constr` transported by congruence |
| `modEq` | `ModM.bridgeM_holds` (`ModM/ContSetComplete.lean:359`; its `EIReg` argument is unused) + congruence |
| `valid`, `e0box`, `jet16`, `ebox`, `d1core` | the 1.1 boxes; `jet16` on `[8, 10.25]` via `regSups` region `[8,12]`: `\|w′\| ≤ 1.8e-4` |
| numeric fields | from `ModNum S D B` |

`P τ₁ ∈ OMod` comes from `hsol` at `τ = τ₁` inside `bootstrapHyp_bsCanon`. Arithmetic at hand-off norms:
`(3.708+0.093)·5e-8 + 51.34·(1.67e-5)² + 3.84·Fn(1.5e-4) + 4.23e-10 = 2.06e-7 ≤ 1e-6` (×4.9). `contSetM_modBound`
(`ModM/ContSetM.lean:129`) only reaches the 1e-3 box level `cbarM`; do not use it.

**`det m(P₁) ≠ 0`** (premise of `mem_OMod_of_handOff`, `Glue/HandOffInst.lean:107`). This is the premise used to
*produce* `hsol`, so `hsol` cannot be used for it. The route is `subM_point` (`ModM/ContSetComplete.lean:502`,
**private**) at `P₁ ∈ BmodM`:
- `BmodSet` (GS, `ValidityBox`, `Λ ≤ Λ̄`): from 1.1 and `h1_Lam'`;
- `t₁ ∈ I`, `λ₁ > 0`;
- `cMod = 0`: `cMod_handOff` (:88);
- `CoreBoxes`: from 1.1.

**But `subM_point` demands `EIReg D B (wAt S D γ θtip P₁)`** — see §2.3.

### 1.4 `hGS2 : RegOpenGS2 …` (`Glue/RegOpenField.lean:452`)

For every `σ ≥ τ₁` with `BS σ`: `GSWith S Γ_σ θ₀ XS 5.40e-4 0.0410`.

**Paper.** GS-2 (`v44/GS_lemma_v44.tex:81–101`, the cellwise remark at :102–105) is proved by
`fix15_review/c/GS_boot_v4c.py` → `GS_boot_v4c.json`:

| region | `sup_ku` | `sup_up` |
|---|---|---|
| `[0, 8]` | 5.390e-4 (binding) | — |
| `[34.25, 60]` | — | 0.040935 (binding) |
| `[8, 10.25]` | — | `W1_on_8_10` = 1.414e-3 |

Method: per cell of width 1/64, `|ku| ≤ K_cell(A|ψ̂₃| + A²|ĥ₂| + W0)` and `|u′| ≤ A|ψ̂₃′| + A²|ĥ₂′| + W1`, with
`A = 2.5e-4` and `W0`/`W1` the B1(c) boxes of the region. On `[8, 10.25]` there is no box, and the bound is the Λ step
of `GS_lemma:98`.

**Lean.**
- Witness: the member chart (`MemGS`, `BSMembers.lean:142`).
- `derivWithin u = wD1 w + (αψ̂₃ + α²ĥ₂)′`.
- Boxes: `MemB1c σ`.
- `[8, 10.25]`: `MemB1b σ` + `LbarPeak` + `EIReg` of the slice at σ (`U1_along_maximal`, `U1P/Glue.lean:54`, then
  `eiReg_of_U1ConclX` and `U1Concl.u_chart`) + `regSups` region `[8,12]` (K812 = 992.4) gives `|w′| ≤ 1.8e-4` at
  `√Λ ≤ 5.3085e-8`. No FTC lemma is needed.
- `x < 0`: `U1Concl.u_even` / `gsU_even`, and evenness of `S.k`.
- Then the cell table `GS2Cells`.

**Same computation as the τ₁ boxes? No.**
- The τ₁ boxes are Λ ⇒ Sobolev ⇒ boxes (closure.py), plus the chart comparison.
- GS-2 is boxes ⇒ cellwise `u` (GS_boot). It consumes the B1(c) member at σ (`alpha`, `tip`, `ir`, `d1`, `w34`,
  `w60`) and B1(b) only on `[8, 10.25]`. It does not consume B2′, G or the hand-off.
- GS-2 at `τ₁` is the special case `σ = τ₁` (`BS τ₁` contains `MemB1c τ₁`).

**Constants are load-bearing.** Weakening `5.40e-4 / 0.0410` to region-sup-provable values breaks `M1.tipArc_hairclip`
(`M1Tip.lean:49–62`). It needs `c₂ ≲ 0.0415` (length factor 1.00138; radius 13.2 margin 0.03) and `c₁ ≲ 7e-4`.
Region sups fail on `[0, 8]`: `1.54·0.0057 > 5.4e-4`. So a cell table is required at least on `[0, 8]`. On
`[34.25, 60]` a single region sup `|ψ̂₃′| ≤ 83.9` suffices for `u′`.

## 2. Hand-off consumption, strength, and genuine gaps

### 2.1 Fields consumed (`HandOffWith`, `HandOff.lean:163–179`)

| item | consumes |
|---|---|
| `hB1c` [0, 34.25] | `h1_Lam` (via `h1_Lam'`), `h1_alpha`, `charts.tip`/`tip0`, `gs_ku`/`gs_du` (only to get GS° ⇒ `OGS` for `local_GSo`), `lam_pos`; flow `IsCDF`, `SymAbout`, `t₁ ∈ I` |
| `hB1c` [34.25, 60] and `hs1` | `charts` (ray chart, `link`, `dir`); `h2` (`j = 0`: `\|f−U\| ≤ 1e-3` on [14,60]); `h2`+`h2f` (`j = 1, 2`: `sup\|∂_s v\| ≤ 0.07`); `h1_alpha`; `hDP` |
| `hF2` | `h1_Lam`, `h1_alpha`, `h1_constr`; the 1.1 boxes; `P τ₁ ∈ OMod` (`hsol`) |
| `det m(P₁)` | the same as `hF2`, minus `hsol`, plus `cMod_handOff` |
| `hGS2` | none (members at σ only) |

Not used: `h3`, `h3_K4`, `h5`, `h6` (beyond flow facts), `far_end`.

### 2.2 Is the formalised hand-off strong enough? Yes, with three comments

- **(a)** `√Λ(τ₁) ≤ 5e-8` (paper 2.29e-8) makes the crude Sobolev arithmetic pass. Margins: IR `w′` 9.36e-4/1e-3
  (6 %), strip `w″` (`sI2V`) 0.0194/0.02 (3 %), `sI1V` 1.44e-3, `S0s` 6.1e-4, tip `w′` 4.1e-5/1e-4, `ab` 2.06e-7/1e-6.
  **At the bootstrap peak 5.3085e-8 the crude strip bound fails (0.0206 > 0.02).** A box module reused for `improve`
  must use the verifier's circle sup (joint constraint `A² + εB² + μV₀² + μεI V₂² ≤ Λ`), not separate maxima.
- **(b)** `HandOffWith` has only GS at `(½, 1)`, not GS-1 `(6.52e-3, 0.0542)`. This is harmless: nothing above needs
  GS-1.
- **(c)** `IsTipChart` is `C¹` only, but regularity is recoverable statically: GS° at `tlx P₁` ⇒ `local_GSo` ⇒ `C^∞` on
  an open `v ⊇ [−60, 60]`. Inside `bootstrapHyp_bsCanon`, `U1_along_maximal` also works. **No U-1 at a single time
  and no new IFT are needed.**

### 2.3 Genuine defect (flag): `EIReg` of `wAt` is unprovable

`ModM.wAt` (`ModM/ContSetM.lean:37`) is `wOf α (gsU …)`, and `gsU` is `Classical.choose` (`U1/Defs.lean:89`),
arbitrary outside `[−60, 60]`. `EIReg.w4` requires `C⁴` on `Ioo (−1) 61` (`EIS/Hyp.lean:34`). Hence the premises
`hreg : EIReg D B (wAt …)` of the following are **undischargeable as stated**:

- `subM_statement` and `contSetM_modBound_statement` (`ModM/ContSetM.lean:90, 98`);
- `contSet_BmodM` and `contSet_BmodM_Iend` (`ModM/ContSetComplete.lean:~855, ~876`);
- `bmodM_cMod_const_of_sol`.

This blocks `det m(P₁) ≠ 0` and, beyond this block, the `modulation_bc` producer of `hsol` (GAPS G5).

**Fix:** restate these premises as `∃ w̄, EIReg D B w̄ ∧ E02Tip w̄ ∧ EqOn w̄ (wAt P) (Icc (−XS) XS)`. Then re-prove,
using the fact that `wtTau`, `msOf` and `cMod` only read `w` on `[0, xχ1] ⊂ (−60, 60)`. The private lemmas
`subM_point`, `mMod_eq_G_add_E` and `wtTau_sub_zero_ii` must be made public or generalised, which means an edit of
`ModM/ContSetComplete.lean` (light module). The alternative, redefining `gsU`, breaks `eq_gsU`-style proofs.

### 2.4 Other mismatches (flag)

- **Paper vs verifier on `[34.25, 60]`.** The paper's "B1(c) by the first cell's box assertion" hides a B2′
  dependency. `farsup`'s docstring claims "`x ≥ 16.25`" for `sI1`, but `K_W` is a bound on `[16.25, 34.25]` only
  (`EIS/NumW.lean:126`), and `v = ζw′ ≠ w′` on `[57, 60]`. `chart_lemma_body:46` repeats the claim ("sup|w′| ≤ sI1 on
  `x ≥ 10.25`"). In Lean, use `sI1V` only on `[16.25, 34.25]` and the chart comparison beyond.
- **`CoreChartT` is never produced.** It is required by `SA_coreChartT_holds`, demands chart constants at the 1e-17
  level, and the same obligation sits inside the `SAHypT` producers of `improve`. Module M5 below gives a crude,
  self-contained version; it does **not** discharge `CoreChartT`.
- **`LbarPeak`** (`T.Lbar τ + T.twoC ≤ 5.3085e-8²` for `τ ≥ τ₁`) is needed for GS-2 on `[8, 10.25]`. No such lemma
  was found in `Cells/`, and `Lbar` is the list recursion `Cells/Defs.lean:241–256`.

## 3. Fixed-number facts

| fact | Lean predicate / `@cert` | external verifier under `certificates/` | action |
|---|---|---|---|
| Sobolev/weight constants `PHX, K12, KREG*, KW, PSI1W, C1W, PHI34, c1` | `EIS.NumEIW S eiC` (`EIS/NumW.lean:27–156`), literals `EIS/Const.lean:99–111` (`@cert constants_v4.json`) | partial: `cert3_tables/verify_tables_and_fixes.py:349` reads `constants_v4.json` (meaning of `NumEIW` not re-audited) | add `NumEIW S eiC` as a (C) premise of `bootstrapHyp_bsCanon` |
| `KR16 = exp φ(16.25) ≤ 3.03e4` | none | n/a (closed arithmetic) | prove in M1 (`rpow` cube trick + `Real.exp` bound) |
| modulation constants `CAB0, CAB0_dlead, MAB, QAB, PHIAB, FN0, FN1, C3`, `stripABR2 = 4.227e-10` | `eiC` (`EIS/Const.lean:76–85`), `modC` (`ModM/Const.lean:2294`) | as above | none |
| ModM state-free hypotheses | `ModM.ModNum S D B` (`ModM/ContSetM.lean:42`) | not found as a dedicated verifier (not re-audited) | add as (C) premise |
| `d` tables `dC0 = 4.22e-5`, `dC1 = 8.56e-5` | `SA.DProfFacts D` (`SA/Hyp.lean:40`), `@cert b0_dprof.json` | none (GAPS §32) | already a premise (`hDP`) |
| `σ_tip` box | `SigmaTipBox S` | existing | none |
| **NEW `ArmCoreS S`**: on `x ∈ [28, 60]`: `\|S.k x\| ≤ 1e-6`, `\|deriv S.k x\| ≤ 1e-6`, `\|S.rayH (S.T x)\| ≤ 1e-6`, `\|S.rayY (S.Γ x) − (x − yShift)\| ≤ 1e-3` (true values ≲ 1e-13 / 3e-20; `chart_lemma_body:46–48`, `hstail.profile_bounds`) | none | none | same pipeline as the planned `ArmEndS`/`ArmRampS` cert (S₁ ODE in arb + tail theorem); merge into one `ArmS` verifier |
| **NEW `GS2Cells S D`**: tables `Kc, P0, H0, P1, H1 : Fin n → ℚ` on aligned cells of `[0, 60]` with `∀ x ∈ cell j`: `\|S.k x\| ≤ Kc j`, `\|D.psi3 x\| ≤ P0 j`, `\|D.h2 x\| ≤ H0 j`, `\|deriv D.psi3 x\| ≤ P1 j`, `\|deriv D.h2 x\| ≤ H1 j`; plus a kernel-checked row inequality (`decide +kernel` on ℚ) with the region boxes `W0, W1` | none | none; source `fix15_review/c/GS_boot_v4c.py` (also `step4/p2/v38/GS_boot_v4c_v38.py`), needs `s1chart2`, `hstail`, `c4fun` | write `certificates/cert6_gs2/verify_gs2_cells.py` exporting the table. Shrink to 1/64 cells on `[0, 8]` only, plus ~10 region rows elsewhere (`[34.25, 60]` `u′` needs `sup\|ψ̂₃′\| ≤ 83.9`) |
| **NEW `LbarPeak T τ₁`**: `∀ τ ≥ τ₁, T.Lbar τ₁ τ + T.twoC ≤ (5.3085e-8)²` | none found | `rate_table_fin13v4c_a0.00015.json` `sqrtL_max` (`@cert`, `SA/Consts.lean:163`) | prove from `Cells.Table` structure if `LbarL` is monotone/explicit; otherwise a `tableCheck` conjunct |
| `S.k` even | check `Shrinker.lean` `sym` (`:48`) | — | likely derivable |

## 4. GS-2 at all bootstrap times

GS-2 at σ follows from members at the same σ only:

| piece | source | estimate |
|---|---|---|
| `alpha` | B1(c) | — |
| `w`, `w′` on `[0, 8]`, `[10.25, 16.25]`, `[16.25, 60]`, `[0, 34.25]`, `[34.25, 60]` | B1(c) `tip`, `ir`, `d1`, `w34`, `w60` | — |
| `w′` on `[8, 10.25]` | B1(b) (Λ ≤ Λ̄) + `LbarPeak` + U-1 regularity at σ | `K_ρ`-Sobolev on `[8, 12]` |
| `x < 0` | evenness | — |
| combination | `GS2Cells` | — |

It is **not** the τ₁ box computation (which goes Λ ⇒ boxes); it is boxes ⇒ `u`. The only shared component is the
`[8, 10.25]` Λ step, which uses the same `regSups` lemma as M4. No hand-off field, B2′ or G is used. Strictness
(`< ½`, `< 1`) is automatic.

## 5. Module plan (smallest risk first)

"No cert" = no new fixed-number certificate is needed.

| # | module (all `Glue/` unless noted) | imports | statement sketch | lines | tier | deps | no cert? |
|---|---|---|---|---|---|---|---|
| M1 | `TipBoxNum` | `EIS.DerivedSups`, `E02S.Defs`, `ModM.Statement` | from `A ≤ 5e-8`, `B ≤ 1.5812e-5`, `V₀ ≤ 1.7678e-7`, `V₂ ≤ 3.2275e-5` and the interpolation bounds: every `supsV`/`ssetSup` entry ≤ its box, and the `modBoundsR2` RHS ≤ 1e-6; `KR16 ≤ 3.03e4` | 300 | SONNET | — | ✔ |
| M2 | `TipChartExt` | `U1P.Graph`, `U1P.U1Main`, `Glue.HandOffInst` | GS°(`tlx P₁`) + flow ⇒ `∃ ū` with `ContDiff ℝ ∞ ū`, even, `EqOn ū u (Icc (−60) 60)`, and `EIReg D (BU1 S) (wOf D α ū) ∧ E02Tip …` (`D : SlowData5`) | 350 | OPUS sig / SONNET | — | ✔ |
| M3 | `TipCongr` | `ModM.FromHyp`, `EIS.Defs` | `EqOn w₁ w₂ (Icc (−60) 60)` ⇒ equal `Lam`, `normsOf`, `wD1`/`wD2` on `Icc`, `Constraints ↔`, `ModEq ↔` | 300 | SONNET | — | ✔ |
| M4 | `TipBoxLam` | M1, M3, `EI.SupsDerived`, `E02S.ProofsSups` | `EIReg w`, `NumEIW`, `SigmaTipBox`, `Lam S w ≤ 2.5e-15` ⇒ all `B1cBox` rows on `[0, 34.25]` + `ValidityBox` + `CoreBoxes` (incl. `[8, 12]`) | 450 | OPUS sig / SONNET | M1–M3 | ✔ (uses existing `NumEIW`) |
| M5 | `TipRayCore` | M2, `Glue.RegOpenField`, `Glue.InitGapInst` | at `τ₁`, `x ∈ [34.25, 60]`: matched `Y ∈ [14, 700]`; `\|wD1 w x\| ≤ 1.1e-3`; `yOf x·\|wD2 w x\| ≤ 0.2` | 900 | OPUS | M2, M4 (to place `x₀`) | ✘ (`ArmCoreS`) |
| M6 | `InitB1cS1` | M4, M5 | `MemB1c S D (bsCanon …) τ₁` and `hs1` | 300 | SONNET | M4, M5 | ✘ (via M5) |
| M7 | `InitF2` | M4, M3, `ModM.ContSetComplete` | `hsol`, `ModNum`, `NumEIW`, H ⇒ `MemF2 (bsCanon …) τ₁` (via `modBoundsR2_holds`, `bridgeM_holds`) | 300 | OPUS sig / SONNET | M1–M4 | ✔ |
| M8 | `ModM/SubMCongr` (+ small edit of `ContSetComplete.lean`: unprivate or generalise `subM_point`) | `ModM.ContSetComplete` | `P ∈ BmodM`, `∃ w̄` congruent and regular ⇒ `P ∈ OMod`; corollary `det m(P₁) ≠ 0` from H + M4; restated `contSet_BmodM_Iend` | 400 | OPUS | M3, M4 | ✔ |
| M9 | `GS2Num` (+ `GS2Data.lean` generated, FLASH) | `DefsEnergy` | `GS2Cells S D` + kernel-checked row arithmetic | 150 + data | SONNET / FLASH | — | ✘ (`GS2Cells`) |
| M10 | `GS2Boot` | M9, M4 (region `[8, 12]`), `U1P.Glue`, `Glue.RegOpenField` | `RegOpenGS2 … (bsCanon …)` from `GS2Cells`, `LbarPeak`, `NumEIW`, flow, `hsol` | 500 | OPUS | M4, M9 | ✘ (`GS2Cells`, `LbarPeak`) |
| M11 | `BootstrapCanon2` | `BootstrapCanon`, M6, M7, M10 | `bootstrapHyp_bsCanon` with `hB1c, hs1, hF2, hGS2` replaced by `ArmCoreS, GS2Cells, LbarPeak, NumEIW, ModNum` | 120 | SONNET | all | — |

- **Total:** ≈ 4.1k Lean lines (range 3–6k), plus Python `cert6_gs2` (~300 lines) and the `ArmCoreS` addition to the
  `ArmS` verifier (~100 lines).
- **Doable with no new certificate:** M1, M2, M3, M4, M7, M8, which covers `hF2` and `det m(P₁)`. `hB1c` and `hs1`
  need `ArmCoreS` (M5); `hGS2` needs `GS2Cells` and `LbarPeak`.

**Main risks.**
1. M5 geometry: the second-derivative identity along `x ↦ Y(x)` and placing the link abscissa. This is the largest
   and least-charted piece.
2. M8: editing private ModM proofs. §2.3 is a real interface defect that also blocks `modulation_bc`'s producer.
3. Crude margins (3 % strip `w″`) are fine at `τ₁` only. Do not reuse M4 at the bootstrap peak without a circle-sup
   version.
4. Kernel cost of `decide +kernel` on a 3840-row ℚ table (shrink cells as proposed).
5. `LbarPeak` may need a new `tableCheck` field.
6. The `KR16` exp/rpow bound.

**Recommended first module: M1 `TipBoxNum`.** It is pure arithmetic, needs no certificate, and pins down every margin
quoted here. Then M2 and M3 in parallel.

## 6. Not verified

- No Lean was built. Statement sketches are untyped proposals.
- Whether `NumEIW S eiC` and `ModNum` are fully certified by `certificates/` (only noted that `cert3` reads
  `constants_v4.json`).
- Whether `eiReg_of_U1ConclX`'s slow-data part (`s5`, `s5b`, `zB`, `even`) can be extracted for a static `ū`
  (`D : SlowData5/6` fields).
- The exact form of `sup_sv_τ₁`'s range use for `[28, 60]`, and that `smooth_input_τ₁_of_handOff` gives `C²` of `h` in
  the form M5 needs.
- `Shrinker` evenness of `k`; monotonicity or explicit form of `Cells.Table.Lbar`; the true values for `ArmCoreS`
  (taken from `chart_lemma_body:46–48`, `GS_lemma:102–105`); the true `sup|ψ̂₃′|` on `[34.25, 60]` (inferred ≈ 83.7
  from `GS_boot` region `u′` = 0.040935).
- The crude margins in §2.2 were computed in float Python, not arb.
- The paper claim that `sI1` covers `x ≥ 16.25` was not checked against `rhs_iv.py`.
