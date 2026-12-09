# LU_SCOPE — discharging `launch`, `improve`, `late_open`, instantiating `NumU`, and the road to `HairclipMain`

Executive scoping, 2026-12-09 (Fable). Read-only: no Lean compiled, no repo file edited, nothing committed.
Repo `/mnt/c/Users/micahw/hairclip` (HEAD 2e66bc2 + untracked W2A/W3A/W3B files), Lean `lean/CWFlow/Hairclip/`.
Tags: **[read]** I read the Lean/Python/TeX source; **[doc]** taken from a report (AUDIT, LU_GATE, RETUNE, W-reports,
SCOPE_LEMMA_U); **[est]** float estimate made here (not certified); **[inf]** my inference, not checked.
`LU:n` = `fix27_texts_v44/lemmaU_v44.tex` line n. Python used: `tools/beta_peak.py` (float, 1 s) and the audit's
`improve_peak.py`.

## 0. Answer first

1. **`launch_statement` is small and independent** (400–700 Lean lines once `NumU` exists). It can be the first
   Lemma U theorem proved and it validates the `NumU` design.
2. **`improve_statement` is three jobs, not one**, and the non-Lemma-U job is bigger than GAPS/AUDIT say:
   - rows `.b1c`, `.f2`: need *joint-sup (ellipse) arithmetic* on `Λ ≤ peak²`; box-form bounds fail [est, read];
   - rows `.b2E`, `.b2core`: `SA_theorem_holdsT` is proved, but its hypothesis `SAHypT` has **three fields with no
     Lean producer and no plan anywhere**: `hjw` (the H-J-W window integrals of `V_m²`), `outer` (Lemma N), and
     `box_seg`/`box_out` beyond zones I/II. **`hjw` needs a new cell certificate** (the verifier's θ/δ-mode
     `unconditional()` run; per-cell `r1_k`, `Φ_k` were never stored). This is the main new finding (§2.4);
   - row `.b3bc`: Prop. U (U-crude) only — U-fine is *not* needed for `improve` (`qB3bc_le_052`).
3. **`late_open_statement`** = (F1) open (small) + B3U(a) open (glue exists; needs U-crude + joint continuity, mostly
   there) + **B4 open**, which carries all the unscoped geometry: U-fine → ray→cylinder (`ray_to_cyl`, to be proved
   with new literals) → `Zone3GeomHyp` (to be *reviewed for truth, restated*, then proved) → strict H6 → openness.
4. **`NumU`**: define `NumUHair` as a generated structure of *meaning fields* (sup/majorant facts about the explicit
   weight) plus *closed arithmetic proved by `norm_num`*; new certified stage `u_export` (arb). Gate first.
5. **Zone III (D5a) is a shared prerequisite** of both S(A) (`SAHypT.outer`, boxes) and Lemma U (`zoneIIIBox_input`,
   `rampNorms_input`). It is geometry (cylinder → ray chart conversion of the B4 data) with no Lean precedent.
6. **Size (honest): 29–48k Lean lines (central ≈ 37k) + 3–5k generated + 4–7k Python**; about 120–220 agent-hours
   at the observed rates including reviews, bounded in wall-clock by the single compile lock. Confidence ±40 %.
   Highest risks: H-J-W fidelity (zero slack, 1e-9 pads), Lemma U level 2 (zero-slack dissipation budget), the
   three geometry blocks (zone-III conversion, ray→cylinder, `Zone3GeomHyp`).
7. **After the three antecedents**: `HairclipMain` is 500–900 lines (one heavy file + one light statement file).
   The step-4 hand-off stays one plainly named hypothesis; C-1 stays a hand link (optionally narrowed with
   `C1.p1_uniqueness`). Five to seven *new* fixed-number premises appear on the way (§6).

## 1. The three antecedents and what each must deliver [read]

`B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend`, `K := Cells.bsConsts Cells.A15.table τ₁ hairK`,
`τmod := toWithTop τm` (`Glue/EndgameCanon4.lean`, `Glue/BootstrapInst.lean:299–360`, `LemmaU/Spec.lean:174`).

| antecedent | statement | members to produce |
|---|---|---|
| `LemmaU.launch_statement NumU B K` | `NumU → 0<λ₁ → smooth_input B τ₁ → (H2) → (H3) → ∀ρ∈[56λ₁, r_χλ₁], ∀j<3, 𝔈^ρ_j(τ₁) ≤ K.Bh j` | Lemma launch (a) + (K2) at `τ₁` |
| `improve_statement S Ds γ θ₀ B K τmod` | `∀σ<τmod, BS σ → ∀i, ∀τ∈[τ₁,σ], bsQ i τ ≤ bsC' K i` | 7 indices: `.b1c ≤ 0.9` (12 box rows), `.f2 ≤ 0.5`, `.b2core ≤ 0.6` (4 rows), `.b2E j ≤ K.Eh j` (j<3), `.b3bc ≤ 0.52` |
| `late_open_statement …` | `∀σ ρ, τ₁≤σ<ρ<τmod → BS σ → (MemReg on [τ₁,ρ]) → ∀ᶠ τ in 𝓝[≥] σ, MemF1 ∧ MemB3Ua ∧ MemB4` | (F1) open, B3U(a) open, B4 open |

Design rules that follow from the consumers (all [read]):
- **R1 (σ = τ₁ must work).** `Traj.trajObligationJ_of_be` uses `improve` at `σ = τ₁` as its base case (R_W1D §3.2).
  `pathChart_bsCanon` needs `τ₁ < σ`. So every one-time lemma is stated *pointwise in τ with a smooth representative
  `ū`* (layer 1 of `TipRay/CanonBS.lean`), with the hand-off representative (`exists_regular_handOff`, M2) at `τ₁`.
- **R2 (no `Be0`, no `TrajObligation` inside `improve`)** — otherwise the BeBox induction becomes circular (R_W1D §3.2
  item 4). Checked against the plan below: none of the units uses `lamRate_le`/`Be0`.
- **R3 (same `K` everywhere)**: all literals at `hairK` (`Glue/HairConsts.lean`), Ê via `EhdispR`, `N2supR`.
- **R4**: `uCrude_statement`/`uFine_statement` stay as written in `Spec.lean` (they are right [read]); only `NumU` is
  instantiated. `LemmaU/Closure.lean` (`LemmaUHyp`, `LemmaWStep2Hyp`) is retired, and `Zone3/Assemble` must stop
  importing it (AUDIT item 8).

## 2. `improve`: the non-Lemma-U part (track A)

Order inside the proof of `improve` at a given `σ` (no circularity [doc: LU:420–434, R_W1D §3.2]):
`BS(σ)` → A1 sharp modulation sups → Z (zone III from B4) → Lemma N → A4 H-J-W → `SAHypT` → `SA_theorem_holdsT`
(a),(b),(c) → rows `.b2E`, `.b2core` → `UInputs` → U-crude → `.b3bc`. Rows `.b1c`, `.f2` come directly from B1(a,b).

### 2.1 What exists [read unless marked]
- `SA.D1.SA_theorem_holdsT : NumD1 → NumD1L2 → SA_theorem_statementT SAlit` (all of (a), (b), (c)-core, (c)-chart).
  **`NumD1.NumD1`, `NumD1L2.NumD1L2` become two new outer premises** of the endgame (certified: `d1_export`,
  `d1_export_L2c`, pinned in manifest v39 [doc]).
- Charts: `TipRay.rampChartC_bsCanon` (= `SAHypT.chart`), `coreChartT_bsCanon`, `rampBox_of_Lam`,
  `rampSups_of_Lam` (premise of `SA_rampBoxT_holds`) — W2A/W3A.
- Slope equation: `Far.slopeEq_input_bsOfMod` on `(ln 28, ln(379.5λ₁/λ))`; the general `slopeEq_input_of_U1dV` is
  written on `regionO τ₁ τ' Y₀ Yt`, so the `(ln 14, ln 700)` form of `SAHypT.slope` is a re-instantiation [inf].
- Smoothness: `sa_smooth_of_modulation` (`SAHypT.smooth`), U-1 bridges for `u_smooth`, `alpha_smooth` (WP-19 [doc]).
- `|α| ≤ α₁`: B1(a) + `abar_A15_le_alpha1` (H-3, proved in `Glue/HairConstsW2.lean`).
- `lam_peak`: B1(b) + `lbarPeak_A15`. `tip`: premise `hTE`. `interp`: `EI.interp_statement_proof`.
- Modulation at general τ: `Traj.modHyp2_wSl`, `modBoundsR2_wSl`, `alphaODE_wSl` (W1B).
- Leaf: `hairK_leaf`, `SA_leaf_holdsR` (strict `<1×` rows only).
- Zone-III slope `|f| ≤ 0.453` on `[253,700]λ₁`: `zone3_slope_late_bsCanon` (nothing for `y f_y`, `v`, norms).

### 2.2 A1 — sharp modulation sups `ā`, `β̄` (rows `.f2`; `SAHypT.ab`, `.alpha_mod`; `modAB_input`, `alphaMod_input`)
Needed: `|a|,|b| ≤ SA.abar = 2.14039e-7`, `|α′ − λ̃α| ≤ SA.betabar = 2.35488e-9` on `[τ₁,σ]`. These literals are baked
into `SAlit` and `NumU`; they cannot be loosened.
- Box-form of the `modBoundsR2` right-hand sides at the peak: `(a,b)` **2.191e-7 > ā**, `β` **2.590e-9 > β̄** [est,
  `improve_peak.py`, `tools/beta_peak.py`]. Joint sup over the ellipse `A² + εB² ≤ peak²` (with
  `W₁ ≤ √(A(B + c₁A))`): `(a,b)` **2.028e-7** (room ×1.055), `β` **1.895e-9** (room ×1.24) [est].
- Unit **A1 `Glue/ModSharp.lean`**: ellipse lemma for the two `modBoundsR2_2` forms (same technique as
  `TipRay/RampSupNum.lean`: AM–GM tangent + exact rational witnesses), then `modAB_sharp_bsCanon`,
  `alphaMod_sharp_bsCanon` (pointwise in τ, representative form, rule R1). **300–600 lines.**
- **Gate GA1** (Python, exact rationals, 1 h): the two ellipse maxima with Lean-shaped witnesses, at `|α| ≤ 1.5e-4`,
  `Λ ≤ (5.3085e-8)²`; also at the hand-off point. Must pass before coding (5.5 % room is an estimate).

### 2.3 A2 — the B1(c) row at ratio 0.9 (`.b1c`, 12 rows of `qB1c`)
| row | route | status |
|---|---|---|
| `|α|/2.5e-4`, `/1e-3`, `/5e-4` | B1(a) + H-3 (`0.6`) | trivial |
| `max(|w|,|w′|) ≤ 1e-3` on `[10.25,16.25]` | **box form fails**: hand-off value 9.5e-4 (`tipNum_regions`), ×1.0617 at the peak = 1.009 [read+est]. Joint sup (`W₁·B` on the ellipse, factor ≈ 0.755) → ≈ 0.76 [est]; verifier max ratio 0.789 [doc] | new ellipse lemmas |
| `[0,8]` rows `≤ 1e-4` | hand-off 4.1e-5 → 4.4e-5 at the peak, box form suffices [est] | generalise `tipNum_*` |
| `|w| ≤ 0.02` on `[0,34.25]`, shape norms `≤ (1e-3)²` | box form suffices [est] | generalise |
| `[16.25,31.25]` `≤ 0.01`; strip `[xChi0,xChi1]` `(w,w′,w″) ≤ 0.02` | `rampBox_of_Lam` (`wR2 = 0.01546` → 0.773) | exists |
| `|w′| ≤ 0.02` on `[16.25,60]` | ramp box on `[16.25,34.25]`; `be0_of_s0` at level 1 on `[34.25,60]`: 0.7656 | exists |
| `|w| ≤ ½` on `[34.25,60]` | `|w(34.25)| + 25.75·(0.0153+1.1e-5)` → 0.79 [est] | small |
- Unit **A2 `Glue/TipBoxPeak*.lean`** (2–3 files): `TipBoxNum`/`TipBoxLam` re-done at the peak norms with ellipse
  sups where needed; conclusion `qB1c ≤ 0.9` pointwise in τ. **900–1600 lines.**
- **Gate GA2** (Python exact, 2 h): all 12 rows, Lean-shaped route, ratio ≤ 0.9, both at the peak and at `τ₁`.

### 2.4 A4 — H-J-W (`SAHypT.hjw`, `hjw_int`) — **new finding, no producer, needs a new certificate**
`SAHypT.hjw`: for `m ∈ {0,1,2,4}` and every window, `∫ VSq(w,m) ≤ Jm m·(1+κ_J) + sm m·T`
(`SAD1/HypT.lean:49–52`). grep: no declaration outside `SA/`, `SAD1/` mentions `hjw`, `Jm`, `kappaJ` [read]. GAPS,
AUDIT, SCOPE_LEMMA_U do not list it.
- Source: `closure.py:211 unconditional()` [read]: with `tot = H + L − N − θ·NEGV`,
  `NEGV = μ MU1 V₀² + (μ/2 + μ ε_I MU2) V₂² + (μ ε_I/2) V₄²`, per march cell a B&B bound `H − (1−δ)N ≤ r1_k s²`
  (θ/δ mode, `L` dropped) and `L − δN ≤ Φ(α)` (`unc.py`), a tail anchor with `r1* ≤ 0`, then
  `X_c = Ly1/2 + Σ_k (r1_k⁺ Lup_k + Φ_k) D_k + L*/2 + Φ(a*)/ρ`, `J_m = X_c/(θ n_m)`; window form and `κ_J` from
  `hjw_rep.py` [read] ((W1) fallback, F0 repair, absolute pad 1e-9).
- The per-cell `r1_k`, `Φ_k` are **not stored** (`hjw_rep.py` header). `Cells.CellsCert` (θ = 0, `totS + F0 ≤ U·Λ`)
  drops the dissipation, so `∫V₄²` cannot be recovered from it [read: `Cells/Statement.lean:40–55`].
- The Lean `Cells.totS` does carry `V4`/`D4` and the `NEG` terms (`TotS.lean:404–410, 622`) [read], so a θ-variant
  can be stated on the same objects.
- Plan:
  - **A4-S (Fable, statement design, 3–5 h)**: split Lean `totS = H + L − NEG` as named sub-terms (they exist inside
    `TotS.lean`; check how separable), define `HJWCert` (per-cell `r1_k`, `Φ_k`, tail `δ_t`, `r1*`, `Φ(a*)`) as a
    fixed-number premise in the style of `CellsCert`, and the Lean statement `hjw_window` in exactly the
    `SAHypT.hjw` form. Decide whether `Φ(α)` (`L − δN ≤ Σ l_k²/(4δ n_k)`, degree-1 forcing) is proved in Lean
    (closed form, preferred) or certified.
  - **GA4 (Python, new certified stage `s1spec/step3nl_v4c_hjw/`, 4–8 h + ≤1 h compute)**: rerun `unconditional()`
    with per-cell logging; assert the reproduced `X_const`, `X_slope`, `J_m`, `s_m`, `κ_J` are ≤ the pinned values
    and the Lean literals `J0..J4`, `s0..s4`, `kappaJ`; evaluate the **Lean-shaped** closed arithmetic in exact
    rationals. Kill criterion: any reproduced value above its Lean literal (the downstream S(A) targets have 1e-9
    pads, so nothing can be re-chosen without redoing `d1_export*`).
  - **A4-P (Opus)**: `Traj/HJW*.lean`: Λ′ ≤ 2 tot with `θ·NEGV` kept (from `lam_deriv_pairings` +
    `pairings_le_totS` — check that the pairing bound keeps `NEG` un-dropped; if `pairings_le_totS_d2a` only
    exports `≤ totS`, the θ-form is free because `NEGV` is part of `totS` as a function of the norms), integration
    per cell, tail, window form, `V₁` by the λ-weighted AM–GM, `κ_J`. **2–3.5k lines.**
  - Independent verifier for `HJWCert` shares the evaluator owed for `CellsCert` (§6).
- Risk: **high for fidelity**, low for mathematics. This is the one place in track A where a chain defect would force
  a chain rerun. Run GA4 first of all gates.

### 2.5 A5/A6 — the rest of `SAHypT`, the S(A) call, rows `.b2E`, `.b2core`
- **A3 `SAProof/LeafR06.lean`** (R_W1D L-1): the four core rows at `≤ 0.6×` (values 0.4712, 0.1729, 0.2621, 0.2420
  [doc]), same witnesses. **150–300 lines.**
- **A5 `Glue/SAHypCanon.lean`** (+1–2 helper files): `SAHypT S D B σ N2supR'` for `bsCanon` from `BS(σ)`:
  `le, smooth, u_smooth, alpha_smooth, alpha_le` (exist), `alpha_mod, ab` (A1), `slope` (re-instantiation on
  `(ln 14, ln 700)`), `box_ramp`, `box_core` (from B2′ `f0,f1,s0` + ramp box + `d`; the `Z1 = 0.52` column needs
  `|D v_A|` on `[14,60]`: from `rampSups_of_Lam`/core `s1` + chart — check [inf]), `box_seg`, `box_out`, `outer`
  (track Z), `hjw_int, hjw` (A4), `sigmaTip`, `lam_peak`, `interp`, `chart` (exists), `dprof`, `tip`.
  **`dprof : DProfFactsC (−σ_tip) D`**: I found no producer from `DProfFacts D` (only the `yShift` iff,
  `SAD1/ChartTrue.lean:92`) [read] → either a short transfer lemma from `ChartNum`/`TipEncl` or **one more outer
  premise** (certified by `d1_export`, true reading). Decide in A5; do not guess. **600–1000 lines.**
- **A6 `Glue/ImproveSA.lean`**: call `SA_theorem_holdsT`; `.b2E j` from (a) + `hairK_leaf`; `.b2core` from
  (c)-core/(c)-chart (`coreSup_of_thmT`, `memB2_s1_of_thmT`, `coreChartT_bsCanon`) + A3; also export
  `saData_input B K σ` for Lemma U and the (F1) window bound for `late_open`. **300–500 lines.**
- **A7 `Glue/ImproveCanon.lean`**: assemble the 7 indices (b3bc via `b3bc_improve_of_uCrude` rewritten on
  `qB3bc_le_052`, no U-fine). **300–500 lines.**

Track A total: **4.6–8k Lean**, 1–2k Python. (AUDIT said 3–6k; the difference is H-J-W.)

## 3. Zone III and the far geometry (track Z)

Shared by S(A) (`outer`, `box_seg`, `box_out`), Lemma U (`zoneIIIBox_input`, `rampNorms_input`) and `late_open` B4.

| unit | content | reuse | size | risk |
|---|---|---|---|---|
| **Z0 `Far/FrameChange*.lean`** | graph over axis `e` ↔ graph over axis `e′` at angle φ: slope, 2nd, 3rd, (4th in L²) derivative transformation with explicit `sec φ` factors; ray chart ↔ cylinder graph of the same arc; `r`-weights | `Gauge.curv_graph/curv_reparam/curv_affine`, `H6/TwoArcs.slope_ratio`, `H6/EndFace.axis_angle_of_slopes`, `Glue/FarCurvRay` | 500–900 | medium |
| **Z1 `Zone3/D5a*.lean`** | cylinder → ray: from `MemB4` (HypA) + `lemmaOArc`/`lemmaO_cone/far` on `|x| ≤ 1`: box Z1 `(0.10032, 0.41974, 0.014291)` on `[253, 379.5]λ₁`; ramp norms `N_k²` (k ≤ 2 sup in τ, k = 3 time-integrated with `dt = λ⁴dτ`); `n^III` on the rest of `[350, 700]` | `Glue/Zone3CoverLate` (coverage, drift, `frame_bounds`), `zone3_slope_late_bsCanon`, `H6/Arc` | 2–4k | **high** (no precedent; `zone3.py:ramp_N` formulas must be matched) |
| **Z2 `Zone3/LemmaN.lean`** | Lemma N (LU:392–399): `sup_τ ∫_{[350,700]} (z^A_k)² ≤ N2supR k` from B3U(a) at `2B̂` (window cover, `w_min`), `n^III`, `δU` | `LemmaU/WindowSob`, `Profile.lemma_dU` | 600–1000 | medium |
| **Z3 `Zone3/Boxes.lean`** | `box_seg` (`[60,350]`: B3U(b,c) where `λy < 253λ₁`, Z1 beyond; `|z₁^A| ≤ 0.61` via Lemma W at `2B̂`: `S₁ = 0.2874`), `box_out` (`[350,700]`) | `B3bcStrict`, `windowSobolev` | 300–600 | low–medium |
| **Z4 `LemmaW/RayToCyl*.lean`** (= M21) | `UFine B BhFine σ` ⟹ `H6.UFineStrip … 0.10151 0.047685 0.054146` with drift slop; replaces `LemmaWStep2Hyp` | Z0, `Zone3.h6GeomDrift_holds` | 1.5–2.5k | medium–high |
| **Z5 `Zone3/Geom*.lean`** | **review, restate, prove** `Zone3GeomHyp` (Lemma O steps 2, 4, 5, 6: overlap witness + frame-change/covering transfer). Present form quantifies over all `dc df` with hard-coded drift `1.6e-5, 8e-5`, unused `I`, `abar`, no horizon premise [read; AUDIT §2.4] | Z0, `H6/EndFace.meet_and_mem_of_handoff_overlap`, `H6/TwoArcs` | 2–4k | **high** (truth of the present statement unchecked by anyone) |
| **Z6 `Glue/B4Open.lean`** | B4 on `[σ, σ+δ)`: strict OBounds at `σ` (`memB4_closure_of_bs` re-based on Z4, Z5, proved `uFine`) + arc extension (`Gauge.arcExtend/arcPersist`) + continuity of the end slice (`arcEndCont_of_flow`) | `Glue/BootstrapLate.memB4_closed`, `LateClosedInst` | 500–900 | medium |

**Gate GZ (Python, 1 day, before Z1/Z4/Z5):** Lean-shaped replay of `zone3.py` — every Z1/N²/n^III/H6 number
recomputed along the route Lean will take (pointwise frame-change inequalities, no shortcuts), with the slack each
consumer can give. Consumer room [doc]: ΔR₂ is 3 % of the level-2 budget, (K2) slack is now 1 %, so `N²` may be
inflated by up to ≈ 20–30 % at level 2; Lemma N has ×2.4; the Z1 box ×1.24; but `h6_strict` is tight
(`0.0708·2.54 = 0.1798 ≤ 0.18`), so Z4's three literals have almost no room. GZ decides the Lean literals.

**Fable review RZ5** of the `Zone3GeomHyp` statement (truth for the real flow, scope of `dc df`, horizon) *before*
any Z5 Lean. If the present structure is false or unprovable, `H6.h6Closure_drift` consumers change — small blast
radius (only `Zone3/Assemble`).

Track Z total: **7.4–13.9k Lean**, 1–1.5k Python.

## 4. Lemma U proper (track U) and `NumU`

### 4.1 `NumU := NumUHair` (design)
Model: `SAD1/NumD1*.lean` + `gen_numd1.py` + `d1_export`. Rule (GAPS rule 1): only statements about fixed numbers and
explicit functions of the weight — nothing about the solution.
- **Meaning fields** (certified by a new arb stage `u_export`): `w_min`; `Γ_m(Θφ)`, `κ̃_φ`, `κ̃_{2,φ}`, `θ(28)`;
  A-coefficient sups on the box 𝓑 (`M0, M1, M0z, M1z, U_max`), on the inner-ramp box and on Z1 (the `F1`-type
  families of NumD1, at Lemma U's boxes); the inner-ramp `rem^η_m` class sups (K-table ingredients, *sup families,
  not 1200 cells*, as in D1); outer `rem^χ_m`, `C_ξ`, `sup e^{−4tℓ₁}` families; launch `c₂`, `c₃` per cell (36),
  `C_A^D`, `q^D`, `Δ^in`; forcing `∫We^{−2σ}`, `c′_j` (or prove `c′_j` in Lean for the power profile — LU marks it
  "[paper] v3.2 Prop. B′"; `step3_proof_v32.tex` has not been read for this, SCOPE_LEMMA_U risk 7).
- **Sweeps as explicit majorants**, not sup-inside-integral: for each `y_c` cell a step function `m̄` on a grid plus
  the analytic tail `W ≤ e^{4(σ+a_W)}`, with fields `∀x, ∀y∈[28,56], profile_x(y) ≤ m̄(x)`; then `S_X = m̄(0)`,
  `Σ = (1/c⁻)∫m̄` are closed sums. This removes the "moving argmax" problem that made LU_GATE adopt cert5's 54 sweep
  enclosures unverified [doc], and with the 1 % re-tune slack the grid can be coarse.
- **Closed arithmetic** (Lean `norm_num`, witness style of `LeafBoxR`): `Ĝ` from `Y`, budget checks, (R2), (R<2),
  `K` folding, `𝓓_k`, `𝓧_k`, foot terms `S₃₃`, `T₂₂₃`, `Δ^R`, the 19 cells × 3 levels of (K2) `𝔅_j(cell) ≤ B̂_j`,
  the two U-fine cells `≤ BhFine`, `Φ_j`, the b-absorber factor 71→73.
- Literal source: `lemmaU_bhat101_cert.json` `numU_literals.values` (233 literals [read]) — a starting table, to be
  re-derived Lean-shaped by the gate. State the outer foot with the **primary** class weights (O-1 [doc]).
- Expected: 90–140 meaning fields, 2–4k generated Lean lines.

### 4.2 Gates (before any M7+ Lean)
- **GU0 — Lean-shaped replay `u_replay.py`** (Opus, 1–2 days; base = the LU_GATE port, which reproduces `u1_ghat`,
  `u2_K`, `ramp_U` bit for bit [doc]): walk the Prop. U closure tree node by node *as Lean will prove it* (sup
  families, majorant sweeps, Lean rounding ≤ 1.5e-12), from the proposed fields to `𝔅 ≤ B̂` and `≤ BhFine`. Fix the
  field list and emit the generators. Explicitly test: (i) the level-2 dissipation budget (zero slack at
  `budget_slack = (0.34, 0.26, 0)` — the Lean identities must use the chain's class split exactly; D1 level 2 hit the
  same and needed the cube split); (ii) coarse sweep grids; (iii) U-fine rooms ×1.000001–1.000004 at `BhFine`
  (these are literal rooms; if the Lean-shaped value exceeds `BhFine`, raise `BhFine` and re-check the H6 literals
  of Z4 — coupled to GZ); (iv) whether `tables_exact.pkl` identities can be replaced by `SAD1/DivAlg` (levels 0, 1)
  and `DivAlg2`/`PW2*Gen` (level 2) instantiated at `Ξ = εΨ_ρ`, by a sympy comparison.
- **GU1 — `u_export`** certified stage (new dir `s1spec/step3nl_v4c_uexport/`, arb, double run, args block):
  the meaning fields with Lean coefficient lists; replay v2 with exported values. Kill criterion as D1's G0.
- The audit's open worry ("outer-type omissions in `u2_K.py`") is answered by LU_GATE's independent port for the
  arithmetic; the *derivations* get re-proved in Lean, which is the real check.

### 4.3 Units (Lean)
Existing and reusable [read]: `Weight.lean` (M1), `WindowSob.lean` (M2), `B3bcStrict.lean` (M3), `Spec.lean` (M4),
`Profile.lean` (M5: Prop. B′, Lemma dU with `cdU_le` by `norm_num`), `Far/SlopeEqInst` (M6), joint continuity
`energyU_contOn_of_U1dV` (most of M20), Toolkit2 (`cmp`, `layer_cake`, `SupFree.cubic_le/quartic_le`,
`WindowSobolev`), `SAD1/DivAlg`, `DivCut`, `PW1L4Gen`, `PW2L4Gen`, `PW2S33Gen`, `SAProof/LemmaLPw`, `SAD1/UEqT`,
`Transport`.

| unit | content (paper) | size | notes |
|---|---|---|---|
| **U1** `LemmaU/NumU*.lean` | generated structures + links (after GU1) | gen 2–4k + 300 | Sonnet |
| **U2** `LemmaU/Launch.lean` | **`launch_statement`** (Lemma launch (a) + (K2) at `τ₁`); also launch (b) | 600–1000 | independent of the PDE; first deliverable |
| **U3** `LemmaU/WeightJets.lean` | `Ψ^{(m)}` split (base / `rem^η` / `rem^χ`), `(Dφ)′/(Dφ)`, `∂_τΨ = −c∂_s[χ²W]η²Dφ`, disjoint ramps (`λ ≤ λ₁`), break points as a `Finset` | 500–800 | |
| **U4** `LemmaU/VEq.lean`, `Forcing.lean` | v-equation on the moving region from `slopeEq_input` + Prop. B′; `R̂`, Step 9 | 500–900 | template `UEqT` |
| **U5** `LemmaU/Transport.lean` | Lemma T (i)–(iv) | 500–800 | template `SAD1/Transport` |
| **U6** `LemmaU/EnergyId{0,1,2}.lean` | `d/dτ 𝔈^ρ_j` on a fixed superset interval (Ψ compactly supported); divergence form for `Ξ = εΨ_ρ` | 1.5–3k | risk: moving weight, local product neighbourhoods in `regionV` |
| **U7** `LemmaU/Base{0,1,2}*.lean` | Steps 1–2: base pairs, L⁴, `{2,3,3}`, interpolation, budget, `Ĝ`, rates | 3–6k | 3 forks by level; level 2 is the hard one |
| **U8** `LemmaU/Inner{0,1,2}*.lean` | Steps 3–6: inner cutoff commutators (`K`), cubic classes, foot terms, conversion to (A) data, Prop. Xterm with majorant sweeps | 3–5k | 3 forks; needs `saData_input` *statement* only |
| **U9** `LemmaU/Outer*.lean` | Step 8: `Δ^R`, `Δ^{R,b}` from `rampNorms_input`, `zoneIIIBox_input` (statements only) | 1–2k | primary weights (O-1) |
| **U10** `LemmaU/PropU{0,1,2}.lean` | Step 7 couplings, Step 10 summation with `Toolkit2.cmp`, levels in order 0, 1, 2; b-absorber | 1–1.5k | |
| **U11** `LemmaU/Cells.lean`, `Crude.lean`, `Fine.lean` | late/present centres, monotonicity in `y_c`, per-cell sup, (K2) ⟹ **`uCrude_statement`**, **`uFine_statement`** at `NumUHair`, `hairK` | 900–1500 | |
| **U12** `LemmaU/M1z.lean` | (U1) box on zones I/II incl. `|z₁| ≤ M₁ᶻ` from B3U(a) at `2B̂` (`S₁(2B̂) = 0.28735 ≤ 0.534`), `U_max` | 300–500 | |
| **U13** `Glue/UInputsCanon.lean` | `UInputs B K σ` for `bsCanon` from `BS(σ)`: A1, A6, Z1, existing hand-off/frame/smooth/slope inputs | 300–500 | |
| **U14** `Glue/LateB3Ua.lean` | `energyCont_input` from `energyU_contOn_of_U1dV`; variant of `memB3Ua_eventually_of_le` with `a ≤ ¼` instead of `modAB_input` on `(σ, σ′]` (only antitonicity of λ is used [read]); B3U(a) open | 300–500 | |

Track U total: **14–24k Lean + 2–4k generated**, 2.5–4k Python (gates + export). Compare D1 (levels 0–2):
≈ 24k lines for the same architecture; Lemma U adds the moving weight, launch/sweeps and the outer ramp, and saves
on generic identities. Level-2 is where D1 found three chain defects; expect at least one here.

### 4.4 `late_open` assembly
- **(F1) open — L1 `Glue/LateF1.lean`** (300–600): SA (b) on `[τ₁,σ]` (A6) gives `≤ C0 + C1 T ≤` `hairK_F1` without
  the factor 2; for windows reaching into `(σ, τ]`: local boundedness of the integrand on `[σ, ρ]` from U-1 (d)
  (`MemReg` on `[τ₁,ρ]`), absorbed by `C0_k > 0`. Reuse `memF1_closed`, `SA_F1_holds`.
- **B3U(a) open** — U14.
- **B4 open** — Z4, Z5, Z6 with `uFine` (U11).
- **L2 `Glue/LateOpenCanon.lean`** (200–300): the three `Eventually`s combined; then **`Glue/EndgameCanon5.lean`**
  (100): `endgame_handOff⁗` with no inner antecedent, `NumU := NumUHair`, new premises listed.

## 5. Order, parallelism, gates

```
Day 0–2 (Python only, parallel):  GA4 (H-J-W cells)   GU0 (U replay)   GZ (zone-III replay)   GA1+GA2 (ellipse rows)
                                  A4-S (Fable statement)   RZ5 (Fable: Zone3GeomHyp truth)   NumU field design (Fable, with GU0)
Wave 1 (no dependence on gates' numbers):   A3 Leaf06 | Z0 FrameChange | U3 WeightJets | U4 VEq/Forcing | U5 Transport
Wave 2 (after GA1/GA2/GU1):                 A1 ModSharp | A2 TipBoxPeak | U1 NumU | U2 Launch  → launch_statement ✔
Wave 3:                                     A4-P HJW | Z1 D5a | U6 EnergyId (3 levels) | Z4 RayToCyl
Wave 4:                                     Z2 LemmaN, Z3 Boxes | U7 Base ×3 | U8 Inner ×3 | U9 Outer | Z5 Geom
Wave 5:                                     A5 SAHypCanon → A6 ImproveSA | U10 PropU | U12 M1z
Wave 6:                                     U11 Cells/Crude/Fine | U13 UInputs → A7 ImproveCanon → improve_statement ✔
Wave 7:                                     U14 | L1 | Z6 | L2 → late_open_statement ✔ → EndgameCanon5
```
- Independent writer tracks at any time: **A (1 writer), Z (1–2), U (2–3)**; statements of the interfaces
  (`saData_input`, `zoneIIIBox_input`, `rampNorms_input`, `UInputs`) are already fixed in `Spec.lean`, which is what
  makes U independent of A and Z until wave 6.
- Fable reviews (statement fidelity, as RC1–RC5): after A4-S; after U1+U2 (NumU meaning fields vs paper); after U6
  (energy identity statements); after Z1 and Z5 statements; final review of `improve`/`late_open` hypothesis lists.
- Kill points: GA4 fails → chain rerun of `unconditional()` consumers (ask Micah). GU0 level-2 budget fails → re-tune
  the Young parameters in a certified addendum (as ROUTE_OUT2), not in Lean. RZ5 says `Zone3GeomHyp` false → restate
  H6 geometry before Z5 (does not block `improve`).
- Milestones: **M-L** launch ✔ (wave 2); **M-I** improve ✔ (wave 6) — at that point `TrajObligation` is also
  unconditional; **M-O** late_open ✔ (wave 7); **M-H** HairclipMain.
- Build discipline (repo CLAUDE.md, Micah): one compile at a time (`hc_tools/lq_hc.sh`), 1 thread, new files only,
  aggregator + `lake build` + commit only on request; python nice 19, RSS ≤ 800 MB.

## 6. Outer premises: what has a verifier, what does not

| premise | kind | verifier today | owed |
|---|---|---|---|
| `Num.TipS S`, `TipEncl S` | S₁ numbers | cert1, tags OK [doc] | — |
| `ArmEndS`, `ArmRampS`, `ArmCoreS` | S₁ arm facts | **none, no tags** [doc] | one arm pipeline verifier (0.5–1k Python) |
| `GS2Cells`, `GS2Sups` | GS-2 tables | `GS2Sups` ψ̂₃/ĥ₂ rows rechecked in the audit; `k` rows and `GS2Cells` **none** | add to the arm pipeline; tags |
| `Cells.CellsCert totS A15.table` | B&B | replay of the *same* Python only | **independent evaluator of the Lean `totS`** + own B&B (1–2k Python); shared with `HJWCert` |
| `NumEIW`, `ModNum`, `E02Num`, `ModHairNum2` | Sobolev/modulation consts | tagged, pinned (v38/v39); `ModNum.nl`, `.arith` should be supplied by theorem (`nlPair_of_modC3`, `ModArith`) rather than assumed [doc] | small Lean wiring; 144-row pin stage (R-7) still owed [doc] |
| `SA.DProfFacts D` | d tables | tagged | — |
| `ChartNum S D` | chart block | `chart_addendum.json` **unpinned**; N-1 symbolic identity for k = 3, 4 owed (may exceed 800 MB: ask) [doc] | pin + N-1 |
| `ShellProfNum`, `FluxShellNumW` | flux shell | W3P outputs/`flux_gate*.json` **unpinned**; `FluxShellNumW` tags 44 OK | pin stage |
| `HandOffWith`, `P₁.lam ≤ 6.75e-5`, `ofReal P₁.t < Tmax` | **trajectory facts** | not certificates; cert4 only spot-checks | named step-4 hypothesis (§7) |
| **new** `NumD1.NumD1`, `NumD1L2.NumD1L2` | S(A) fields | `d1_export`, `L2c` + addendum, pinned v39; L2 fields independently re-certified, the 77 NumD1 fields only once [doc] | optional recert (~1 h) |
| **new** `DProfFactsC (−σ_tip) D` (unless derived in A5) | d tables, true reading | `d1_export` | decide in A5 |
| **new** `HJWCert` | θ/δ-mode cells | **does not exist** | GA4 stage + independent evaluator |
| **new** `NumUHair` | Lemma U fields | cert5 (167 PASS / 60 PASS-COND / 44 since decided by LU_GATE), not in `verify_all.py`; re-tune stage unpinned | `u_export` stage; wire into `verify_all.py`; pin |
| zone-III / H6 literals | closed arithmetic | Lean `norm_num` | none (GZ fixes the literals) |

Also owed for the records: one pin stage (manifest v40) for bhat101, GATES flux gates, W3P, chart addendum, hjw,
u_export; the `lambdify` erratum (AUDIT §3); `ast_polarity_audit.py --run-lean`.
**Vacuity note (unchanged from the audit):** the final theorem is "for S, D satisfying the Num facts …"; every
premise without an independent verifier is a place where a false literal would make it vacuous.

## 7. From `endgame_handOff⁗` to `HairclipMain`

What exists (heavy side, built [doc: ROADMAP, HAIRCLIP_MAIN_DIGEST]): `C1.Gamma0` (explicit `X⁰` from 3,761 dyadic
modes, H6, symmetry), `HairclipGlue.exists_maximal_from_gamma0` (maximal CDF flow from `F0 b₂`, symmetric,
`MaxCDF`, `SymAbout … 0`), `H6_at_time_of_maximal`, `flowIend_of_gamma0`, `endgameConclusion_of_L`,
`not_extendable_of_maximal`, Lean uniqueness `cdf_unique`, `C1.p1_uniqueness`, `Tstar_gt_of_bendingEnergy_bdd`.

Remaining:
1. **Statement layer (light, `Hairclip/Main/Statement.lean`, 200–300 lines; Fable-reviewed):**
   - `structure Certs (S : Shrinker) (D : SlowData6) : Prop` bundling *only* fixed-number premises (§6 list), each
     field docstring naming its certificate. No trajectory fact inside (GAPS rule 1; AUDIT §5.1).
   - `def Step4HandOff (S D) (b₂) (Φ) : Prop := ∃ t₁ P₁ u θ h ϑ θend, 0 < t₁ ∧ ofReal t₁ < Tstar ∧ P₁.t = t₁ ∧
     HandOffWith S D.toSlowData γ_Φ 0 P₁ u θ h ϑ θend ∧ P₁.lam ≤ 6.75e-5` — **the step-4 numbers, plainly named**:
     (H1) `|α₁| ≤ 1.5e-4`, `√Λ₁ ≤ 5e-8`, constraints; (H2) `(1e-8, 1e-6, 1e-3)`; (H2f); (H3) incl. `K₄ ≤ 0.06`; (H4)
     charts on `[14,700]`; (H5); (GS); far end; `λ₁ ≤ 6.75e-5`; `t₁ < T*`. (H6) need not be assumed: it is
     `H6_at_time_of_maximal`.
   - `def ClosureSigns : Prop` — the sign condition of `closureInt` at `b2_lo_q`, `b2_hi_q` (premise of
     `exists_b2_closure_zero`; a Cert4 number about Γ₀).
2. **`hairclip_blowup` (heavy, `HairclipMain.lean`, 300–600 lines):**
   `ClosureSigns → (∃ S D, Certs S D ∧ ∀ b₂ root in the bracket, ∀ maximal Φ from F0 b₂, Step4HandOff S D b₂ Φ) →
   ∃ b₂ ∈ bracket, closureInt b₂ = 0 ∧ ∃ Tstar Φ, IsMaximalCDF Tstar Φ ∧ Φ 0 = F0 b₂ ∧ Tstar < ∞ ∧ [curvature
   blow-up at one point, rate 0.33/λ, T − t₁ ≤ 2.1e-17, ∫κ² ≥ 2.24/λ]`.
   The quantifier over Φ in the hypothesis is harmless by `cdf_unique` (state it as `∃` and transport, whichever
   reads more honestly — a Fable statement decision; the `∃ b₂` vs `∀ b₂` choice likewise: the step-4 certificate is
   for the Krawczyk enclosure, half-width 8e-24, so `∀ b₂` in the bracket is what step 4 certifies).
   Wiring: `exists_maximal_from_gamma0` → `flowIend`/`hsymT` → `endgame_handOff⁗` → `endgameConclusion_of_L`.
3. **C-1 (identification of the step-4 Galerkin solution with the Lean flow) stays a hand link.** The Lean
   statement is about the Lean flow; step 4 certifies a gauge solution of (P1); `C1_identification_v44.tex` joins
   them. Optional later milestone (not needed for `hairclip_blowup`): restate `Step4HandOff` on a (P1) gauge solution
   and transfer with `C1.p1_uniqueness` + `GaugePDE` (est. 1–2k lines heavy; `lean_scope2`: validated integration
   itself is never in the kernel).
4. **Vacuity/statement review** (Fable, read-only): satisfiability of `Certs` (every field true for S₁ per a named
   certificate), no trajectory fact in `Certs`, `ModNum.nl/.arith` supplied by theorems, polarity audit run.
5. Records: `lake build` of the full closure (1 thread; heavy), commit, hairclip repo push, STATUS/paper sync.

## 8. Sizes and risk (summary)

| block | Lean lines | Python | agent-h (incl. review) | risk |
|---|---|---|---|---|
| A: improve non-U (A1–A7) | 4.6–8k | 1–2k | 25–45 | H-J-W fidelity **high**; rest low–medium |
| Z: zone III + far geometry (Z0–Z6) | 7.4–13.9k | 1–1.5k | 35–65 | Z1, Z5 **high**; Z4 medium–high |
| U: Lemma U + NumU (U1–U14) | 14–24k (+2–4k gen) | 2.5–4k | 50–90 | level 2 **high**; U6 medium–high |
| late_open assembly, EndgameCanon5 | 0.6–1k | — | 4–8 | low |
| HairclipMain + statement layer | 0.5–0.9k | — | 6–12 | low (statement choices need review) |
| verifiers, pin stage | — | 2–3.5k | 10–20 | low |
| **total** | **≈ 29–48k (+2–4k gen)** | **≈ 6.5–11k** | **≈ 130–240** | |

The audit's 37–52k total included `TrajObligation` (now done, ≈ 7k). Net, this scope is **higher** than the audit's
remainder by the H-J-W block and by counting D5a/Lemma N/boxes as S(A) prerequisites.

Things that could shrink it: `dprof` and box fields turning out to be one-liners; reuse of `SAD1` identities at
levels 0, 1 verbatim (GU0 (iv)); coarse cells if GU0 shows the 1 % slack survives a 6-cell partition.
Things that could grow it: a chain defect at Lemma U level 2 or in H-J-W; `Zone3GeomHyp` false as stated; the
(A)-side `Z1`-column boxes on `[14,60]` not following from existing sups.

## 9. Not checked in this scoping
- No Lean compiled; proof bodies not read; "exists" claims rest on headers, `grep`, and the W-reports.
- `TotS.lean` internals (how separable `H`, `L`, `NEG` are) — decides A4's size.
- Whether `pairings_le_totS_d2a` keeps `NEG` in a θ-usable form.
- `Zone3GeomHyp` truth; `zone3.py` details; `step3_proof_v32.tex` Prop. B′ (`c′_j`); `L4_general_weight.md`.
- The ellipse numbers of §2.2–2.3 are floats (`tools/beta_peak.py`, audit `improve_peak.py`); gates GA1/GA2 owed.
- `SAHypT.box_ramp/box_core` column `Z1 = 0.52` and `DProfFactsC` producer: inferred, not traced.
- Whether LemmaU files M1–M5 still compile after later edits (taken from WAVE0: recompiled rc=0).
