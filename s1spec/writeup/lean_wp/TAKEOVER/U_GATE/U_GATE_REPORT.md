# U_GATE: Lean-shaped replay gate for Prop. U (Lemma U), Dec 9 2026

**Scope.** Python only. No Lean was compiled, no repo or pinned file was edited, nothing was committed.
- Repo HEAD 8043db9: the Lean files that were read are asserted clean against git and their blobs are recorded.
- Pinned inputs are asserted against manifest_v39 via the LU_GATE port, copied verbatim into `tools/base/` (`base_SHA256.txt`).
- Arithmetic: python-flint arb (outward rounding) for the field enclosures. The closure itself is exact `fmpq` arithmetic on the field literals, with an explicit rational witness for every square root and fractional power (r² ≥ x checked exactly), which is the way `norm_num` will prove it.
- Final runs: run3 and run4, each 252 s, peak RSS 94 MB, nice 19, watchdog polling every 0.5 s. Their JSON outputs are identical apart from argv.

Files:
- `out/u_replay_run3.json`: rows, nodes, closures, studies, fields, args.
- `out/sweep_fields_run3.json`: the sweep lists.
- `out/numUHair_fields_prototype.json`.
- `out/h6_probe.json`.
- `tools/`: `u_replay.py`, `u_exact.py`, `u_sweeps.py`, `h6_probe.py`, `wd.py`.
- `LOG.md`.

## 0. Verdict: GO WITH CHANGES

The Prop. U closure holds in the Lean shape at the current Lean constants:
- hairK: Eh = EhdispR, Bh = (4.92217e-6, 5.64998e-4, 0.370787), C0 and C1;
- `SA.abar` = 2.140390000000001e-7, the H2/H3 thresholds, and BhFine.

Every square root is an exact witness. The sweeps are step-function majorants, which replace the 54 adopted cert5 rows. Five changes are required (§4). Four of them are literal or design choices; the fifth is the zone-III pad decision.

## 1. The closure at the Lean constants (exact rationals)

**(K2) U-crude, minimum B̂/𝔅** over the late centre and the 18 present cells:

| sweep fields | zone III current literals | zone III D-2 pad (+0.5 %) | zone III minimal pad (+0.1 %) |
|---|---|---|---|
| step majorants, log-step 0.0025, 800 y-cells (chosen) | **1.0100804** at [168.67, 185] level 0 | **1.0100245** | **1.0100703** |
| log-step 0.005 / 400 | 1.0099258 (late, level 1) | 1.0098100 | 1.0099148 |
| log-step 0.01 / 400 | 1.0082265 | 1.0081264 | 1.0082155 |
| log-step 0.02 / 400 | 1.0049858 | 1.0048864 | 1.0049749 |
| log-step 0.05 / 200 (run2) | **0.99536 FAIL** | 0.99526 FAIL | — |
| cert5 sweep literals (reference only) | 1.0100883 | 1.0100324 | 1.0100783 |

- The arb re-run of the gate's `g_closure` on the same inputs agrees to 2.2e-11 relative.
- **Late centre, level 2** (the zero-slack-budget level) has room ×1.0113. Its terms are: launch 0.1410, ramp data X 0.1409, inflow 0.0727, outer Δ₂ 0.01146, T223 4.5e-4, rs 2.5e-4, S33 7.6e-5, foot 7.7e-5. Total under the root 0.36757, against B̂₂ = 0.370787.

**Other nodes.** All are exact unless noted.
- b-absorber factor: 73.0003 ≥ 71.
- (R<2): s₀, s₁ > 0.
- θ(28) ≤ 3/5: room ×1.62.
- M1z S₁(2B̂) = 0.287350, which is ≤ 0.534 (×1.858) and ≤ the NumU literal 0.287351 (×1.000002).
- (K3) window margins: min ×2.225 (M0 at [159, 168.67]); M1 ×2.35 (late).
- Lemma-T and launch pieces: see the nodes in the JSON.

**U-fine** (centres [150, 168.67], against Lean `BhFine` = (4.87165e-6, 2.62614e-4, 0.02582)):

| zone III | grid 0.0025:800 | grid 0.005:400 | grid 0.01:400 |
|---|---|---|---|
| current | **PASS** ×1.0000121 / ×1.0000335 / ×1.0007117 | FAIL (0.99992 / 0.99987 / 0.99984) | FAIL |
| minimal pad | **PASS** ×1.0000022 / ×1.0000102 / ×1.0007001 | FAIL | FAIL |
| D-2 pad | **FAIL** 0.99996 / 0.99982 / 0.99841 at every grid, and also with the cert5 sweep literals | FAIL | FAIL |

- U-fine is the only consumer with ~1e-5 rooms. It forces both a fine sweep grid and a small zone-III pad.
- The level-2 U-fine value moves one-for-one with Δ₂. The D-2 pad raises Δ₂ by 0.5 %, which costs 2.3e-3 relative in U-fine at level 2.
- Raising BhFine instead breaks the H6/ray_to_cyl literals. At BhFine = (4.87187e-6, 2.62661e-4, 0.0258611):

  | literal | room |
  |---|---|
  | U-fine K₂ 0.046957 | 0.99993 |
  | cone K₂ 0.0476842 / 0.047685 | 0.99993 |
  | K₃ strip 0.054146 | 0.99977 |
  | slope 0.1015028 | still passes, ×1.000004 |

  Source: `out/h6_probe.json`. Raising BhFine therefore means H6 literal edits (DESIGN F-2 option (a): about 12 places, plus a recheck of `coneK3 ≤ 0.0718` and the tight `h6_strict` 0.1798 ≤ 0.18).

**Answer to the coordinator's D-2 question.**
- With the D-2 pad, **U-crude closes**: (K2) 1.0100245, level-2 room 1.0111, and the budget is untouched because the pad enters only data terms.
- **U-fine does not close at the current BhFine.** The D-2 version is usable only together with a BhFine raise and the H6 literal edits.
- **Recommended instead: a minimal pad of about +0.1 %**: b0 0.10032 (unchanged), b1 0.42016, bz 0.014306, N² (8.289e-5, 0.10160, 1.35806, 25350).
  - It covers every R1 shortfall listed in D5A_SCOPE §5: b1 −2.3e-4, bz −2.2e-4, N²₀ −5.4e-4, N²₁ −3.6e-4, N²₂ −2.9e-4. N²₃ and b0 already have positive room.
  - It closes everything with no further literal edit: (K2) 1.0100703, U-fine ×1.0000022 / ×1.0000102 / ×1.0007.
  - Its Δⱼ stay below the NumU `outer_j` literals, at ×1.0014 / ×1.0014 / ×1.0019.
  - It leaves D5a with only 1.1e-4 to 8e-4 room against devC/devF (R1). If D5a needs more, the cost is BhFine plus H6 edits, as for D-2. **Micah / main session decision.**
- With the D-2 pad, Δⱼ (4.5151e-8, 6.8411e-6, 0.0115183) exceed the NumU `outer_j` literals by 0.35 % / 0.59 % / 0.32 %. The closure above uses the recomputed values.

## 2. Level-2 dissipation budget (exact)

Units are a_min = (1 + 0.15²)⁻² = 160000/167281, exactly. The available dissipation is 2 a_min (from 2𝒟ⱼ).

| level | interpolation | Young steps that charge N_{j+2}² | reserve | used | slack |
|---|---|---|---|---|---|
| 0 | 3/2 | 2 × 2/25 | 0 | 83/50 | 17/50 |
| 1 | 3/2 | 3 × 2/25 | 0 | 87/50 | 13/50 |
| 2 | 3/2 | **5 × 2/25** | 1/10 (S33 foot, drawn once) | **2** | **0** |

- The zero slack is exact equality. It is harmless in exact arithmetic **provided** the Lean level-2 derivation produces exactly these 5 items, each charged at exactly (2/25) a_min.
- **Table check (row TAB, PASS).** The SAD1 `DivAlg`/`DivAlg2` signed tables (`divform_L012.json`, general Ξ, 123 entries) equal `tables_exact.pkl` |coef| at levels 0–2, in both directions. The level-2 pairs are (0,2), (0,3), (1,2), (1,3), (2,2), (2,3), (3,3), (4,4). The z₄ items come only from the coefficient jets Z₄ and from the S33 class, not from extra table pairs. Ξ₃ occurs only in C_{j,j+1}, which suits Ψ ∈ C² with Ψ‴ piecewise. **So DivAlg/DivAlg2 can be instantiated verbatim at Ξ = Ψ_ρ** (scope test (iv)).
- **Recommended Lean route: merge the Young steps per column x**, with share count_x · (2/25)(1−ε). By Cauchy–Schwarz the merged add is ≤ the chain's sum per column. Effect on Ĝ₂₂ (all ≤ the closure literal):

  | ε | dissipation freed | Ĝ₂₂ |
  |---|---|---|
  | 0 | 0 | 339943 |
  | 1e-2 | 0.004 a_min | 340200 |
  | 0.1 | 0.04 a_min | 342768 |

  Ĝ₂₂ is 348281 on the chain split (field route) and 348342 for the NumU literal. Taking ε = 0.1 therefore gives the Lean proof a positive budget reserve **and** a smaller Ĝ₂₂. Ĝ₂₀ and Ĝ₂₁ are unchanged.

## 3. Field list (NumUHair) and the u_export prototype

The prototype list is `out/numUHair_fields_prototype.json`: **143 fields**, each with meaning, literal, enclosure, room and method. Of these, 137 are meaning fields and 6 are derived Ĝ intermediates.

| group | fields | content |
|---|---|---|
| weight | 9 | Γ₁(Θ); Γ₁..₃(Θφ); κ̃; κ̃₂; D(28)φ(28); φ(28); ln1.5 ≥ 0.4054651 |
| A-coefficients | 36 (better as 4 list fields) | sup\|aᵏ\|, sup\|bᵏ\|, k ≤ 8, on \|f\| ≤ 0.15 (base) and ≤ 0.11 (ramp) |
| Ĝ (arith) | 6 | closed arithmetic from the above plus the exact tables. Lean literals at 9 digits: Ĝ = (51321.689, 4.93710231, 33960.0394, 27.9779538, 458.488411, 348281.12) |
| inner ramp | 17 | K_jk ×10 (with a coefficient vector `comps`, as in d1_export), c33, c223, L_max, R, C_η, footw₁, footw₂ |
| outer ramp | 3 | outer_j; replaced in Lean by closed arithmetic over K^o, Kz^o, CXI, footw_out, W33 and sup_outer Dφ (rows OUT.*) |
| launch | 41 | c₂ and c₃ per cell (36), C_A^D, q^D, Δ^in ×3 |
| mismatch | 3 | δU_j (rpow 56^p, ln 2) |
| forcing | 5 | ∫W e^{−2σ}, e^{0.6}, c′₀..₂ |
| K3 | 15 | U₁ at the window ends (rpow) |
| sweeps | 8 | 4 list fields SW_k plus 4 tails ST_k |

**Forcing.** Φ_j(y_c) is closed arithmetic from these fields with witness square roots. This removes the 57 per-cell Φ literals. Lean must not use the NumU Φ literals: 11 of them sit 1e-7 to 1.5e-6 below the field-route value (rows PHI.*, informational).

**Sweeps as majorants.**
- One step function per profile k ∈ {in, E, X, rs}, on a **shared rational Y-grid**, valid for all 19 y_c values. It uses W_x(y) = W(ln(y/Y)) with Y = y_c eˣ.
- Field (SW_k): ∀Y ∈ [Y_i, Y_{i+1}], ∀y ∈ [28, 56], f_k(y) W(ln(y/Y)) ≤ G_{k,i}.
- Tail (ST_k): for Y ≥ Y_N, the bound is T_k (Y_N/Y)⁴.
- Closed sum: Σ_k(y_c) ≤ (1/c⁻)[Σ_{i≥i₀} G_{k,i}(r_i − 1/r_i)/2 + T_k/4], using the two-line Lean lemma ln r ≤ (r − 1/r)/2. S_X = G_{X,i₀}.
- Certification uses W monotone (σ ≤ 0 < ℓ₁/2) and y-cells.
- **The grid is set by U-fine, not by (K2).** (K2) is happy at log-step 0.01 (718 points). U-fine needs 0.0025 with 800 y-cells: 2818 points, i.e. 4 lists of 2817 values. That is about 11k numerals, which is 3–5k generated Lean lines.
- Optional savings:
  - Σ_X and S_X can use the proved monotone route (sup at y = 56; closed integral, gate U09), which drops one list;
  - a nonuniform grid that is fine only on [150, 253] and coarse beyond.

**Prototype u_export stage** (not created): new directory `s1spec/step3nl_v4c_uexport/`.
- Inputs: manifest_v39 pins, repo HEAD blobs, the bhat101 cert and the chosen zone-III literals.
- Code: the U_GATE tools frozen (`u_sweeps`, `u_exact`, and a field certifier split out of `u_replay`).
- Output: `u_export.json` with the 143 fields as {arb, literal, dir, room}. It adds `comps` for K_jk (the coefficient vectors, which Lean must prove ≤ literal), the 4 sweep lists plus tails, and numerics_table `@cert` keys.
- `gen_numu.py` writes `LemmaU/NumUHair{Basis,Comps,Sweeps,}.lean` (byte-identical regeneration).
- Replay v2 is the exact closure from the exported literals.
- Double run, args block, then pinned in manifest v40.
- Kill criterion (as D1 G0): any exported value above its literal, or (K2) / U-fine / (R2) failing in replay v2.

## 4. Required changes (before U1/U2 Lean)

1. **Ĝ literals.** NumU Ĝ₂₂ = 348342 **violates (R2)**: the threshold is (1−4ā)g/((1+g/56⁴)e^{K_b/28}) = 348341.820 (row R2.numU). Use the field-route literals (Ĝ₂₂ = 348281.12, (R2) room ×1.000174), or the merged-Young values of §2.
2. **Z1R literal.** 0.50786 is below b1_lit + pU₁(379.5) = 0.5078685 (row Z1R.current). Use 0.50787 with the current box; 0.510129 with the D-2 b1 0.4220; for the minimal pad (b1 0.42016) the computed value is about 0.50829.
3. **Zone-III pad.** Use the minimal pad, which closes everything. The D-2 pad requires a BhFine raise plus H6 literal edits (§1).
4. **Sweep grid.** Log-step ≤ 0.0025 with 800 y-cells for U-fine at the current BhFine.
5. **Level-2 budget.** Either the chain split verbatim (5 Young steps at 2/25, reserve 1/10, exact equality), or the merged-per-column route with ε = 0.1 (recommended).

Also: Φ is computed from fields, not from the NumU Φ literals.

## 5. Lean unit plan U1–U14 (refreshed)

| unit | content | size | change vs LU_SCOPE |
|---|---|---|---|
| U1 NumU*.lean | generated NumUHair (143 fields; sweep lists) plus links | 300 + gen 3–5k | sweep lists set the generated size |
| U2 Launch | launch (a) + (K2) at τ₁ | 600–1000 | c₂ and c₃ fields only |
| U3 WeightJets | Ψ^{(m)} split, (Dφ)′/(Dφ), break set | 500–800 | — |
| U4 VEq/Forcing | v-equation, R̂, c′_j (prove or keep the field) | 500–900 | Φ by closed arithmetic |
| U5 Transport | Lemma T | 500–800 | — |
| U6 EnergyId{0,1,2} | DivAlg/DivAlg2 reused at Ξ = Ψ_ρ (TAB PASS) | 1.2–2.5k | slightly smaller |
| U7 Base{0,1,2} | pairs, L⁴, {2,3,3}, interpolation, budget, Ĝ | 3–5.5k | merged Young: positive level-2 reserve |
| U8 Inner{0,1,2} | K, cubic, foot, conversion, sweeps (closed sums) | 3–5k | sweep lemma ln r ≤ (r − 1/r)/2 (+100) |
| U9 Outer | Δ from rampN2, Z1, K^o fields | 1–2k | Z1R recomputed |
| U10 PropU{0,1,2} | Step 7/10 summation, b-absorber | 1–1.5k | — |
| U11 Cells/Crude/Fine | 19 centres, (K2), U-fine | 0.9–1.5k | U-fine rooms are 2e-6 to 7e-4: the witnesses need ≥ 15 digits |
| U12 M1z | S₁(2B̂) ≤ 0.534 | 300–500 | — |
| U13 UInputsCanon | | 300–500 | — |
| U14 LateB3Ua | | 300–500 | — |

Track U total: **13.5–23k Lean plus 3–5k generated**. The Python stage `u_export` is 1–1.5k lines and mostly exists here.

## 6. Not covered
- The (A)-side keys (A0_Rsup, Fg, κᵒ, ...) are pinned inputs.
- `tables_exact.pkl` is not re-derived; it is matched to DivAlg.
- ā and β̄ are D1 outputs.
- c′_j is checked against the gate's own B&B, not proved.
- The K_jk B&B is the gate's (no `comps` export yet).
- The derivations themselves (Prop. U) are not re-proved.
- The LU_GATE F-2 rows still FAIL at the *old* BhFine. That is expected: the current BhFine passes them (h6_probe "current").
