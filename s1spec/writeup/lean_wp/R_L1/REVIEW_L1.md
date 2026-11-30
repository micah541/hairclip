# Review of the Lean proof of (D1) level 1 (`PW1.SA_level_atT_1`), unit D1_L1

27 Nov 2026. Independent reviewer (Fable). Read-only on the Lean tree; wrote only into `lean_wp/R_L1/`.
**No Lean was compiled** (no lake, no lean.exe). Nothing here says (D1) or step 3 is closed.

Labels: [exact] = my exact rationals (flint `fmpq`); [cert] = my arb computation, outward; [log] = read in the
agent's compile log (rc=0), not recompiled; [read] = read in the cited file.
Paths: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `P/` = `lean_wp/D1_L1/`;
`X/` = `s1spec/step3nl_v4c_d1export/`; `R/` = `lean_wp/R_L1/`; `C/` = `writeup/lemmaU/bulk/fix13_v37chain/t2_A/rigor/`.

## Verdict: OK WITH FIXES (none blocking for the Lean result)

`PW1.pw1_holds : NumD1 → SAHypT S D B τ′ N2 → Asm1.PW1 B τ′ N2 (Asm1.src1 B)` and
`PW1.SA_level_atT_1 : NumD1.NumD1 → SA_level_atT SAlit 1` (`H/SAD1/PW1Final.lean:120, 128`) are stated against the
unmodified committed target (`LevelAtT.lean:45`), take no hypothesis beyond `NumD1` (+ `SAHypT` inside), and every
level-1 number I recomputed holds. The agent's finding F-1 is a real omission in the chain; the Lean route around it
is sound and moves no pinned number, but the chain/text need a fix and level 2 needs the same check (F-2 below).

Limit: the proof is trusted to the kernel through the agent's logs [log]; no `lake build` of the 27 files (F-1).
`PW1`, `Src1`, `src1` and the `PW1Spec` props are internal: the final theorem is elaborated against the target, so
their fidelity matters for the paper correspondence, not for soundness.

## 1. Checks

| # | check | result |
|---|---|---|
| 1 | 27 files vs `P/snap/SHA256SUMS_final.txt` | 27/27 equal (tree and snap); 5354 lines |
| 1 | committed files | `git status`: no tracked Lean file modified (HEAD a489cee); only `notes/PLAN.md` (+79 lines, not Lean) and untracked files (the 27, AK/*, logs). `P/logs/pre_existing_SHA256SUMS.txt`: all verify except `PW0Coef.lean` (coordinator's binder edit 11:20, now the committed version). Lean files newer than `P/.t0` other than the 27: `All3.lean`, `PW0Coef.lean`, both committed |
| 1 | compile order | final pass 11:28:25–11:39:51, after `lake build All3` success (11:28:14, `all3_build2.log`) and after `PW0Coef.olean` (11:24); 27/27 rc=0, 0 error, 0 sorry, sha start = end = current, every import compiled earlier in the pass (checked from the import lists); `.olean` times agree [log] |
| 2 | target / signature | `LevelAtT.lean`, `Asm0*`, `PW0*`, `NumD1*`, `SA/Consts.lean` are the committed files. Log: `SA_level_atT_1 : NumD1.NumD1 → (SA_level_atT SAlit 1)` [log]. `pw1_holds` has explicit `(hN) (h)`, implicit `{S D B τ′ N2}` only [read] |
| 2 | `PW1`, `Src1`, `src1` | `PW1` = `PW0` shape at `j = 1` (inflow `z₁`, `CZ_1_0..2`, `e28·Gh11·E₁ − r₁a_c X₁ + 𝔰 + coup₁ + oh₁`), printed with `pp.parens` in `raw_Asm1Stmt_p1.log` (no swallowed term). `Src1` = the four source conjuncts of the target verbatim. `d1_level1` (`Asm1Main.lean:22`) derives the target inequality from `PW1` + `level_bound_1T` + `gp1_arith` + `forcing1_le`; nothing weaker is needed. `src1` = 7 parts of `assembly_rep.py:133–206` at `j = 1` (table in `Asm1Stmt.lean:22–30`) [read] |
| 2 | specs | `SumSpec, BaseSpec, L4Spec, CutRampSpec, CutOutSpec` quantify over all `SAHypT` instances (+ `NumD1`), `τ ∈ Icc`; all five are proved (`sumSpec_holds`, `baseSpec_C/S/O`, `l4Spec_holds`, `cutRampSpec_holds`, `cutOutSpec_holds`) and consumed only by `pw1_of_specs`; no spec remains a hypothesis of the final theorems |
| 3 | tokens | no `sorry, axiom, native_decide, implemented_by, maxHeartbeats, admit, unsafe, opaque, ofReduceBool, syntax, elab, instance, attribute, irreducible`. Present: `local notation` (`lo, hi, l28, l350`, `IB[..]` etc. with `set_option hygiene false`), `set_option pp.parens`, one tactic `macro "nums_tac"` (`PW1Final.lean:29`, = `norm_num [defs]`), one `by decide` (`Asm1Time.lean:27`, `Finset.Icc 1 2 = {1,2}`). See F-5 |
| 3 | guards | 63 `#guard_msgs`, all `[propext, Classical.choice, Quot.sound]` on `#print axioms`; include `nums1`, `pw1_holds`, `SA_level_atT_1`, `l4Spec_holds`, `L4_mix_Y`, `cutRampSpec_holds`, `cutOutSpec_holds`, `coef_bounds1`, `tot1_lit`, `d1_level1` |
| 4 | lints | `int_lint` 0 hits ×27; `int_plus_lint` 0 hits ×27; `numerics_table --strict --lean-dir SAD1`: 81 OK, 0 FAIL, 0 UNREADABLE, 79 files not pinned (`R/logs/numerics_table_SAD1.log`); the 27 files carry no `@cert` tag |
| 4 | hypotheses | §2 |
| 5 | numbers | `R/tools/recheck_l1.py` → `R/logs/recheck_l1.log`, `R/out/recheck_l1.json`: 57 inequality checks (one a negative control) + 7 field re-certifications, 0 fail (§3) |

## 2. Hypotheses, integrals

- **Nothing hidden.** Final theorems are explicit and elaborated [log]. `NumD1` fields used by the 27 files [grep]:
  `fab`, `uprof.U_60/350/700`, `outer.HF`, `outer.sup_rho`, `outer1` (5), `zone.Ycoef_250_350_lvl1`, `ramp1`
  (`q_0_0, q_1_1, topJ_1/2, cls12_data_1_1/2_1/2_2, cls13_young_1`), `rampAux.infl_1_1, frm_1, frm_2`, `forc`
  (`Feps2_1`, `I_int`), `sliver`. Re-certified here from Lean's own formulas [cert]: `zone`, `outer1` ×5, `HF`
  (`fab`, `uprof`, `sup_rho` were re-certified in R_PW0). Not rechecked: `ramp1` ×8, `rampAux` ×3, `forc`, `sliver`
  (they rest on the unpinned `d1_export`, F-3).
- **`SAHypT` fields used**: `le, alpha_le, alpha_mod, ab, slope, box_ramp/core/seg/out, outer, toReg`. Side b of
  `[250, 350]` uses `box_seg` (stated on `[60, 350]`) and `U_350 ≤ 2/25`: legitimate.
- **Junk integrals / L-4.** Lints 0. Every split goes through integrability (`SumSpec` exports
  `IntervalIntegrable Qs1` and `ContinuousOn bQ1`; `piece_Q`, `L4_int`, `cQ1_int_on`); `EA_eqk, XA1_eq, rampCS2_eq`
  are `integral_congr_Ioo_of_le` rewrites. `PW1` quantifies `τ ∈ Ioo`, the specs `τ ∈ Icc`; `B.τ₁ < τ′` comes from
  `τ ∈ Ioo`. No closed-endpoint claim found.
- **Vacuity.** No new hypothesis is introduced; `Nums` is proved (`nums1`), the specs are proved.

## 3. Numbers (independent; literals parsed from Lean, formulas retyped)

| item | room (rel.) | label |
|---|---|---|
| `Ab12`: my expansion of `Coef.A1j 2` (`Coef.lean:169–171`) = `PW1Coef.Ab12` with **`2·b₀·p³·U`** on the 4 boxes; `At12z2 = a₁ + b₁(3M₁ + pU)`, `At12z3 = b₀` | identity | [exact] |
| `Ỹ_a`: `YC2C + L4YC ≤ 87.336484641982` — Lean route (`ln 2 ≥ 0.6931471803`) / true `ln 2` | 3.01e-13 / 8.6e-12 | [exact] / [cert] |
| `YC2S + L4YS ≤ Y1L = 107.89867354518` — Lean route / true | 1.47e-12 / 1.3e-11 | [exact] / [cert] |
| `YC2O + L4YO ≤ Y2L = 928.450026813`; F3 literal `858.52715389352 ≤ Y2L` | 6.8e-2; 7.5e-2 | [exact] |
| F3 side a: plateau `≤ A_a = 104.50335166041` (`n_mixA`); `Af_a`, `B_a`, `C_a` | 3.0e-13; 7.2e-11, 9.1e-11, 1.1e-13 | [exact] |
| F3 side b (segment data **with** outer-foot half): `272.198 ≤ A_b = 764.540` (`n_mixB`); `B_b`, `C_b` | ×2.81; ×3.65, ×3.65 | [exact] |
| `NumZone` field `Yz(t) ≤ 858.52715389352` on `[0,1]` (adaptive, 177 cells); sample sup 848.208 at t ≈ 0.689 | 1.2e-2 | [cert] |
| footw: `(13/25)(15/8)W_C/ln 2 ≤ 1.9406565552703` — Lean route / true | 1.98e-13 / 3.8e-10 | [exact] / [cert] |
| `Ĝ^ramp_11(Ỹ_a) ≤ 2428.951457826` (`r0`); `YC0C ≤ 0.59177781334618` (`q0`) | 1.90e-12; 2.40e-13 | [exact] |
| `[28,40]`: `28⁻⁴Ĝ^core_11(Ỹ_a) ≤ e28·Gh11` (same factor both sides, i.e. `Ĝ^core_11 ≤ Gh11 = 5492.0700500394`) | 2.08e-12 | [exact] |
| zones `r2..r7` ([40,50] rise … O) | 0.54 … 0.998 | [exact] |
| coupling `c1` (`28⁻⁴YC0C ≤ e28·G10`), `c4`, `c7` | 1.000e-9, 0.87, 0.999 | [exact] |
| budgets `d0` (ramp, δ₁₃ = 0.2054), `dC`, `dS`, `dM`, `dO` | 1.32e-4, 8.0e-4, 8.0e-4, 1.1e-3, ≥ 0 | [exact] |
| `κ₁₀, κ₁₁, κ₁₂ ≤ SAlit.kap` | 1.000e-9, 1.001e-9, 1.000e-9 | [exact] |
| `gp1 ≤ 1/4 − ā − 2ā/14 − e28·Gh11` | 6.44e-8 | [exact] |
| outer-foot `μ_o = 15097908824347929/10¹⁵`: equals the chain formula `(YC₂ᴼ+1)/(Z₁W_O²)` (`weights_t2.py:195`) on Lean's base to 2.4e-17 rel.; the superseded value `…880810776733` violates `k2` by 2.5e-9 (consistent with the LOG correction). Any `μ_o > 0` is valid in Lean (AM–GM parameter); only `k2` constrains it | | [exact] |
| comps: 8 outer + 12 ramp level-1 coefficients ≤ `NumD1Comps` literals; outer ones re-derived from `cutQ1` (`PW1Spec.lean:43–48`), ramp ones evaluated in Lean's stated forms; all lists = export `comps`; F3 comps = export | 3.9e-14 … 1.8e-13 | [exact] |
| fields `NumOuter1` ×5, `NumOuter.HF` re-certified on `[0,1]`; sample sup / literal | 0.9916 … 0.9972 | [cert] |
| `q_1_1`, `q_0_0` extra literals: `NumD1` = export `extra_coefs` = `Asm1Stmt.Fq11/Fq10`; `CutOutSpec` literals = `s01..s13` | | [read/exact] |

Thin rooms (1e-13 … 1e-12) are exact-rational `norm_num` statements, so thinness is not a risk. The 1e-9 rooms are
the RC1 pad of `SAlit`. Not rechecked: `tot1_lit` / `src1_Src1` (`Dsrc1` 9.92e-10, `Ds1` 9.96e-10) and `forcing1_le`
(9.98e-10) — kernel `norm_num` on export literals [log].

## 4. Findings

- **F-1 (should-fix, records).** The 27 files are compiled per file only and are untracked; no aggregator imports
  them (`All3.lean` stops at level 0). Owed: aggregator, one `lake build` (1 thread), commit (Micah's go). Low risk:
  hashes, order and `.olean` times are consistent.
- **F-2 (must-fix in chain/text; Lean unaffected) — the agent's F-1 is confirmed.** `C/weights_t2.py:194–196` adds
  the outer-foot AM–GM base half `Z₁/2·μ·W²` (and `ofoot`) only to `YCo`, i.e. to the O plateau; the `[250, 350]`
  zone is built at `:245–253` with `P2 = (dO, CO, None)` on side b, so `cellvals` has no such term. The product it
  comes from, `‖W z₂‖_{φ₂}·Z₁‖h_f z₂‖`, carries the weight `φ₂ = χ_bΘ` on all of P₂ = [250, 700], so the half is
  needed on side b of `[250, 350]` too.
  - Size [exact/cert, mine]: the export's `A_b = 764.540443` is exactly the O-data plateau **without** the half;
    with the half (100.38) the O-data coefficient has sup ≈ 941.62 at t ≈ 0.701 > `Ỹ_O` = 928.45. The chain would
    then set `Ỹ_O` ≈ 941.62 and `κᵒ₁₁` would rise by 3.4e-10 = **+0.98 %** (pad 1e-9): the chain's own derivation
    of `κᵒ₁₁` at level 1 is incomplete as certified.
  - Lean route: side b uses segment data (`box_seg` covers `[60, 350]`) and `K2` contains `Z₁μ_o/2`
    (`PW1L4Defs.lean:52–57`, applied on all of P₂). True coefficient ≤ field function `Yz` termwise
    (`L4_mix_Y`, `:167`): rooms ×2.81 (A), ×3.65 (B, C) — the LOG's "×1.8..×2.65" is not what I get, but the
    direction is the same. Field re-certified here. **No pinned number changes; `SAlit.kap11` stands, by the Lean proof.**
  - Owed: (a) chain patch at the next chain touch (side b = segment data + half, with an assert), or a sentence that
    the Lean route is the proof of this zone; erratum line; `lemmaS_A` Step 5 wording. (b) **Before WP-23b design:
    the same omission exists at level 2** (`weights_t2.py:197–203`: the S33 foot halves go to `YCo[3]`, `YCo[2]`
    and the L⁴ half to `YCo[r]`, O plateau only). Room at level 2 not assessed here.
- **F-3 (should-fix, records).** `X/out/d1_export.json` (b0851f5b…) still unpinned. `SA_level_atT_1` is conditional
  on `NumD1`; the level-1 fields `ramp1` ×8, `rampAux` ×3, `forc`, `sliver` have one certification only (the export).
- **F-4 (text, A-2 at level 1).** Lean's `Ỹ` on `[14, 40]` is `87.336484641982` (the `Y_C` literal of `q_1_1`),
  not the chain's `Y_c` (tree `w/1/Yc` lit `87.336484642078`). Same rewording as R_PW0 F-3, now for `j = 1`.
- **F-5 (minor).** `PW1Final.lean:29` defines a tactic macro `nums_tac`; the unit's token scan
  (`P/tools/compile.sh`) does not look for `macro`, R_PW0's did. It expands to `norm_num [...]` and every use is
  kernel-checked (guards on `nums1`), so no risk; inline it or add `macro` to the scan's allow-list note.
- **F-6 (minor, records).** `P/LOG.md` quotes F-1 rooms "×1.8..×2.65" (mine ×2.81/×3.65). Linter leftovers:
  unused binder `s` `PW1Final.lean:123–124`, unused simp arg `Asm1Stmt.lean:51`. `notes/PLAN.md` is modified and
  uncommitted (not from this unit as far as the logs show).

## 5. What is and is not established

- Established [log + this review]: `SA_level_atT SAlit 1` (D1 at level 1, true reading) from `NumD1` alone.
- Not established: level 2 of (D1); the `SAHypT` hypotheses for the actual flow; pinning of the export; a full
  build/commit of the 27 files; the chain-side repair of F-2. Do not describe (D1) or step 3 as closed.
