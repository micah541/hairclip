# Review of the Lean proof of `PW0` (level 0 of (D1)), unit D1_PW0

27 Nov 2026. Independent reviewer (Fable). Read-only on the Lean tree; wrote only into `lean_wp/R_PW0/`.
**No Lean was compiled** (no lake, no lean.exe). Nothing here says (D1) or step 3 is closed.

Labels: [exact] = my exact rational arithmetic (flint `fmpq`); [cert] = my arb computation, outward;
[log] = read in the agent's compile log (rc=0), not recompiled; [read] = read in the cited file.

Paths: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `P/` = `lean_wp/D1_PW0/`;
`X/` = `s1spec/step3nl_v4c_d1export/`; `R/` = `lean_wp/R_PW0/`.

## Verdict: OK WITH FIXES (none blocking)

`PW0.pw0_holds : NumD1 → SAHypT S D B τ′ N2 → Asm0.PW0 B τ′ N2 (Asm0.src0 B)` and
`PW0.SA_level_atT_0 : NumD1.NumD1 → SA_level_atT SAlit 0` (`H/SAD1/PW0Final.lean:151, 388`) are stated against the
unmodified targets, use no hypothesis beyond `NumD1` and `SAHypT`, and every `NumD1` field the PW0 files consume is
true by my own certification from Lean's formulas. The fixes are records and text only.

Limit of this review: the proof itself is trusted to the kernel through the agent's logs [log]. A full
`lake build` has not been run on these 15 files (F-1).

## 1. Checks

| # | check | result |
|---|---|---|
| 1 | 15 new files vs `P/snap` | 15/15 sha256 equal, all listed in `P/snap/SHA256SUMS`; 3447 lines |
| 1 | pre-existing files | `find -newer P/.t0` under `H/` lists only the 15 new files; `P/logs/pre_existing_SHA256SUMS.txt` 49/49 verify now |
| 2 | statements unchanged | `Asm0{Main,Lit,Src,Forc,Time}` = `D1_ASM/snap`; `LevelAtT, HypT, ChartTrue, Conv*3, ConvTrue, JetsR` = `CONV_FIX2/snap`; `TheoremT, LevelBoundT, EnergyIdT, UEqT, TipCert` = `TRUE_READ/snap`; `NumD1*` = `NUMD1/snap`; `RampChartI, Conv{Statement2,Calc,Core}` = `G1_FIX/snap` (byte-identical). `PW0` is `Asm0Main.lean:47`, `SA_level_atT` is `LevelAtT.lean:45` |
| 2 | final signature | log `raw_PW0Final_2.log`: `SA_level_atT_0 : NumD1.NumD1 → (SA_level_atT SAlit 0)` [log]. `pw0_holds` has explicit binders `(hN) (h)` and only the implicit `{S D B τ′ N2}`; the `section Fixed` variables are closed before it [read] |
| 3 | tokens | no `sorry, axiom, native_decide, implemented_by, maxHeartbeats, admit, unsafe, opaque, ofReduceBool, macro, syntax, elab, instance, attribute, irreducible` in the 15 files; only `local notation` for `lo, hi, l28, l350`; only `set_option pp.parens` |
| 3 | axiom guards | 42 `#guard_msgs`, all `[propext, Classical.choice, Quot.sound]`, each on a `#print axioms`; includes `pw0_holds`, `SA_level_atT_0`, `lemmaL_interp_pw`, `base_pt`, `lemmaL_app` |
| 3 | compile logs | last run of each file rc=0, no `sorry` warning, sha at start = sha at end = current sha; last compiles are in dependency order (Gen 08:53 → Coef → Base → Num → Ytil → Ramp → Pt → Int → Piece → PieceR → Rate → Rate2 → Split → Final 09:44), LemmaLPw 08:48 [log] |
| 4 | lints | `int_lint` 0 hits ×15, `int_plus_lint` 0 hits ×15; `numerics_table --strict --lean-dir SAD1`: 81 OK, 0 FAIL, 0 UNREADABLE (`R/logs/numerics_table_SAD1.log`); the new files carry no `@cert` tag (they introduce no certified literal) |
| 4 | hypotheses | see §2 |
| 5 | numbers | `R/tools/recheck_pw0.py` → `R/logs/recheck_pw0.log`, `R/out/recheck_pw0.json`: 43 checks, 0 fail (§3) |

## 2. Hypotheses (question 4)

- **Nothing hidden.** The helper lemmas' hypotheses cannot leak: the two final theorems have explicit signatures and
  were elaborated by Lean [log]. `lemmaL_flux / lemmaL_piece / lemmaL_interp_pw` (`H/SAProof/LemmaLPw.lean`) are
  generic and take only continuity on `Icc`, `HasDerivAt` on `Ioo`, sign and endpoint-vanishing hypotheses; all are
  discharged in `lemmaL_app` (`PW0Split.lean:106`) [read].
- **`NumD1` fields actually used by the PW0 files** [read, grep]: `fab` (32 fields), `uprof.U_60/U_350/U_700`,
  `outer0.cls01_sup_w`, `outer0.cls11_sup_w`, `outer.sup_rho`. I re-certified all 38 from Lean's own formulas
  (`LemmaO/Defs.lean:30–46`, `Coef.lean:37–39`, `NumD1Basis.lean`), not from the export code: 38/38 hold [cert].
  The export literals of the three outer fields sit 0.3–0.6% above the true sup (cell bound), so they are not tight.
  `ramp0`, `rampAux`, `forc` enter only through the pre-existing `src0_Src0` / `SA_level_atT_0_of` (D1_ASM), not
  through the new files.
- **`SAHypT` fields used** [read, grep]: `alpha_le`, `box_ramp/core/seg/out` (closed `Icc` in τ and y),
  `outer`, and `toReg` (`le, smooth, alpha_smooth`). No chart, tip or `dprof` field: PW0 lives in `y`, so the
  true-reading shift `c = −σ_tip` does not enter this unit at all. Nothing stronger than the pre-existing structure.
- **Junk integrals.** Every integral of `PW0` is shown interval-integrable before it is split (`sum3`,
  `Qs_int`, `split8/split6`); `CZ_0_2` with the discontinuous `Ξ‴` goes through `Cut.Xi3_mul_intervalIntegrable`.
  `EA_eq, XA_eq, outer_eq, rampG_eq` are `integral_congr_Ioo_of_le` rewrites, no closed-endpoint claim. The L-4
  pattern (`∫ …, f + Y`) does not occur (lint 0).
- **Open/closed.** `PW0` quantifies `τ ∈ Ioo`; the proof passes to `Icc` for the boxes; no step needs `τ₁ = τ′`
  (`hlt` comes from `τ ∈ Ioo`).
- **Vacuity.** Not introduced here: no new hypothesis. (`SAHypT` non-vacuity is a matter of the earlier reviews.)

## 3. Numbers (question 5), independent

Literals parsed from the Lean sources; formulas retyped from `PW0Coef.lean:362–379`, `PW0Base.lean:50–58`,
`PW0Num.lean`; compared with the chain's own dump `P/out/lvl0_dump.json` and `X/out/d1_tree_v3.json`.

| item | value | room (rel.) | label |
|---|---|---|---|
| `Fa?/Fb?` (32 literals) = `NumFab` literals = export `lit`, domains equal | | | [exact] |
| `YC_core/seg/O` (Lean) vs chain balls | agree to ≤ 1.3e-12, inside the chain's radii | | [exact vs chain] |
| **F-2** `YC_core[1] ≤ Ỹ_a = 83.704656982539` | 83.70465698252394 | 1.80e-13 | [exact] |
| `YC_seg[1] ≤ Y1`, `YC_O[1] ≤ Y2` | | 9.9e-13, 0.106 | [exact] |
| `Ĝ^ramp(Ỹ_a) ≤ 2258.9502367863` (literal inside `q_0_0`, = export `extra_coefs`, = `Asm0Src.Fq`) | | 1.43e-12 | [exact] |
| `Ĝ^core(Ỹ_a) ≤ Gh00 = 4347.6556357949` | | 1.51e-12 | [exact] |
| ramp budget `(3/2 + 0.3034)a_r + 2a_c/10 ≤ 2a_r` | slack 0.303776097580 (chain node 0.30377609758002) | 1.88e-4 | [exact] |
| retained core / segments `≥ (1249/1000)a_c`; `O` reserve `≥ 0` | | 8.0e-4, 8.0e-4 | [exact] |
| 7 zones `≤ 28⁻⁴ Gh00` | `[28,40]` is the plateau (1.5e-12); others ≥ 0.74 | | [exact] |
| crude rise: `max|S″| = 10/√3 ≤ 6` | | 3.8e-2 | [cert] |
| 14 class coefficients ≤ `NumD1Comps` literals; 27 lists = export `comps` | | 3.4e-14 … 1.9e-13 | [exact] |
| `κ₀₀`, `κ₀₁ ≤ SAlit.kap` with `μ = 6369051672525773·2⁻⁵²` | 5.8425105578659e-9, 1.7028235148281e-9 | 1.000e-9, 1.005e-9 | [exact] |
| 8 Lemma-L constants `cp`: `3/2·a_r`; `11/20·a_c` ×3; `262089/500000·a_s` ×3; `774999/500000·a_o` | = chain `bc` (11/20, 262089/500000, 774999/500000) and ramp 3/2 | | [read] |
| boxes: core `(11/100, 13/25, 1/20, 1/50, 13/25)`, seg, `O` = chain `RC/RS/RO`; ramp `M₁ = 9/10` = `ramp_rep.py:35` (from `box_ramp`'s 52/100 by monotonicity, safe) | | | [read] |
| `U` literals ≤ region boxes `1/20, 2/25, 81/500` | | 0.74, 1.0e-2, 5.8e-3 | [exact] |

All rounding is outward (up for upper bounds). The thin rooms (1e-13 … 1e-12) are exact-rational statements proved
by `norm_num` in `PW0Num.lean` [log], so thinness is not a risk.

## 4. Findings

- **F-1 (should-fix, records).** The 15 files are compiled per file only and are in no aggregator
  (`H/SAD1/All*.lean` do not import them). Owed: an `All` file, one `lake build` (1 thread), then commit
  (Micah's go). Low risk: start/end hashes and dependency order of the logs are consistent.
- **F-2 (should-fix, records).** `X/out/d1_export.json` (b0851f5b…) is still unpinned (`numerics_table`: 79 files
  not pinned). `SA_level_atT_0` is conditional on `NumD1`, whose truth rests on that export. For the 38 fields the
  PW0 files use, this review gives a second certification; the `ramp0 / rampAux / forc` fields used by D1_ASM were
  not rechecked here.
- **F-3 (text, carried from G2 F-2; not done by this unit).** Lean's `Ỹ` on `[14, 40]` is the literal
  83.704656982539 (`= YC_{j+1}` of the chain's `q`-table), not the chain's `Y_c = 83.704656982606`.
  `lemmaS_A_v44.tex:213, 227(b), 236` still say `Ỹ = Y_c`; reword + one erratum line + a chain assert are owed.
  Note: G2 quoted the room of `YC₁ ≤` literal as 3.6e-15; the exact figure is 1.80e-13 rel. (1.5e-11 abs.).
- **F-4 (minor, records).** `P/LOG.md` "G2 F-3 NOT needed" is correct: `Gh00` is unchanged (so `Asm0Main.lean`
  was not edited) and `Ĝ^core(Ỹ_a) ≤ Gh00` holds exactly with room 1.5e-12. No action.
- **F-5 (cosmetic).** Linter warnings left: unused section variables (`ca`, `da`, `int_lin`, `Th_ramp`,
  `fz2_mid`), unused simp argument (`PW0Final.lean:68`, `PW0Int.lean:96`), unused names (`PW0Coef.lean:218`,
  `PW0Ytil.lean:208`). None affects a statement.

## 5. What is and is not established

- Established [log + this review]: `SA_level_atT SAlit 0` (D1 at level 0, true reading) from `NumD1` alone.
- Not established: level 1 and level 2 of (D1); the `SAHypT`-internal hypotheses (slope, chart, `hjw`, …) for the
  actual flow; pinning of the export; a full build. Do not describe (D1) or step 3 as closed.
