# WP-23a unit U0 / gate G0 (levels 0 and 1): report

26 Nov 2026. Design: `lean_wp/WP23a_DESIGN/DESIGN_D1.md` (§0.2, §2.5, §2.9, §3, §5 R-5/R-6, §6 FC-1/FC-2).

Scope:
- No Lean was written or compiled.
- No certified export stage was created. `d1_export` was **not** written or run; its specification is in §5.
- Read-only on the chain and on SA/. The only files written are in this directory (checked by `find -newer`).
- Step 3 is not closed by this, in Lean or on paper.

Labels: [cert] means arb, outward, from the chain's certified objects. [replay] means this script's Lean-shaped tree. [est] means an estimate.

## 0. G0 verdict

| level | roots ≤ `SAlit` | crude zone route | verdict |
|---|---|---|---|
| 0 | all 9 targets pass (+3 F7 box checks) | passes. `[250,350]` Ỹ-check by convexity, no field. | **PASS** |
| 1 | all 10 targets pass (+3 F7) | passes, except the `[250,350]` Ỹ-check, which needs **one zone field** (F3) | **PASS, with 1 F3 field** |

Every root lands below its `SAlit` literal. The 10⁻⁹ RC1 pad is consumed by at most 1.5·10⁻¹² (Dsrc₁, with the Mathlib d9 log 2 enclosure). The Lean tree is the chain's tree: FC-2 differences are ≤ 1.8·10⁻¹², apart from the log 2 widening (§3).

## 1. Model (`tools/d1_replay.py`)

- **Leaves.**
  - Certified sup fields are evaluated at arb prec 200 with the chain's own cell code, then replaced by 14-digit decimals rounded outward (relative excess ≤ 10⁻¹³).
  - Ramp and outer sup fields are sups of Σ cᵢ|Dᵢ(t)|w(t). The script computes Lean's coefficient list c^L and the chain's list (both arb), and sets field^L = lit(chain table·(1+δ)), squared for Young tables, with δ = max cᵢ^L/cᵢ − 1. This is valid because every cᵢ ≥ 0. Measured δ is 5·10⁻¹⁴ to 3·10⁻¹³; it is 1.3·10⁻¹¹ for `q/1/1` (log 2, §3).
  - Input constants are the **SA/Consts.lean literals** parsed from the Lean source: J, s, κ_J, ā, β̄, c₁W, the d tables incl. slivers, and the N1 chart constants. They are not the chain doubles.
- **Tree.**
  - All derived nodes use arb at prec 45, which rounds outward by ≤ 5.7·10⁻¹⁴ per operation. This is stricter than Lean, which is exact between literal nodes.
  - Named nodes (Ĝ, footw, slack, Yc, D, F2, κ, …) are additionally rounded to outward 14-digit literals.
  - Point parameters (η, l, μ, δ shares) are the replay's rationals.
- **Irrationals.**
  - log 2 ∈ [0.6931471803, 0.6931471808] (`Real.log_two_gt_d9` / `lt_d9`); a `--ln2 d16` variant is also run.
  - π ∈ [3.141592, 3.141593].
  - Zone logs use only 1 − 1/x ≤ log x.
- **Chain code reused unmodified, by import:** `weights_t2.{Reg, alloc, piece_constants, ghat}`, `ramp_rep.level_terms`, `outer_L2.level_classes`, `assembly_rep.assemble`. Their module globals are patched to the Lean values.
- **Records.**
  - `out/d1_tree.json` holds targets, 50 nodes, 77 fields, zones, FC-2, deltas and an args block with input sha256.
  - The run is double-run byte-identical (`out/run1/`), at 84 MB and about 2 s per run.

## 2. Targets (levels 0, 1)

`margin` = SAlit/replay for upper bounds and replay/SAlit for lower bounds, exact. The SAlit pad is 1+10⁻⁹.

| target | rel | replay [replay] | SAlit | margin − 1 |
|---|---|---|---|---|
| gp0 | ≥ | 0.242926424882064 | 0.242926424639 | 1.001e-9 |
| Dsrc0 | ≤ | 1.808649164256e-7 | 1.80864916607e-7 | 1.003e-9 |
| Ds0 | ≤ | 8.738272649193e-10 | 8.73827265793e-10 | 1.000e-9 |
| F2_0 | ≤ | 3.593123915418e-13 | 3.59312391902e-13 | 1.002e-9 |
| kap00 / kap01 / kap02 | ≤ | 5.8425105579e-9 / 1.7028235148e-9 / 0 | 5.84251056371e-9 / 1.70282351654e-9 / 1e-20 | 1.000e-9 / 1.005e-9 / – |
| gp1 | ≥ | 0.241064546995503 | 0.241064546754 | 1.002e-9 |
| Dsrc1 | ≤ | 9.829939347154e-5 | 9.82993935697e-5 | 0.9985e-9 (d16: 0.9997e-9) |
| Ds1 | ≤ | 5.260200362014e-8 | 5.26020036728e-8 | 1.001e-9 |
| F2_1 | ≤ | 3.819774929110e-13 | 3.81977493293e-13 | 0.9999e-9 |
| G10 | ≤ | 0.591777813346198 | 0.591777813938 | 1.000e-9 |
| kap10 / kap11 / kap12 | ≤ | 4.9830123e-11 / 3.4363773805e-8 / 6.787048554e-10 | literals | 1.000e-9 / 1.001e-9 / 0.9998e-9 |
| retained_j ≥ rExp = 1.249 (j = 0, 1) | ≥ | 1.25 (exact: 2 − B_c − used/a_c) | 1.249 | 8.0e-4 |
| D_window_const_j ≤ Dsrc_j | ≤ | – | – | 2.0e-2 / 2.2e-3 |
| F7: U(α₁,60) ≤ 1/20, U(350) ≤ 0.08, U(700) ≤ 0.162 | ≤ | 0.012996 / 0.079169 / 0.161060 | – | 2.85 / 1.05e-2 / 5.8e-3 |

The leaf margins C0/C1 at k = 0, 1 were not re-read (the design flagged them; WP23a's leaf proof covers them). They are unaffected, because the inputs are the SAlit literals.

## 3. Findings

- **G0-1. Ỹ on O is pinned by a fine-cell sup, and κᵒ has no room.**
  - The interpolation remainder Ỹ_O·sup_ρ carries 53 % of κᵒ₀₀ and 69 % of κᵒ₁₁ [cert, `outer_L2.json`]. So Lean must use the chain's Ỹ_O = plateau_O (121.0124411194 and 928.4500268130; replay literal +≤10⁻¹³).
  - Ỹ_O is the chain's 64-cell sup on `[250,350]` × (1+10⁻¹²). The crude one-cell bound gives 193.9 and 1183.3 [replay].
  - Level 0: there is no localised identity (L4 = S33 = 0), so the coefficient is χ_a A + χ_b B with χ_a + χ_b = 1. Hence it is ≤ max(85.63, 108.24) < 121.01 (convexity, one Lean line). **No field.**
  - Level 1: the L4 'k' products carry q² terms (q = |χ′|/√χ ≤ πS′/ℓ). The bound needs the cells, so **one F3 field** is required: `sup_t Ycoef₂(t) ≤ 928.4500268130` on `[250,350]`.
    - The replay's fine cells at Lean literals give 928.45002669762, which is 1.24·10⁻¹⁰ below.
    - The design's "zero zone fields" target is thus met at level 0 only.
  - All Ĝ-domination checks pass crude, with worst ratios 0.263/0.461 on `[40,50]` and ≤ 0.13 elsewhere (fine: 0.241/0.270).
- **G0-2. ln 2 (R-5), measured.**
  - With d9, the targets still pass, consuming ≤ 1.5·10⁻¹².
  - But d9 widens the level-1 L4 foot (`etap = 15/(8 ln 2)`) by 3.8·10⁻¹⁰. That breaks the chain's 10⁻¹² cushions of Y_c and plateau1 at level 1, so Lean must pick its own Y_c and plateau1 (+10⁻¹²). Both cost nothing visible.
  - It also breaks the design's FC-2 tolerance of 1e-11: `w/1/footw` and `asm/1/foot` move by 3.8e-10, `Ĝ_core,11` by 1.6e-11, `ramp_comm₁` by 1.4e-11, and ramp `q/1/1` has δ = 1.3e-11.
  - With a 16-digit log 2 (`--ln2 d16`), FC-2 is ≤ 9.4·10⁻¹³ everywhere.
  - Recommendation (a design choice for U3/U7):
    - field functions keep `Real.log 2` symbolic, so `d1_export` certifies them exactly;
    - for the derived-literal tree, either accept d9 or prove a 16-digit enclosure (about 100 lines, R-5);
    - the F3 field at level 1 must use the symbolic form, because its room is only 1.2·10⁻¹⁰.
- **G0-3. B_c equalities (R-6 b).** The chain's float step gives a B_c that is **above the arb lower bound** in these places [cert, chain mode, `bc_float_chain_mode`]:
  - all 64 cells of `[40,50]` and `[50,60]` at both levels;
  - the core B_c (11/20, 9/20);
  - the O B_c (31/20, 29/20).

  In every case the available fraction is an **exact rational equal to B_c**: used/a is exactly 2 or 3 Young products at 1/10 each, so avail = 2 − k/10 − 5/4 or 2 − k/10 − 1/4. This is an equality, not a deficit, and Lean's exact arithmetic proves it. The replay's Lean route takes B_c^O = avail − 10⁻⁶ (774999/500000, 724999/500000), which costs only the O zone ratio. There are **no float violations** on `[175,250]`, `[250,350]` or the (60,175] plateau. Level 2 (fix11 C-7 at r₂) is out of scope.
- **G0-4. m-pattern (R-6 a, SA:150), asserted** on `tables_exact.pkl` at levels 0, 1, 2:
  - m = 3 only on (j, j+1);
  - on (a, j+1) with a < j, m ≤ 2 (level 2: m ≤ 1);
  - on the top pair, m ≤ 2.

  So the IBPs of SA §2.6 are legal at levels 0, 1.
- **Observation.** The chain's zone sups are ball overestimates. At level 0, Ỹ_O = 121.01 against a true coefficient max of 108.24: a wide ball's upper end moves about 10⁻⁹ relative under 30-bit radius rounding. This is harmless, but replay and chain `supY` agree only in chain mode (reproduced exactly: 121.012441119306, 928.450026812022).

## 4. Num fields needed (levels 0, 1): 77, against the design's estimate of 110–125

| family | n | content (key in `out/d1_tree.json` `fields`) | certificate / source |
|---|---|---|---|
| F1 `NumFab` | 32 | `F1/<box>/{a,b}k`, k ≤ 3; boxes core 11/100, seg 3/20, O 1/2, ramp 1/20; sup\|∂ᵏ(1+p²)⁻²\|, sup\|∂ᵏ(−3p(1+p²)⁻³)\| | `weights_exact.sup_rat_arb` (600 cells); **not exported** today |
| F2 ramp | 20 | `F2/ramp/j/{q/k/m, topJ/m, clsXY/data/k/m, clsXY/young/m}` | `C/out/ramp_rep.json` `res.j.{q,topJ,classes_J}` × (1+δ) |
| F2 infl/frm | 5 | `F2/infl_tab/{0/0, 1/1}`, `F2/frm_tab/{1,2,3}` (m = 3 is used only at level 2: 4 needed) | `assembly_arb.infl_tab` (1500 cells), `frm_tab(400)`; inside assembly only |
| F3 zone | 1 | `F3/zone_250_350/1/Ycoef_sup` | weights_t2 `zone()` cells; `weights_t2.json` `levels.1.transition2.partition.supY` |
| F4 outer | 9 | `HF`; `sup_rho`; T2 `sup_w` (levels 0: (0,1), (1,1); 1: (0,1), (1,1), (1,2), (2,2)); T3 `sup_w2/Θ` (1,3) | `weights_t2.json` `outer_sups.HF`; `outer_L2.json` `sups.rho`, `res.j.classes` × (1+δ) |
| F5 sliver | 4 | `G_i`, i ≤ 3 | `assembly_arb.sliver_G` (64 v-cells) |
| F6 forcing | 3 | `Feps2/0`, `Feps2/1`, `I_int` | `r3_forcing.feps2(j,14,700,28,α₁)`, `assembly_rep.py:131`; `r3_forcing.json` |
| F7 profile | 3 | U(α₁, y) for y = 60, 350, 700 | asserts at `weights_t2.py:127` (no key) |

Lean inputs already in `SA/Consts.lean` (no new field):
- J0–J2, J4, s0–s2, s4, kappaJ;
- abar, betabar, c1W, and α₁ = 3/20000;
- dW0–3 + dWs0–3;
- rhoR, XR0–3, b22R, b32R, b33R, db22R, epsR.

peak, dR and chiR enter only at level 2 or in (d).

## 5. What `d1_export` would compute (not run; needs Micah's OK as a new certified stage)

The stage would be one process of a few minutes at under 800 MB [est]. It would read `d1_tree.json` (Lean's coefficient lists) and import the chain's `Cells`, `tenc`, `sup_tab`, `zone` and `sup_rat_arb` unmodified. Per key it would produce:

1. **F1:** 32 sups, as `sup_rat_arb` computes them.
2. **F2:**
   - the 20 ramp tables, recomputed on 1200 cells with Lean's coefficients c^L: jet-free pairs, plus Lean Ĝ^ramp_jk·G and Lean YC_{j+1}·ρ in q_k;
   - `infl_tab` j = 0, 1, and `frm_tab` m = 1, 2.
3. **F3:** the level-1 `[250,350]` coefficient sup on 64 cells with Lean's coefficients, keeping log 2 and π symbolic in the Lean function.
4. **F4:** the 7 outer class sups with Lean coefficients, plus `sup_ρ` and HF.
5. **F5, F6, F7:** as the existing code computes them.

Each key would carry raw, arb and the sha256 of its coefficient list. The assert `chain ≤ raw ≤ chain·(1+10⁻¹¹)` needs one tolerance change: `q/1/1` and the F3 key exceed 10⁻¹¹ if Lean's coefficients use d9 rationals, and pass if they use symbolic log 2 or d16.

## 6. `tools/gen_divform.py` (FC-1)

The signed identity **T_j = Σ C_ab z_a z_b + DΦ_j** is checked with an **explicit flux Φ_j**. Φ_j is built by replaying the chain's IBPs: j IBPs, then `reduce_terms`, then the `div_form` IBP. The **residual is 0** by exact expansion, both whole and per A_i.

- **Tables.** |co| equals `tables_exact.pkl` entry by entry: 26 monomials at level 0, 34 at level 1, and 63 at level 2 (also run).
- **Lemma P signs.** +4, +2, −2, as in `a3_signs.json`.
- **Ξ₃ (X3).** It does not occur in Φ_j, and occurs in no C_ab except (j, j+1).
- **Φ_j contents** (a polynomial with factor ε):
  - level 0: Ξ ≤ 2, A orders ≤ 1, z ≤ 3, 16 terms;
  - level 1: Ξ ≤ 2, A orders ≤ 2, z ≤ 4, 28 terms.
- **Sizes per A_i** (lhs terms / rhs ΣCzz + DΦ terms):
  - level 0: (6 / 12), (6 / 17), (6 / 32);
  - level 1: (10 / 32), (10 / 31), (10 / 30);
  - level 2: ≤ 15 / 57.

  All are within the design's ≤ 30/60 estimate.
- **Lean output.** `out/divAlg_L01.lean.txt` holds the six `divAlg_j_i … := by ring` statements as text for U4. They are **not compiled**.

The run is double-run byte-identical, at 72 MB and 0.5–1.6 s.

## 7. Not done / owed

- FC-3 to FC-7 (Lean-side checks) were not run, since no Lean exists.
- The level-2 replay belongs to WP-23b.
- The C0/C1 leaf margins at k = 0, 1 were not re-read.
- The transport, conversion and Lemma L steps are replayed only as the chain codes them; their analytic validity is the subject of U1–U8 and is not checked here.
- The hypotheses R-9 (`SAHyp.slope`, `RampChart`, `interp`, `hjw`) remain in force.

## 8. Files

- `tools/d1_replay.py` (`--ln2 d9|d16`) and `tools/gen_divform.py`.
- `out/d1_tree.json`, the production run (d9), and `out/d1_tree_ln2d16.json`.
- `out/divform_L01.json` and `out/divAlg_L01.lean.txt` (levels 0, 1); `out/divform_L012.json` and `out/divAlg_L012.lean.txt` (with level 2).
- `out/run1/`: the first-run copies used for the byte-identity check.
- `logs/*.log`, `logs/*.err` (maxrss).
- `U0_LOG.md`; `SHA256SUMS`.

Run:
```
cd /home/claude/s1spec/writeup/lean_wp/WP23a_U0 && (ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B tools/d1_replay.py)
```
Then the same with `tools/gen_divform.py`.
