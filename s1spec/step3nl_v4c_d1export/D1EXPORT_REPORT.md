# d1_export stage (tag v4c_d1export): report

27 Nov 2026. Approved by Micah (Nov 27). Spec: `writeup/lean_wp/WP23a_U0/U0_REPORT.md` §5 and `WP23a_DESIGN/DESIGN_D1.md` §3.1, corrected by `R_CONV/REVIEW_CONV.md` R-1/R-2 and `CONV_FIX2/LOG.md`.

**Result:** all 77 Num fields of the Lean (D1) tree (levels 0, 1) are certified [cert, arb, outward]. With the exported literals substituted, every level-0/1 `SAlit` target still passes (19 targets + 3 F7 boxes; crude zones pass with the F3 field). Both scripts were double-run byte-identical. No Lean file was touched; `SA/Consts.lean`, `SA/Defs.lean` and `SAD1/ChartTrue.lean` are read only. Nothing outside this directory was written (checked by `find -newer`; the newer files under `writeup/lean_wp/TRUE_READ`, `R_CONV2` and `lean_plan/tools/closure_cache.json` belong to other agents). This does not close step 3 or (D1).

## 1. What is certified (`d1_export.py` → `out/d1_export.json`)

| family | n | how |
|---|---|---|
| F1 `NumFab` | 32 | `weights_exact.sup_rat_arb`, 600 cells, prec 200 |
| F2 ramp | 20 | the chain's 1200 ramp cells (`ramp_rep.Cells`, `tenc`, `sup_tab`, unmodified), with **Lean's coefficient lists** |
| F2 aux | 5 | `assembly_arb.infl_tab(0/1)` (1500 cells), `frm_tab(400)` |
| F3 zone | 1 | level-1 [250,350] z₂² coefficient, symbolic form (below), 512 cells |
| F4 outer | 9 | HF (`weights_t2.py:162-170` loop, verbatim); `sup_rho` and 7 class sups on `outer_L2.Cells` (1200 cells), with Lean's coefficient lists |
| F5 sliver | 4 | max(f12 `G_needed` (pinned), G on σ ∈ [14 − eR(Lean), 16.25 − X0lo]) (REVIEW_CONV R-1) |
| F6 forcing | 3 | `r3_forcing.feps2(j,14,700,28,α₁)`; I_int in closed form |
| F7 profile | 3 | `arlib.U_of_y` |

- **Coefficient lists.**
  - Lean has no Num structures yet: a grep for NumFab, NumRamp, … in `Hairclip/` finds nothing. Only `SA/Consts.lean` holds Lean literals, and the replay parses those.
  - So the lists are **defined here**: the replay's Lean-mode tree (F1 literals + Consts literals, arb prec 45, Mathlib d9 log 2), summed per basis function D[m,q] and rounded outward to 14 digits.
  - Each field carries its `comps`, a `function` text and a `comps_sha256`.
  - Lean must (a) use these lists verbatim and (b) prove true coefficient ≤ literal for each entry; (b) is not done here.
  - The basis functions and weights keep `log 2` symbolic (exact arb ln 2 on the cells).
- **F3 form.** Y(t) = Σ_{s=a,b} (A_s + Af_s/log 2)χ_s + B_s√χ_s·q + C_s·q², with χ_a = cos²(π/2·S), χ_b = sin²(π/2·S), q = π|S′|/log(7/5).
  - This is the exact quadratic-form decomposition of `weights_t2.alloc`: checked at 4 test points (χ, q, η′).
  - It also agrees with the replay's `cellvals` at 201 points t to ≤ 9.2e-12 relative.
- **Per field:** `raw` (smallest double ≥ the certified upper end), `lit` (14-digit decimal ≥ raw), `arb_ball`, `lean_field` (proposed names, e.g. `NumRamp1.q_1_1`), `cert_tag` in the numerics_table format, a regression, and the margin against the U0 (v1) and CONV_FIX2 (v2) replay literals.
- **Tags:** all 77 resolve with numerics_table's own `read_raw`, with raw equal and lit ≥ raw exactly (`tools_tagcheck.py`, `logs/tagcheck.log`). They cannot yet be matched to Lean declarations, because there are none.

## 2. Regressions and margins

- **Ramp and outer:** chain ≤ raw ≤ chain·(1 + tol) holds on the same cells.
  - Measured: 8e-14 to 3.3e-13, except `q/1/1` at 8.3e-12 (tol 1e-10, because d9 ln 2 enters through the level-1 foot, U0 G0-2).
  - Squared tables use tol 2e-11.
- **Same-code fields:** HF, sup_rho, F1, F5 and I_int reproduce the chain exactly. F6 agrees to its 15-digit print.
- **Against the v2 replay literals:** export lit ≤ replay lit for 76 of 77 fields, by 0 to 5e-12. The exception is `F4/outer/1/cls13/sup_w2_over_Theta`: it is **9.1e-14 above**, because of coefficient rounding inside a squared table. The replay below absorbs it.
- **F1:** 3 literals are one 14th digit *lower* than the replay's. The replay rounded `arb(v)` at prec 45 first.
- **F3 finding.**
  - The chain's 64-cell cover overestimates this sup by about 8 % (interval dependency of χ and q on a cell). The replay inherited that.
  - Certified on 512 cells: **858.52715389352 ≤ Ỹ_O = 928.45002681298**, room **8.1e-2**. The U0 report had 1.2e-10.
  - On the chain's 64 cells the decomposed function gives 928.4500220 vs chain 928.4500268 (−5.2e-9; tol 1e-8).

## 3. Replay with the exported values (`d1_replay_v3.py` → `out/d1_tree_v3.json`)

- **What it is:** a copy of `d1_replay_v2.py` with F1 taken through `sup_lit` and F2–F7 through `field()` from `d1_export.json`. It asserts that all 77 are substituted and that tree fields = export literals.
- **Result:** G0 targets level 0 **PASS** and level 1 **PASS**, plus the 3 F7 boxes. Crude zones pass; level 1 [250,350] passes with the F3 field.
- **Room / pad (pad 1e-9), unchanged vs v2 within 1.6e-13** (replay values change by −1.6e-13 to 0):

| target | room/pad |
|---|---|
| Dsrc1 | 0.9940 (tightest) |
| Ds0 | 0.9950 |
| Ds1 | 0.9960 |
| Dsrc0 | 0.9980 |
| all others | ≥ 1.0000 |

  Full table: `logs/margins_v3.txt`.

## 4. Inputs and pins

44 inputs with sha256 (args block). 17 are pinned in manifest_v38 (be909bbf), and each is asserted equal to its pin. That covers the chain outputs `weights_t2.json`, `ramp_rep.json`, `outer_L2.json`, `asm_design_N2ref.json`, `hjw_rep.json` and `A_interface.json`, plus `arlib.py`, `assembly_rep.py`, `assembly_arb.py`, `r3_forcing.py`, `v36cfg.py`, `n1_chart_fin13v4c.json`, `b0_dprof.json`, `f12_sliver.json`, `f12_sliver_v38.py`, `lemmaS_F10p_M0.52.json` and `cap_F10p.json`.

**Not yet pinned (for a later manifest stage):**
- **Chain helper code:**
  - `t2_A/rigor/{ramp_rep.py 461caab0, outer_L2.py 1e6a3999, weights_t2.py ed87327e, weights_rep.py 38fe9a8e}`;
  - `t2_A/base_ibp/rigor/{weights_exact.py ef601afc, arbio.py dbf20c5e}`;
  - `t2_A/base_ibp/{lemmaS_B3.py 71637489, lemmaS_F1.py 08cc332a, lemmaS_L4terms.py 65ecceee, lemmaS_interval.py 9203d04b, lemmaS_prop1_bounds.py 4265ea18, lemmaS_prop1_sym.py cbbc172a, run_F1.py 59fefb07}`.
- **Chain data:** `base_ibp/rigor/{tables_exact.pkl 861e3ac8, weights_exact.json 0d17e927, ramp_tables.json 764c4172}`, `r3/r3_forcing.json 2ceae90c`.
- **Replay and tree files:**
  - `WP23a_U0/tools/d1_replay.py b2f73ee6` and `WP23a_U0/out/d1_tree.json 65aba96b`;
  - `CONV_FIX2/replay/d1_replay_v2.py bcc094c5` (= `lib/` copy) and its `out/d1_tree_v2.json f3b31bfb`.
- **Lean sources read:** `SA/Consts.lean 9767f67c`, `SA/Defs.lean 5af33251`, `SAD1/ChartTrue.lean 979bb798`.
- **This stage:** `d1_export.py`, `d1_replay_v3.py`, `out/d1_export.json b0851f5b`, `out/d1_tree_v3.json c466bfb7` (see `SHA256SUMS`).

## 5. Not done / owed

- The Lean Num structures and functions do not exist. When they are written, their coefficient lists and function forms must equal `comps` / `function` (compare `comps_sha256`).
- Lean still has to prove true coefficient ≤ literal (from the F1 literals, Consts and the d9 log 2) for every F2, F3 and F4 entry.
- The `lean_field` names are proposals.
- Level 2 is out of scope (WP-23b). `frm_tab/3` is exported anyway, because it is in the 77.
- Pinning of this stage and of the helpers listed in §4 is owed.

## 6. Run

```
cd /home/claude/s1spec/step3nl_v4c_d1export
(ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B d1_export.py)      # 12 s, 111 MB
(ulimit -v 800000; PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 nice -n 19 python3 -B d1_replay_v3.py)   # 2.5 s, 87 MB
python3 -B tools_tagcheck.py; python3 -B tools_margins.py
```
First-run copies are in `out/run1/`; `logs/*_run{1,2}.log` are identical.
