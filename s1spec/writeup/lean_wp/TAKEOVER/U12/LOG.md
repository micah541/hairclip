# U12 log (Lemma U units U1 + U2), Dec 9-10 2026

## U1: install NumUHair*
- Copied generator output (`step3nl_v4c_uexport/out/lean/`, shas match export) into `lean/CWFlow/Hairclip/LemmaU/`.
- Basis, Comps, Sweeps compiled rc=0 (25 s, 25 s, 35 s; commit never below 10 GB).
- **NumUHair.lean failed: unterminated comment.** Lean comments nest; the derived-literal docstrings contain the arb
  ball text `+/- r`, whose `/-` opens a nested comment. Generator `esc` escaped only `-/`.
- Patched copy `U12/tools/gen_numu_u12.py` (original export tool untouched):
  1. `esc` also maps `/-` -> `/ -`, and is applied to the arb ball text (24 derived docstrings only);
  2. numerics_table --strict: `ell1_lo` tag `dir=lo` -> `dir=down` (tool vocabulary up|down|exact);
  3. the 4 sweep-list tags (`key=sweeps/G/k (list)`, no raw/lit -> legacy + UNREADABLE) replaced by full-tuple tags on
     the `SWlist_k` defs: `key=sweeps/raw_upper/k raw=(2817 certified upper ends) lit=(2817 list literals) dir=up`;
     the structure fields `SW_k` keep a plain docstring pointing to the def (no second tag).
- Double generation byte-identical (gen1 = gen2). Basis/Comps unchanged vs export; Sweeps and NumUHair differ only in
  docstrings (no Lean term changed).
- numerics_table --strict on the 4 files: 144 rows, 144 OK, 0 FAIL, 0 UNREADABLE, 0 legacy (unpinned: expected, pin stage open).
- Recompiled Sweeps 35 s, NumUHair 25 s, rc=0 (warnings: dupNamespace only, generated names `NumUHair.NumUHair.*`).

## Full-tree numerics_table (--strict, root /home/claude)
- 1367 rows: 1361 OK, 3 FAIL, 3 UNREADABLE, 14 legacy; all 144 NumUHair rows OK. The 3 FAIL + 3 UNREADABLE are
  pre-existing, in `TipRay/RampBoxDefs.lean:15,19,23` (wR0, wR1, wR2: decimal literal below the exact certified
  double by < 1 ulp; second clauses `c.ir_sset1_KR16`, `c.far_sI1`, `c.far_sI2_sliver` unreadable). Not touched here.
  Output `numerics_table_full.txt`; the 4-file run `numerics_table_numu.txt`.

## U2: launch_statement
- Design: `Spec.lean` not edited. `NumUHair Q` is about an abstract record `Q : UHairTrue`; the meaning of the 36
  launch fields is fixed by new defs `c2True a b`, `c3True a b` (`LaunchDefs.lean`, exactly the paper's `c₂`, `c₃`
  as sups over the y_c-cell, `sSup` of a compact continuous image, bounded-above proved) and the predicate
  `LaunchLink Q` (generated, 36 conjuncts `true ≤ Q.field`). Generated parts by `tools/gen_launch.py` (cells sorted,
  contiguity of [56, 253] asserted).
- `Launch.lean`: `launch_cell` (Lemma launch (a) on one cell: cover [28, 379.5] by [28,60] + five windows, Ψ ≤ WDφ,
  per-piece sup bounds, (H2) via shellE 28 60 ≤ shellE 14 60, (H3) at y_w = y_k), 18 `num_i` (K2 arithmetic per
  cell from the NumUHair literals, norm_num), `cell_close`, **`launch_holds`**:
  `∀ Q, LaunchLink Q → ∀ B K, (∀ j<3, BhU j ≤ K.Bh j) → launch_statement (NumUHair Q) B K`.
  Integrability from `smooth_input B τ₁` only (integrand = continuous one on the open interval).
- `LaunchHair.lean`: `launch_hairK` (K = Cells.bsConsts T τ₁ hairK), `launch_bsCanon_hair` (the exact antecedent
  form of `endgame_handOff''''`).
- Float sanity check of the definitions against the literals (`tools/float_check_launch.py`, dense grids, not a
  certificate): max grid value / literal = 0.999999986 (c2), 0.999999919 (c3): definitions match what the export
  certified (c2 sup at the cell corner y_c = a, y = 60).
- Min (K2) room at launch: level 0, cell [168.67, 185], ×1.026 (exact arithmetic, norm_num).
- Spec literal differences: none used. launch_statement involves only BhFine-free quantities; the zone-III pad,
  Z1R, GhatU, rampN2 of `Spec_lean.patch` do not enter `launch_statement`.
- Final sequential compile (compile_seq_final.log): all 7 rc=0; the only warnings are the 146 generated dupNamespace ones.
