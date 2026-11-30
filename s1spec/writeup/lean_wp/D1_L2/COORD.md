# D1_L2 coordination: forks, files, namespaces, interfaces

Goal: `SA_level_atT_2 : NumD1.NumD1 → NumD1L2.NumD1L2 → SA_level_atT SAlit 2` via `Asm2.SA_level_atT_2_of_PW2`
(needs `LevelBound2Spec`, `Forcing2Spec`, `∀ SAHypT, Src2 B τ' (src2 B)`, `∀ SAHypT, PW2 B τ' N2 (src2 B)`).
Statement layer (WP23b_S/R2/X, uncommitted, do not edit unless essential + logged): Asm2Stmt, Asm2Main, PW2Spec, PW2Q, PW2W,
NumD1L2*, DivAlg2, PW2Cross(Core). Spec reviews: R_L2S/REVIEW_L2S.md. Template: level 1 (D1_L1/, Asm1*, PW1*).

## Forks (one LOG_<X>.md each in this dir; tools/<x>_*.py; out/<x>_*.json; logs via tools/compile.sh)

| fork | files (SAD1/) | namespace | delivers |
|---|---|---|---|
| A (energy) | Asm2LB*, Asm2Forc* | `...SA.D1.Asm2.A` | `LevelBound2Spec` (level-2 energy identity incl. the c_ss cross term, transport k = −3, forcing pairing), `Forcing2Spec` |
| D2 (source) | PW2Phi*, Asm2Time*, Asm2Src*, Asm2Lit* | `...SA.D1.PW2.D2`, `...SA.D1.Asm2.S` | `PhiSpec PhiD PhiC PhiS` (Lemma Φ, true reading), `∀ SAHypT, Src2 B τ' (src2 B)` from NumD1, NumD1L2 (source tree, conversions, literals; Dsrc2 0.81 pad with d9) |
| B (base) | PW2Coef*, PW2Base*, PW2Sum* | `...SA.D1.PW2.B` | level-2 A-jet bounds (all boxes; **"COEF READY <sha>" line in LOG_B.md as soon as PW2Coef compiles**), `SumSpec2`, `BaseSpec2` on core [14,60], seg [60,350], O [350,700] |
| C1 (L4) | PW2L4* | `...SA.D1.PW2.C1` | `L4Spec2 LY2 LY3 LU fw of` (halves H1, H2 on [250,350]) |
| C2 (S33) | PW2S33* | `...SA.D1.PW2.C2` | `S33Spec LS2 LS3 LSU fw of` (rise [50,60], foot3/4, halves H3–H6 with wB/wB1); WsS ≤ 8.0014218296859, WsO − WsS ≤ 6.8055271469067 |
| D1 (ramp cut) | PW2Cut* | `...SA.D1.PW2.D1` | `CutRampSpec2` incl. Lemma P(i) point-term sign at y = 28 |
| D3 (outer cut) | PW2Out* | `...SA.D1.PW2.D3` | `CutOutSpec2 k0 k1 k2 dl` incl. point-term sign at y = 350 |
| M (main) | PW2Ytil*, PW2Split*, PW2Rate*, PW2Asm*, PW2Main*, PW2Final* | `...SA.D1.PW2.M` | Ỹ₂, Lemma L(ii) on z₂,z₃,z₄, rates, `pw2_of_specs` (parametric, uses `Asm2.crossSpec2_EA`, keeps the two ramp pieces), Nums2 + pre-check, then `PW2Final`: `pw2_holds`, `SA_level_atT_2` |

Constants that a fork derives are exact formulas (Lean `def`s from NumD1/NumD1L2 literals and rationals), mirrored exactly in
its python pre-check, which also writes them as exact rationals to `out/<x>_consts.json` (M consumes). Lean formulas = chain
formulas (`fix13_v37chain/t2_A/rigor/weights_t2.py`, `assembly_rep.py`, `ramp_rep.py`, `outer_L2.py`; export
`s1spec/step3nl_v4c_d1export_L2b/tools/l2tree.py`) unless a deviation is safe-side and logged.

## READY protocol
At the end of its work each fork appends to its LOG_<X>.md a section `## READY` with: theorem names and exact signatures, the
constant defs (name = formula, exact value), files + sha256, tightest rooms, open items. Its handback repeats this.

## Rules (binding)
New files only; never edit committed files; statement-layer files only if essential (log every edit, keep a copy in snap/).
Light imports (no bare `import Mathlib`); no sorry/axiom/native_decide/implemented_by/maxHeartbeats/admit (split declarations);
`#guard_msgs` axiom guards [propext, Classical.choice, Quot.sound] on main theorems; @cert tags for any new literal (prefer none:
use NumD1/NumD1L2 literals and the export tree nodes); compile only via `tools/compile.sh SAD1/<File>.lean <run>` (lq.sh 4000,
queued, 1 thread); no lake build, no commit; never leave lean.exe running. Python: `(ulimit -v 800000; nice -n 19 python3 -B ...)`.
Pre-check (exact rationals or arb outward) of every inequality BEFORE proving it; if a node fails or a room is negative: STOP,
write it in your LOG and hand back — do not weaken statements, do not change SAlit or literals, do not invent numbers.
Lints: lean_wp/R_K6/tools/int_lint.py, lean_wp/WP23a_L2/tools/int_plus_lint.py (compile.sh runs both),
lean_plan/tools/numerics_table.py --strict --lean-dir SAD1 (at the end).
Waiting for another fork's marker: use the Monitor tool with an until-loop on `grep -q 'COEF READY' LOG_B.md` (no foreground sleep).
