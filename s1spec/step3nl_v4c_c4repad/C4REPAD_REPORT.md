# C^4 re-pad stage: report (Dec 21, 2026)

Python only; no Lean file edited, nothing committed. All files in `/home/claude/s1spec/step3nl_v4c_c4repad/`.

## Verdict

**The re-pad closes everywhere it was gated.** With 147 certified literals raised to (certified C^4 value) + 1e-6 relative, every consumer
inequality passes in exact rationals, and the CURRENT cell tables A15/A125 and the HJW option-U/tail rows remain certified. So U, r1, rho, peak
and J are unchanged, and nothing downstream of the tables (S(A), NumD1, Lemma U, flux, H6) moves. Not yet compiled in Lean.

## A. Reruns on C^4 [certified]

- 36-step chain (`chain.py`), each step under a namespace overlay (real trees not written), RSS watchdog, peak RSS 208.5 MB over all runs.
- Baseline (C^3, `c3_1`) reproduces the pinned outputs; differences are <= 5.7e-16 relative rounding plus untagged float eigenvalue fields (`out/cmp_c3_1_pinned.json`). All tags covered.
- C^4 runs `c4_1`, `c4_2` agree in every numeric field apart from timing (`out/cmp_c4_1_c4_2.json`). `nlin_E2` needs GROUP=100 to reproduce its pinned file.
- Import search (by grep over sources): c2_t3d, c3_modx, c4_hardy, agent_int v3/c4switch, flux2/chart4_shell, n1_chart, b0_dprof, GS_boot, h1/win already use the C^4 functions; c1/c2/c3/c4 reproduce their pinned values here. No C^3 use was found outside step3nl / step3nl_v4 / step3nl_v4c.
- 634 tags cite recomputed files: 453 covered on C^4, 181 not. Largest excess 7.66e-6 relative (NF3), then NF7 3.7e-6; the rest <= 5.5e-7.
  The 181 = 143 certified fields + 38 composites. Four more certified fields (r1lo/hi, g33Llo/hi) change through the strip widening: 147 changed.

## B. Classification (`out/classify.json`)

| set | literals | PROVABLY FALSE | TRUE on C^4 [certified] | undecided |
|---|---|---|---|---|
| the 73 of the transfer stage | 73 | 0 | 52 | 21 |
| all changed certified fields | 147 | 0 | 52 | 95 |

- TRUE: a finer-subdivision run of the same producer (`refine.py c4 20 200 2`) gives a certified bound below the CURRENT literal: 44 cubic, 2 alin, 6 strip-drift fields (smallest room 3.0e-4 relative, CF4_012). These failed only through interval slack.
- Undecided: the producers give only upper bounds, or (r0, r1, g33L, gB, c23) boxes that overlap the literal, so neither truth nor falsity is proved. No lower bounds were computed. "0 provably false" means none was shown false, not that all are true.
- The 38 composites are not certificate premises: Lean proves them from the ingredients (ModArith / E02Arith). They are kept.

## C. New literals

`out/CHANGE_LIST.md`, `out/changes.json`. Padding 1e-6 relative over the C^4 value (12-digit outward rounding); no literal needed a smaller pad. ModM composite nodes are recomputed by the generator.
Headroom: pads of 1e-5 and 1e-4 also pass the ModArith, E0, E02Arith and HJW-Phi gates (scratch runs; the cell B&B was not rerun at those pads).

## D. Consumer gates (exact rationals unless noted; `gates/`, `out/gates/`)

| gate | result | tightest |
|---|---|---|
| 1656 ModArith facts (`arith_recheck`), and Arith `show` lines = facts (`show_check`) | 0 fail | qblSup 5.09e-5 (its inputs unchanged); SF_ab_al 9.03e-4; SF_beta_al 9.15e-4; FNEED 9.45e-4; NEEDE 1.36e-3; copositivity 1.98e-3 |
| NumModFF, 48 nodes | pass | AGL equality (0 by design) |
| E0_mod nodes (`gate2b_copy`) | pass | PI3 14.9 % |
| E02Arith (`arith_exact`) | pass | 1/AG_MIN <= CB1 4.7e-16, XW 8.6e-17 (inputs unchanged) |
| signs of modC/e02C/eiC, `cells_literals` (`misc`) | pass | - |
| stepCheck / tailCheck, both tables (`recheck2`) | pass, table untouched | - |
| HJW PhiL facts, constants, slopes (`lean_arith`) | pass | PhiL(aU) 4.1e-11, PhiL(aT) 1.6e-10; slopes 1.6e-5 |
| cell rows U, anchors, HJW r1 + radial at q = 256 (`decide.py`, float-interval B&B, 23 rows + 2 radial) | all certified, double run identical | every row about 5.0e-4 absolute in the rate |

- ModArith's own rounding nodes have about 1e-9 room by construction and are regenerated with the constants.
- PhiL is insensitive to the changed fields: GABN +0.9 % still passes.
- eiC has no changed field; every AEq table constant is unchanged. A grep of the changed literals finds no hard-coded duplicate elsewhere.
- The B&B uses the verifier's own bounding functions at doubles dominating the new literals; it is not an independent evaluator.

## E. Lean change (NOT applied)

| file | value lines | tag lines |
|---|---|---|
| `E02S/Const.lean` | 58 | 214 |
| `ModM/Const.lean` | 571 (89 certified, 482 derived) | 136 |
| `ModM/Arith.lean` | 1272 `show` lines (generated) | 0 |

- Ready files: `final/`; line patches: `out/patch/`; field list with line numbers: `out/CHANGE_LIST.md`. `Chain.lean` and `HDefs.lean` come out unchanged.
- Generator: `repad.py` (calls `modm/c4/gen_c4.py`), then `finalize.py`; second run byte-identical. On C^3 data the generator reproduces the repository's ModM files.
- Statements: Arith is identical up to numerals. numerics_table on `final/`: 374 OK, 0 FAIL, unpinned.
- Recommendation: **edit in place.** e02C/modC are named by some 240 modules, so parallel files would duplicate most of the ModM/E02S/Glue tree.
- Recompile: 242 modules (`out/consumers.json`), including HairclipMain, MainL, MainC and MainPi. EIS, SA, SAD1 constants and LemmaU numerics are not edited.
- Tags: the 12 kept composites in these files keep their old tag, as do 26 in EIS/ConstS and Cells/Table. Their cited C^3 floats are 3e-11 to 1e-8 below the C^4 ones; suggest a docstring "proved by ModArith".
- Before `--require-pin`: copy `out/cert/` (39 files, 2.1 MB) into the repo and pin this stage. The new tags point there.

## Not covered

- Lean compile of the three files; 95 literals undecided at their OLD values (irrelevant after the change).
- Premises outside this chain (ArmEnd/Ramp/Core, GS2Sups, TipS) belong to `step3nl_v4c_premises`.

## Isolation check

`out/manifest_check_final.json`: 1291 distinct files listed in manifests v38-v41 re-hashed in the real tree. Two mismatches, both repo Lean files last modified on
Dec 17, before this stage (`LemmaU/Spec.lean`, `TipRay/ChartNum.lean`); three relative Lean paths not resolved by the checker. No file in step3nl, step3nl_v4,
step3nl_v4c, step3, s1_tight or s1_cap was modified on Dec 21 after 14:00.
Control: `decide.py` at the old constants (`out/decide_pinned_control.json`) passes too; the certified point rates rise by 3.6e-9 to 1.8e-8 at the new ones, against the 5.0e-4 room.
