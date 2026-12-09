# TAKEOVER build report: hairclip lean @ fa9efc4 (Dec 8, 2026)

Repo: C:\Users\micahw\hairclip (branch main, fa9efc4). Lean project: hairclip\lean (v4.33.1).
Nothing committed or pushed. Nothing inside C:\Users\micahw\agents\lean\CWFlow or \MM was modified.

## 1. Package reuse: WORKED (no Mathlib rebuild)
- All 10 git packages in hairclip `lake-manifest.json` have the same rev and URL as CWFlow's manifest. CWFlow's `.lake/packages/<pkg>` checkouts are at those revs, clean, and origin = the manifest URL.
- ShortTime: CWFlow uses the path dep `../MM`. `C:\Users\micahw\agents\lean\MM` is at HEAD 7b15b01b2d957ffa977396b3d555ad37b27cb515 (the hairclip pin), clean, and origin = https://github.com/micah541/parabolic-short-time-lean.
- Created 11 junctions with `mklink /J`: `hairclip\lean\.lake\packages\{mathlib,batteries,aesop,Qq,proofwidgets,importGraph,LeanSearchClient,plausible,Cli,DifferentialGeometry}` -> `CWFlow\.lake\packages\<pkg>`, and `ShortTime` -> `agents\lean\MM`. They are left in place.
- Dry run `lake build --no-build` on all 13 sinks: every out-of-date target was CWFlow.*.
- Builds rebuilt only CWFlow.* modules. After every build, `find -newer` over `CWFlow/.lake/packages/*/.lake` and `MM/.lake` found 0 files, and MM's git tree stayed clean.
- No lake update, lake clean or cache command was run.

## 2. Builds
All builds: LEAN_NUM_THREADS=1, `start /belownormal /wait /b`, one lake process at a time. Wrapper: tools/build.sh. Logs: logs/.

| # | target(s) | jobs | modules built | wall time | errors | sorryAx |
|---|---|---:|---:|---:|---:|---:|
| b01 | CWFlow.Hairclip.Prelude (light smoke test) | 2771 | 3 | 481 s | 0 | 0 |
| b02 | CWFlow.Hairclip.All6 (light; includes All..All5) | 3344 | 369 | 10640 s (~3 h) | 0 | 0 |
| b03 | 9 light sinks not reached by All6: Far.SlopeEqInst, Flux2.Flux2, Glue.EndgameCanon2, LemmaU.Profile, Sonnet.{EndgameNumbers,Gamma0Checks,RampBoxProof}, Traj.{JoinE02,StateBoxes} | 3377 | 65 | 2051 s | 0 | 0 |
| b04 | heavy: Curve.All, Curve.EndgameAll, HairclipGlue.FlowIend (FlowIend also covers C1Main, OfFlow, SymInst) | 10451 | 104 | 6496 s (~1.8 h) | 0 | 0 |

- Targets were chosen with tools/graph.py (graph.json). It computes the import graph of all 815 CWFlow modules. Inside Hairclip, HairclipGlue and Curve there are 13 sinks (modules no other module imports); every other module is in the closure of one of them.
- Coverage: all 815 tracked `lean/CWFlow/**/*.lean` files have a `.olean` (623 Hairclip, 4 HairclipGlue, 20 Curve, plus the library closure). No module failed.
- The four logs together contain 0 `error`, 0 `sorryAx` and 0 "declaration uses 'sorry'". Warnings are linter noise: 27, 1136, 1210 and 630.
- Heavy build: it started at 11.4 GB free commit and finished without a memory stop.
- No tracked .lean file changed between 15:24 and 21:04 (the build window), so b01–b04 built exactly fa9efc4.

## 3. Final up-to-date check: rc=3, explained
`--no-build` over the 13 sinks at 21:16 reported Glue.BootstrapInst and LemmaU.Closure out of date. Cause: a concurrent agent edited five tracked files in place at 21:05:21, 60 s after b04 ended: Glue/BootstrapInst, Glue/LateClosedInst, LemmaU/B3bcStrict, LemmaU/Closure and LemmaU/Spec (presumably the planned wave-0 B-hat literal batch). Those files and their dependents need a rebuild once that batch is done. The untracked WIP files (Flux2/ConstsR, Flux3/*, SA/ConstsR, SA/LeafR, SAProof/LeafBoxR, SAProof/LeafR, TipRay/*, Traj/{AlphaODE,EnergyRate,ModState,RepSlice,TrajCont}) are not in fa9efc4 and were not built here; 12 of them have no .olean (olean_missing.txt).

## 4. Checks (all run on fa9efc4 content, before the 21:05 edits)
- Axiom guards (tools/guards.py, guards_scan.txt): 1562 `#guard_msgs in #print axioms` in 420 files.
  - Expected messages: 1561 are [propext, Classical.choice, Quot.sound] (3 of them line-wrapped), 1 is [propext, Quot.sound] (Sonnet/Gamma0Checks), and 1 is "does not depend on any axioms". None expects sorryAx.
  - A failed guard is a build error, and every build had 0 errors, so all guards passed.
  - There are also 7 `#print axioms` without a guard; the build logs contain no sorryAx.
- Forbidden tokens (forbidden_raw.txt) over Hairclip, HairclipGlue and Curve:
  - sorry 6, admit 4, native_decide 8: all occur only in doc comments ("No sorry/admit/...");
  - `axiom` declarations 0; implemented_by 0;
  - **maxHeartbeats: 1 real use**, `Glue/LateClosedInst.lean:134` (fa9efc4; line 131 in the current edited copy): `set_option maxHeartbeats 1600000 in`. This breaks the old plan rule (an earlier housekeeping round removed a similar one).
- `numerics_table.py --strict`: run from the repo root, nice 19, ulimit 800 MB, 20 s, no path change needed. Result: **1079 cert rows (1066 tags), 1079 OK, 0 FAIL, 0 UNREADABLE, 0 legacy, 0 not pinned.** (numerics_table_strict.txt)
- "NOT COMPILED" headers: only `HairclipGlue/FlowIend.lean` (header dated 2026-12-06). **It BUILT here** (b04). The header is stale, as GAPS.md says. No other file has a not-compiled/unbuilt marker.

## 5. Inventory
modules_inventory.txt lists lines per directory and per module, with heavy/light flags. The target dirs hold 647 modules and 147,016 lines: Hairclip 623, HairclipGlue 4 (all heavy) and Curve 20 (13 heavy). All of them were built.

## 6. Notes
- `git status` also shows HANDOFF_OPUS_FABLE.md modified: that is the main session's DO-NOT-FOLLOW banner, not this agent.
- Light builds here are slow (All6 took ~3 h, against 42 min on the other machine), probably because of /mnt/c I/O or memory pressure (2–3 GB free physical).
