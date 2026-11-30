# Lean catalogue: what is proved at CWFlow commit ac25485 (draft for an outside reviewer)

Status date: 30 Nov 2026. Read-only survey; nothing was compiled for this note.
**Step 3 is not closed, either in Lean or on paper.** This catalogue lists kernel-checked pieces and the hypotheses
they still carry.

## 0. Conventions, paths, build and check records

**Paths.**
- `L/` is the vendored copy of the sources, `<hairclip repo>/lean/CWFlow/`. Its `Hairclip/` directory has 546 `.lean` files; the whole tree has 736.
- `R/` is `s1spec/writeup/lean_wp/` (the work-package records and reviews).
- `P/` is `s1spec/writeup/lean_plan/`.

**Commit.**
- ac254853e1e3 (`R/HOUSEKEEPING6/commit_hash.txt`). It added 111 files: `E02S/` 45, `ModM/` 64, `Cells/E02SLink.lean` and `All6.lean` (`R/HOUSEKEEPING6/LOG.md`).
- The 111 files in `L/` match `R/HOUSEKEEPING6/SOURCES_SHA256.txt` (I re-ran `sha256sum -c`; rc=0).
- Earlier commits:

| commit | content | record |
|---|---|---|
| 3130aef | Curve | `s1spec/writeup/lean_bridge/full_build_Curve_All_3130aef.log` |
| 7dd55a8 | Endgame | — |
| b34c188 | All, OfFlow | — |
| 40142fe | All2 | — |
| a489cee | All3 | — |
| 090371e | All4 | `R/HOUSEKEEPING4/LOG.md` |
| 6f28928 | All5, SymInst | `R/HOUSEKEEPING5/LOG.md` |

**Vendored package.**
- `L/../lakefile.toml` has the roots `CWFlow.Curve.All`, `CWFlow.Curve.EndgameAll`, `CWFlow.Hairclip.All6`, `CWFlow.HairclipGlue.OfFlow` and `CWFlow.HairclipGlue.SymInst`.
- It uses Lean v4.33.1 and Mathlib v4.33.1, and requires `ShortTime` from git at 7b15b01.
- `L/../README.md` says the vendored copy itself was **not** built. The build logs below come from the original repo.

**Aggregators.**
- `Hairclip/All.lean` ⊂ `All2` ⊂ … ⊂ `All6`; each imports the previous one plus new modules.
- `All6` = `All5` + `E02S.All` + `ModM.All2` + `Cells.E02SLink` (`L/Hairclip/All6.lean`).
- The heavy glue (`HairclipGlue/OfFlow`, `SymInst`) is built as separate targets. No light file imports it (`L/HairclipGlue/SymInst.lean` docstring).

**Axiom guards.**
- The convention is `/-- info: '<name>' depends on axioms: [propext, Classical.choice, Quot.sound] -/` followed by `#guard_msgs in #print axioms <name>`.
- My grep of `L/` finds 1185 `#guard_msgs` (Hairclip 1150, Curve 31, HairclipGlue 4).
- Every `depends on axioms` message in the tree lists exactly `[propext, Classical.choice, Quot.sound]`.
- There are 0 `sorry` and 0 `axiom` declarations in `L/`. The only "sorry" is a comment at `Curve/N1.lean:6`, noting that the old `glue_seam` sorry was dropped and superseded by `CWFlow.rst_glue`.
- Records: 251 guards in the ac25485 file set (`R/UNITM_CLEAN/axiom_guards.txt`). The scans found 0 forbidden tokens (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`) in code (`R/HOUSEKEEPING6/forbidden.txt`).

**Lake builds** (Windows, 1 thread, below-normal priority, no `update`/`clean`/`cache`). Verbatim from `R/HOUSEKEEPING6/LOG.md`, with the user directory redacted:

```
cmd.exe /c "cd /d C:\Users\<user>\agents\lean\CWFlow && set LEAN_NUM_THREADS=1&& start /belownormal /wait /b C:\Users\<user>\.elan\bin\lake.exe build CWFlow.Hairclip.All6 > all6_build.log 2>&1"
```

| target | result | record |
|---|---|---|
| `CWFlow.Hairclip.All6` (29 Nov) | 3343 jobs, rc=0, 0 errors, 0 sorryAx, no guard failures | `R/HOUSEKEEPING6/all6_build.log` |
| `CWFlow.Hairclip.All5` | 3231 jobs | `R/HOUSEKEEPING5/LOG.md` |
| `CWFlow.HairclipGlue.SymInst` | 10409 jobs | `R/HOUSEKEEPING5/LOG.md` |
| `CWFlow.Hairclip.All4` | 3173 jobs | `R/HOUSEKEEPING4/LOG.md` |
| `CWFlow.HairclipGlue.OfFlow` | 10321 jobs | `R/HOUSEKEEPING/HK_LOG.md:13` |
| `CWFlow.Curve.All` | 10316 jobs | `s1spec/writeup/lean_bridge/full_build_Curve_All_3130aef.log` |
| `CWFlow.Curve.EndgameAll` | — | `s1spec/writeup/lean_m1/full_build_EndgameAll.log` |

Between commits, work was compiled one file at a time (`lq.sh`, raw `lean`, `autoImplicit=false`).

**numerics_table.py** is `P/tools/numerics_table.py`. Its default `--lean-dir` is the live `.../CWFlow/CWFlow/Hairclip`.
- What it checks: every `@cert` tag against its certificate file, in exact `Fraction` arithmetic, and the direction `up`/`down`/`exact`.
- Exit code: 1 on any FAIL or UNREADABLE row. `--strict` also fails on legacy tags; `--require-pin` also fails on certificate files that are not pinned in `FINAL_manifest_v38/v33/v32`.
- Usage line in the tool: `nice -n 19 python3 -B numerics_table.py [--markdown OUT.md] [--migrate OUT.txt] [--strict] [--require-pin]`.
- Invocation in the records: `numerics_table.py --strict --lean-dir SAD1` (`R/WP23b_S/LOG.md:125`) and `numerics_table.py --strict --require-pin --lean-dir …/SAD1` (`R/NUMD1/LOG.md:38`).
- Latest result: ModM 148 OK, E02S 227 OK, Cells 101 OK, 0 FAIL (`R/UNITM_CLEAN/CLEAN_REPORT.md`).
- Tag count: `L/Hairclip` has 1046 `@cert` occurrences in 17 files (grep).
- **Many certificate files are still unpinned.** The tool reports 147 unpinned files (`R/R_L2/REVIEW_L2.md` F-2), and 159 E02S rows are unpinned (`R/UNITM_CLEAN/CLEAN_REPORT.md`).

**Hypothesis kinds used below.**
- **(i) cert:** structures of numeric literals tagged `@cert`. The literals are checked by `numerics_table.py`. The certified values themselves come from python-flint `arb` runs outside Lean.
- **(ii) hand:** structural facts justified only on paper.
- **(iii) state:** bootstrap, box or regularity hypotheses about the trajectory. They are to be discharged by the assembly (WP-28), which does not exist yet.

**Shrinker.** S1 enters everywhere as an abstract `Shrinker` structure (`L/Hairclip/Shrinker.lean:59`):
- fields: smooth, unit speed, reflection symmetry, tip tangent, profile ODE, `sigmaTip` asymptotics and `rayDir`;
- profile enclosures enter only as hypotheses, e.g. `Num.TipS`, `SigmaTipBox`, `TipEncl`, `-2.25 ≤ S.sigmaTip ≤ -2.249`;
- no Lean statement constructs S1.

## 1. Catalogue by result group

### 1.1 Curve: well-posedness, maximal flow, L² criterion, n = 1 CDF (`L/Curve/`)

| theorem (file:line) | content |
|---|---|
| `cdf_exists` (`N1.lean:83`), `cdf_unique` (`:103`), `cdf_unique_up_to_reparam` (`:128`) | LWP and uniqueness of the repo's flow at n = 1 (`E1 = EuclideanSpace ℝ (Fin 1)`, `M = Circle`, `V = ℂ`) |
| `cdf_symmetric` (`:260`) | reflection symmetry is preserved |
| `flowVel_eq_neg_kss` (`N1Basic.lean:278`) | the repo velocity is `-κ_ss N`, i.e. it is CDF |
| `cdf_exists_maximal` (`Criterion.lean:84`) | maximal flow; `Tmax < ∞` ⇒ `∫κ² ds` is unbounded |
| `cdf_extends_of_bounded_energy` (`Criterion.lean:28`) | replaces the DKS Thm 3.1 extension step |
| `aNormSq_eq_curv_sq` (`Lift3.lean:29`), `IsFlow.lift_isCDF` (`Lift.lean:37`) | links the repo's `|A|²` and `IsFlow` to curves |
| `IsCDF.curv_sq_le` (`Energy.lean:349`) | `κ² ≤ K²/2 + K + E₁` |
| `exists_isLagImmersion_of_periodic` (`Periodic2Circle.lean:122`) | periodic regular curve ⇒ immersion of `Circle` |
| `cdf_maximal_shift`, `isFlow_glue_endpoint` (`MaxShift.lean:41,129`) | maximal time shift; gluing at an endpoint |

- Hypotheses: only analytic ones (smooth immersion, `IsFlow` class). There are no numeric hypotheses.
- These rest on the general CWFlow library, which `Curve.All` imports.
- Not in Lean: identifying the step-4 validated solution with this flow is the hand Theorem C-1 (§2).
- Review: `s1spec/writeup/lean_bridge/REVIEW_W7.md`, "Sound; no blocking finding". Its should-fix items S1–S3 were later closed by the full build and by `Periodic2Circle`/`MaxShift`, per the commit logs above.

### 1.2 Endgame M1 (`L/Curve/Endgame*.lean`; light port `Hairclip/EndgameCore.lean`; hair-clip assembly `Hairclip/M1*.lean`)

**Theorems.**
- `endgame` (`Curve/Endgame.lean:175`): a maximal CDF that is `Trapped` on `[t₁, T_f)` has `T_f = Tmax = T < ∞`, blows up at the rate `(T-t)^{-1/4}`, and only at `p⋆`.
- Also `endgame_of_immersion` (`:435`), `endgame_of_frameLaw` (`:453`), `endgame_hairclip` (`:464`) and `curv_bdd_of_isFlow` (`:152`).
- `M1.endgame_of_BS` (`Hairclip/M1Assemble.lean:146`) and `trappedL_of_BS` (`:82`). From bootstrap data they give:
  - `T - t₁ ≤ 2.1e-17`;
  - `|κ| ≥ 0.33 (T-t)^{-1/4}` within `(13.2 + C_p) λ` of `p⋆`;
  - `∫κ² ≥ 2.24/λ`.

**Hypotheses.**
- (i) `Num.TipS S` (`M1Tip.lean:29`, 5 `@cert`), `B.lam1 ≤ 6.75e-5`, and the `Numerics.lean` literals (`tip_*_const`, `rate_const`, `time_const`, proved by `norm_num`).
- (ii) The fields of `Trapped`: `frame_end`, `Tf_le`, `axis`, `tip`, `far`, `energy`, `scale`, `centre` (`Endgame.lean:74-109`). `M1Inputs` (`M1Assemble.lean:73-79`) supplies `frame`, `far` and `energy`; it also needs `P2cEnd` and `0 < t1`.
- (iii) `∀ τ ∈ modDom, Mem S D γ θ₀ B K τ` (bootstrap membership).

**Reviews.**
- `s1spec/writeup/lean_m1_review/REVIEW_M1.md`: "SOUND WITH FIXES", fixed in `lean_m1/M1_REPORT_v2.md`.
- WP-0 light port: `R/R1/REVIEW_R1.md`, OK WITH FIXES. Its acceptance (`OfFlow` reproduces the committed statement) passed per `R/HOUSEKEEPING/HK_LOG.md`.
- I found no dedicated review of `M1Assemble` in `R/R*`, `R/RC*` (grep).

### 1.3 Lemma O (`L/Hairclip/LemmaO/`, 28 files)

**Theorems.**
- `lemmaO_holds : lemmaO_statement` (`OFull.lean:153`), `lemmaO_core_holds` (`OCoreHolds.lean:27`), `mean_holds` (`Mean.lean:229`), `E1_holds` (`E1.lean:202`), `E3_holds` (`E3.lean:40`).
- Hair-clip corollaries `lemmaO_cone`, `lemmaO_far` (`OCoreHolds.lean:44,55`). Their constants are checked by `norm_num` (LemmaO/Numbers*; no `@cert`).

**Hypotheses.**
- (iii) `OHyp P t₁ h` and `P.CsBound Cs` (`OStatement.lean:47`): a graph solution on the cylinder with a priori bounds.
- (i)/(ii): none.

**Not proved.**
- Applying it arc by arc to the flow is H6 (§1.13), which is partial.
- The end-face condition for far members beyond 700λ₁ is unrecorded (`R/WP7/WP7_REPORT.md`).

**Review.** Statements: `R/R1/REVIEW_R1.md` and `R/R3/REVIEW_R3.md`, both OK WITH FIXES. I found no dedicated proof review [unverified beyond grep].

### 1.4 K5 join / w-equation / rescaled frame / charts

**Theorems.**
- `k5_join_v2 : k5_join_v2_statement` (`K5JoinV2.lean:105`). It is the identity `½ d/dτ V₀² = ⟨v, ζ(Lw+Φ_F+N(w)+M)′⟩_W` on `[10.25, 60]`; its derivative and continuity form is stated at `K5JoinV2Statement.lean`.
- Supporting results:

| theorem | file |
|---|---|
| `k5_join`, `k5_join_graphSign` | `K5Join.lean:33,175` |
| `wEquation` | `GraphOpMain.lean:22` |
| `normalGraphChart` | `NormalChartMain.lean:151` |
| `rescaledFrame` | `RescaledFrame.lean:90` |
| `graphGauge`, `arcPersist` | `Gauge/Gauge.lean:211`, `Gauge/Persist.lean:80` |
| `chart_family`, `gs_chart_joint` | `Lift/` |
| `Lop_eq_deriv_Fgr_zero` | E02S |
| `energyV0_identity` | `EnergyV0.lean:53` |

**Hypotheses.**
- (ii) The modulation ODE with `Aa, Ab, Aβ` C^∞ on an open set (P2′), and (GS°) tip charts along the path. Both are explicit premises of `k5_join_v2_statement`.
- (iii) `IsCDF I γ` and `|S.k x · u| < 1`.
- (i) None.

**Reviews.**
- `R/K5_VERDICT/K5_VERDICT.md`: GO WITH CONDITIONS.
- `R/R_WP15_16/REVIEW.md`: OK WITH FIXES (coefficients match the verifier; `Lop = dF(0)`).
- `R/RC2/REVIEW_RC2.md` (WP-15b): OK WITH FIXES. Open items: E-1 open-vs-one-sided interval at t₁ (text); E-2 chart only δ past 60; GS°-openness and evenness.

### 1.5 E_I lemma (`L/Hairclip/EIS/` statements, `EI/` level 0, `EI2/` level 2, `K6/`)

**Theorems.**

| theorem | file:line |
|---|---|
| `EIJoin.ei_level0 : EI_level0_statement` | `EI/Level0.lean:36` |
| `ei_hair_level0` | `EI/Level0.lean:144` |
| `EI2.ei_level2` | `EI2/Level2.lean:165` |
| `ei_lemma : EI_statement` | `:259` |
| `ei_hair : EI_hair_statement` | `:262` |
| `energyV2_identity`, `t1_level2` | `EI2/All.lean` guards |
| `ei_level0_T123` | `K6/HairT13.lean:80` |

**Hypotheses** (from `EI_hair_statement` in `EIS/`).
- (i) `NumEI S D B`, built from `NumEIW` (`EIS/NumW.lean:27`, 44 `@cert`) and `NumEIT` (`EIS/NumT.lean:24`, 96 `@cert`). The constants are in `EIS/ConstS.lean`/`ConstT.lean`, and `K6/NumericsK6` supplies `Garding`, `WeightSups`, `T2IR`. Example tag (`EIS/ConstS.lean`):
  `@cert file=/home/claude/s1spec/step3nl_v4/agent_int/v2/v2_T4_P2_0.25.json key="sup/*/%2Dmu1 (min over regions of -value)" raw=0.15552264661840653 lit=0.1555226466184065 dir=down kind=c`
- (i/S1) `-2.25 ≤ S.sigmaTip ≤ -2.249`.
- (iii) `EIReg D B w`, `SupHyp w P`, `EIBox S α w`, `BeBox eiC w`, `ModBounds eiC α a b β …`.

**Not proved.**
- The flux terms `K0OR`, `K2OR` stay explicit on the right-hand side; their bound is the flux lemma (WP-24, §2).
- Discharging `EIReg` from U-1: bridge `eiReg_of_U1ConclX` exists; for the full chain see §1.8.
- The V-1 sliver certificates (stage `step3nl_v4c_sliver`) are unpinned.

**Reviews.**
- `R/RC5_WP21c/REVIEW_RC5_WP21c.md`: OK WITH FIXES; level 2 statements faithful, true, non-vacuous.
- `R/RC2/REVIEW_RC2.md`: level-0 pieces OK WITH FIXES.
- `R/R_K6/REVIEW_K6.md`: OK WITH FIXES.

### 1.6 Lemma S(A) (`L/Hairclip/SA/` statements, `SAProof/`, `SAD1/` 141 files)

**Theorems.**
- `SA_level_atT_0 (hN : NumD1) : SA_level_atT SAlit 0` (`SAD1/PW0Final.lean:389`).
- `SA_level_atT_1` (`SAD1/PW1Final.lean:128`).
- `SA_level_atT_2 (hN : NumD1) (hN2 : NumD1L2)` (`SAD1/PW2Final.lean:40`).
- `SA_level_atT` (`SAD1/LevelAtT.lean`) includes the window bound `∫ 𝔰 ≤ D^src_j + D^s_j T`, i.e. (D2) in window form (`SA/Statement.lean:12,42`). So **(D2) is proved at all three levels inside `SA_level_atT`**.
- Also proved:

| theorem | file:line |
|---|---|
| `SA_theorem_abT` | `LevelAtT.lean:196` |
| `SA_theorem_abcT` ((a), (b), (c)-core) | `TheoremT.lean:117` |
| `SA_lemmaD_holds` | `SAProof/LemmaD.lean:45` |
| `SA_int_holds`, `SA_coreSobolev_holds`, `SA_leaf_holds` | `SAProof/` |
| `conv_core`, `conv_true` | `ConvCore.lean:332`, `ConvTrue.lean:137` |

**Hypotheses.**
- (i) `NumD1` (`SAD1/NumD1.lean:332`, 77 fields) and `NumD1L2` (`SAD1/NumD1L2.lean:296`, 68 fields). The literal constants are `SAlit` (`SA/Consts.lean`, 76 `@cert`). Example tags:
  `@cert file=s1spec/step3nl_v4c_d1export/out/d1_export.json key=fields/F1/O/a0/raw raw=1.0000027902443975 lit=1.0000027902444e0 dir=up kind=c`
  `@cert file=s1spec/step3nl_v4c_d1export_L2c/out/d1_export_L2c.json key=fields/F1/O/a4/raw raw=72.00200021266937 lit=7.200200021267e1 dir=up kind=c`
- (iii) `SAHypT S D B τ' N2` (`SAD1/HypT.lean:32`), which sits inside `SA_level_atT`:
  - smoothness of `f`, `u`, `α`;
  - `|α| ≤ α₁`, `|a|, |b| ≤ ā`;
  - slope; the boxes `box_ramp/core/seg/out` on `[14, 700]`; outer L² ≤ N2;
  - window integrability; `lam_peak`; `interp`;
  - `chart` (`RampChartC` at `c = -σ_tip`), `dprof` and `tip : TipEncl S` (the last ones are S1-profile facts, kind (i)).

**Not proved / conditional.**
- `SA_coreChartT_statement` and `SA_rampBoxT_statement` are open. They are the (c)-chart conjunct, so `SA_theorem_statementT_of_level` (`TheoremT.lean:133`) is conditional on it.
- No declaration states `SA_level_statementT SAlit` for all `j` (grep). It follows from the three level theorems via `SA_level_statementT_iff` (`LevelAtT.lean:59`), but that is not written.
- Chain errata the reviews found are in the Python chain and the text, not in Lean:
  - level-2 outer Leibniz factor (`R/R_OUT2/ROUTE_OUT2.md`, route inside `SAlit`);
  - outer-foot AM-GM (`R/R_L1/REVIEW_L1.md` F-2);
  - S33 product rounding;
  - `Ỹ = YC_{j+1}` (`R/R_L2/REVIEW_L2.md` T-7).
- Exports `d1_export`, `d1_export_L2b/L2c` and `outer2_addendum` are unpinned (`R/R_L2/REVIEW_L2.md` F-2).

**Reviews.**
- `R/R_L2/REVIEW_L2.md` (28 Nov): OK WITH FIXES, nothing blocking for the Lean result. All 68 `NumD1L2` fields were re-certified in arb.
- `R/R_L1/REVIEW_L1.md` and `R/R_PW0/REVIEW_PW0.md`: OK WITH FIXES.

### 1.7 (P3′) interior regularity (`L/Hairclip/P3/`, 23 files)

**Theorems.**
- `P3_holds`, `P3_uniform_holds`, `P3_corA_holds` (`P3/Main.lean:25,56,85`).
- `P3_limit_smooth_holds` (`LimitSmooth.lean:122`).
- `P3_of_graphCDF` (`Bridge.lean:127`), which combines Lemma O objects with a smooth limit `G₀ ∈ C^∞`.
- `P3_uniform_shift_holds`.

**Hypotheses.**
- (iii) `GraphCDF X t' h ∧ HypA X t' K₂ K₃ h` for every `t' < T`.
- No (i) or (ii).

**Not proved.** The link to step-3 member objects (B4, arcs, frames) and Cor 2(B) (`R/RC4_WP27/REVIEW_RC4_WP27.md` F-3).

**Review.** `R/RC4_WP27/REVIEW_RC4_WP27.md`: OK WITH FIXES, none blocking. Its fixes F-1 and F-2 are done in `WP27b`. I found no review of the `WP27b` files (grep).

### 1.8 U-1 / modulation (`L/Hairclip/U1/` statements, `U1P/` 38 files, `HairclipGlue/SymInst.lean`)

**Theorems.**
- `U1_holds : U1_statement`, `U1X_holds`, `modulation_a/b/c_holds` (`ModA.lean:232`…), `gsGap_open_holds`, `OGS_open`, `local_GSo`, `gsU_even`.
- Bridges `eiReg_of_U1ConclX`, `sa_u_smooth_of_U1Concl`, `sa_alpha_smooth_of_U1Concl` (`U1P/All.lean`).
- `Bmod_closed_holds`, `U1_along_maximal`, `maximal_noExt`, `gs_limit_frame/curve` (`U1P/All2.lean`).
- `U1d_holds` (`U1D.lean:193`), `U1dV_holds` (`U1DV.lean:29`), `U1c_holds` (`U1C.lean:151`), `sa_smooth_of_modulation` (`U1DGlue.lean:104`).
- Heavy glue: `symAbout_of_isFlow` (`SymInst.lean`) and light `symAbout_of_conj` (`Join.lean:83`).

**Hypotheses** (`U1_statement`, `U1/U1Statement.lean`).
- (iii) `IsCDF I γ`, `SymAbout I γ θtip` (supplied by `SymInst` for a flow from symmetric data), and `GSoAt` along the path.
- (i) `SigmaTipBox S`.
- (ii) The modulation ODE path and C^∞ `Aa, Ab, Aβ` on an open set. These are hypotheses of U-1, though `modulation_*_holds` prove the smoothness facts.

**Not proved.**
- `U1cK_statement` (`U1P/U1CStatement.lean:89`) is an open statement and **not provable as written**: it divides by `1 - k u₀` with no guard (`R/R_WP19e/REVIEW_WP19e.md` K-1).
- Tying the modulation path to `BSData` (`B.a τ = AMod(P τ)₀`) is owed to WP-28.

**Reviews.** `R/R_WP19e/REVIEW_WP19e.md` (29 Nov): OK WITH FIXES. Earlier rounds: `R/R_WP19/`, `R/R_WP19b/`, `R/R_WP19d/`, each OK WITH FIXES, no blocking item.

### 1.9 Cells ⇒ B1 (`L/Hairclip/Cells/`, 15 files)

**Theorems.**
- `cells_B1 (T) : cells_B1_statement T`, `cells_B1_A15`, `cells_B1_A125`, `B1_of_cells_A15/A125` (`CellsB1.lean:20-148`).
- Also `tail_lemma`, `firstTouch_of_cells` (`BSBridge.lean`), `alpha_ode_of_modulation`, `handoff_fits`, `tableCheck_A15/A125`.

**Hypotheses.**
- (i) `CellsCert totS T`, i.e. the verifier's march and anchor cell bounds (`Statement.lean:53`); `JointScaling totS`; the literals in `Table.lean` (99 `@cert`). Example:
  `@cert file=s1spec/step3nl_v4c/verifier/constants.py key=re:LAMT\s*=\s*-(\d\.\d+) raw=0.2561532 lit=2.561532e-1 dir=down kind=c`
- (iii) `TrajHyp` (`Statement.lean:116`) and `TrajObligation` (`BSBridge.lean:62`, fixed to `B.τ₁ ≤ σ` after `R/R_WP22` F-1).

**Not proved.** Discharge of `TrajHyp`: the β bound for `alpha_ode` had no source statement (`R/R_WP22/REVIEW_WP22.md` D-2, D-3). `TrajObligation` is for WP-19/20/21/24/28.

**Review.** `R/R_WP22/REVIEW_WP22.md`: OK WITH FIXES. The tables pass an independent re-implementation (A15: 200, A125: 182 checks).

### 1.10 E0/E2 inner energy blocks (`L/Hairclip/E02S/`, 45 files)

**Theorems** (`E02S/All.lean` guards):
- `E0_split`, `E2_split`, `E0_comm`, `E2_comm`;
- `garding2`, `E2_lin`, `E0_lin`;
- `E0_nl`, `E2_nl`, `E0_nl_hair` (`NlAsm3.lean:133`);
- `Lop_eq_deriv_Fgr_zero`.

**Hypotheses.**
- (i) `NumE0T`, `NumE0N`, `NumGard`, `NumE02T`, `NumSpectral` (`NumE0T.lean:251,308`; `Gard.lean:49`; `Hyp.lean:43`; `Spectral.lean:42`). Coercivity enters as a numeric statement over functions. The literals are in `E02S/Const.lean` (227 `@cert`). Example:
  `@cert file=/home/claude/s1spec/step3/certificate_step3_theta_T1.json key=omega raw=0.03125 lit=0.03125 dir=down kind=c`
- (i) `NumEIW S eiC`.
- (iii) `E02Common`, `E0Box`, `H8Box`, `E2Box`, `JetBox16`.

**Not proved.** The generic `E0_block_statement`, `E0_mod_statement`, `E2_block_statement`, `E2_mod_statement` and `E02_hair_statement` (`E02S/Statement.lean:79-180`) are statement-only. The hair-clip instance is proved in unit M (§1.11).

**Review.** `R/R_WP20/REVIEW_WP20.md` (29 Nov): OK WITH FIXES, no blocking item.

### 1.11 Unit M modulation algebra and NlPair (`L/Hairclip/ModM/`, 64 files)

**Theorems** (`ModM/All2.lean` guards):
- `E02_hair_block2 : E02_hair_block2_statement` (`E02Block2.lean:37`). It is the E0 and E2 inequalities at `(eiC, e02C)`.
- `E0_mod_hair2` (`E0Mod2.lean:333`), `E2_mod_hair` (`E2Mod.lean:260`).
- `nlPair_of_modC3`, `nlPair_reduction2`, `Ge_fields_of_FF`.

**Hypotheses.**
- (i) `ModHairNum2`, which carries `NumModFF` (`FFields.lean:79`) and `NumMod`, `NumNl0`, `NumModE0`. The literals are in `ModM/Const.lean` (147 `@cert`). Example:
  `@cert file=s1spec/step3nl_v4c/agent_mod/gram8_g1s4.json key=G.6.6.0 raw=3.3456459812956565 lit=3.3456459812956560462 dir=down kind=c`
- (i) `NumEIW`, `E02Num`.
- (iii) The boxes as in §1.10.

**Not proved / superseded.**
- `E02_hair_block_statement`, `E0_mod_hair_statement` and `E02_hair_block_of_mod` (`E02Block.lean:85`, `E02Hair.lean:27`) are unproved, superseded and unguarded.
- `nlPair_of_modC` (`NlPairFinal.lean`) is **conditional** on `NumNlInt`, `NlIBP`.
- The final theorem assumes the same certificate twice (`NumMod` pairing fields and `NumModFF`). The restatement is pending (RM6 F-2), as is the `ModHyp2` wiring (`R/UNITM_CLEAN/CLEAN_REPORT.md`).

**Reviews.** `R/R_UNITM_M3b/REVIEW_UNITM_M3b.md`: OK WITH FIXES. Its F-1 name clashes were fixed in `UNITM_CLEAN`. Also `R/R_UNITM_M6b/`, `M6/`, `M3/`, `S1/`, `S1b/`, `S2/`, each OK or GO WITH FIXES.

### 1.12 Bootstrap, definitions, numerics

- `bootstrap_closure : bootstrap_closure_statement` (`Bootstrap.lean:121`). It is abstract: for a finite family, `BootstrapHyp D` gives `BS τ'` for all `τ' < τmod`. Plus `bootstrap_closure_upTo`.
- Definitions: `BSMembers`, `HandOff`, `Defs2*`. Well-definedness results: `tipChart_unique`, `GSo_unique`, `LamOf_unique`.
- `Numerics.lean` has the structures `Endgame`, `Tip`, `HandOffH1/H2/H2f` (17 `@cert`) and `norm_num` margin theorems (`H1_alpha_margin`, …).
- Reviews: `R/R1/REVIEW_R1.md` ("3a WP-10 OK") and `R/R3/REVIEW_R3.md` (definitions II, OK WITH FIXES).

### 1.13 H6 (partial; `L/Hairclip/H6/`, 5 files)

- `h6Closure : h6Closure_statement` and `h6Closure_B4` (`H6/Closure.lean:50,69`), plus `h6_numbers` (zone-III table, `norm_num`), `arcAt_unique` and `lemmaOArc`.
- **H6 is not closed in Lean.** The statement assumes (ii)/(iii) `UFineStrip`, `H6Geom` (frame change, covering, K3 pieces) and `Horizon` (`R/WP7/WP7_REPORT.md`).
- I found no dedicated review (grep).

### 1.14 Toolkit (`Toolkit/`, `Toolkit2/`, 12 files)

- `Toolkit/` (WP-18a): weighted L², interpolation, Sobolev/Hardy, cutoff IBP.
- `Toolkit2/` (WP-18b): `window_integral_le`, `le_damped_of_deriv`, `layer_cake`, `cubic_le`, `quartic_le`, `exp_window_le`, ….
- Pure analysis: no numeric or state hypotheses.
- Reports: `R/WP18a/WP18a_REPORT.md`, `R/WP18b/WP18b_REPORT.md`. They were reviewed only through their consumers (RC1/RC2).

## 2. Not in Lean (or only partly)

Sources: the status table in `P/PLAN_CORE_v2.md` §2, and my grep of `L/`.

| item | Lean status |
|---|---|
| WP-24 flux lemma v2 | **Absent.** `K0OR`/`K2OR` appear only as explicit terms in the E_I statement (`EIS/`); the flux remainder appears as `φ` in `TrajObligation`. No grep hits for `FLUX0`/`FLUX2` outside constants and statements. |
| WP-25 Lemma U | **Absent**, apart from pieces: `K6/LemmaD.lean` (`lemmaD_level0`), `SAProof/LemmaD.lean` (`SA_lemmaD_holds`, window form) and Toolkit2 (window and H-J-W tools). |
| WP-26 Lemma R / zone III / cone family | **Absent**, apart from the zone-III table checked by `norm_num` in `H6/Numbers.lean` and the family definitions in `Defs2Families.lean`. |
| WP-28 assembly | **Absent.** No `Step3Lemmas` or `blowup_core` anywhere in `L/` (grep; WP-12 glue `Main.lean` not written). The pieces that exist are `bootstrap_closure` (abstract), `M1.endgame_of_BS` and `firstTouch_of_cells`. |
| Lemma S(A) Theorem (c)-chart | Open statements `SA_coreChartT_statement`, `SA_rampBoxT_statement`. (D2) window form: proved inside `SA_level_atT`, levels 0–2 (§1.6). |
| Step-4 validated integration | Not in Lean. Enters only as `HandOff*` hypotheses and `Numerics.lean` literals. |
| S1 profile constants | Not in Lean. Abstract `Shrinker` plus numeric hypotheses (`TipS`, `SigmaTipBox`, `TipEncl`, σ_tip box). |
| C-1 (step-4 solution = Lean flow; continuation past t₁) | Hand proof. The Lean ingredients `cdf_unique`, `cdf_maximal_shift` and `cdf_extends_of_bounded_energy` exist, but the identification itself is not formalised. |
| (P2′) frame/modulation law, (GS°) tip charts, coercivity (spectral) certificates | Hypotheses: (ii), plus `NumSpectral`. |

## 3. Open record items carried by the latest reviews

- **Pins.** Many certificate files feeding `@cert` tags are not pinned in any manifest: `d1_export*`, `outer2_addendum`, the sliver stage, `lem_integrals.json`, gate2b, 159 E02S rows (`R/R_L2/REVIEW_L2.md` F-2; `R/UNITM_CLEAN/CLEAN_REPORT.md`).
- **`NumD1` re-certification.** Only 7 of its 77 fields were re-certified independently (`R/R_L2/REVIEW_L2.md` F-3).
- **Build status.** The vendored copy is unbuilt; the logs are from the original repo (`L/../README.md`). All committed target builds report 0 errors and 0 `sorryAx` (§0).
