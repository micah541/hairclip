# Status of the hair-clip CDF blow-up project (30 November 2026)

> **Updated Snapshot (1 December 2026):** Many of the open items listed below (`SA_coreChartT_statement`, guarded `U1cK`, Flux v2, C-1 identification, `H6` `>700λ₁` & drift, `BmodM` `ContSet`, `totS` scaling/monotonicity, `agC` 256-bit `arb` addendum, and `lambdify_arb` fixes) have now been formalised/verified. See **[`HANDOFF_OPUS_FABLE.md`](HANDOFF_OPUS_FABLE.md)**, **[`ROADMAP.md`](ROADMAP.md)**, and **[`PROGRESS_LOG.md`](PROGRESS_LOG.md)** for the exact current module inventory and remaining 4-step completion plan.

Author: Micah Warren.

This note is for an outside reader who wants to judge where the project stands. It is short by design and
points to the records. **The proof is not complete. In particular, step 3 is not closed, either on paper
or in Lean.** Every number below is either *certified* (python-flint `arb`, outward rounding, or exact
rational arithmetic in Lean) or *estimated*, and is labelled where it matters.

Paths are relative to the repository root. `lean_wp/` means `s1spec/writeup/lean_wp/` (one directory per
work package: reports, logs, snapshots and the independent reviews `R_*`, `RC*`).

## 1. Goal and the four steps

Goal: a computer-assisted proof that an explicit, embedded, reflection-symmetric planar curve Γ0 (the
"hair clip") develops a finite-time singularity under curve diffusion flow (normal velocity −κ_ss), with the
blow-up modelled on the non-embedded one-loop self-similar shrinker S1. The flow loses embeddedness early
(t ≈ 0.003), as S1 itself self-crosses. The programme follows the working notes.

| Step | Content | State |
|---|---|---|
| 1 | S1 exists, with tight validated enclosures | done (certified; `s1_cap/`, `s1_tight/`) |
| 2 | Linear stability of S1 modulo symmetries | done (`s1spec/writeup/step2_proof.pdf`); an independent result, not used by step 3 |
| 3 | Nonlinear trapping near S1 in the rescaled frame, then blow-up | **open**: certified chain + paper text reviewed with no blocking item, but errata remain (§5) and the Lean formalisation is partial (§3, §4) |
| 4 | Validated integration from Γ0 to the hand-off time t₁ ≈ 4.5979 | done (certified; `s1spec/step4/STEP4_RESULT.md`, write-up `s1spec/writeup/step4_proof_v3/`) |

The paper text of step 3 is `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/` (assembled `step3_v44_main`,
PDFs in `pdf/`). The certified step-3 verifier is `s1spec/step3nl_v4c/`; the lemma (A) chain is
`s1spec/writeup/lemmaU/bulk/fix13_v37chain/`.

## 2. What the Lean code is and is not

`lean/` is a vendored copy of the CWFlow package at commit `ac254853e1e3` (736 files, ~159k lines; see
`lean/README.md`). It contains the general CWFlow library parts that the hair-clip files import, plus:
- `CWFlow/Curve/` (20 files): CDF well-posedness at n = 1, maximal flow, L² blow-up criterion, endgame;
- `CWFlow/Hairclip/` (546 files) and `CWFlow/HairclipGlue/` (2 files): the step-3 formalisation, in progress.

The Lean statements are *conditional*. Each main theorem takes three kinds of hypotheses:
- **(i) certified numeric hypotheses**: structures of literals, each tagged `@cert file=… key=… raw=… lit=… dir=…`.
  `lean_plan/tools/numerics_table.py` re-reads every tagged value from its certificate file and checks the literal
  is on the safe side, in exact rational arithmetic. The certificates themselves come from `arb` runs outside Lean.
- **(ii) structural hypotheses justified by hand** on paper (e.g. the modulation ODE, tip charts).
- **(iii) state/bootstrap hypotheses** about the trajectory (boxes, regularity classes, bootstrap membership).
  These are meant to be discharged by the final assembly (WP-28), which does not exist yet.

S1 enters only as an abstract `Shrinker` structure (`Hairclip/Shrinker.lean`) with numeric enclosure hypotheses
(`Num.TipS`, `SigmaTipBox`, `TipEncl`, −2.25 ≤ σ_tip ≤ −2.249). No Lean statement constructs S1.

Axioms: 1185 `#guard_msgs` blocks in `Curve/`, `Hairclip/` and `HairclipGlue/` check that `#print axioms` gives exactly
`[propext, Classical.choice, Quot.sound]`. The vendored files contain no `sorry`, no `axiom` declaration and no
`native_decide` (the words occur only in comments).

## 3. Proved in Lean (kernel-checked, under the hypotheses listed)

| Group | Main theorems (module) | (i) certified numeric | (ii) hand | (iii) state |
|---|---|---|---|---|
| CDF at n = 1 | `cdf_exists`, `cdf_unique`, `cdf_unique_up_to_reparam`, `cdf_symmetric` (`Curve.N1`); `flowVel_eq_neg_kss` (`Curve.N1Basic`); `cdf_exists_maximal`, `cdf_extends_of_bounded_energy` (`Curve.Criterion`); `IsCDF.curv_sq_le`; `cdf_maximal_shift`, `isFlow_glue_endpoint` (`Curve.MaxShift`) | none | none | smooth immersion of the circle |
| Endgame (M1) | `endgame` (`Curve.Endgame`); `M1.endgame_of_BS`, `M1.trappedL_of_BS` (`Hairclip.M1Assemble`): T − t₁ ≤ 2.1e-17, \|κ\| ≥ 0.33 (T−t)^(−1/4) near one point, ∫κ² ≥ 2.24/λ | `Num.TipS` (`M1Tip`), `Numerics.lean` (`@cert` on step-4 hand-off data) | the fields of `M1Inputs` (frame, far, energy), `P2cEnd` | bootstrap membership on the modulation domain |
| Lemma O | `lemmaO_holds`, `lemmaO_core_holds`, `mean_holds`; corollaries `lemmaO_cone`, `lemmaO_far` (`Hairclip.LemmaO.*`) | constants by `norm_num` | none | graph solution with a priori bounds (`OHyp`, `CsBound`) |
| Rescaled frame, charts, w-equation, energy identity (K5) | `rescaledFrame`, `normalGraphChart`, `wEquation`, `chart_family`, `k5_join_v2` (`Hairclip.K5JoinV2`), `Lop_eq_deriv_Fgr_zero` | none | modulation ODE with C^∞ coefficients (P2′); (GS°) tip charts along the path | `IsCDF`, \|k u\| < 1 |
| E_I lemma (tip zone) | `EIJoin.ei_level0`, `EI2.ei_level2`, `ei_lemma`, `ei_hair` (`Hairclip.EI`, `EI2`, `K6`) | `NumEIW`, `NumEIT` (`EIS/NumW.lean`, `NumT.lean`), K6 Gårding/weight/IR fields | — | `EIReg`, `SupHyp`, `EIBox`, `BeBox`, `ModBounds`; flux terms K0/K2 left explicit |
| Lemma S(A), levels 0–2 | `SA_level_atT_0`, `_1`, `_2` (`Hairclip.SAD1.PW0Final/PW1Final/PW2Final`), incl. the level-j energy inequality (D1) and the window bound (D2) at each level; `SA_theorem_abcT` ((a), (b), core part of (c)); `conv_true` | `NumD1` (77 fields, `d1_export`), `NumD1L2` (68 fields, `d1_export_L2b/L2c`), literals `SAlit` (`SA/Consts.lean`) | — | `SAHypT` (smoothness, boxes on [14,700], window integrability, chart at the true σ_tip reading) |
| (P3′) interior regularity | `P3_holds`, `P3_uniform_holds`, `P3_limit_smooth_holds`, `P3_of_graphCDF` (`Hairclip.P3.*`) | none | none | `GraphCDF ∧ HypA` |
| U-1 regularity and modulation | `U1_holds`, `U1c_holds`, `U1dV_holds`, `modulation_*_holds`, `sa_smooth_of_modulation` (`Hairclip.U1P.*`); `symAbout_of_isFlow` (`HairclipGlue.SymInst`) | `SigmaTipBox` | modulation path (P2′) | `IsCDF`, symmetry, (GS°) along the path |
| Cells ⇒ bootstrap item B1 | `cells_B1`, `tail_lemma`, `firstTouch_of_cells` (`Hairclip.Cells.*`) | `CellsCert` (verifier march/anchor cells), `Cells/Table.lean` | — | `TrajHyp`, `TrajObligation` |
| E0/E2 inner blocks, modulation algebra | `E0_nl_hair`, `garding2`, … (`Hairclip.E02S.*`); `E02_hair_block2`, `E0_mod_hair2`, `E2_mod_hair` (`Hairclip.ModM.*`) | `NumE0T`, `NumGard`, `NumSpectral` (coercivity as numeric statements), `NumModFF`, `NumMod`, `NumNl0`, `NumModE0` | — | `E0Box`, `E2Box`, `H8Box`, `JetBox16` |
| Bootstrap logic | `bootstrap_closure` (`Hairclip.Bootstrap`, abstract finite family) | — | — | `BootstrapHyp` |
| Toolkit | weighted L², interpolation, Sobolev/Hardy, window integration (`Hairclip.Toolkit`, `Toolkit2`) | none | none | none |

Example `@cert` tags (verbatim):
- `@cert file=s1spec/step3nl_v4c_d1export/out/d1_export.json key=fields/F1/O/a0/raw raw=1.0000027902443975 lit=1.0000027902444e0 dir=up kind=c`
- `@cert file=s1spec/step3nl_v4c/verifier/constants.py key=re:LAMT\s*=\s*-(\d\.\d+) raw=0.2561532 lit=2.561532e-1 dir=down kind=c`

Conditional or open *inside* the Lean tree:
- S(A) Theorem (c), chart part: `SA_coreChartT_statement`, `SA_rampBoxT_statement` are stated, not proved.
  No declaration yet combines the three level theorems into one all-levels statement (a one-line step).
- `U1cK_statement` is open and, as written, not provable (division by 1 − k u₀ without a guard; `lean_wp/R_WP19e`).
- `nlPair_of_modC` is conditional on `NumNlInt`, `NlIBP`. Superseded statements `E02_hair_block_statement`,
  `E02_hair_block_of_mod` remain in the tree unproved and unguarded; the generic E0/E2 block statements in
  `E02S/Statement.lean` are statement-only.
- H6 (`Hairclip.H6.Closure`) is proved only modulo `UFineStrip`, `H6Geom`, `Horizon`: H6 is **not** closed in Lean.

Reviews: every group above except H6, the M1 assembly, the Lemma O proofs, the Toolkit and the (P3′) bridge files
had an independent review; all verdicts were "OK/GO WITH FIXES", none blocking (`lean_wp/R_*`, `RC*`,
`K5_VERDICT`, `s1spec/writeup/lean_bridge/REVIEW_W7.md`, `s1spec/writeup/lean_m1_review/REVIEW_M1.md`).

## 4. Not in Lean

| Item | State |
|---|---|
| WP-24 flux lemma (bounds on the flux terms K0/K2 left explicit in E_I) | absent; certified on paper (`s1spec/writeup/lemmaU/bulk/fix8_flux2_impl/`) |
| WP-25 Lemma U (late/outer energy) | absent, except Lemma D pieces and window tools |
| WP-26 Lemma R / zone III / cone family | absent, except the zone-III table (`norm_num`) and family definitions |
| WP-28 assembly (bootstrap instances → trapped flow → endgame) | absent; no top-level blow-up theorem exists in Lean |
| Lemma S(A) Theorem (c) chart part | open statements (see §3) |
| Step-4 validated integration Γ0 → t₁ | not in Lean; enters as `HandOff*` hypotheses and `@cert` literals |
| S1 profile constants | not in Lean; abstract `Shrinker` + enclosure hypotheses |
| C-1: the step-4 solution is the (unique) smooth Lean flow, and it continues past t₁ | **hand proof** (`fix27_texts_v44/C1_identification_v44.tex`), using the Lean results `cdf_unique`, `cdf_maximal_shift`, `cdf_extends_of_bounded_energy` |
| (P2′) modulation law, (GS°) tip charts, spectral coercivity | hypotheses (kinds (ii) and (i)) |

## 5. Known errata and findings from the formalisation

Found while writing Lean proofs against the certified chain. Unless stated, no pinned certified number changes.
Detailed table: `s1spec/writeup/review_pack/errata_pins.md` (with record paths); a fuller Lean catalogue is `lean_catalogue.md` there.

| Item | Effect |
|---|---|
| `outer_L2.py:100` drops the Leibniz factor 4^p of d/ds e^{−4s} (level 2 only); also T5 as sum of sups vs sup of sum | as coded, level-2 outer constants were up to ×1.079 too small. Repaired by a certified addendum with re-chosen AM-GM weights: new values ≤ 0.99931 of the pinned ones (≤ 0.984 for the third) (`s1spec/step3nl_v4c_outer2_addendum/`). The chain script itself is not patched |
| `weights_t2.py:194-203` outer-foot AM-GM halves charged only on the O plateau (levels 1, 2) | chain derivation incomplete as coded (level 1: +0.98% vs a 1e-9 pad; level 2 zone certificate fails as coded). Lean uses a segment route that holds with room ×1.4–×3.6 |
| `weights_t2.alloc`: sympy Rational × arb gives a float midpoint, dropping the radius (level ≥ 2) | values on cell balls were not enclosures (8036.3 → 8814.2 on [250,350]). Exports use `alloc_arb`; chain not patched |
| `lemmaS_A_v44.tex:206` cross term c_ss z1 z2: only the z2² half of AM-GM is charged | real text/chain gap; closed inside the existing constants by a Hardy step on the ramp [14,28] (room ×744), proved in Lean (`CrossSpec2`) |
| F-C1/F-C2 (`ibp_final.py:63`, `:57`): strip feedback terms omitted | uses 1.04e-2 of a 1.98e-2 room (F-C1); < 1e-6 (F-C2). Lean proves the corrected form |
| Exports rounded to nearest (`float(z.upper())`), not outward (`lem_integrals.py`, `r2_strip_ibp.py`) | up to half an ulp low; Lean literals are one ulp outward, so no field affected |
| A Gårding-type certificate (`agC`) has room 6.7e-17 (0.6 ulp) by exact recheck | safe only by how three roundings fell; certified addendum owed |
| Tail anchor: verifier takes `a_star == steps[-1].alpha_next` (zero room); the Lean tail with an extension step starts later | barrier 1.57e-4 above the verifier's vs consumer reserves ~1e-5; resolution (drop the extension step in Lean) recorded, status to be rechecked |
| `step3nl_v4c/verifier/TAIL_LEMMA.tex` stale vs `closure.py` (missing QBL·Λ and STRIP terms) | text only |
| V-1: σ-box certificates left slivers of width ~9.4e-10 at x = 10.25, 16.25, 26, 34.25 | closed by a sliver stage (261 arb checks; tightest ×1.0000007) |
| χ32 transition points quoted as 31.25/34.25; true 31.24907…/34.24907… | wording only (code uses the exact cutoff) |
| (H4) angle certificate was for the base curve; true-curve range quoted from hand text | closed by a certified transfer (`audit_h4`; \|φ\| ≤ 0.128, covers [14,700]); theorem range [48,700] → [14,700] in texts owed |
| Ỹ = YC_{j+1}, not Y_c, in `lemmaS_A_v44.tex:213,227,236` | no number moves (room ~2e-13) |
| Stale ā = 2.19103e-7 in three texts (current 2.14039e-7); sign convention b_graph = −b_frame; D^c vs D^src in two texts; `NumSpectral.lamt` literal differs from the certificate double by 9.4e-19 | text/record fixes |

Most of these still need an erratum line or a text change in the step-3 documents; none has been folded into
the v44 texts yet.

## 6. How to build and check

Lean (toolchain `leanprover/lean4:v4.33.1`, Mathlib v4.33.1; ShortTime from
`github.com/micah541/parabolic-short-time-lean` at 7b15b01):
```
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build CWFlow.Hairclip.All6          # ~3300 jobs
LEAN_NUM_THREADS=1 lake build CWFlow.Curve.EndgameAll CWFlow.HairclipGlue.OfFlow CWFlow.HairclipGlue.SymInst
```
Memory: the light Hairclip modules need ~3 GB per Lean process; the glue modules (`HairclipGlue.*`, `Curve.*`)
import the full flow library and need ~8–11 GB. Use one thread; a from-scratch build takes hours (the last incremental build of `All6` took 42 min).
This vendored copy has **not** been built; the
same files built cleanly in the source repository (logs: `lean_wp/HOUSEKEEPING6/all6_build.log`,
`HOUSEKEEPING5/`, `s1spec/writeup/lean_m1/full_build_EndgameAll.log`).

Axioms: each module ends with blocks of the form
```
/-- info: 'ei_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ei_lemma
```
so a successful build is the axiom check. `grep -rn "guard_msgs" lean/CWFlow/Hairclip` lists them.

Numeric tags:
```
nice -n 19 python3 -B s1spec/writeup/lean_plan/tools/numerics_table.py --strict --lean-dir lean/CWFlow/Hairclip/SAD1
```
It checks every `@cert` literal against its certificate file (exact arithmetic, direction up/down) and exits 1 on
any FAIL or unreadable row. Last recorded result on the new modules: 0 FAIL. Certificate paths are absolute
under `/home/claude/` (see `README.md`, "Layout and paths"). `--require-pin` checks pins against the v32/v33/v38
manifests only, so it reports v39-pinned files as unpinned.

## 7. Pinned manifests

| Manifest | sha256 | Content |
|---|---|---|
| `s1spec/step4/p2/out_v38/FINAL_manifest_v38.json` | be909bbf… | 29 stages: step 4 plus the step-3 verifier v4c (`runs/P`), (A) chain v37, flux lemma v37, interface checks. Documented exceptions `EXCEPTION_*.json` |
| `s1spec/step4/p2/out_v39/FINAL_manifest_v39.json` | 72bf1de5… | 38 stages = v38 + sliver stage, `audit_h4`, `audit_chi32`, `d1_export`, `d1_export_L2/L2b/L2c`, outer2 addendum (1090 pins; double run identical apart from timing; no new exception). Driver `s1spec/step4/p2/v39/final_tail_v39.py`, report `out_v39/PIN_REPORT_v39.md` |

Unpinned (in no manifest): about 144 certificate files cited by Lean `@cert` tags (e.g. theta, Gårding, modulation
forms, `lem_integrals.json`, `r2_strip_ibp.json`), the 159 E02S rows, the gate replay `UNITM_M3b/out/gate2b.json`,
the G-b box export, and the planned `agC`/`fe_strip_k` addenda. The Lean sources themselves are pinned by git
commit, not by a manifest. Older manifests: `out/FINAL_manifest.json` (e01cb4da, v3.1/v3.2) and
`out_v33/FINAL_manifest_v33.json` (8bc47e83).

## 8. Where to start reading

1. `README.md` (layout, kits, absolute-path convention) and this file.
2. Step 3 on paper: `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/pdf/step3_v44_main.pdf`; the bootstrap set is
   `bootstrap_v44.tex` in the same directory.
3. Lean plan and status by work package: `s1spec/writeup/lean_plan/PLAN_CORE_v2.md`.
4. Lean entry points: `lean/CWFlow/Hairclip/All6.lean` (aggregator), `Curve/Endgame.lean`,
   `Hairclip/EI2/Level2.lean`, `Hairclip/SAD1/PW2Final.lean`, `Hairclip/U1P/U1Main.lean`, `Hairclip/Cells/CellsB1.lean`.
5. Recent reviews: `lean_wp/R_L2/REVIEW_L2.md`, `R_OUT2/ROUTE_OUT2.md`, `R_WP19e/`, `R_WP20/`, `R_WP22/`,
   `R_UNITM_M3b/`.
6. Step 4: `s1spec/step4/STEP4_RESULT.md`, `s1spec/writeup/step4_proof_v3/`.

The records were produced by AI agents working under the author's direction; each work package has a log,
a report and, for most, an independent review. They are working records, not polished text.
