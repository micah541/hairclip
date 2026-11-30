# Lean work-package plan, built so that build memory never blocks progress

24 Nov 2026. Planning only: no Lean was compiled, nothing outside `writeup/lean_plan/` was written.
Inputs: `lean_scope2/SCOPE2.md`, `lean_m1/M1_REPORT_v2.md`, `M1_LOG.md`, the repo at commit 7dd55a8 (read-only).
Labels: **[meas]** measured today or read from a build log; **[est]** estimate.

Short names: `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`; `O/` = `writeup/lemmaO/`; `AI` = `writeup/author_items/author_items.tex`; `Curve/` = `CWFlow/Curve/`.

## 0. What was measured

Tool: `lean_plan/tools/import_closure.py` (reads import headers and `.olean` sizes; no Lean). Full table: `import_closure.tsv` (223 modules).
The proxy is the total `.olean` size of a module's import closure.

| Import closure | Proxy [meas] | Commit used when compiled [meas, build logs] |
|---|---|---|
| `EndgameScale` (Mathlib only) | 2,454 MB, 3,522 modules | about 3.3 GB, 25 s |
| `EndgameTurn` (`Curve.Energy`: `IsCDF`, `curv`, `bendingEnergy`) | 2,851 MB | under 4.1 GB, 30 s |
| Everything section 1 allows (above + Grönwall, Picard–Lindelöf, implicit function theorem, parametric integrals) | 2,872 MB | about 3.5–3.8 GB [est] |
| `Endgame.lean`, `Curve.All` (IsFlow closure) | 8,085 MB, 12,013 modules | 5.2–5.7 GB, left 0.33–0.52 GB free |

Three findings.

1. **`IsCDF` is light.** `Curve/{Defs, Periodic, Arclength, Energy, EndgameScale, EndgameTurn}` have Mathlib-only closures. `IsCDF I γ` for `γ : ℝ × ℝ → ℂ` (`Curve/Arclength.lean:428`) is the curve diffusion equation in coordinates, with no `Circle`, `IsFlow` or `flowVel`. All of step 3 can be stated on it.
2. **Heavy means: reaches `flowVel`, `IsLagImmersion` or `IsFlow`.** 102 of 223 CWFlow modules are heavy, 121 light (classification column in the TSV). In `Curve/`: heavy = `N1Basic, LiftV, Lift3, Periodic2Circle, N1, Lift, Criterion, MaxShift, Endgame, EndgameAll, All`; light = the six above plus `CircleChart, LiftA, LiftC`.
3. **About 3.0 GB of the heavy closure is seven bare `import Mathlib` lines**, not IsFlow itself: `CWFlow/Moser/{Forms,Chart}.lean`, four files in `../MM/ShortTime`, one in DifferentialGeometry. Without them the IsFlow closure would be 5.1 GB of oleans instead of 8.1. Fixing this means editing committed files and rebuilding everything downstream, so it is not part of this plan (option at the end).

`Endgame.lean` (M1, 523 lines) is heavy only because of 6 call sites of `IsFlow` (`Endgame.lean:154,195,209,261,293,315`). Anything that imports it becomes heavy, so M3 must not build on it as it stands (WP-0).

## 1. Architecture rule

**R1. Two kinds of file.**

- **Light** (`CWFlow/Hairclip/**`): imports only `CWFlow.Hairclip.Prelude` and other light Hairclip files. `Prelude.lean` fixes the import set once: `CWFlow.Curve.{Energy, EndgameScale, EndgameTurn}` plus the Mathlib modules for Grönwall, Picard–Lindelöf, `ImplicitContDiff`, Taylor, parametric interval integrals. Never `import Mathlib`, never `Geometry.Manifold`, never `Circle`.
- **Glue** (`CWFlow/HairclipGlue/*.lean`): the only files that may import the IsFlow closure. At most 3 files, at most 150 lines each, no mathematics beyond unpacking.

**R2. Lint before every compile.** `python3 tools/import_closure.py CWFlow.Hairclip.X` must print `heavy=[]` and at most 3,000 MB. It runs in WSL in seconds and needs no memory. A light file that fails the lint is not queued.

**R3. Queue settings.** Light: `lq.sh <file> 4000` (the default 6000 makes light jobs wait for memory they do not need). Glue: `lq.sh <file> 6500`, only in the batches of section 3. No light file ever waits on a glue `.olean`.

**R4. Abstract objects.** Light mathematics is stated for:

| Object | Lean form | Used by |
|---|---|---|
| the flow | `γ : ℝ × ℝ → ℂ` with `IsCDF (Ioo 0 T) γ` | everything |
| maximality | `MaxCDF Tmax γ` (below) | endgame, continuation |
| a curve at one time | `c : ℝ → ℂ`, 2π-periodic, regular | `HandOff`, `GS`, `G` |
| graph CDF | `h : ℝ × ℝ → ℝ`, `ContDiffOn` on `Icc 0 t₁ ×ˢ Icc (-2) 2`, `∂ₜh = −∂ₓ(a(hₓ)hₓₓₓ + b(hₓ)hₓₓ²)` | Lemma O, (P3′) |
| chart function | `u : ℝ × ℝ → ℝ` (τ, x), jointly smooth, with an equation in coordinates | K5, energies |
| profile | `structure Shrinker` (SCOPE2 §1.1), fields only | charts, constants |

```lean
-- LIGHT: CWFlow/Hairclip/MaxCDF.lean
structure MaxCDF (Tmax : ℝ≥0∞) (γ : ℝ × ℝ → ℂ) : Prop where
  cdf  : ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ Tmax → IsCDF (Ioo 0 T) γ
  crit : ∀ t₀ : ℝ, 0 ≤ t₀ → ENNReal.ofReal t₀ < Tmax → Tmax ≠ ⊤ →
           ∀ K : ℝ, ∃ t ∈ Ico t₀ Tmax.toReal, K < bendingEnergy fun θ => γ (t, θ)
```

**R5. Statements first.** Each package first delivers `XStatement.lean`: its theorem as `def X_statement : Prop := …`, compiled, with no proof. Packages downstream take `(h : X_statement)` as a hypothesis. So the dependency graph below is a graph of statements; proofs run in parallel and are joined in a short `Assemble.lean`.

**R6. Small files.** At most 500 lines per file; one agent per file; new files only.

### Why the final statements stay faithful

The glue instantiates, it does not restate.

```lean
-- GLUE: CWFlow/HairclipGlue/OfFlow.lean   (heavy, ~80 lines)
theorem IsMaximalCDF.toMaxCDF (h : IsMaximalCDF Tmax Φ) :
    Hairclip.MaxCDF Tmax (fun q => Φ q.1 (Circle.exp q.2))
-- cdf  := isCDF_of_forall_isFlow (Curve/Lift.lean, T4)
-- crit := cdf_maximal_shift      (Curve/MaxShift.lean)

-- GLUE: CWFlow/HairclipGlue/Main.lean     (heavy, ~100 lines)
theorem blowup_of_handoff {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀) … :
    ∃ Tmax Φ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ ∧ (HandOff S (lift (Φ t₁)) … → EndgameConclusion …)
-- := cdf_exists_maximalCDF hF₀, then Hairclip.blowup_core h.toMaxCDF …
```

- The theorem a reader sees mentions only `IsLagImmersion`, `IsMaximalCDF`, `lift (Φ t)` and predicates of curves. `MaxCDF` appears in no final statement.
- `fun θ => (fun q => Φ q.1 (Circle.exp q.2)) (t, θ)` is `lift (Φ t)` by `rfl` (`Curve/Defs.lean:36`), so light conclusions transfer without rewriting.
- The one conclusion that quantifies over `IsFlow` (`not_extendable`, `Endgame.lean:125`) is derived in the glue from `IsMaximalCDF.maximal`, about 10 lines.
- Symmetry enters the same way: `cdf_symmetric` (`Curve/N1.lean:260`) gives the light hypothesis `∀ t θ, γ (t, −θ) = conj (γ (t, θ))`.
- Acceptance for WP-0: the glue re-proves `endgame` with the statement of commit 7dd55a8 unchanged, checked by `example : <old statement> := new_proof`.

After WP-0 the whole programme needs three heavy files, compiled a handful of times in total.

## 2. Work packages

### Calibration

| | Scoped | Actual [meas] |
|---|---|---|
| M1 | 1.5–3k lines, 30–60 h | 1,040 lines; about 1 agent-hour in two rounds (`M1_LOG.md`: 14:35–15:20, 16:40–16:56), plus one review |
| L² bridge | 1.9–2.9k lines, 30–50 h | 3,042 lines (2,314 new); one evening after the scope (19:40 to about 23:00, Nov 23), part of it blocked on memory |

- **Lines:** actual/scoped-midpoint is 0.46 (M1) and 1.27 (bridge). I use SCOPE2 × 0.75, range × 0.45–1.25.
- **Hours:** both ran at roughly 700–1,000 lines per agent-hour; SCOPE2 assumed 60–100. I do not plan at the observed rate: 200 lines/h for low-risk packages, 100 lines/h for the statement layer and K5, 150 lines/h for the analytic core. Reviews are added separately.
- Two data points, both of easy 1D calculus. WP-3 is the re-calibration point (SCOPE2's K2): if it needs more than 2× its estimate, rescale everything after it.

All packages are light unless marked. Standard acceptance test for every package (**AT**): lint passes; compiles through `lq.sh`; no `sorry`/`axiom`/`native_decide`/`maxHeartbeats`; `#guard_msgs in #print axioms` gives `[propext, Classical.choice, Quot.sound]` for each headline theorem; snapshot with sha256 and logs; statement checked line by line against the cited text by a reviewer who did not write it.

### Foundation

| WP | Goal | Source | Depends | Lines [est] | Hours [est] |
|---|---|---|---|---|---|
| **0** | `Prelude.lean`; `MaxCDF`; `curv_bdd` on compact time intervals from `IsCDF`; `EndgameCore.lean`: `MaxCDF Tmax γ → TrappedL … → EndgameConclusionL …` (port of `Endgame.lean:175–430` with `lift (Φ t)` replaced by `fun θ => γ (t, θ)`). **Glue** `OfFlow.lean`. | `lean_m1/snap_2/Endgame.lean`; `v44/continuation_v44.tex:99–112` | – | 600–700 light, 80 glue | 3–5 |
| **13** | `Numerics.lean` and its table (section 4). Standing; every package appends. | section 4 | – | 100 at start | 1, then ongoing |

AT for WP-0 adds the unchanged-statement check above. The M1 files stay as committed.

### M2: Lemma O

`def G (h) := a(hₓ) hₓₓₓ + b(hₓ) hₓₓ²`, `a p = (1+p²)⁻²`, `b p = −3p(1+p²)⁻³`; `structure GraphCDF (t₁) (h : ℝ × ℝ → ℝ)`; hypotheses (A), (I) of `O/lemmaO.tex:23–27`.

| WP | Goal | Source | Depends | Lines | Hours |
|---|---|---|---|---|---|
| **1** | Coefficient lemma: sups `A₁ = r`, `B₀ = ¾r`, …, `r = (16/17)³`; identities for `Gₓ`, `Gₓₓ`; smoothstep `S = 10σ³ − 15σ⁴ + 6σ⁵` with `S₁ = 15/8`, `S₂ = 10/√3`; the 1D inequalities. Also `OStatement.lean` (Theorem O, constants `C₀…C₃` as Lean `def`s from eq. (consts)). | `O/lemmaO.tex:37–80`, `:155` | – | 500–900 | 3–5 |
| **2** | Level 1: `∫ ζ² gₓ² ≤ C t`, `g = h − h₀`. Contains the reusable lemma "d/dt of a cutoff energy of a jointly smooth function". | `O/lemmaO.tex:82–104` | 1 | 600–1,200 | 3–6 |
| **3** | Level 3: `∫ ζ² gₓₓₓ² ≤ C t`. **Calibration point.** | `O/lemmaO.tex:105–133` | 1, lemma of 2 | 900–1,800 | 5–9 |
| **4** | Mean bound, interpolation, Theorem O; the sharper κ of v3. | `O/lemmaO.tex:134–168`; `lemmaO_v32/lemmaO_v32.tex:10–13` | 2, 3 | 400–800 | 2–4 |
| **5** | Numbers by `norm_num`: `C₁ ≤ 18.70`, `C₂ ≤ 98.87`, `C₃ ≤ 3574`, `t* ≥ 3.683e-7`, margin 2.30 (cone); far family; `C_*` polynomial bound. No hypotheses: these become theorems. | `lemmaO_v32/lemmaO_v32.tex:15–47`; `lemmaO_v32_interval.py`, `lemmaO_v32_consts.json` | `def`s of 1 only | 300–600 | 2–3 (Sonnet) |
| **6** | Graph gauge: a sub-arc of an `IsCDF` curve that is a graph over a line gives `h` with `GraphCDF`; persistence. Produces `Chart/IFT1D.lean` (smooth inverse of a monotone coordinate, joint in time), reused by WP-15. | `AI:127–141` (Def. arc, Lemmas O1, O2); `O/lemmaO.tex:15–21` | – | 700–1,500 | 5–10 |
| **7** | H6 closure (a-priori bounds hold strictly in every cylinder) and the arc-by-arc reading; the U-fine input is a `Prop` hypothesis. | `lemmaO_v32/lemmaO_v32.tex:63–111`; `AI:143–178`; `v44/step3_v44_main.tex:78–99` | 4, 5, 6 | 500–1,000 | 3–6 |

M2 total: 3.9–7.8k lines, 23–43 h plus review. WP-1, 5, 6 are mutually independent; 2 and 3 run in parallel once WP-1's statement file exists.

### M3: statement layer and conditional main theorem

| WP | Goal | Source | Depends | Lines | Hours |
|---|---|---|---|---|---|
| **8** | Definitions I: `Shrinker`; `Ψ(x,n) = S(x) + n ν(x)`; `GS c P`, `G c P` as predicates of a curve; `w = u − α ψ̂₃ − α² ĥ₂`; weights `ρ`, `W`; cutoff `χ₃₂` with `S(u) = u⁴(35 − 84u + 70u² − 20u³)`; energies `E`, `E_I`, `Λ` as interval integrals. Uniqueness of `u` under GS. Fable designs, Opus writes. | `step3_proof_v32/step3_proof_v32.tex:37–86`; `v44/U1_regularity_v44.tex:122–128`; `v44/step3_v44_main.tex:29–36` | – | 800–1,500 | 8–15 |
| **9** | Definitions II: `HandOff` ((H1)–(H6), (H2f), (GS)) about a curve and a frame; the members of `BS`; shell and window energies; the Lemma O families. A member that needs machinery not yet built is a predicate parameter, recorded as such. | `v44/step3_v44_main.tex:40–53`; `v44/bootstrap_v44.tex:33–45` | 8, 1 (defs) | 800–1,500 | 8–15 |
| **10** | Abstract closure of a bootstrap: members with a uniform gap extend by continuity, two members are re-derived by first touch. No analysis; imports order topology only. | `v44/bootstrap_v44.tex:86–103` | – | 300–600 | 2–3 |
| **11** | The M1 obligations from `BS`. (a) frame law from the modulation ODE (`t′ = λ⁴`, `λ′ = −(¼−a)λ`, `ξ′ = −λb`); (b) tip arc: GS and the S1 turning give turning ≥ 6.782 on length ≤ 20.53 λ, in the lift parameter, `b − a ≤ 2π`; (c) far curvature from Lemma O members and the covering; (d) energy bound by region; (e) `frame_end` from (P2′)(c) as a hypothesis. | `M1_REPORT_v2.md` "Hypotheses that remain"; `lean_m1_review/REVIEW_M1.md` §5; `AI:186–226`; `v44/continuation_v44.tex:57–112` | 0, 8, 9 | 1,500–3,000 | 10–20 |
| **12** | `blowup_core` (light): `MaxCDF`, `HandOff`, and `Step3Lemmas` (one `Prop` field per row of the order table) imply `EndgameConclusionL`. **Glue** `Main.lean`. Deliverable: the field ↔ certificate table. | `v44/bootstrap_v44.tex:66–83` | 10, 11 | 500–900 light, 100 glue | 4–7 |

M3 total: 3.9–7.5k lines, 32–60 h plus review.

### K5: the kill test

| WP | Goal | Source | Depends | Lines | Hours |
|---|---|---|---|---|---|
| **14** | Rescaled frame: for `IsCDF γ` and a C¹ path `(t, λ, ξ)(τ)` solving the frame ODE, `Γ = (γ(t(τ), ·) − ξ)/λ` has normal velocity `−κ_ss + (¼−a)⟨Γ,ν⟩ + b⟨e₁,ν⟩`. | `v44/U1_regularity_v44.tex:136–140`; `step3_proof_v32.tex:39–44` | – | 400–800 | 4–8 |
| **15** | Normal-graph chart over a unit-speed base curve: joint smoothness of `u(τ,x)` and the identity between `u_τ` and the normal velocity of `Γ`. | `v44/U1_regularity_v44.tex:130–134` | `IFT1D` of 6 | 1,000–2,000 | 10–20 |
| **16** | The graph operator over S1 and the `w`-equation `w_τ = Lw + Φ_F + N(w) + M`, `N = c w⁗ + N_low`, `c = 1 − J⁻⁴`, with the coefficient functions as explicit Lean `def`s. | `v44/ei_lemma_v4c_v44.tex:62–70`; `fix5/ei_spec/EI_SPEC.md` §2.1–2.2; `step3nl_v4c/graph_eq.py` | 14, 15, 8 | 1,500–3,000 | 15–30 |
| **17** | One energy identity: for jointly smooth `w` and `v = ζ w′` on `[10.25, 60]`, `V₀²` is C¹ and `½ d/dτ V₀² = ⟨v, v_τ⟩_W`; boundary terms vanish. Needs no PDE. | `v44/ei_lemma_v4c_v44.tex:72–77`; `v44/U1_regularity_v44.tex:176–186` | – | 400–800 | 4–8 |

K5 total: 3.3–6.6k lines, 33–66 h. **Kill rule:** WP-14 to 17 compiled and joined (`½ d/dτ V₀² = ⟨v, ζ(Lw + …)′⟩_W` for the Lean flow's chart function) within 80 agent-hours, else stop; M1–M3 stand. Fable gives the verdict; Micah decides.

### Step-3 analytic core (after K5; refine then)

| WP | Goal | Source | Depends | Lines | Hours |
|---|---|---|---|---|---|
| **18** | 1D toolkit: weighted integration by parts with cutoffs, window Sobolev, sup-free cubic bound, layer cake, H-J-W, barrier lemmas. Many independent small lemmas; can start any time as filler. | `v44/lemmaU_v44.tex:167,195,235,374`; `v44/lemmaS_A_v44.tex:145–200` | – | 3–6k | 20–40 |
| **19** | (P2′) modulation path and Theorem U-1. | `v44/U1_regularity_v44.tex:142–195` | 15, 16 | 4–8k | 30–55 |
| **20** | Inner energies, E0, E2 blocks. | `step3_proof_v32.tex:120–165`; `v44/E0_LEMMA_v4c_v44.tex:41` | 16, 18 | 6–11k | 40–75 |
| **21** | E_I lemma, one sub-package per term `T₁…T₁₂`, each against one field of `Numerics`. | `v44/ei_lemma_v4c_v44.tex:92–140`; `EI_SPEC.md` | 16, 17, 18 | 7.5–15k | 50–100 |
| **22** | Cells imply B1; tail; reflected integral. | `step3nl_v4c/verifier/TAIL_LEMMA.tex`; `v44/flux2_lemma_v44.tex:158–195` | 10 | 2.3–4.5k | 15–30 |
| **23** | Lemma S(A), Lemma D, G1. | `v44/lemmaS_A_v44.tex:114–340`; `v44/G1_export_k2_v44.tex:45–140` | 18 | 6–11k | 40–75 |
| **24** | Flux lemma v2. | `v44/flux2_lemma_v44.tex:57–167` | 21, 23 | 3–6k | 20–40 |
| **25** | Lemma U. | `v44/lemmaU_v44.tex:65–474` | 18, 23 | 9–19k | 60–125 |
| **26** | Lemma R, zone III, cone family. | `lemmaO_v32/lemmaR.tex:27`; `v44/step3_v44_main.tex:78–99` | 7, 25 | 4.5–9k | 30–60 |
| **27** | (P3′) interior regularity. Same toolkit as Lemma O; can follow WP-3 directly. | `AI:37–120` | lemma of 2 | 2.3–4.5k | 12–25 |
| **28** | Assembly: replace the fields of `Step3Lemmas` by proofs; recompile `Main.lean`. | – | all | 1.5–3k | 10–20 |

Core total: 49–97k lines, 330–645 h [est]. Whole programme: about 60–120k lines, 420–810 agent-hours, against SCOPE2's 1,500–3,000. The difference is the hours rate only, and it rests on two easy data points. Each defect found costs a verifier rerun (20–40 h) on top.

### Dependency graph

```
0 ─────────────┐
1 ─┬─ 2 ─┬─ 4 ─┼─ 7 ──────────────── 26
   ├─ 3 ─┘     │
   └─ 5 ───────┤          2 ── 27
6 ─────────────┘── 15 ─┐
8 ── 9 ─┬─ 11 ── 12    ├─ 16 ─┬─ 19, 20, 21 ── 24
10 ─────┘   (0)   14 ──┘      │
17 ───────────────────────────┘     18 ── 23 ── 25
13 (standing)
```

No heavy file is a dependency of any light file.

## 3. Order of execution

**Start now, in parallel, all light:**

- **WP-0** (Opus): prelude, `MaxCDF`, `EndgameCore`. Unblocks M3 from the IsFlow closure.
- **WP-1** (Opus), with `OStatement.lean` first; then WP-2 and WP-3 by two agents.
- **WP-10** then **WP-17** (Opus): small, no dependencies.
- **WP-13 + WP-5** (Sonnet): `Numerics.lean` skeleton, then the Lemma O numbers once WP-1's `def`s exist.
- Alongside, without Lean: Fable writes the design of WP-8 (definitions with text line references).

Up to four agents share the queue; a light compile takes about 30 s, so the queue is never the bottleneck.

| When | Light work | Heavy batch | Review (Fable) |
|---|---|---|---|
| Days 1–2 | WP-0, 1, 10, 13; then 2, 3, 5, 17 | **H1**, one night: `OfFlow.lean` only (about 5.5 GB; `lq.sh … 6500`, when Micah's own Lean jobs are idle) | R1: `MaxCDF` and the Theorem O statement, before proofs go deep |
| Days 3–5 | WP-3, 4, 6, 14; WP-8 written | none | R2: M2 statements against `O/lemmaO.tex`; calibration from WP-3 |
| Days 6–9 | WP-7, 9, 11, 15; WP-18 as filler | none | R3: `HandOff` and `BS` against `v44/step3_v44_main.tex:40–53` and `bootstrap_v44.tex:33–45`. The highest-value review; Micah reads `HandOff` too |
| Days 10–14 | WP-12, 16; join K5 | **H2**, one night: `Main.lean`, then `lake build CWFlow.HairclipGlue.All` right after a reboot | R4: M3 theorem and field ↔ certificate table; K5 verdict |

- Light files are checked nightly with one `lake build CWFlow.Hairclip.All` (light closure only, a few minutes [est]). If lake proposes to rebuild anything outside `Hairclip/`, stop and report instead of letting it run.
- If a heavy batch fails for memory, nothing waits: retry the next night. Two heavy batches in two weeks.
- Commits: only when Micah asks; each milestone is a snapshot directory with sha256 until then.

## 4. Numerical-hypothesis interface

One standing light file, `CWFlow/Hairclip/Numerics.lean`, imports only `Hairclip/Shrinker.lean` (definitions). It grows as packages land. The block below is a sketch of the shape; field names such as `tipTurning` are placeholders until WP-8 fixes the definitions.

```lean
namespace Hairclip.Num

/-- Endgame (M1).  -/
structure Endgame where
  abar : ℝ
  /-- @cert step3nl_v4c/runs/P/modsups_fin13v4c  key=abar  value=2.14039e-7  kind=c  typed bound -/
  abar_le : abar ≤ 1e-6
  abar_nonneg : 0 ≤ abar

/-- Tip arc (author_items Thm 9(b)). -/
structure Tip (S : Shrinker) : Prop where
  /-- @cert author_items.tex:216  S1 turning 6.8642 − 0.0819  kind=c -/
  turning : (6.782 : ℝ) ≤ S.tipTurning 10.2491
  /-- @cert author_items.tex:218  kind=c -/
  length  : S.tipLength 10.2491 ≤ 20.53

structure Shrinker… ; structure EI (S) : Prop … ; structure SA … ; structure U … ; structure HandOff (c : ℝ → ℂ) … : Prop

/-- Everything assumed from computation. -/
structure All (S : Shrinker) (c₁ : ℝ → ℂ) : Prop extends Tip S, EI S, SA S, U S, HandOff c₁
end Hairclip.Num
```

Rules.

1. **One field, one inequality, one certificate.** The docstring carries a machine-read tag `@cert <file> key=<key> value=<certified value> kind=<a|b|c|d>` (kinds as SCOPE2 §1.2). Same variable, interval and rounding direction as the script.
2. **Kind (a) facts are theorems, not fields** (`norm_num`): Lemma O's constants and `t*`, the M1 rate constants. They appear in the table with certificate "Lean".
3. **Field names are the ledger names** (`paper_v1/numbers/ledger.json`, 352 entries), so `tools/numerics_table.py` (to be written in WP-13) can generate `NUMERICS_TABLE.md`: field, statement, file, key, sha256, pinned manifest stage, kit check. It also checks in exact rational arithmetic that the certified value satisfies the typed bound.
4. **A field is added only by the package that consumes it**, in the same change, and each lemma takes the smallest sub-structure it needs. Unused fields are a lint failure.
5. **No field may hide mathematics.** A field is a bound on an explicit expression in `Shrinker` data or in the curve at `t₁`. Statements quantified over functions (coercivity, Gårding) go in a separate structure `Num.Spectral`, listed separately in the paper.
6. **Stable order of sub-structures** follows the order table (`v44/bootstrap_v44.tex:66–83`), so the table reads like the paper.

First content (WP-13): `Num.Endgame`, `Num.Tip`, and the Lemma O theorems from WP-5.

## Open choices for Micah

- **Bare `import Mathlib` upstream.** Replacing the seven bare imports would cut the heavy closure from 8.1 to 5.1 GB of oleans. It edits committed files in CWFlow and `../MM` and forces a full rebuild of everything downstream. Not needed for this plan; worth doing only if heavy compiles stay a problem.
- **K5 budget:** 80 agent-hours here, against SCOPE2's 150.
