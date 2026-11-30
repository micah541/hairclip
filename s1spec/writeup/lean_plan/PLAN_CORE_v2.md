# Analytic core, plan v2 (WP-18..28 re-cut after K6)

25 Nov 2026. Planning only; no Lean compiled. Replaces PLAN.md §2 "Step-3 analytic core" and the K5 verdict's
re-estimate. PLAN.md §1 (rules R1–R6, lint, queue) and §4 (numerics interface) stay in force.
Inputs: `PLAN.md`, `lean_scope2/SCOPE2.md`, `lean_wp/K5_VERDICT/K5_VERDICT.md`, `lean_wp/K6/K6_REPORT.md`,
`lean_wp/R_K6/REVIEW_K6.md`, `lean_wp/R_WP15_16/REVIEW.md`, `lean_wp/WP15b/WP15b_REPORT.md`.
Labels: [meas] from a report or log; [est] estimate. Nothing here says step 3 is closed, in Lean or on paper.

Short names: `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`; `ei` = `v44/ei_lemma_v4c_v44.tex`;
`V/` = `s1spec/step3nl_v4c/`; `C/` = `writeup/lemmaU/bulk/fix13_v37chain/`; `AI` = `writeup/author_items/author_items.tex`.

## 1. Calibration and what changes

| Data point [meas] | Lines | Hours | Rate |
|---|---|---|---|
| K6 (level-0 T₁, T₂, T₃, Lemma D): inequalities written as flux identities + pointwise bounds | 1,689 | 1.5 | ≈ 1,100 lines/h |
| WP-4 (interpolation chain, one monolithic proof, a heartbeat timeout) | 938 | 2.5 | ≈ 375 lines/h, at plan hours |
| K5 join, WP-3, WP-6 (identities, 1D calculus) | – | – | 370–1,400 lines/h |

Planning rates used below [est]: 500 lines/h for terms that reduce to one flux identity plus pointwise bounds (half
the K6 rate, because K6 took the cleanest terms); 250 lines/h for bookkeeping-heavy or time-integrated arguments;
100 lines/h for statement files. Reviews are listed separately.

Lessons built into the plan:

1. **Fidelity is the main risk, not proof engineering.** K6 found no proof difficulty; it found one mis-parsed
   statement (caught by luck), and the review found tag errors and a certificate-coverage sliver. So each package has
   a fidelity acceptance test against the verifier constants, and a reviewer who did not write it.
2. **Statements first, and reviewed first.** Every analytic package is split into `-S` (statement + `Num` fields +
   cert tags, compiled, no proofs) and proof sub-packages. Proofs start only after the `-S` review.
3. **One review per package**, short, on the statement and the fields; proof bodies are left to the kernel.
4. **Write every integration by parts as a flux identity** (`integral_eq_of_flux`, sympy finds `R`, Lean checks
   `R′` with one `ring`), and every later step pointwise. Avoid monolithic proofs (WP-4).

### Acceptance test for every core package (AT-core)

PLAN.md's AT, plus:

- `int_lint.py` (`lean_wp/R_K6/tools/`) reports 0 hits; each `*Statement.lean` ends with a fully parenthesised
  `#print` of its statement, kept in the log.
- Every `Num` field has a tag `@cert file= key= raw= lit= dir= kind=`; `numerics_table.py` (WP-13b) re-reads each file
  and checks, in exact rational arithmetic, that the literal is on the safe side of the raw value, and that the
  file's sha256 is pinned (directly or through `constants_v4.json` `args.inputs`) in `FINAL_manifest_v38.json`.
- **Fidelity check:** a table "Lean term ↔ text line ↔ verifier line ↔ constant key" for every term of the package,
  filled by the writer and re-read by the reviewer against `V/verifier/rhs_iv.py` (E_I, E0, E2), the (A)-chain
  scripts and JSONs under `C/`, or the flux scripts. Same variable, norm, weight, zone, box, rounding direction.
- No junk values: every statement that contains an inverse states or derives its non-vanishing first (recipe for
  `1 − k u₀`, `1 − k u`: the `kU` table field, `R_K6` F5).
- Exact expressions are carried between packages; rounded display constants only in leaf corollaries (`R_K6` F4).

## 2. Packages

All light. "Heavy" below means heavy in bookkeeping or polynomial size (risk of heartbeat splitting), not in imports.
Lines and hours are [est].

| WP | Goal | Source | Deps | Weight | Lines | Hours | Fidelity target |
|---|---|---|---|---|---|---|---|
| **13b** | Tools: `numerics_table.py` with the tag grammar; `int_lint` in the compile wrapper; re-tag `NumK6*` (R_K6 F2, F3); move `K6/*` into `All.lean` | PLAN §4; `R_K6` F1–F3, F6 | – | light | 300 py | 2–3 (Sonnet) | all 30 K6 literals reproduce `R_K6` §1 |
| **18a** | Toolkit I: promote `K6/IBP` (flux identity, `wl2`, weighted Cauchy–Schwarz, Young); interpolation `V₁ ≤ (V₀(V₂ + c₁W V₀))^{1/2}`; zone Sobolev sups (`K_W`, `K_ρ`, Hardy `Φ`); level-0 cutoff IBP (I10) | `ei:40–42, 77, 133–134`; `V/v4cert/c4_hardy.py` | – | light | 1.5–3k | 4–8 | `c1W`, `KWIR`, `KAP_*`, `RWR`, `HD[*]` keys |
| **18b** | Toolkit II: window Sobolev, sup-free cubic/quartic, layer cake, comparison, H-J-W integration | `v44/lemmaU_v44.tex:167, 195, 227, 235, 374`; `v44/lemmaS_A_v44.tex:182–200` | – | light | 1.5–3k | 5–10 | none (pure analysis) |
| **21-S** | Full statement of the E_I lemma, both levels: `I₀, L₀, I₂, L₂`, `Σ_Z`, `R₅`, `R_Q`, derived sups, modulation bounds `AB`, `BT` as an interface structure; `Num.EI` fields for Table EI:tab:const; hypotheses (B-a)–(B-f), (E0), (E2), (H8), (I3′) | `ei:35–60, 84–124`; `V/verifier/rhs_iv.py:118–260`; `EI_SPEC.md` §5 | K6 | **fidelity-critical** | 500–900 | 5–8 + review 3 | line-by-line against `_ei_v4` and `constants_v4.json` (269 keys) |
| **21a** | Level 0, rest: T₄ (`R_Q`), T₅ on Z₁ and IR, T₆ | `ei:132–135` | 21-S, 18a | medium | 1.5–3k | 5–10 | `TQ[*]` rows `d010…d300, A0, A1`, `k4_*`, `k3_*`, `C0P`, `C0Hb` |
| **21b** | Modulation terms T₇–T₁₂ at level 0 and the `L` list | `ei:136–140`; `V/v4cert/u3_strip_form.py` | 21-S, 18a | medium; first use of `1 − ku` | 1.5–3k | 6–12 | `T0, TC0, NAB, NP3, NP12, DQ0/1, EA0/1, QUF, FNW*` |
| **21c** | Level 2: `½ d/dτ V₂² = ⟨D₂v, v_τ⟩_W` (extends WP-17), T₁ (μ₂, E₁, E₀), T₂ (`c_j`), T₃, T₄, `Σ_Z`, `R₅`; decide the D-4 route (density on `𝓗` or six derivatives) | `ei:72–76, 129–134` | 21-S, 18a, 19-S | **heavy** (12-monomial `N_low′`, I8) | 3–6k | 15–30 | `MU2`, `E1, E0`, `CF0..3`, `_a/_b` rows, `two_PSI1`, `PSI2` |
| **21d** | Derived sups from the free variables and the box hypotheses: `S_{1r}…S_{2z}`, `s_Z`, `s_{OR}`, `s_{g1}`, `s_G`, `S_{all34}`; closes the hypotheses of `t3_state`, `t2_IR_shape` | `ei:42, 49–56`; `V/verifier/closure.py` `box_assert` | 21-S, 18a | medium | 1–2k | 5–10 | region constants `KREG`, `z35_96`, `s1v32`, `s1v54` |
| **19-S** | Statement of (P2′) and U-1 in the form the energies need: `v = ζw′ ∈ Jet4` on `[10.25, 60]` for the chart of WP-15b; `SlowData` extended to piecewise C⁵ with the breakpoint set `B` | `v44/U1_regularity_v44.tex:142–195`; `V/agent_int/v3/c4fun.py` | 15b | fidelity-critical (regularity class) | 300–600 | 4–6 + review 2 | `B` = breakpoints of `c4fun.py` |
| **19** | Proofs: modulation map smooth on an open set (implicit function), path by Picard–Lindelöf, no breakdown before `T_max`, U-1 (a)–(d), Leibniz and piecewise IBP | same; `v44/continuation_v44.tex:41–112` | 19-S, 16 | heavy | 3–6k | 15–35 | modulation matrix constants (`Num.Mod`) |
| **20** | E0, E2 blocks (inner energies). Needs `Lop = dF(0)` first (`R_WP15_16` F1) and `Num.Spectral` (coercivity as statements over functions) | `step3_proof_v32.tex:120–165`; `v44/E0_LEMMA_v4c_v44.tex:41`; `ei:142–146` | 16, 18a, 21-S | heavy | 4–8k | 20–40 | `PI3`, `ALIN`, `BB`, `n3_123`, E2 fix constants, H8 |
| **22** | Cells ⇒ B1; tail lemma; reflected integral; the verifier's cell certificates as one hypothesis family | `V/verifier/TAIL_LEMMA.tex`; `v44/flux2_lemma_v44.tex:158–195`; `ei:120–124` | 10 | medium; interface design is fidelity-critical | 2–4k | 8–15 | `rate_table_fin13v4c_*.json` keys |
| **23-S** | Statements of Lemma S(A): level-`j` inequality (D1), Theorem (a)–(e), (D2) window form, with `Num.SA` | `v44/lemmaS_A_v44.tex:105–135, 300–330`; `C/t2_A/out/A_interface.json` | K6 | **fidelity-critical** | 400–700 | 4–7 + review 3 | `A_interface.json` `res.tight.*`, `HJW.*`, `segments` |
| **23a** | (D1) at levels 0, 1: divergence form, Lemmas P, L, conversion, Φ, tools on `O`; integration | `v44/lemmaS_A_v44.tex:145–300` | 23-S, 18b | heavy | 3–6k | 15–30 | `gp`, `F2`, `kappa_o`, `Ghat_core`, segment ratios |
| **23b** | (D2) on every window; level 2 with `r₂` (G1) | `v44/lemmaS_A_v44.tex:317–330`; `v44/G1_export_k2_v44.tex:45–140` | 23a | medium | 2–4k | 8–16 | `Dsrc`, `D_window_*`, `r2_export.*` |
| **24** | Flux lemma v2 | `v44/flux2_lemma_v44.tex:57–167` | 21-S, 23b | medium (time-integrated) | 2.5–5k | 10–20 | `FLUX0`, `FLUX2`, `C′`, flux v37 outputs |
| **25** | Lemma U: dU, T, launch, data term, U, N, closure, U-fine. Split into `-S` and 4 proof units when started | `v44/lemmaU_v44.tex:65–474` | 18b, 23 | heavy | 7–14k | 30–60 | `U_cert_v36_pass2.json` |
| **26** | Lemma R, zone III, cone family | `lemmaO_v32/lemmaR.tex:27`; `v44/step3_v44_main.tex:78–99` | 7, 25 | medium | 4–8k | 15–30 | `zone3_interface.json` |
| **27** | (P3′) interior regularity | `AI:37–120` | Lemma O toolkit (done) | light | 2–4k | 6–12 | none |
| **28** | Assembly: fields of `Step3Lemmas` replaced by proofs. Needs WP-12 (`blowup_core`, glue `Main.lean`), not yet done | `v44/bootstrap_v44.tex:66–103` | all, 12 | medium | 1.5–3k | 8–15 | field ↔ certificate table complete |

Totals [est]: 37–80k lines; Lean work 190–400 h; reviews 35–55 h (Fable); central ≈ 320 h. The K5 verdict's central
value was 330 h of Lean plus reviews; K6 lowers the proof-writing share and this plan spends the difference on
statements and reviews. Each defect found in a text or the verifier still costs 20–40 h outside Lean; expect 2–5.

Parallelism: `18a`, `18b`, `21-S`, `23-S`, `19-S`, `22`, `27`, `13b` have no mutual dependencies. After the `-S`
reviews, `21a`/`21b`/`21d` run in parallel, as do `23a` and `19`. `21c`, `20`, `24`, `25` come after. Four light
agents share the compile queue; a light compile is 15–30 s [meas].

## 3. Order for the next 1–2 days

**Start now (4 agents):**

1. **WP-21-S** (Opus writes, Fable designs the structure of `Num.EI` and the derived-sup definitions). The largest
   fidelity surface in the project; nothing in WP-21 should be proved before it is reviewed.
2. **WP-23-S** (Opus). Same reason for (A); also settles text item T-1.
3. **WP-18a** (Opus). No fidelity risk, unblocks 21a/21b/21d.
4. **WP-13b** (Sonnet). The acceptance test of everything else depends on it.

**When a slot frees (day 1–2):** WP-19-S (needed by 21c and by the `Jet4` link of the K6 theorems), then WP-27 and
WP-18b as fillers, WP-22's interface design (Fable).

**Day 2, after RC1:** WP-21a, 21b, 21d in parallel; WP-23a.

Not before Micah decides: anything that changes certificates or texts (V-1 sliver stage, text round).

## 4. Review checkpoints (Fable, reviewer ≠ writer)

| | When | What | Gate |
|---|---|---|---|
| RC1 | after 21-S and 23-S compile | statement and every field against `rhs_iv.py` `_ei_v4` / `L_list` and `A_interface.json`, in the format of `R_K6/REVIEW_K6.md` §1–§3 | proofs of WP-21, WP-23 start only on OK |
| RC2 | after 21a | level 0 of E_I complete: fidelity table, hours against estimate | if hours > 2 × estimate, or a text/verifier mismatch appears: stop, re-estimate, Micah decides |
| RC3 | after 19-S | regularity class and `SlowData` against U-1 and `c4fun.py` | 21c starts on OK |
| RC4.. | each package at delivery | AT-core, 1–2 h each | package enters `All.lean` |
| RC-final | before WP-28 | `Num.All` table against manifest_v38 and the kits | – |

## 5. Author and text items that block

| Item | Blocks | Owner |
|---|---|---|
| V-1: σ-box certificates do not cover `x ∈ [10.25, 10.25 + 9.4e-10)` (`R_K6` §5). Sliver stage or equivalent, and a sweep of the other σ-box scripts | `Garding`, `CTables` entering `Num.All`; any field from the same scripts in 21a–21c | Micah (go for a new stage + manifest addendum) |
| T-1: Lemma D, `D^c` vs `D^src`, `ĉ_k` vs `coup_k(τ)` (`lemmaS_A_v44.tex:117, 125, 320` vs `lemmaU_v44.tex:186`) | WP-23-S at `k ≥ 1` | text round |
| K5 C4: `U:lem:graph` must state the lift (S₁ self-crosses); `P ∈ C^∞`; the `τ₁` endpoint; uniform `ε′` past ±60; sign of `b` (`b_graph = −b_frame`) | WP-19-S wording; paper | text round |
| `Lop = dF(0)` as a Lean lemma (`R_WP15_16` F1); guard `1 − k u₀ ≠ 0` (F2) | WP-20; WP-21b | Claude (small) |
| D-4 (`ei:129`): the level-2 Gårding step uses six derivatives; the density argument is [hand] | WP-21c route | Fable decides at RC3 |
| Cell certificates: hypotheses of the Lean theorem, or a sum-of-squares experiment (SCOPE2 §1.4) | WP-22 interface | Micah |
| (P3′), Lemma O arc by arc, single-point statement, (P2′)/frame conventions (CLAUDE.md, Nov 24 list) | WP-27 source; WP-26, WP-28 | Micah confirms; Fable drafts |
| WP-12 (`blowup_core`, glue `Main.lean`) not yet written | WP-28 | Claude; one heavy compile |
| Commit of `K6/*`, `K5JoinV2*`, `Lift/*`; one `lake build CWFlow.Hairclip.All` | records only | Micah |
| Step-3 texts v44 are not independently final-reviewed after v42–v44 | calling anything closed | Fable, after the text round |
