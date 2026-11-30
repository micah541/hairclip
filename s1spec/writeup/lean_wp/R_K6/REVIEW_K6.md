# Fidelity review of the K6 gate (E_I level-0 T₁ + T₃ + T₂(IR), Lemma D level 0)

25 Nov 2026. Reviewer: Fable, not a writer of K6. Read-only; no Lean compiled; nothing written outside this
directory. Peak memory: one sympy run under a 800 MB limit.

**Verdict: OK WITH FIXES.** No blocking finding for the gate. The Lean statements are the inequalities the verifier
consumes (direction, constants, norms, weights, zones), every numeric literal is on the safe side of its certificate,
and nothing is vacuous. Fixes: a lint (F1), cert-tag records (F2, F3), two statement-use rules for the bulk (F4, F5),
one records item (F6). Two items are outside Lean and need Micah's decision: a verifier-side coverage sliver at
`x = 10.25` (V-1) and a text inconsistency in Lemma D (T-1). Step 3 is not closed by any of this.

Labels: [read] read in the file today; [meas] recomputed today (hashes, JSON values, script runs); [sym] sympy rerun
today; [hand] my argument, not machine-checked; [rep] from the K6 report; [est] estimate.

Short names: `K/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/K6/`; `v44/` =
`/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`; `V/` = `/home/claude/s1spec/step3nl_v4c/`;
`C/` = `/home/claude/s1spec/writeup/lemmaU/bulk/fix13_v37chain/`; `ei` = `v44/ei_lemma_v4c_v44.tex`.

## 0. What was reviewed

- Lean, read in full: `EIStatement`, `LemmaDStatement`, `NumericsK6`, `NumericsK6C`, `CLinkDefs`, `CLink`, `HairDefs`,
  `HairWeight`, `HairT13`, `ShapeLink`, `LemmaD` (level-0 part), `IBP` (`integral_eq_of_flux`, `wl2`); `HairT2`
  (statements and the two headline proofs); WP-8 definitions `DefsCutoff.lean:37–64, 185, 229–249`,
  `DefsEnergy.lean:71–132`, `Shrinker.lean:59–96`. Proof bodies of `T1/T2/T3.lean` not read (kernel-checked).
- [meas] All 17 files in `K/` are byte-identical to `lean_wp/K6/snap/`. Token scan: no `sorry`, `axiom`,
  `native_decide`, `maxHeartbeats`, `admit`, `unsafe`, `implemented_by`.
- Texts: `ei:30–135`; `v44/lemmaU_v44.tex:165–197`; `v44/lemmaS_A_v44.tex:108–125, 300–330`.
- Verifier and certificates: `V/verifier/rhs_iv.py:118–162, 355–366`, `constants.py:83–114`;
  `V/v4cert/out/constants_v4.json`, `c2_t3d.json`, `c2_t3d_boxes.json`, `c1_cut_sups.json`; `V/v4cert/c2_t3d.py`,
  `c1_cut_sups.py:60–100`; `V/agent_int/v2/int_garding.py`, `int_common.py:99–142`, `v2_T4_P2_0.25.json`;
  `V/agent_coup/verify_identity.py`, `run_coup.py:1–70`, `coup_common.py:70–84`, `coupling_constants.json`;
  `V/agent_int/planB/pb_common.py:87–100`; `/home/claude/s1spec/step3/hstail.py:49–57`;
  `C/t2_A/out/A_interface.json`, `C/t4_cert/out/U_cert_v36_pass2.json`.
- Not checked: Lemma D level 2 (`fix10_proofs`, G1) is outside the gate; `pb_nlin.box_vals` (the base `c` table) was
  not re-derived, only its use; hours and line counts are the report's.

## 1. `@cert` fields against the files [meas]

Hashes: `constants_v4.json` 590102ee… (as cited; pinned in `FINAL_manifest_v38.json`); its `args.inputs` pin the four
raw files below, so they are pinned transitively. `A_interface.json` c48791b2…, `U_cert_v36_pass2.json` 645b3a80…
(as cited; pass 3 has the same `supersolution` values). The `step3nl_v4/` and `step3nl_v4c/` copies of the raw files
are byte-identical.

| Field | Lean literal | File / key (re-read) | Raw value | Verifier copy (`constants_v4.json`) | Safe side |
|---|---|---|---|---|---|
| `Garding.MU1` | ≥ 0.1555226466184065 | `v2_T4_P2_0.25.json` `sup["[10.25,16.25]"]["-mu1"]` (binding; other 4 regions ≤ −0.2868) | −0.15552264661840653 | `MU1` 0.1555226466184065, dir down | yes |
| `WeightSups.PSI1` | ≤ 1.3048713258470932 | `c1_cut_sups.json` `weight.PSI1` | 1.304871325847093 | 1.3048713258470932, up | yes |
| `WeightSups.PSI2` | ≤ 1.6954376780660845 | `weight.PSI2` | 1.6954376780660843 | 1.6954376780660845, up | yes |
| `two_PSI1_const` | 2.6097426516941864 | `weight.two_PSI1` | 2.609742651694186 | 2.6097426516941864, up | yes (`norm_num`) |
| `T2IR.AF` | ≤ 0.06955503763448807 ρ | `coupling_constants.json` `P.2.rigorous.a_f` | 0.06955503763448806 | 0.06955503763448807, up | yes |
| `T2IR.BF` | ≤ 0.03935891543587019 ρ | `…b_f` | 0.03935891543587018 | 0.03935891543587019, up | yes |
| `CTables.IR` | (6.921919145952418e-05, 1.776851482304665e-05, 0.023534269304946072) | `c2_t3d.json` `tables.0.00025.IR.sup.{c,c_a,c_b}` | (6.921919145952417e-05, 1.7768514823046647e-05, 0.02353426930494607) | `TQ[0.00025][IR][*]` = Lean literal, up | yes |
| `CTables.ZA` | (0.0019776843109866613, 4.6238196659942346e-05, 0.12625007936730986) | `…ZA.sup…` | (0.001977684310986661, 4.623819665994234e-05, 0.12625007936730984) | = Lean literal, up | yes |
| `CTables.ZB` | (0.0033654761100478945, 6.164049716517186e-05, 0.1651209793053568) | `…ZB.sup…` | (0.003365476110047894, 6.164049716517185e-05, 0.16512097930535677) | = Lean literal, up | yes |
| `LemmaD0.Eh_le` | ≤ 1.2003045211715115e-6 | `U` `supersolution.EA[0]` | 1.2003045211715114232e-6 ± 3.03e-27 | – | yes |
| `Dsrc_le` | ≤ 1.808649164254785e-7 | `A` `res.tight.Dsrc[0]` | 1.80864916425478e-7 ± 3.89e-22 (double 1.808649164254784e-07, up) | – | yes (room 1e-22) |
| `F2_le` | ≤ 3.593123915417e-13 | `res.tight.F2[0]` | 3.59312391541699e-13 ± 2.61e-28 | – | yes |
| `gp_ge` | ≥ 0.242926424882121 | `res.tight.gp[0]` | 0.242926424882122 ± 2.13e-16, lo | – | yes |
| `coup_le` | ≤ 1e-20 | `res.tight.coup[0]` | ≤ 1e-323 | – | yes |
| `oh_le` factors | 5.84251055786477e-9, 1.70282351482779e-9; 0.071470377045385746, 0.33010950945996509 | `res.tight.kappa_o[0][0..1]`; `U` `supersolution.N2[0..1]` | 5.84251055786476e-9 ± 4.55e-24, 1.70282351482778e-9 ± 3.94e-24; 0.071470377045385745542 ± 9.9e-23, 0.33010950945996508613 ± 2.1e-21 | – | yes |
| `Ds_le` | ≤ 8.738272649190335e-10 | `res.tight.B0.D_window_slope[0]` | 8.73827264919033e-10 ± 4.64e-25 | – | yes (room 4e-25) |
| `ac_const` | 0.976232249400863 ≤ (1+0.11²)⁻² | `res.tight.amin_c` | 0.976232249400864 ± 3.04e-16, lo | – | yes (`norm_num`) |
| `lemmaD0_constants` | C0₀ ≤ 1.1328e-6, C1₀ ≤ 1.5226e-9 | `U` `supersolution.C0[0]`, `C1[0]`; `r_export[0]` = 1249/1000 | 1.13274295837e-6, 1.52255285417e-9 | – | yes |

All 30 literals are on the safe side. Tag defects are in F2.

## 2. Is each statement the inequality the verifier consumes?

| Item | Text | Verifier | Lean | Result |
|---|---|---|---|---|
| T₁, level 0 | `ei:95, 129`: `⟨v, L₁v⟩_W ≤ −μ₁V₀² − ½V₂²`, `L₁ = −∂⁴ − k²∂² − (7km + q/4)∂ + e₀`, `e₀ = −8m² − (5/2)kp` (`ei:63`) | `rhs_iv.py:365` `I0n = MU1·V0² + ½·V2²`; `MU1` from `constants_v4.json` (`constants.py:98`), not the typed 0.1552 | `t1_hair`: `∫_{10.25}^{60} W v L₁v ≤ −0.1555226466184065·V₀² − ½V₂²`, `V_j = wl2 wW`, `v = v′ = 0` at both ends | same inequality [read]. `mu1Form` = `forms(c2,c1,c0)` of `int_garding.py:24–27` term by term; `a₂′, a₂″, a₁′` in `HairDefs` agree with the profile ODE `k′ = m, m′ = p/4, q′ = 1 + kp` [hand]. Flux and Young identities: residual 0 [sym] |
| T₃, level 0 | `ei:100` line 1, `ei:131` (I1) | `rhs_iv.py:159`: `CBAR·V2² + (C1 + two_PSI1·CBAR)V1V2 + (PSI1·C1 + PSI2·CBAR)V0V2`, `CBAR = TG('c')`, `C1 = TG('c_a') + TG('c_b')·sg1` | `t3_state`: the same expression with `c̄ = 0.0033654761100478945`, `C₁ = 6.164049716517186e-05 + 0.1651209793053568·s_{g1}` | same [read]. (I1) re-derived by hand: signs and the two boundary conditions (`v = 0`, then `v′ − ψ′v = 0`) are right; residual 0 [sym]. `TG` = max over IR, ZA, ZB is ZB for all three [meas]. All three coefficients are ≥ 0, so replacing `V₁` by the verifier's interpolation bound is monotone |
| T₂ on IR, level 0 | `ei:100` (`a_f W₁² + b_f B²`), `ei:130` | `rhs_iv.py:158` `AF·W1² + BF·B²` | `t2_IR_hair_le` + `t2_IR_shape`: `−∫_IR W ζg [L₁,ζ]g ≤ a_f‖w̃′‖²_ρ + b_f‖w̃″‖²_ρ` | same [read]. `commL1` = `[L₁, ζ]g` (re-derived by hand); `AzForm`, `BzForm` = `verify_identity.py:11–12`; `a_f = sup (A_z/W)·(W/ρ)` positive part (`run_coup.py:56–66`, `e2 = φ − φ_I`), so `A_z ≤ a_f ρ` is the certified statement. `ρ = e^{−φ}`, `W = e^{−ψ}` with `ψ(0) = 0` in both. Boundary terms at 16.25 vanish because `ζ′ = ζ″ = ζ‴ = 0` there (checked for every term of the flux) |
| zone | `ei:77, 131`: T₁, T₃ global on `[10.25, 60]`, no boundary term at 16.25, 57; T₂ split IR / OR, OR part in `K₀^OR` | – | T₁, T₃ on `Icc xIR0 xOR1`; T₂ on `Icc xIR0 xIR1` | same. "On Z₁" in the gate wording is the text's zone rule, correctly read |
| Lemma D | `lemmaU_v44.tex:173–186` | `A_interface` `C0_rule`, `C1_rule`; `U` `supersolution.C0/C1` | `lemmaD`: `∫x ≤ (Ê + D^src)/(r a_c) + (2F²/γ′ + coup + oh + D^s)/(r a_c)·T` | same as the lemmaU form. Lean is slightly more general where it differs: (D1) a.e., `E` continuous with integrable derivative, no sign condition on `F`, `𝔰`, `D^c`, `D^s`. Lean uses the exact `a_c`; the chain uses the lower bound `amin_c`, which is the safe direction |

Weights and cutoff [read]: `dpsi = (1 − s)·4x/(1+x²) + s·φ′`, `s = S₇((x − 30.25)/8)`, `φ = ¼(1+x²)^{2/3}`,
`ζ = S₇((x − 10.25)/6)·S₇((60 − x)/3)` agree with `ei:38–40` and with the scripts at `P = 2`. `psiP2..psiP4` are Lean
`deriv`s of `dpsi`, so they cannot drift from it.

The report's statement "no text ↔ verifier mismatch in the K6 items" holds for what I checked. Its remarks R1–R4 are
correct [meas for R2: `coup[0]` = 1e-323, `kappa_o[0][2]` = 1.5e-323].

## 3. The boxes (B-a)–(B-d)

`c_state` / `t3_state` hypotheses against `ei:49–52` and `c2_t3d.py:145–149` [read, meas]:

| | Text | Script box | Lean |
|---|---|---|---|
| (B-a) | `|α| ≤ 2.5e-4` | `A = arb(0, AMAX)`, level 2.5e-4, both signs | `|α| ≤ 2.5e-4` |
| (B-b) | IR: `S_{0r}, S_{1r} ≤ 1e-3` | IR: `e0 = e1 = 1e-3` | `|w|, |w′| ≤ 1e-3` on `[10.25, 16.25]` |
| (B-c) | `|w′| ≤ 0.02` on `[16.25, 60]` | ZA, ZB: `e1 = 0.02` | `|w′| ≤ 0.02` on `[16.25, 60]` |
| (B-d) | `|w| ≤ 0.02` on `[16.25, 26]`, `≤ ½` on `[26, 60]` | `e0 = 0.02 if x < 26 else 0.5` | same; at `x = 26` Lean asks for the 0.5 box, which the script's box starting at 26 certifies (`c2_t3d_boxes.json`: `xa = 26.0`, `kU` jumps there) |

- `c^a = c_k m + c_{U₀}U₁ + c_{U₁}a₂`, `c^b = c_{U₁}` match `Dx(coef).subs(g1, 0)` and `diff(coef, U1)`
  (`c2_t3d.py:41, 71–73`). The script evaluates `a₂ = u₀″` from the same `α`-ball independently of `U₀, U₁`; Lean
  ties them. Certified sup ≥ Lean sup.
- The link from the verifier's variables (`S_{0r}`, `s_{I1}`, `S^V_0`, `|w(34.25)| + 25.75·S^V_0`, `s_{g1}`) to
  these pointwise boxes is not in K6 (report §5 item 3). It belongs to the derived-sup lemmas of WP-21.
- `CTables S D` is a statement about `D : SlowData`, which only records `ψ̂₃, ĥ₂ ∈ C⁴`. It is true for the `c4fun.py`
  functions only. That is the intended design (PLAN R4), but it means `SlowData` is part of the numerical interface.

## 4. Vacuity and junk values

| Risk | Status |
|---|---|
| `cQ = 1 − (Q²)⁻¹` at `Q = (1 − kU₀)² + U₁² = 0` (Lean gives `c = 1`) | **Guarded.** `c_state` derives `Q ≠ 0` from the table bound `|c| ≤ 0.0034` before using `(Q²)⁻¹`, `(Q³)⁻¹`. The table itself is true there: `c2_t3d.py:111` asserts `|kU₀| < 0.5` on every box |
| `1 − k u₀` (review `R_WP15_16` F2: `Φ_F`, `N`, `d₀₀₀`) | **Not touched by K6.** T₁, T₂, T₃ at level 0 contain no `1/(1 − ku₀)`. It returns in T₅, T₇, T₉, T₁₂ (see F5) |
| `wl2` of a non-integrable function (integral = 0) | Guarded: every `v_j` in a `Jet4` is continuous on `Icc`; `ShapeLink` takes integrability as an explicit hypothesis |
| `v₄` on the exceptional set `B` | Harmless: measure zero; `v₃` continuous with integrable derivative off a finite set gives the fundamental theorem (`integral_eq_of_flux`) |
| Division in Lemma D | `0 < γ`, `0 < r`, `0 < a_c` are hypotheses |
| Hypotheses jointly unsatisfiable | No. `Jet4`, `Jet3`, `C1J` hold for smooth functions; `LemmaD0` is a set of bounds on free reals (satisfied by the bounds themselves); `WeightSups` is a closed statement about explicit functions; `Garding`, `T2IR`, `CTables` are certified for S₁, modulo V-1 |
| Statement weaker than it reads | `LemmaD0` does not constrain any Lean object: the content of level 0 is (D1)–(D3), still hypotheses. The report says so in §5 item 4; its §2 sentence "every one a bound on an explicit Lean expression" is wrong for these seven fields (F2) |

## 5. Findings

| # | Severity | Where | Finding | Fix |
|---|---|---|---|---|
| F1 | medium (process) | `K/EIStatement.lean`, log 06:29 | The author's own statement defect: `−(1/2) * ∫ … − ∫ …` parsed as `−(1/2) * ∫ (… − ∫ …)`. It was caught only because the proof failed. A statement file is compiled without a proof (PLAN R5), so the same slip in a hypothesis, or in a statement proved later by someone who trusts it, would not be caught | Lint, written and tested: `R_K6/tools/int_lint.py` (§6). Add it to the acceptance test of every package and to `kb.sh`-style compile wrappers |
| F2 | low (records) | `K/NumericsK6C.lean` tags; `K/NumericsK6.lean` | (a) `CTables` tags give `value=` the `constants_v4.json` value while citing `c2_t3d.json`, whose raw value is one ulp lower. (b) `WeightSups`, `T2IR` cite `step3nl_v4/…`, `Garding`, `CTables` cite `step3nl_v4c/…` (identical bytes; the pinned tree is v4c). (c) `LemmaD0` fields are tagged `kind=c` but bound free parameters. (d) Keys are prose (`sup[region]["-mu1"] (min over …)`), not machine-readable | One tag grammar: `@cert file= key=<json path> raw= lit= dir=<up|down> kind=`. Then `numerics_table.py` (owed since WP-13) can do §1 mechanically. Mark `LemmaD0` as `kind=param` |
| F3 | low (records) | `K/HairT13.lean` | `t1_hair`, `t3_hair` have no `#guard_msgs` of their own (10 guards, the report says 12 theorems are guarded). They are covered through `ei_level0_T123` and `t3_state` | add two guards, or correct the sentence |
| F4 | low (use) | `K/LemmaD.lean:121` | `lemmaD_level0` concludes with the 5-digit display values 1.1328e-6, 1.5226e-9. The chain consumes the certified `C0[0]`, `C1[0]` (5e-5 smaller). Lemma U's closed arithmetic has margins ≥ 1.18, so this is harmless today, but a rounded intermediate is how constants drift | In WP-23/25 carry the exact expression of `lemmaD` plus the fields; keep `lemmaD_level0` as a display corollary |
| F5 | low now, needed for WP-21 | – | Guard recipe for `1 − k u₀` and `1 − k u`: the stage-C2 table has `TQ[level][zone][kU]` (`sup |k·U₀|` over the box, which contains `ω₀ = 0`). One field per zone gives `|k u₀| ≤ kU < 1` and `|k u| ≤ kU < 1` | Every WP-21 statement that contains `Q_u`, `C_u`, `E_A`, `E_B`, `Φ_F`, `N_low` takes that field and proves non-vanishing first, as `c_state` does for `Q` |
| F6 | low (records) | repo | `K/` (17 files), `K5JoinOpen`, `K5JoinV2*`, `Lift/*` are not in `Hairclip/All.lean` and not committed (`HOUSEKEEPING/HK_LOG.md`). Raw per-file compiles only | one `lake build CWFlow.Hairclip.All` after adding them; Micah commits |

Outside Lean (need Micah's decision; neither blocks the gate):

- **V-1, verifier side, new [read, meas; effect est. negligible].** The σ-box certificates (`int_garding.py`,
  `c2_t3d.py`, both through `make_segments` / `make_box`) start their first box at
  `σ = sig_of_x(10.25) = 10.25 + (upper end of the tip enclosure)` and bound the profile on each box by the tail
  bounds `profile_bounds(sa)`, valid for `σ ≥ sa` (`hstail.py:49`). For the true tip `σ_tip` below that upper end,
  the points `x ∈ [10.25, 10.25 + δ)`, `δ ≤` width of the tip enclosure `≈ 9.4e-10` (`c2_t3d_boxes.json`: last
  `xb = 60.000000000943984`), have `σ < sa` and are covered by no box as far as `k, m, p, q` are concerned (the
  explicit `x`-functions are covered). So `Garding.MU1` and `CTables.IR`, stated on all of `[10.25, …]`, are certified
  on `[10.25 + δ, …]` only. Interior breakpoints share exact σ endpoints and `x = 60` is covered. The `x`-box scripts
  (`run_coup.py`, `c1_cut_sups.py`) do not have the issue. Same kind of item as the `f12_sliver` stage of (A). Fix
  options: (a) a small sliver stage certifying the same sups on `σ ∈ [10.25 + lower tip end, sig_of_x(10.25)]`
  (seconds; new files; one manifest addendum); (b) leave the certificates and add a Lean lemma that the sliver
  contributes nothing (needs a crude bound of `μ₁`, `c` there, which again needs profile bounds). I recommend (a),
  together with a sweep of the other σ-box scripts (`c4_hardy`, `pb_ramp`, `int_nlin`, …) for the same pattern at
  their left ends. Until then the two fields should carry a doc note.
- **T-1, text.** `v44/lemmaS_A_v44.tex:320` writes `C0_k = (Ê_k + D^c_k)/(r_k a_c)` and `ĉ_k` in `C1_k`;
  `v44/lemmaU_v44.tex:186` writes `D^src_k` and `coup_k`. The certified numbers are the `D^src` form (report R1,
  confirmed: `C0_rule`). In addition `lemmaS_A_v44.tex:117, 125` has `coup_j(τ) = Σ_{k<j} Ĝ^core_{jk} 28⁻⁴ E^A_k(τ)`,
  a function of `τ`, while Lemma D's (D1) takes a constant. The step `coup_j(τ) ≤ ĉ_j` (from (D3) at the lower
  levels) is used silently. Trivial at `k = 0`; for `k = 1, 2` WP-23 needs it stated. One sentence in the next text
  round.

## 6. The lint (F1)

`R_K6/tools/int_lint.py` (45 lines, Python only, no Lean): after stripping comments it finds every `∫`, `∑`, `∏`,
and reports it if a binary `+` or `−` follows at the same bracket depth before a relation, `:=`, or the closing
bracket. Rule it enforces: an integral followed by `+`/`−` is written `(∫ …, …)`; a body that is a sum is written
`∫ …, (f + g)`.

- [meas] It flags the defective first draft of `T1_level0_statement` (reconstructed from the log).
- [meas] 0 hits in the 17 K6 files and 0 hits in the other 100 files under `Hairclip/`, so it can be switched on
  without touching existing files.
- Limits: textual, so it does not see notation defined elsewhere or `∫` hidden in a `local notation`.

Second, complementary check (needs a compile, a few seconds per statement file): end each `*Statement.lean` with
`set_option pp.parens true in #print <X_statement>` and keep the output in the log; the reviewer reads the
fully-parenthesised form instead of the source.

## 7. What the gate does and does not show

- Shown: for the cleanest level-0 terms, the Lean inequality is the verifier's, with certified constants as fields,
  in about 1.5 agent-hours [rep]. `tools/flux_check.py` reruns with all five residuals 0 [sym,
  `R_K6/tools/flux_check_rerun.log`].
- Not shown: anything about T₄–T₁₂, level 2, the derived sups, the regularity link `v = ζw′ ∈ Jet4` (U-1), or (D1)–(D3)
  of (A). The report says this (§5); I agree with its list.
- The gate condition "stop if it surfaces a text defect" (K5 verdict C3): T-1 is a wording inconsistency with the
  numbers unaffected, and V-1 is a certificate-coverage sliver with no numerical effect [est]. I do not read either
  as a reason to stop; both should be decided before `Garding` and `CTables` enter `Num.All`.
