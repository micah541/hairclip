> **CORRECTION, Dec 21, 2026 (later the same day).** The statement "No premise was found to be false" below is superseded. `Cert4_Step4Handoff`
> places the S1 tip at circle parameter `0`; the real tip is at `π`, so that premise is false for the real clip (hand argument,
> `TAKEOVER/C1_AUDIT/C1_AUDIT.md` §2; floating-point convention test `TAKEOVER/HANDOFF_TEST`). This audit did not examine the tip
> parameter. The corrected record is `Cert4_Step4HandoffPi` (`hairclip_blowupPi`, `TAKEOVER/TIPPI/REPORT.md`). The rest of this file is unchanged.

# Premise-truth audit of `hairclip_blowupC` (Dec 21, 2026)

Read-only audit of repo commit 5a4fc78 plus the untracked `SDDef/` and `HairclipMainC.lean`. No Lean file, literal or certificate was changed.

## Verdict
- **No premise was found to be false.** About 600 sampled values, covering most of the leaf fields I could evaluate cheaply, all satisfy the Lean bound on the theorem's own (C^4) objects.
- **Sampling is not proof.** Every "room" below is **[est]**: sampled arb/float values (point grids, corners, random states), from my own S1 profile, my own adjoint f3 and evaluators written from the Lean definitions. A sampled sup is a lower bound of the true sup. Nothing here replaces a certificate.
- **The certificate chain does not yet prove several premises as stated.** The reasons are the C^3/C^4 object change, missing producers, and hand content. These are listed under "Findings".

## How the checks were made
- `s1prof.py`: S1 by shooting, D = 2.50080627662, k0 = 1.53982063787, sigma_tip = -2.24907765112. All lie in the certified step-1 intervals.
- `lib.py`, `adj.py`: phi, W, chi, zeta, F, the nine coefficient functions, psi3C/h2C from the Chebyshev data with the C^4 corrections, and f3 from its own ODE (scale -2.5389e-25).
- `chk1`-`chk10`: one script per group; outputs `out_chk*.log|json`. chk5 and chk8 evaluate Python generated from the Lean text itself.
- The FAIL lines for AF, SA and IA in `out_chk4_*.log` were bugs in my evaluator (series truncation; kinked integrand). `chk4b.py` redoes them: OK. See LOG.md.

## Status codes
| code | meaning |
|---|---|
| M | certified object and domain match the Lean statement (code read), and my samples agree |
| T | certified for the C^3 slow functions, Lean uses C^4: recertification needed; samples on C^4 agree |
| P | match by code reading or an earlier review only; not sampled here |
| N | no producer script, or no stage asserts it; samples agree where made |
| H | hand/analytic content that no script proves |

## Cert1 (11 groups: M 4, P 1, N 5, H 1)
Domain convention: x = arclength from the tip; the true reading is sigma = x + sigma_tip.

| premise | Lean quantity | producer: object and domain | status | room [est] |
|---|---|---|---|---|
| `TipEncl` | sigma_tip in [-2.2490776515195, -2.2490776505754] | s1_tight CAPD bracket; stage `sigtip_assert`; tags cite `s1chart.py` source and `s1_tight/README.md` | M | interior |
| `TipS` | axis crossing, k(0), turning, length at tip | `prof_tight.txt` (CAPD, true S1); **two tags cite a README** | N (weak producer record) | X0: 2.2e-6 |
| `ArmEndS` | ray coordinate and angle at x = 60 | none ("OPEN certificate item") | N | 57.7509 vs 57 |
| `ArmRampS` | [0,15], [15,60] | none | N | 12.7509 vs 13.25 |
| `ArmCoreS` | [28,60] | none | N | factor > 1e3 |
| `GS2Cells` | sup over [0,8] of abs(k)(1e-4 + 2.5e-4 abs(psi3) + ...) <= 5.40e-4 | `GS_boot_v4c_v38.py`, c4fun, 1/64 cells; no @cert tag | M | 0.19% |
| `GS2Sups` | psi3, h2, k region sups | slow-function rows by GS_boot; **k rows have no producer** | N | psi3': 9.8e-4 |
| `ChartNum` | chart coefficients, closed cells, true reading, abs(alpha) <= 1.5e-4 (shell 2.5e-4) | `n1_chart.py`, `chart4_shell`, addendum: c4fun, slivers included; k = 3, 4 identity by sympy plus one hand lemma | P | - |
| `DProfFacts` | at sigma = x - 2.2490776515 | `b0_dprof.py`, c4fun | M | >= 3e-6 |
| `DProfFactsC` | at c = -sigma_tip | same script; its ball covers sigma_tip | M | >= 3e-6 |
| `IsF3Def` | some F of class C^4 near [0, 32 - sigma_tip] builds f3 | by construction (`lyap_copy.py`); smoothness of the CAPD profile F is a hand step; F itself is not pinned to a value in Lean | H | - |

## Cert2 (8 groups: M 3, T 4, P 1)
| premise | Lean quantity | producer | status | room [est] |
|---|---|---|---|---|
| `NumSpectral` | theta form: (Lv,v) + abs2(v'')/9 <= -abs2(v)/32 on {f1,f2,f3}-perp, half line [0, 32 - sigma_tip], C^3 class | theta certificate (`gen_hs3.py`): validated ODE on S1 hulls, same omega and FM; half-line form = Lean form | M | needs <= -0.03125, found -0.04891 |
| `NumMod`, Gram and G-b | G entries, r0, r1, gA, gB, gp, EPS1 | `mod_gram2`, `pair_f3`, `psi3ip`: **C^3** | T | 1.3e-6 up; gB 1e-6 class |
| `NumMod`, EA/EB rows | for all C^1 w in the two-zone box | `lem_integrals`: numbers **C^3**; the step to "for all w" is Cauchy-Schwarz by hand; strip box abs(w) <= 0.02 covered only by `fe_strip_k` (no stage) | T | worst ratio 0.78 on 14 random w |
| `NumMod`, SU/SR rows | strip commutator, sup norms | `lem_integrals`, `r2_strip_ibp` (profile only here) | M | worst ratio 0.45 |
| `NumModE0` | r0, r1, NEEDE, N3E2, NH2R, GABN, LOOPC, HOB ... | `bloop_*`, `e0_lemma_consts`: **C^3** | T | from 0.02% |
| `NumNl0`, linear part | mI, off, sl at abs(alpha) <= 5e-4 | `ibp_run` boxes use c4fun; `ibp_consts.py` reads the **C^3** `psi3ip.json`/`h2res.json` | T | mI2 0.24, rest more |
| `NumNl0`, quadratic/cubic part | gq, mc, sg, sm | `ibp_gen`/`ibp_run`, c4fun; bit-exact replay in UNITM_S2 | P | - |
| `HJWCertN` | two shell box bounds, two radial tests at q* = 256 | `hjw_stage`, `tail_cert`; `bb.qcut` uses the radial lemma inside the B&B | M | r1: 0.013374 vs 0.013871; radial x2.5 |

## Cert3 (16 groups: M 9, T 5, P 1, H 1)
| premise | producer: object and domain | status | room [est] |
|---|---|---|---|
| `NumEIW` (43) | weights only, closed zones; slivers at 10.25, 16.25, 26, 34.25 covered by the Nov 26 stage | M | KWIR is an equality; PHI34 1.1e-7 |
| `NumEIT`, coefficient tables | c4fun (`c2_t3d`, `c3_modx`, `agent_int/v3`); IR, ZA, ZB, OR boxes as in Lean | M | smallest 2.1e-4 |
| `NumEIT`, forcing norms FN, FNW, FNWd | `int_f23`, c4fun; alpha up to 2.5e-4 | M | 1.6% |
| `NumEIT`, Hardy majorants `hd_*` | numbers by `c4_hardy.py`; the **existence of an integrable majorant** is read off its cell function by hand | H | - |
| `NumE0T`, ALIN, strip, drift | `alin_E0_spec`, `e0_strip_drift`: **C^3** | T | CA1 3.4e-13 (profile only), rest >= 1e-4 |
| `NumE0T`, cubic monomials CF, C3S | `cubic_E0fine`: **C^3**, abs(alpha) <= 1e-3 | T | total remainder ratio < 1 on 5400 random points |
| `NumE0N` | GABN, NH2R, RA2, RB2 from `e0_lemma_consts`, `e2_consts`, `e0_strip_drift`: **C^3** | T | not sampled |
| `NumGard` | `garding_cert`, profile only | M | e1 0.5%, e0 0.3% (mu2 not sampled) |
| `NumE02T` (ND1-8, NF1-7) | `e2_nlin_regions.py`: **C^3, not rerun on C^4** | T | smallest 8.5e-4 |
| `NumModFF` | `lem_integrals`, `ag_exact` (no stage): **C^3** | T | agC 3.4e-4, rest >= 0.5%; `f3c1` is qualitative |
| `ShellProfNum` | `chart4_shell`, c4fun | M | 0.39% |
| `FluxShellNumW` | `flux2_coef`, c4fun | M | z4 8.3e-7 |
| `NumD1`, `NumD1L2` (145) | explicit cutoff functions, no S1; `d1_export`, `L2c` | M (136 of 145 sampled) | 2.7e-15 (`U_350`), usually 1e-7 to 1e-8 |
| `NumUCanonOL`, coefficient sups Fa, Fb (36) | explicit rational functions | M | 4.9e-8 |
| `NumUCanonOL`, kernels, launch, sweeps, outer | `u_export`, `u_outer`; two facts on cell bounds (monotone y_c, unimodal W) by hand (R_QH F-2) | P | - |
| `CellsCert` for `totS`, A15 | `bb.py` B&B; statement sampled by my evaluator generated from the Lean text, 10 + 9 cells and both anchors | M | absolute 5e-4 in every cell (= B&B tolerance) |

The pairing-level rows EA/EB/SU/SR in `NumMod` look like consequences of `NumModFF` plus Cauchy-Schwarz, so they look redundant (not proved here).

## Cert4: clause by clause (11 groups: M 1, N 1, H 9)
Numbers: `STEP4_RESULT.md`, `out_v40` stages. All are certified for the *numerical* solution enclosure. That this solution is the Lean flow is the hand argument C-1.

| clause | what step 4 certifies | what stays by hand | status |
|---|---|---|---|
| `signs` | C(lo) = +1.62e-23, C(hi) = -1.63e-23, unique root in a 4e-16 box that contains the bracket | nothing; I re-evaluated Lean's `closureInt` from the Lean mode list by DFT (N = 16384 and 32768 agree) and matched all 3761 modes to `gamma0_final.json` | M |
| `P1.lam <= 6.75e-5` | `t1clock.json` ln-lambda gives [6.4920e-5, 6.7401e-5] | **no stage asserts the Lean bound**; hand-off factor lambda_f <= 1 is typed | N (room 0.15%) |
| `0 < t1 < Tstar` | t1 in [4.5978574775, 4.5978586144], curvature bounded on P1 and P2 | existence past t1: C-1 plus the Lean blow-up criterion | H |
| `h1_*` | abs(alpha) <= 1.1739e-4, sqrt(Lambda) <= 2.29e-8; same weights, half line, zeta and C^4 psi3/h2 as Lean (`h1.py` read) | base-to-true-curve transfer by constants C_alpha, C_Lambda | H (x1.27, x2.18) |
| `h2`, `h2f`, `h3` | shells and windows with weight 28/y and D = y d/dy, c4fun; matches `shellE` | same transfer | H (x27, x3.2, x15.7) |
| `h3_K4` | y in [50,350] = centre 200, L = 50, X = 3 | chart to `ArcAt` language | H (x10.7) |
| `charts` (H4) | AUDIT_H4: true curve is a ray graph on [14,700] | C-1 | H |
| `h5` | cone and far families | base-arclength centres versus Lean's ray-coordinate centres | H (x1.40 at the thinnest data row) |
| `HandOffFar`, `far_end` | `hfar_assert`: arclength 730 against 356244 | parameter to arclength map | H |
| `gs_ku`, `gs_du` | 6.52e-3, 0.0542 on 60.25 | C-1 | H |
| identification C-1 | nothing in Lean; Uniqueness.lean and the maximal-flow lemmas are pieces of it | gauge lemma, P2 a-priori form, Galerkin limit | H |

**Time origin: no problem.** Step 4 labels Gamma0 "t = 0.001" but quotes t1 as time since Gamma0. Lean starts the flow at 0, and the flow is autonomous. Lean asserts only 0 < t1.

## Totals (46 groups)
M 17, T 9, P 3, N 6, H 11. Mismatch that makes a premise false: 0 found.

## Findings, most serious first
1. **C-1 sits inside Cert4 (H).** The theorem's step-4 premise is a statement about the Lean flow. It is not a numerical certificate, and it has one implementation and one hand proof behind it. The two kits reproduce the same code; that is not an independent check.
2. **C^3 against C^4 (T).** The mismatch is real and is wider than the 73 failed tags. `e2_nlin_regions`, `e2_consts`, `e0_lemma_consts` and `ibp_consts` feed Lean literals and were not rerun by the transfer stage. Neither were `n3_forcing`, `dmod_norms`, `q2_ip`, `nlin_E2`; no Lean tag cites those directly, so whether they matter depends on the scripts that import them. The "73 violated literals" are 73 *enclosures* that exceed literals placed one ulp above the old value. Every such field I evaluated on the C^4 functions is true, with room 0.02% to 70%. Not evaluated: `H33*e23`, `Qfull`, alpha2 remainders r1/r2.
3. **No producer for `ArmEndS`, `ArmRampS`, `ArmCoreS` and the k rows of `GS2Sups`; no stage asserts `lambda1 <= 6.75e-5`.** All true with room in my samples. Cheap to close.
4. **Tags that cite prose or code instead of output:** `s1_tight/README.md` (4 uses), `s1chart.py` (2), `constants.py`, `run_v4c.sh`. A tag checker cannot validate these.
5. **Qualitative content in "numeric" premises:** integrable Hardy majorants, integrability in `u3`, `f3c1`, F of class C^4, the "for all w" rows, the two monotonicity facts for sweeps.
6. **`CellsCert` and `HJWCertN` have no independent certified evaluator.** My sampled evaluator, generated from the Lean text, agrees.
7. **Small unpinned addenda still owed:** `fe_strip_k`, `ag_exact`. The transfer report's phrase "violated" should read "not covered by the new enclosure".

## Joint truth and contradictions
All profile-dependent samples use one object (S1, f3, psi3C, h2C), and all bounds hold together there. That is evidence, not proof, that the records are jointly satisfiable. I found no pair of contradictory fields. Lean integrals default to 0 when not integrable; I found no field that is true only for that reason, because each sampled integral is finite and close to its literal or inside its interval.

Existence of S1 in the certified set is a CAPD result outside Lean. The certificates hold for every S1 in the enclosure, so uniqueness is not needed.

## Not checked
- `ChartNum` atoms, `NumE0N`, the U kernels and sweeps, `NumNl0` quadratic part, mu2 in `NumGard`, 9 fields of `NumD1`/`NumD1L2` (two zone sups, four slivers, three forcing integrals).
- No step-4 PDE data was recomputed, apart from Gamma0's closure.
- I read producer code for objects, domains and imports. I did not re-derive every formula.
