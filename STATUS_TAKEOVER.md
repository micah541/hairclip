# Status for an outside reviewer (header refreshed Dec 17, 2026; §1–§7 are the Dec 8–9 snapshot)

> **CORRECTION, Dec 28, 2026.** Up to commit `da10609` the premise `hND1` of Cert3 was false as typed (`NumD1.NumSliver`, shift range too wide), so every main theorem
> that takes it was vacuous. It is repaired in place (`c <= 26`), rebuilt and recertified; see the top of `NEXT_STEPS.md`, which has the current state. The proof is not complete.
>
> **CORRECTION, Dec 21, 2026.** `Cert4_Step4Handoff` (used by `hairclip_blowup`, `hairclip_blowup_exists`, `hairclip_blowupL`,
> `hairclip_blowupC`) puts the S1 tip at circle parameter `0`. For the real clip the tip is at `π` (`θ = 0` is the far end), so
> that hypothesis is false for the real clip (hand argument, `s1spec/writeup/lean_wp/TAKEOVER/C1_AUDIT/C1_AUDIT.md` §2, not a Lean
> theorem) and those four theorems say nothing about the clip. **The corrected main theorem is `CWFlow.Hairclip.hairclip_blowupPi`**
> (`lean/CWFlow/HairclipMainPi.lean`, `Main/StatementPi.lean`; premises `S`, `f3`, `TipEncl`, `IsF3Def`, `Cert1_ShrinkerS1L`,
> `Cert2_LinearCoercivityL`, `Cert3_PointwiseTablesL`, `Cert4_Step4HandoffPi` at `slowData6F S slowLAMT f3`; same conclusion). It is
> in a full `lake build` (`TAKEOVER/HK15`, 11170 jobs, 0 errors) and was reviewed (`TAKEOVER/R_C4PI`, nothing blocking).
> Wherever this file says `hairclip_blowup` is the theorem for the clip, read `hairclip_blowupPi`. The certificate literals that had
> been certified for the earlier C^3 slow functions are recertified for the C^4 ones and re-padded (`s1spec/step3nl_v4c_c4repad`; pinned as files in manifest v42).
> **Update, Dec 22, 2026 (P2 repair).** The independent derivation of step 4's Theorem P2 (`TAKEOVER/P2_INDEP`) found a gap (the box on
> `x^2|e_xxx|` was used for `y < 28` but verified only for `y >= 28`) and omitted linear terms. The repair (`s1spec/step4/p2/v43`, H1 closed by
> time-integrated `e'''` through the V4 dissipation [hand proof, certified constants]) was reviewed (`TAKEOVER/R_P2V43`: sound, nothing
> blocking) and is pinned in manifest v42 (`s1spec/step4/p2/out_v42/FINAL_manifest_v42.json`, SHA-256
> `efe4719e293792cbdc3bcbc29ae77f536a80d325c9b73fd88d1d9659167174c3`, 83 stages, 2899 pins + 142 repo files; `PIN_REPORT_v42.md`).
> An independent floating-point solver from the Lean `Gamma0` through the hand-off agrees with step 4 (`TAKEOVER/STEP4_INDEP`). The tip knots
> of the base, previously recomputed in floating point (18 and 1 ulp off on this machine), are stored exactly and the stages that load the
> store were rerun with them; the only flipped check is an exact-equality comparison that cannot hold after a knot change. The repaired texts are
> `s1spec/writeup/step4_proof_v4` and `s1spec/writeup/c1_v45`; they are not pinned. The analytic steps of Theorem P2 and C-1 are hand proofs;
> **the proof is not complete.** The independent recheck of step 4 (`TAKEOVER/STEP4_RECHECK`, own code) found no constant on the unsafe side.
> **Update, Dec 23, 2026 (independent checks).** (1) `TAKEOVER/INDEP_CHECK`: an interval checker written from the Lean statements covers the numerical
> premises in `Cert1L`-`Cert3L`: 1065 rows, 1064 PASS, 0 FAIL, 0 undecided, 1 by hand (`int_W_integrable`). Reviewed in `TAKEOVER/R_INDEP` (nothing wrong found).
> Still by hand there: `IsF3Def`, integrability and `f3c1` clauses, one integration by parts (SR0-2), the reductions the checker itself uses, and the existence theorem
> for S1 (step 1). `Cert4` is not covered. (2) `TAKEOVER/STEP4_RECHECK`: certified on slabs 2-180 for coercivity, the E0/E2/E_I constants, C3 and the Lemma F
> constants (the last with the T6 residual-jet hulls as input); closure, P1 ball norms and switch cells also certified. Only in floating point: H1, windows, shells,
> residual norms. Not redone: the 55 terms of Lemma 4c and the n3far suprema term by term (only their room was tested), the assembly of the closure
> coefficients, P1's 96 validated slabs, the hand-off error constants. It is a partial second check, not a full one, and was not itself reviewed.
> The rows below that say "no independent verifier" for `TipS`, `Arm*S`, `GS2Sups`, `CellsCert` and `HJWCert` describe the state before `INDEP_CHECK`.
> Both checks are pinned as files (not rerun by the driver) in manifest v44, `s1spec/step4/p2/out_v44/FINAL_manifest_v44.json`, SHA-256
> `c83b6e211c3c9aa5eb4d97aceae5255fbb6b97fccf37990269ddc9acc6fcc80e`, 86 stages (v42's 83 carried by hash).
> `PREMISE_AUDIT/AUDIT.md`'s "no false premise" is superseded for `Cert4` (it did not look at the tip parameter).

## Current status (Dec 17, 2026, HEAD `1089a00`)

**Note, Dec 17, 2026:** the adversarial review `s1spec/writeup/lean_wp/TAKEOVER/R_MAIN/REVIEW_MAIN.md` (verdict SOUND WITH
FIXES, no blocking Lean finding) found that the paper and this file claimed more than the Lean theorem states. Text fix
round 1 is recorded in `s1spec/writeup/lean_wp/TAKEOVER/FIX_MAIN1/`.

What `CWFlow.Hairclip.hairclip_blowup` (`lean/CWFlow/HairclipMain.lean`) proves (superseded for the clip by `hairclip_blowupPi`, see the correction above; the conclusion is the same, the hand-off premise is at tip `π`):
- **Statement.** Given the four hypothesis records `Cert1_ShrinkerS1`–`Cert4_Step4Handoff`
  (`lean/CWFlow/Hairclip/Main/Statement.lean`):
  - there is a closure root `b2` in the rational interval;
  - the maximal symmetric curve diffusion flow `Φ` from `Γ0 = F0 b2` has finite maximal time `T`;
  - there are `t₁ > 0`, `0 < λ₁ ≤ 6.75e-5` and `T − t₁ ≤ 2.1e-17`;
  - the full `EndgameConclusion` holds (`Curve/Endgame.lean`:112). Its rate, tip-energy and single-point clauses hold on
    `[t₁, T)` only.
- **Constants.** `M1.hairclipConsts`: `ā = 1e-6`, `Θ = 6.782`, `ℓ = 20.53`, `ρtip = 13.2`.
- **Axioms.** Only `[propext, Classical.choice, Quot.sound]`.
- **Not in the Lean theorem** (certified computation or hand proof, listed in `paper/hairclip.tex`, Proposition
  "Established outside the Lean theorem"):
  - embeddedness of `Γ0`;
  - uniqueness of `b2`;
  - `t₁ ∈ [4.5978574775, 4.5978586144]`;
  - `λ₁ ≥ 6.49e-5`;
  - `ā ≤ 2.14039e-7`;
  - the trapping numbers;
  - smooth convergence away from `p⋆`;
  - the self-intersection of `γ(t₁)`.
- **Trust boundary.**
  - `Cert4.handoff` is stated about the Lean flow. It therefore contains the hand-proved identification C-1 of the
    step-4 validated solution with `Φ`, so it is not pure numerics.
  - Some certificate fields are analysis, not numbers: `HJWCert` (radial/scaling/Sturm content),
    `FluxShellNumW.W57`, `F3Reg`, and the 24 closed-form `[L]` fields of `NumUCanonOC`. They are hypotheses not yet
    proved in Lean (punchlist P2.1, P2.2, P6.1).
  - The existence of S1 satisfying `Cert1` is a hypothesis (`hairclip_blowup_exists`).
- **Hygiene.** There is no `sorry`, `axiom`, `native_decide` or `maxHeartbeats`. There are two pre-existing
  `set_option maxRecDepth 100000` options, in `LemmaU/ConvSweepData.lean` and `LemmaU/ConvSweepLink.lean`.
- **Compile status.** The paper text was synced in FIX_MAIN1. Its LaTeX compile is pending: there is no LaTeX in WSL.

The sections below (§1–§7) describe the Dec 8–9 state. Their "not proved" list is superseded by §8 and by the block above.
For example, `HairclipMain` and Prop. U now exist.

## Dec 8–9 snapshot (historical)

Repo `main` at `2e66bc2`, plus about 36 untracked Lean files and directories (listed by `git status`) that are due to be
committed next. This section covers only the Dec 8–9 work. Older entry documents (`STATUS.md` of Nov 30, `GAPS.md`,
`ROADMAP.md`, `CHECK_TRAJ_DEFECTS.md`) predate it. `HANDOFF_OPUS_FABLE.md` §4 "Step 3 / Cert3" is marked do-not-follow:
it would assume the false `Flux2.NumFlux2` bounds, which would make the main theorem vacuous.

Paths: Lean paths are relative to `lean/CWFlow/Hairclip/`. Record paths `s1spec/...` refer to the project record tree.
Only `s1spec/writeup/lean_wp/TAKEOVER/GATES/` and `s1spec/step3nl_v4c_lemmaU_bhat101/` are in the repo so far. The other
TAKEOVER reports and the stages `step3nl_v4c_chart_addendum/` and `step3nl_v4c_hjw/` still have to be copied in.

## 1. Summary, and what is NOT proved

**Goal.** A Lean 4 theorem saying that an explicit embedded "hair-clip" curve under curve diffusion flow
(V = −κ_ss) blows up in finite time at one point, at the rate of the one-loop shrinker S1. The fixed numbers come from
certified interval arithmetic (python-flint `arb`, outward rounding), and Lean consumes them as named premises.

**Where things stand.**
- **Endgame.** `Glue.endgame_handOff'''` (`Glue/EndgameCanon4.lean`) is compiled and has clean axioms. It says that if
  three bootstrap antecedents hold for the produced trajectory, the flow blows up with the endgame conclusion
  (`T' − t₁ ≤ 2.1e-17`).
  - The antecedents are `launch_statement`, `improve_statement` and `late_open_statement`.
  - The premises are certified fixed-number structures, the step-4 hand-off and flow hypotheses.
- **Improve.** Dec 8–9 proved `improve_statement` for this trajectory as `Glue.A4.improve_bsCanon_hair`
  (`Glue/A4Wire.lean`), modulo the named premises of §2. It also removed the flux and trajectory obligations from the
  endgame.
- **Zone III.** The zone-III (H6/B4) statements were reviewed and restated (`Zone3V2/`), and several of their pieces
  are proved.

**Not proved (do not read this repo as a closed proof of step 3):**
1. **Lemma U** (Prop. U = `uCrude_statement` + `NumU`, U-fine `uFine_statement`). `NumU` is a free `Prop`, not yet
   instantiated. No Lemma U theorem is proved in Lean.
2. **`LemmaU.launch_statement`.** Not proved.
3. **`late_open_statement`.** Not proved. It needs (F1) open, B3U(a) open and B4 open; B4 needs Z5 cone/far and Z6
   (§2a).
4. **Zone III data (D5a).** `SAGapsD5a` (zone-III `box_seg` and `box_out`), `zoneIIIBox_input`, `rampNorms_input`,
   and the Lemma N zone-III integral `hZ3`. There is no Lean statement tying them to B4 yet, and no producer.
5. **The composition.** `endgame_handOff'''` with `improve_bsCanon_hair` plugged in (a file like
   `Glue/EndgameCanon5.lean`) is sketched in `TAKEOVER/R_A4/REVIEW_A4.md` §3 but not written. Until it compiles,
   "improve is discharged in the endgame" is a claim about Lean terms that do not exist yet.
6. **`hfar`.** The far-order premise (`B.ϑ₁ 700 ∈ farCentres …`) is not derivable from `HandOffWith`. The author has
   not yet decided whether it becomes a hand-off hypothesis (§2c).
7. **Final theorem.** No `HairclipMain`. Step-4 integration, the S1 profile numbers and the identification C-1 of the
   Lean flow with the step-4 numerical solution stay outside the kernel. C-1 is a hand link.
8. **Builds and pins.** All new modules are in the aggregator `CWFlow.Hairclip.All8` and lake-built (1 thread).
   Several certificate stages are **unpinned** (§2b).

## 2. The theorem chain as it stands

```
endgame_handOff'''  (Glue/EndgameCanon4)   compiled; antecedents: launch, improve, late_open
 ├─ FluxObligation   discharged by FluxM.fluxObligation_bsCanon (FluxM/Canon)
 ├─ improve          Glue.A4.improve_bsCanon_hair (Glue/A4Wire)   compiled, premises below
 │    ├─ .b1c  B1cPeak.improve_b1c_bsCanon_A15      (A2)
 │    ├─ .f2   B1cPeak.improve_f2_bsCanon_A15       (A2, ModHypRep)
 │    ├─ .b2E/.b2core  improve_b2_bsCanon_A15 ← saHypT_bsCanon_wired (nested first touch, HJW)
 │    └─ .b3bc improve_b3bc_bsCanon_A15 ← uCrude_statement (Prop. U)
 ├─ launch           OPEN (Lemma U)
 └─ late_open        OPEN; B4 part via Zone3V2.memB4_closure_v2c_Z4 (conditional on Z5 cone/far)
```

`TrajObligationJB ⇐ trajObligationJB_bsCanon ∘ fluxObligation_bsCanon`. Neither uses `improve`.
`TrajObligationJ` and `TrajObligation` sit downstream of `improve`. Review R_A4 found no circle (§3 of that review).

### (a) Open analysis premises
Each is quantified over every σ with τ₁ ≤ σ < τ_mod and `BS(σ)`. In the composition they must also be quantified over
the existentially produced `(τm, P)`.

| premise | where it is consumed | status |
|---|---|---|
| `hUc : uCrude_statement NumU …` + `hNum : NumU` (Prop. U) | `.b3bc` via `A3.improve_b3bc_bsCanon_of_uCrude` | open. This is an **analysis** fact: `NumU` is a free Prop, not a certificate |
| `LemmaU.launch_statement NumU …` | endgame antecedent | open (est. 400–700 lines once `NumU` exists, `LU_SCOPE` §0) |
| `late_open_statement` | endgame antecedent | open: (F1) open, B3U(a) open (glue largely exists, needs U-crude), B4 open |
| `hD5 : SAGapsD5a` (zone-III `box_seg`, `box_out` on [350,700]) | `SAHypT` | open (D5a; no producer) |
| `hZ3 : zoneIIIBox_input`, `hRN : rampNorms_input` | `UInputs` (11 of 13 conjuncts produced by `A3.uInputs_bsCanon`) | open (D5a) |
| `hO : OuterAt … N2supR2` (Lemma N) | `SAHypT.outer` | **proved** by `LN.outer_bsCanon` (`Glue/LemmaNCanon.lean`), modulo its own premise `∫_{cIII}^{ln700} (z^A_k)² ≤ nIIIneed k` (D5a). Room against the certified n^III: 2.9e-8 / 1.4e-7 / 2.1e-6 absolute, after the N2 re-pad (§3) |
| `hJB : TrajObligationJB …` | `hjw` wiring | has a producer (`Traj.trajObligationJB_bsCanon ∘ FluxM.fluxObligation_bsCanon`); used only in the unwritten composition |
| Zone III B4: `h6GeomCone_v2_statement` (Z5a) | `Zone3V2.memB4_closure_v2c_Z4` | **proved**: `Zone3V2.h6GeomCone_v2_holds` (`Zone3V2/ConeThm.lean`); far part (Z5c) open, needs `hfar` |
| Zone III B4: `h6GeomFar_v2_statement` (far part of Z5) | same | not started; it takes `hfar`, which awaits the author's decision |
| `b4Open_v2_statement` (Z6) | `late_open` | not started (est. 600–1000 lines) |
| `UFine B Bf σ` (U-fine) and `StripReg` | B4 closure | U-fine is Lemma U (open). `StripReg` needs 80–150 lines of glue from `U1P.f_smoothV_of_modulation` |

Proved Zone III pieces (Dec 9; compiled per file and not reviewed, except where noted):
- `axisAngle_holds` (Z4a);
- `frameChange_holds` (Z0/A1, v2b form);
- `mirror_holds` (Z5b, with `mirror_symAbout` and `mirror_end`);
- `Z4.ufineStrip2c_holds` (Z4, v2c form, with the extra premise `hϑc`, discharged for `bsCanon` by `hϑc_bsCanon`);
- the pure-number pieces N1–N5 (`Numbers`, `Strip`, `Cover`; statements reviewed in R_ZS).

The v2b `ufineStrip2_statement` is **not derivable** from its premises (`TAKEOVER/Z4P/Z4P_REPORT.md`, round 1): nothing
ties the ray charts at different τ together. The v2c statement adds continuity of `B.ϑ` on the region.

### (b) Certified fixed-number premises
These are statements about `S`, `D` or tables only. "Pinned" means pinned in `s1spec/step4/p2/out_v39/FINAL_manifest_v39.json`
or in the repo `certificates/MANIFEST_addendum.json`.

| structure | certificate source | pin status |
|---|---|---|
| `Num.TipS`, `ArmEndS`, `ArmRampS`, `ArmCoreS`; `k` rows of `GS2Sups` | S1 arm/tip numbers | values tagged; **no independent verifier** (AUDIT §3) |
| `GS2Cells` | `GS_boot_v4c.json` | not in `certificates/`, no tag |
| `SA.DProfFacts D`, `DProfFactsC (−σ_tip) D` | `b0_dprof`, `n1_chart dB0_slivers` | pinned. Owed: one line asserting −yShift ∈ STIP ball (R_A4 §4) |
| `Cells.CellsCert Cells.totS A15.table` | verifier B&B (`bb.bound_cell`) | pinned. The verifier only replays the same Python; **the Lean `totS` (~600 lines) is never evaluated independently** |
| `NumEIW`, `ModNum`, `E02Num`, `ModHairNum2`, `NumSpectral` | fin13v4c chain | pinned (all tags OK) |
| `SA.D1.NumD1`, `NumD1L2` | `step3nl_v4c_d1export`, `…_L2c` (+ `outer2_addendum`) | pinned (v39) |
| `SA.D1.TR.TipEncl` | `s1chart.py` | pinned |
| `TipRay.ChartNum` | `n1_chart` (pinned) + `chart4_shell` (pinned) + **`step3nl_v4c_chart_addendum` (UNPINNED)** | identification certificate χ_k = Lean form for k = 3, 4 rests on W3P N-1: staged exact sympy plus **one hand lemma** |
| `FluxM.ShellProfNum` | `chart4_shell.json` (pinned); W3P `spn_literals.json` (**UNPINNED**) | literals ≥ pinned arb uppers, rooms 3e-7 to 7e-6 |
| `Flux3.FluxShellNumW` | `flux2_coef.json` | pinned |
| `HJW.HJWCert` | **`step3nl_v4c_hjw` (UNPINNED)**: `hjw_export.json`, `hjw_stage.py`, `tail_cert_log.txt` | contains two structural facts besides the B&B numbers (below-shell scaling "mode s", radial lemma for unbounded D4/V4). An independent `totS` evaluator is owed (R_A F-2) |
| `flux2Consts_hairR`, `MDataArith` witnesses | `TAKEOVER/GATES/out/flux_gate*.json`, W3P `pf1_exact.json` | **UNPINNED** (GATES copied into the repo) |
| B̂, `EhdispR`, `N2supR`, `BhFine` | **`step3nl_v4c_lemmaU_bhat101` (UNPINNED, in repo)** | |
| `N2supR2` | `TAKEOVER/N2PAD/gate/` | **UNPINNED** |
| `Zone3V2/Lit.lean` (25 literals) | `TAKEOVER/GZ_H6/out/gz_h6.json` | **UNPINNED** |
| `ModSharpNum` (ā, β̄ joint sups), B1c rows | closed by `norm_num` from `eiC`/`modC` literals; witnesses from `G_ELL/out/g_ell.json` | witnesses need no pin |

Earlier fixed-number premises of the endgame are unchanged. The four added by Dec 8–9 to the endgame are `TipEncl`,
`ChartNum`, `ShellProfNum` and `FluxShellNumW`. Four more enter through improve: `HJWCert`, `NumD1`, `NumD1L2` and
`DProfFactsC`.

### (c) Hand-off and step-4 hypotheses
- `MaxCDF Tmax γ`, symmetry `hsymT`, the times `0 ≤ t₀ < P₁.t` and `ofReal P₁.t < Tmax`,
  `HandOffWith S D γ θtip P₁ u θ h ϑ θend`, and `P₁.lam ≤ 6.75e-5`.
  - These are facts about the step-4 numerical solution at the hand-off time t₁.
  - The C-1 identification (the Lean flow equals the validated step-4 solution) is a hand argument.
- **`hfar` (pending author decision).** It is needed by the far part of Z5 and by Z6.
  - Option (a): add it as a hand-off premise. Step 4 certifies it in substance: the far rows run from base arclength
    471 to the far end.
  - Option (b): derive it. That needs S1 numerics that do not exist.
  - The review recommends (a) (`TAKEOVER/R_ZS/REVIEW_ZS.md` §2.1).

## 3. What was done Dec 8–9, by area

The reports below are under `s1spec/writeup/lean_wp/TAKEOVER/<unit>/`.

**Audit and plan.**
- `AUDIT` found that all statement repairs since 504ac27 go in the safe direction and that the main theorem is not
  vacuous.
- `DESIGN1` (Fable) fixed the work packages and decided `bsC'` = (0.9, 0.5, 0.6, Ê, 0.52).
- `BUILD` built fa9efc4 fully with one thread (`lake build` of All6 and the heavy sinks; 0 errors, 0 sorryAx).

**B̂ re-tune** (stage `s1spec/step3nl_v4c_lemmaU_bhat101`, `WAVE0`).
- B̂ was raised ×1.01, to (4.92217e-6, 5.64998e-4, 0.370787). The (K2) slack went from 1.0000640 to 1.0100653.
- `BhFine` was lowered to the certified per-cell max (4.87165e-6, 2.62614e-4, 0.02582).
- The SA side was redone in new files: `SA/ConstsR`, `SA/LeafR`, `SAProof/LeafBoxR`, `SAProof/LeafR`.
- `maxHeartbeats` was removed from `Glue/LateClosedInst`.

**Flux** (`GATES`, `W1C`, `W3P`, `W3B`).
- The generic `NumFlux2.k0_le` is **false** (oscillating counterexample) and `k2_le` is false asymptotically.
- They were replaced by per-time pointwise lemmas `Flux3.k0_of_pt` and `k2_of_pt`, which are proved, and by
  `Flux2/ConstsR` (re-chosen literals).
- `FluxM/*` proves `fluxMData_of_shell` and `fluxObligation_bsCanon`.

**Chart block A1–A6** (`TipRay/`; `W1A`, `W2A`, `W3A`, gates `GATES`/`GATES2`).
- Transport and the tip→ray identity: `sDer_comp_eq`, `tip_ray_first_ramp`.
- Atomised chart identity for k ≤ 4 (`Jets`, `JetsSimp`, `Split`), `chart_master`, `chartIdC_of_charts`.
- `rampBox_of_Lam`: the ramp box from Λ ≤ peak², via a Lagrange multiplier with exact witnesses.
- `rampChartC_bsCanon`, `coreChartT_bsCanon`, `shellChart_bsCanon`.

**Trajectory obligation** (`Traj/`; `W1B`, `W1D`, `W2B`).
- Built: `RepSlice`, `ModState`, `EnergyRate`, `AlphaODE`, `TrajCont`, `TrajInit`, `EnergyInt`.
- `BeBoxInduction` provides a nested first touch for `Be0`, and `TrajCanon` provides `trajObligationJB_bsCanon`.
- `LbarPeak A15` is proved by `decide +kernel`.
- `Glue/EndgameCanon3`, `3B`, `4`: the endgame no longer has `TrajObligation` or `FluxObligation` as premises.

**Improve** (`A1`–`A4`; gates `G_ELL`, `A2/gate`, `A3/gate`).
- `ModSharp*`: sharp ā, β̄ from the joint (ellipse) sup. The box form fails (2.19e-7 > 2.14039e-7).
- `B1cPeak*`, `ModHypRep`: `.b1c` and `.f2`, for every σ including τ₁.
- `A3Base`, `A3Slope`, `A3SAHyp`, `A3Improve`, `A3Seg`: SAHypT producers, `.b2*` and `.b3bc`.
- `A4Wire`:
  - `hjw` is wired by a second nested first touch on `beQ`;
  - the base case at τ₁ uses the degenerate fields;
  - `improve_bsCanon_hair` is assembled.

**H-J-W** (`G_HJW`, stage `s1spec/step3nl_v4c_hjw`, `HJW_L`).
- The per-cell numbers had never been stored. They are now exported; option U (one cell for the whole march) is the
  primary route.
- `HJW/*` proves `hjw_bsCanon` from `TrajObligationJB` + `HJWCert`.

**Lemma N and the N2 re-pad** (`LN`, `N2PAD`).
- `LN.lemmaN_at` is generic; `LN.outer_bsCanon` covers bsCanon.
- At `N2supR` the D5a premise had only about 1e-18 absolute room.
- `N2supR2 = N2supR·(1+4e-7)` was introduced in new files `SA/ConstsR2`, `SA/LeafR2`, `SAProof/LeafBoxR2`,
  `SAProof/LeafR2`, `Glue/HairConstsR2`.
- `A3Improve`, `A3Seg`, `A4Wire` and `LemmaNCanon` were re-pointed to it. These files are untracked; the change only
  weakens premises.

**Zone III restatement** (`Z0`, `GZ_H6`, `ZS`, `R_ZS`, `ZV2B`, `Z0P`, `Z5BP`, `Z4P`, `Z5AP`).
- `Zone3GeomHyp` was found equivalent to `H6GeomDrift` but **not provable by the paper's argument**. It freezes the
  idealisations of `zone3.py`, one of them geometrically impossible.
- It was restated in `Zone3V2/Statements.lean` (v2b), with the Z5 cone/far split, no `Horizon/abar` premise, and the
  explicit `hfar`.
- Every literal was re-certified in GZ-H6: 78 checks, outward rational intervals.

## 4. Errata and findings for the paper texts and chain records

None of these changes a pinned certified number that step 3 consumes, unless stated.

1. **F-2, `n1_chart` far sups** (`n1_chart.py:54-56`, `chart_lemma_body_v44.tex:45`). The verifier sups are applied
   on all of x ≥ 10.25 but certified only on [10.25, 34.25]. A two-zone replay reproduces `chiC0`, `chiC1` and `eC`
   bit for bit (`step3nl_v4c_chart_addendum/ERRATUM_F2.md`).
2. **H6 margins.** Done honestly:
   - the minimum H6 margin is **×1.80** (far K₃ = 0.1662), not ×1.86 (0.1613);
   - the cone slope margin is **×1.53** (route B strip slope 0.163);
   - the `h6_strict` factors are reported margins, not requirements;
   - the `zone3.py` H6 block is an idealised covering (`Z0` D1, `GZ_H6`).
3. **Z0 literal corrections.**
   - Strip slope/K literals rise by about 1.3 % (D4, D5).
   - Z0's far-base covering (±170, split at 603) has a hole. GZ-H6 uses side offset ±145 and split at 640.
   - `LU_SCOPE`'s claim that "Z4's literals have almost no room" is wrong: the rooms are ×2.4, ×3.6 and ×3.1.
   - The N2 room is 4.9e-7, not 1.6e-6 (R_ZS §4).
4. **Chain omissions (Lemma U / S(A)).**
   - LU_GATE O-1: `ramp_U.py`'s outer foot uses contract-convention weights (Ĝ₂₂ 348341.315 vs 348341.1 in the paper).
   - Port omissions in `ghat_arb.py`: 4^p, S33 radius, outer-foot AM-GM halves. Only S33 has been checked.
   - H6/ray_to_cyl literals U23a-d, L21 and L22 held only with the chain's sharper B̂^fine (fixed by lowering `BhFine`).
   - `b3bc_strict_crude` at ratio 0.51 fails, so 0.52 is used; it has no consumer.
5. **Lemma N.**
   - The route with Lean's `wminU = 0.73492` fails at `N2supR`; the exact W(0) is needed.
   - The D5a budget had essentially zero room, hence the re-pad.
   - `NumK6.oh_le` is stale at the pre-retune N2. It has no consumer outside K6.
6. **Flux.**
   - Six committed `Flux2/Consts.lean` node literals lie below the Lean-shaped replay (GATES §B.2).
   - The certificate's integration by parts gives the (2,1) pair, not (1,1) (W1C note for the F5 text).
7. **Chart literals.**
   - `chiR3`, `XR3` and `b32R` have about 1 ulp of room against one pinned evaluator (GATES2). They must not be
     tightened by any re-derivation.
   - The 4-digit SA box literals (`SA.sI1 = 0.001161`) fail. `RampBox` uses the raw verifier doubles.
   - Member boxes alone cannot feed the ramp/core `RampBox`.
8. **CoreBox far zone uses 0.6/31.** `MemB2.s1` measures y = x − 2.2490776515, which can lie about 2e-11 below σ.
9. **`DProfFactsC`.** It is a new certificate premise and is not derivable from `DProfFacts`: the k = 3 row would need
   fifth derivatives of ψ̂₃ and ĥ₂.
10. **lambdify contamination** (AUDIT §3).
    - Several pinned scripts let sympy print rationals as float division before `arb`, so those outputs are not
      strictly outward-rounded, at the 1e-16 relative level.
    - Every affected margin seen is ≥ 7e-7.
    - Fix: erratum line, and rerun with `lambdify_arb` at the next re-pin.
11. **`unc.Phi`, decimal vs double** (`step3nl_v4c_hjw` finding 6).
    - The float Φ was evaluated at the decimal `str(alpha_up)`, while the B&B cell uses the double.
    - In 3 cases it lies up to 1.1e-16 relative below the exact value.
    - The exported literals are outward from the max, so Lean is unaffected.
12. **HJW wording.** The `floors=True` / floors-off difference is not a D-6 issue. In drop-L mode, H and NEG are
    identical either way (HJW_L erratum).
13. **ā, β̄ in the text.** The paper's box-form bound gives 2.19e-7 > ā. The text must state the joint (ellipse) sup
    argument (G_ELL, A1).
14. **Records.**
    - The A4 report says 425 lines; the file has 436.
    - The `improve_bsCanon_A15` name in the LOG is `improve_bsCanon_hair` in the file.

## 5. Trust model

**Kernel rules.**
- No use of `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by` or `maxHeartbeats` in
  `Hairclip/` (the words occur only in doc comments). The token scan is run per unit.
- `decide +kernel` is allowed: A15 table checks, rpow certificates such as `T^123·10^35000 ≤ n^5000`.
- Every main theorem carries `#guard_msgs in #print axioms` expecting `[propext, Classical.choice, Quot.sound]`.
  A failing guard is a build error. At fa9efc4 there were 1562 guards and all passed.
- Per-file compiles use `-DautoImplicit=false`, matching the lakefile.

**Numerics.**
- Every literal that comes from a computation carries an `@cert` tag (file:key, direction).
- `numerics_table.py` re-reads the certificate value and compares it **exactly** (as a rational) with the Lean literal.
- Certificates are python-flint `arb` with outward rounding (`nextafter` on read-out). Each stage asserts its inputs'
  sha256 against manifest v39, and double runs are byte-identical.
- Before any Lean, an exact-`Fraction` "gate" checks every `norm_num` target. Examples: `A2/gate`, `A3/gate`,
  `N2PAD/gate`, `ZV2B` `z4a_pre.py`, `Z5AP/z5a_pre.py`.

**Statement review.**
- Every unit's statements were checked by an independent model before or after the proof: R_W1BC, R_W1D, R_W2A,
  R_W3, R_A, R_A4, R_ZS, plus the Z0 truth review.
- Not yet reviewed: LN, N2PAD, the Zone3V2 proofs (Z4a, Z0P, Z5b, Z4, Z5a).

**Hand arguments that remain.**
- W3P N-1 uses one hand lemma: two derivations that agree on generators agree on the generated ring. On it rests the
  identification of the certified χ_k (k = 3, 4) and Dβ₂₂ with the Lean forms.
- The geometric reading of the GZ-H6 / `Zone3V2/Cover.lean` numbers is proved for the cone regime (Z5a); for the far
  regime (Z5c, open) the far cover cells are still closed arithmetic without a proved geometric reading.
- The R_ZS derivations of G-1 (the counter-model for `hfar`) and the side-member argument are by hand.
- C-1 (the Lean flow equals the step-4 solution) is by hand.
- `HJWCert` builds in the structural facts "mode s" and the radial lemma.
- The `CellsCert` link Lean `totS` ↔ verifier `rhs_pn` is only a float comparison on random states.
- The `FluxShellNum` identifications (ζ factor, ψ′ = φ′ on OR) are recorded in its header.

**Junk values.**
- A non-integrable integrand integrates to 0, and derivatives at a closed endpoint are `Within` derivatives.
- Several statements depend on this. For example, the L² conjunct of Z4 with a non-integrable indicator is still a
  valid bound.
- Reviews checked that this never helps a false claim. It is still a good place to look.

## 6. How to build and verify

The Lean project is `lean/` (Lean v4.33.1). The package revisions are those of `lean/lake-manifest.json`; ShortTime is
pinned at 7b15b01 (github `micah541/parabolic-short-time-lean`).

```
cd lean
# one thread, one lake process at a time (memory)
LEAN_NUM_THREADS=1 lake build CWFlow.Hairclip.All7          # 3457 jobs at 2e66bc2 (~1-3 h)
LEAN_NUM_THREADS=1 lake build CWFlow.Curve.All CWFlow.Curve.EndgameAll CWFlow.HairclipGlue.FlowIend   # heavy (~2 h, ~10 GB)
```

- The untracked Dec 9 files are not in `All7`. Until an aggregator exists, build them by module, for example:
  - `lake build CWFlow.Hairclip.Glue.A4Wire CWFlow.Hairclip.Glue.LemmaNCanon CWFlow.Hairclip.Zone3V2.Z4Closure`;
  - or `lake env lean -DautoImplicit=false <file>`.
- They have only been compiled per file, in dependency order. Some earlier per-file oleans may be stale relative to
  later in-place edits, so a clean lake build of the new modules is itself a useful check.

Numerics (run from the repo root):
```
python3 -B s1spec/writeup/lean_plan/tools/numerics_table.py --strict
```

Today on this checkout the command reports **1224 rows: 1206 OK, 0 FAIL, 18 UNREADABLE, 61 files not pinned**.
- The 18 UNREADABLE rows are tag-format issues, not failed numbers: keys the reader cannot parse
  (`c.far_sI1`, `c.far_sI2_sliver`, `c.ir_sset1_KR16` in `TipRay/RampBoxDefs`; `b_shell.literals.Abar0..Abar4`;
  10 tags whose target is not a plain number; the legacy prose tag on `hairK`). They are to be fixed in the pin stage.
- `--require-pin` will fail until the pin stage is done.

Certificate stages rerun with `./run.sh` or the command in each report; they need python-flint 0.9.0 and sympy 1.14.

## 7. Suggested review focus

1. **Premise honesty of the composed endgame.** Take the premise list of R_A4 §3 (endgame list + `HJWCert`, `NumD1`,
   `NumD1L2`, `DProfFactsC` + the analysis premises). For each item check:
   - whether it is satisfiable for the real flow;
   - whether it is really a fixed-number fact or hides analysis. `NumU` and `HJWCert`'s structural facts are the known
     cases.
2. **`Glue/A4Wire.lean` `saHypT_bsCanon_wired`.**
   - The nested first touch on `beQ` (levels 0.601/1; room 4.3e-6 at line 178).
   - The degenerate base at τ₁.
   - That no producer of an open premise can need `improve`.
3. **Zone III v2/v2c statements against the paper.**
   - `Zone3V2/Statements.lean`, `StatementsC.lean`.
   - The new `hϑc` premise and `Z4Discharge.hϑc_bsCanon`.
   - Whether `hfar` is a reasonable hand-off hypothesis.
   - The cone/far split of `h6Geom`.
4. **Thin rooms.**
   - Lemma N D5a budget (2.9e-8 abs).
   - `HJW`: κ²N ≤ a*² holds exactly with ratio 1.0 by construction.
   - `chiR3`/`XR3`/`b32R` (1 ulp).
   - `LeafR2` C1₁ ×1.00000046.
   - `MDataArith` s2c 1.24e-6.
   - A2 peak box 0.99964.
   - `ModSharp.lamt_DL` (about 1e-18).
   - Cone K₃ 8.6e-5.
5. **Certificate fidelity where Lean and Python differ in shape.**
   - `FluxShellNum` header identifications.
   - `DProfFacts` vs `DProfFactsC` readings (x − yShift vs x + σ_tip).
   - `RampBox` raw doubles.
   - W3P N-1 hand lemma.
6. **Junk-value and `Within`-derivative semantics** in `frameChange_statement`, `UFine`, the L² conjuncts, and
   `iteratedDerivWithin` at base endpoints.
7. **Records.** Literals in `Zone3V2/Lit.lean`, `HJW/Defs.lean`, `TipRay/ChartNum.lean` against their (unpinned)
   JSONs; the `@cert` directions.

---

## 8. Dec 10–11 update

Same standing rules as above. **Step 3 is NOT closed.** Everything below is a Lean statement or proof modulo the named
premises, or a certificate layer. All new Lean files compile under `lake build CWFlow.Hairclip.All9` (see
`s1spec/writeup/lean_wp/TAKEOVER/HK9/`); axiom guards read `[propext, Classical.choice, Quot.sound]` throughout.
Almost all items below are not yet reviewed by an independent reader.

### Composed endgame (EC5)
- `Glue/EndgameCanon5.lean`, `endgame_handOff''''`. It composes `improve` (A4Wire), the Lemma N outer step
  (`LN.outer_bsCanon`) and the trajectory obligation (flux) at `hairK`/A15, so `improve_statement` is no longer an antecedent.
- What it still assumes:
  - the analysis premises `hZ : ZoneIIIData` (one structure: seg3, box_out, boxIII, ramp, intIII) and Prop. U (`hUc`, `hNum`);
  - the antecedents `launch_statement` and `late_open_statement`;
  - the flow, hand-off and ~20 certificate structures listed in section 2.
- `ZoneIIIData` has no Lean producer yet (design in `TAKEOVER/D5A/D5A_SCOPE.md`; it needs Lemma R).

### Zone III geometry (complete as Lean theorems)
- Cone: `h6GeomCone_v2_holds` (`Zone3V2/Cone*`, 3.2k lines).
- Far: `h6GeomFar_v2_holds` (`Zone3V2/Far*`, 1.8k lines; records `Z5CP`).
  - It uses `HandOffFar`: the hand-off arm reaches ray 700 λ₁ before θ_end, so `B.ϑ₁ 700 ∈ farCentres`.
  - This is an **explicit, plainly named step-4 hand-off hypothesis**, at the trust level of (H1)–(H6). It is not derivable from the
    typed premises. It is still to be checked against the step-4 far-family data in a pin-stage assert.
- Z4: `ufineStrip2c_holds`, `memB4_closure_v2c_Z4`. The statement was changed to v2c, which adds the premise `hϑc`;
  `hϑc` is produced by `contOn_theta_bsOfMod` (no new assumption).
- Z6: `b4Open_v2c_of_far` (`Z6*`, 957 lines; records `Z6P`).
- Glue `ZGlue*` (records `ZG`): `pathData_bsCanon`, `stripReg_bsCanon`, `b4Open_bsCanon`.

### late_open and launch
- `late_open_bsCanon` (`Zone3V2/LO*`, records `LO`) is proved modulo its named premises: `UFineObl`, `HandOffFar`, and the
  F1/B3U(a) obligations.
- `launch_bsCanon_hair` (`LemmaU/Launch*`, records `U12`) is proved given `LaunchLink`, the certificate link of 36
  true-quantity ≤ field conjuncts.

### Lemma U certificate layer
- `NumUHair` (164 fields, from the certified `step3nl_v4c_uexport` stage, minimal zone-III pad +0.1%, merged Young ε = 1/10).
  - K2 ×1.01007; U-fine ×1.0000022.
  - The exported fields are certified; the stage is not yet pinned in a manifest.
- `QH*` (records `QH`, `R_QH`): true-quantity definitions for 97 fields plus the launch quantities, with pointwise links
  (junk `sSup` values cannot satisfy them). `NumUCanon` replaces Spec's free `NumU`.
- `QHO` / `QLinkOuter` / `QOuterDelta` (records `QHO`, `R_QHO`, stage `step3nl_v4c_uexport_outer`): the outer-ramp Δ_j is linked.
  `DeltaOTrue_j ≤ outer_j` is proved from `QLink`, `QLinkOuter` and the zone-III pad. Review: OK with fixes, none blocking
  (F-2: the consumer's obligation list is longer than the report says).
- `Spec.lean` was patched in place (records `SPECP`): new zone-III pad (`rampN2`, `zoneIIIBox_input`) and `Z1R`, `GhatU`.
  The pad weakens the premises `zoneIIIBox_input`/`rampNorms_input`. 138 dependants were recompiled.

### Prop. U statement layer and first proof units
- `PUForm`, `PUSpec`, `PUAssembly` (records `LU_PUS`, `LU_PLAN`): the statement layer of Prop. U (U-crude and U-fine),
  and `propU_of_specs`, proved from fork specs.
  - **Under review.** `uCrude`/`uFine` themselves are unproved.
- Units done:
  - M1 weight jets (`LemmaU/WJ/`, record `LU_M1`);
  - M2/M3/M10 (`VEq*`, `Forcing*`, `UBox`, record `LU_M2`): the v-equation, forcing and box.
- The arithmetic layer `PUArith*` is in progress and is not part of this snapshot.

### Known record issues
- `numerics_table.py --strict` reports 3 FAIL and 3 UNREADABLE, all in `TipRay/RampBoxDefs.lean` `wR0..wR2`: decimals below the
  certified doubles by < 1 ulp (records only; `rampBox_of_Lam` proves the bounds independently).
- Many `@cert` JSONs are not pinned in a manifest (the count is printed by the tool).
- The text of Lemma U (`lemmaU_v44`) still has the unmerged Young step, and the stale `Ytilde` and `Ĝ₂₂` values.

### `All10` / `HK10` update (Dec 12 UTC)
- **Step 3 is NOT closed.** The open Prop. U obligations below remain unproved in Lean.
- **`All10.lean` built & pushed (`HK10`):** `CWFlow.Hairclip.All10` (`All9` + 28 new `LemmaU` modules, excluding `*Print.lean`) passed `LEAN_NUM_THREADS=1` `lake.exe build CWFlow.Hairclip.All10` (`4281 jobs`, `rc=0`), Gate B (`29` scanned files, `0` forbidden tokens, `76` standard `[propext, Classical.choice, Quot.sound]` axiom guards), and Gate C (`numerics_table.py --strict --manifest FINAL_manifest_v40.json`: `1549 cert rows`, `1543 OK`, `3 FAIL` + `3 UNREADABLE` all in `TipRay/RampBoxDefs.lean` `wR0..wR2`, `152` unpinned).
- **Units completed under `All10`:**
  - `PUArith*` + `PUFacts`, `PUTerms`, `PUBridge` (`uLit_*` cells and arithmetic layer);
  - `LU_M4A` (`PUFix`, `PUTransport*`, `PUCoup`): `TransportSpec` and `CoupSpec`;
  - `LU_M4B` (`PUEnergy*`): moving-weight `EnergyIdSpec` at `puTerms`;
  - `LU_M6B` (`Conv*`): `ConvSpec` instantiated at all 19 `uLit_*` cells (`convSpec_late`, `convSpec_c56_60` .. `convSpec_c220_253`);
  - `LU_M7` (`PUOuter*`): `OuterSpec` (`Sd.o = oPU`) and `OuterPtSpec` modulo the open pointwise outer G-K + A-jet premise `OuterCoefPt`;
  - `LU_GK` exact rational G-K Python gate (`TAKEOVER/LU_GK/`): verified all 20 inner + 20 outer `comps_*` lists (`70` entries) plus `lit_footw_out_1`, `lit_footw_out_2`, `lit_W33_out_2` in exact `fractions.Fraction` (`0` discrepancies, deterministic JSON) — G-K items (i), (ii), and outer structure PASS (`R_W2LU` F-3); item (iii) closed under `All11` via `LU_GK3`.

### `All11` / `HK11` update (Dec 12 UTC)
- **Step 3 is NOT closed.**
- **`All11.lean` built & pushed (`HK11`):** `CWFlow.Hairclip.All11` (`All10` + 10 compiled & adversarially reviewed Wave 3/4 `LemmaU` modules; excludes unreviewed `PUBase*`, partial `PULaunch2`, and `*Print.lean`) passed `LEAN_NUM_THREADS=1` `lake.exe build CWFlow.Hairclip.All11` (`4292 jobs`, `EXIT_CODE=0`, log `all11_build.log`), Gate B (`SCANNED_FILES=11`, `FORBIDDEN_HITS=0`, `AXIOM_GUARDS=18`, `NON_STANDARD=0` — all `[propext, Classical.choice, Quot.sound]`), and Gate C (`numerics_table.py --strict --manifest FINAL_manifest_v40.json`: `SUMMARY: 1549 cert rows (1441 tags), 1543 OK, 3 FAIL, 3 UNREADABLE, 15 legacy (need migration), 152 file(s) not pinned`; all 3 FAIL + 3 UNREADABLE pre-existing in `TipRay/RampBoxDefs.lean` `wR0..wR2`, zero new failures).
- **Units & gates completed under `All11`:**
  - `PUAJets` (`LU_W3`): parametric `AJetBox` A-coefficient jet bounds up to `r = 3` (`baseAJetBox`, `rampAJetBox`).
  - `PUOuterCoefAlg` + `PUOuterCoef` (`LU_W3`): discharges M7's open premise `OuterCoefPt` (`OC.outerCoefPt_of_box`).
  - `PUInnerAlg` + `PUInnerPt` + `PUInner` (`LU_W3`): closes M6a `InnerSpec` (`OC.innerSpec_puTerms`).
  - `PUGlue1` (`LU_GLUE1`): `outerBox_of_inputs` & `innerHyps_of_inputs` producers.
  - `PUCubicCore` + `PUCubicTime` + `PUCubic` (`LU_CUBIC`): closes M6a `CubicSpec` (`cubicSpec_of`, `cubicHyp_of_inputs`).
  - `LU_GK3`: G-K item (iii) — `25/25` `QHGhat` `xLit` inputs certified (`0` FAIL, deterministic JSON).
  - Adversarial reviews synced: `R_W2LU`, `R_W3LU`, `R_W4LU` (`R_W4LU` F-1 flags open Lean proof of `QLink.R_ratio` from `L_max`).

### `All12` / `All13` (`HK12`–`HK13`) update
- **`All12.lean` (`HK12`):** `CWFlow.Hairclip.All12` (M5 `PUBase*`, `PURRatio`, `PULaunch*`, `PUReg`, `PUQLink*`, `PUM9*`, **`PropU.uCrude_holds`/`uFine_holds`**, `Glue/PropUCanon`, `Glue/EndgameCanon6` `endgame_handOff₆`, and `Z3D/{Box,Reduce}` `endgame_handOff₇`) passed `lake build CWFlow.Hairclip.All12` (`4318 jobs`, `EXIT_CODE=0`), 0 forbidden tokens, 50 standard axiom guards (`R_W5LU`–`R_W7LU`, `R_M11` synced).
- **`All13.lean` built (`HK13`):** `CWFlow.Hairclip.All13` (`All12` + `D5A` Waves 1–3 `Z3D/{Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR,Ramp,Core}`) passed Gate A (`LEAN_NUM_THREADS=1` `lake.exe build CWFlow.Hairclip.All13`, `4328 jobs`, `EXIT_CODE=0`, 0 warnings/errors on `All13` and `Z3D/*`, log `TAKEOVER/HK13/all13_build.log`), Gate B (`SCANNED_FILES=10`, `FORBIDDEN_HITS=0`, `AXIOM_GUARDS=43`, `NON_STANDARD=0` — all `[propext, Classical.choice, Quot.sound]`), and Gate C (`numerics_table.py --strict --manifest FINAL_manifest_v40.json`: `1549 cert rows`, `1543 OK`, pre-existing `3 FAIL + 3 UNREADABLE` in `TipRay/RampBoxDefs.lean` `wR0..wR2`, zero new failures).
- **Units & theorems completed under `All13` (`D5A`, `TAKEOVER/LU_U0B/`, `TAKEOVER/LU_Z3D/`):**
  - `LU_U0B`: exact rational `Fraction`/`isqrt` replay (`u0b_replay.py`) confirming Route `R1` passes all `boxIII`/`boxOutIII`/`ramp`/`intIII` budgets with zero `LemmaO` edits and zero `LemmaU/Spec` padding.
  - `Z3D/{Arith,Member,T1Slope,Point}` (`U1`–`U5`): `zoneIIIBox_of_bs` (`LemmaU.zoneIIIBox_input B σ`) and `boxOutIII_of_bs` (`Z3D.boxOutIII_input B σ`).
  - `Z3D/{L2Piece,IntIII}` (`U6`–`U7`): `intIII_of_bs` (Lemma N zone-III integrals `≤ LN.nIIIneed k` via `LemmaU.lemma_dU` + chained far bounds).
  - `Z3D/{LemmaR,Ramp}` (`U8`–`U9`): generalized `LemmaR.member_h4_cone` + 4th-order frame-change jets + moving-strip time-domain Minkowski giving `rampNorms_of_bs` (`LemmaU.rampNorms_input B σ`).
  - `Z3D/Core` (`U10`): `Z3D.zoneIIICore_of_bs`, `Z3D.zoneIIICore_bsCanon`, and **`Glue.endgame_handOff₈`** (`endgame_handOff₇` with `hZc` discharged — **zero open analysis premises remain**).

### `HairclipMain` (`M-H`) & Closeout Wave 1 (`P1.1`–`P1.3`, `P2.3`) update
- **`CWFlow/Hairclip/Main/Statement.lean`** (light) + **`CWFlow/HairclipMain.lean`** (heavy):
  - (Dec 21: tip parameter `0` in `Cert4_Step4Handoff` is false for the real clip; `Cert4_Step4HandoffPi` in `HairclipMainPi.lean` is the corrected record. Records `Cert1L`–`Cert3L` replace `Cert1`–`Cert3` with fewer analytic fields: `HJWCertN`, `IsF3Def`, `FluxShellNum`, `NumUCanonOL`; see `TAKEOVER/CERTL`, `HJWN`, `F3DEF`.)
  - Deduplicated external trust boundary, four records. Correction (Dec 17, R_MAIN F-1/F-2): this was claimed to match
    Theorem 1.1 of `paper/hairclip.tex` "1-to-1". It did not, because the paper's theorem stated more than Lean concludes.
    The paper was restated in FIX_MAIN1 (LaTeX compile pending). The records are:
    - `Cert1_ShrinkerS1 S D Bf` (11 fields: `TipEncl`, `TipS`, `ArmEndS`, `ArmRampS`, `ArmCoreS`, `GS2Cells`, `GS2Sups`, `ChartNum`, `DProfFacts`, `DProfFactsC`, `F3Reg`)
    - `Cert2_LinearCoercivity S D` (5 fields: `NumSpectral`, `NumMod`, `NumModE0`, `NumNl0`, `HJWCert`)
    - `Cert3_PointwiseTables S D` (10 fields: `NumEIW`, `NumEIT`, `E02Num`, `NumModFF`, `ShellProfNum`, `FluxShellNumW`, `NumD1`, `NumD1L2`, `NumUCanonOC`, `CellsCert`)
    - `Cert4_Step4Handoff S D` (`ClosureSigns` + `Step4HandOff` on maximal CDF flows from `F0 b2 hcl`; `(H6)` discharged automatically by `HairclipGlue.H6_at_time_of_maximal`). `Step4HandOff` is stated about the Lean flow. It thus also carries the hand-proved C-1 identification of the step-4 Galerkin/P2 solution with `Φ` (R_MAIN F-3).
  - `Main.certs_of_123` constructs `ModM.ModNum` and `ModM.ModHairNum2` inside Lean — discharging `ModM.ModArith` (`ModM.modArith_hair`) and the universal nonlinear pairing `ModM.NlPair` (`ModM.nlPair_of_modC3`) with **zero** `∀ w` PDE pairings and **zero** duplicate fields in `Cert1`–`Cert3`.
  - **`CWFlow.Hairclip.hairclip_blowup`** and **`hairclip_blowup_exists`** built cleanly via `lake.exe build CWFlow.HairclipMain` (`11,139` jobs, `EXIT_CODE=0`, standard `[propext, Classical.choice, Quot.sound]` axioms, `0` forbidden tokens, `0` stale `.olean`s; note: the pre-existing `set_option maxRecDepth 100000` options in `LemmaU/ConvSweepData.lean` and `ConvSweepLink.lean` are not counted as forbidden, R_MAIN §4).
  - Constant-reachability audit (`P2.3`): across all `119,562` constants reachable from `CWFlow.Hairclip.hairclip_blowup`, `Flux2.NumFlux2`, `LemmaU.LemmaUHyp`, `LemmaU.LemmaWStep2Hyp`, `ray_to_cyl`, `zone3_assemble`, and `sorryAx` are all unreachable (`false`).
- **Gate C & Phase 4 Verifiers 100% Green (`P1.3`):**
  - Added `s1spec/step4/p2/out_v40/FINAL_manifest_v40.json` to the repo, updated `certificates/MANIFEST_addendum.json` (`23` pinned files), and applied the 3-file `@cert` docstring migration (`TipRay/RampBoxDefs.lean`, `TipRay/ChartNum.lean`, `LemmaU/Spec.lean`).
  - `python certificates/verify_all.py` passes end-to-end (`126.7s`, `EXIT_CODE=0`), including `numerics_table.py --strict --require-pin`: **`1546 cert rows (1438 tags), 1546 OK, 0 FAIL, 0 UNREADABLE, 0 legacy, 0 file(s) not pinned`**.

### What remains (full closeout spec in `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md`)
- **`P4.1`:** Independent second-model (Claude Code Opus) adversarial review of the final 13 Lean files (`Z3D/{Box..Core}.lean`, `Main/Statement.lean`, `CWFlow/HairclipMain.lean`). **Done Dec 17: `TAKEOVER/R_MAIN/REVIEW_MAIN.md` (SOUND WITH FIXES); text fixes in `TAKEOVER/FIX_MAIN1/`.**
- **`P1.4`:** Filter `certificates/ast_polarity_audit.py` to evaluate polarity on the assumed external `Cert1`–`Cert4` `Prop` structures rather than internal proved monotonicity lemmas (`TotSMono`).
- **`P2.1`:** Discharge the 24 closed-form route-`[L]` scalar fields of `LemmaU/PUQLinkC.lean` in Lean (`QLinkCC`).
- **`P3.1`–`P3.5`:** Standalone `arb` verifiers for `Cells.totS` (`A15.table`), `gpu_gate_run1_cells.json`, `Γ₀` 701-arc embeddedness, and `out_v40` hand-off checks, wired into `certificates/verify_all.py`.
- **`P5.1`–`P5.2`:** Sync `paper/hairclip.tex` to `Cert1`–`Cert4`, `Flux3`, `LemmaU/PU`, `Zone3V2`+`Z3D`, and `out_v40` (`check_paper_refs.py` + PDF build).
