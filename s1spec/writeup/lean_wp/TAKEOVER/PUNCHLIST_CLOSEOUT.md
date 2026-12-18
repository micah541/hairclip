# Hair-Clip Blow-Up Proof — Closeout Punchlist (`HEAD = dd3477f`)

> **Note, 2026-12-17 (after R_MAIN):**
> - The review `TAKEOVER/R_MAIN/REVIEW_MAIN.md` (HEAD `1089a00`; verdict SOUND WITH FIXES, no blocking Lean finding)
>   found overclaims in this file and in the paper:
>   - F-1: the paper's Theorem 1.1 stated more than the Lean conclusion;
>   - F-2: the "1-to-1" claim, the "0 overrides" claim and the strict ClosureSigns wording;
>   - F-3: C-1 lives inside `Cert4`;
>   - F-4: some certificate fields are analysis.
> - Text fix round 1 is in `TAKEOVER/FIX_MAIN1/`. The corrections are marked inline below. The paper's LaTeX compile is
>   still pending.

Pinned: 2026-12-17 after ground-truth audit of `CWFlow/HairclipMain.lean`, `CWFlow/Hairclip/Main/Statement.lean`, all 21 `Main.Certs` structures, `numerics_table.py` + WSL `out_v40`, `certificates/*`, `TAKEOVER/R_*` review logs, and `paper/hairclip.tex`.

---

## 0. Ground-Truth Baseline at `dd3477f`

- **Lean spine:** `lake.exe build CWFlow.HairclipMain` succeeds (`11,139` jobs, `0` warnings/errors). `CWFlow.Hairclip.hairclip_blowup` and `hairclip_blowup_exists` depend only on `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` custom `axiom`, `0` `native_decide`, and `0` `maxHeartbeats` overrides. **Correction (R_MAIN §4):** there are two pre-existing `set_option maxRecDepth 100000` options, in `LemmaU/ConvSweepData.lean` (15 occurrences) and `LemmaU/ConvSweepLink.lean` (5 occurrences). They are harmless for soundness, but this list omitted them.
- **Transitive module closure of `CWFlow.HairclipMain`:** `1,007` `CWFlow.*` modules (`18` `CWFlow.Curve.*`, `821` `CWFlow.Hairclip*`, `168` `CWFlow.Aux*`).
- **Certificate tag baseline (`numerics_table.py`):**
  - `76` distinct `@cert` JSON/text files referenced across `CWFlow/Hairclip/`; **all `76` exist inside the git working tree** (`0` missing files).
  - Out of `1,549` `@cert` rows (`1,441` tags): `1,543` OK, **`3` FAIL + `3` UNREADABLE** (`TipRay/RampBoxDefs.lean:15-24`), and **`15` legacy** (`TipRay/RampBoxDefs.lean` [3], `TipRay/ChartNum.lean` [11], `LemmaU/Spec.lean` [1]).
  - **100% of those `3` FAIL, `3` UNREADABLE, and `15` legacy rows** are resolved by the 3-file docstring-only patch in `/home/claude/s1spec/step4/p2/out_v40/LEAN_TAG_FIXES_v40.md`.
  - When all manifests in `numerics_table.py` (`MANIFEST_addendum.json` + `FINAL_manifest_v40..v32.json` + `constants_v4.json`) are combined, **only 1 of 76 files is unpinned**: `s1spec/writeup/lean_wp/TAKEOVER/LU_PU/out/gpu_gate_run1_cells.json` (plus `FINAL_manifest_v40.json` itself needs to be copied from WSL `/home/claude/s1spec/step4/p2/out_v40/` into the repo).
- **Major audit discoveries:**
  1. **`Main.Certs` currently includes `ModM.ModNum` raw, hiding an already-proved universal `∀ w` PDE pairing (`NlPair`):** `ModM.nlPair_of_modC3` (`ModM/NlPairGam.lean:331`) *already proves* `NlPair S D modC (BU1 S)` in Lean from `(tipLo, tipHi, NumNl0, F3Reg, NumE0T)`! And `ModM.modArith_hair` (`ModM/Arith.lean:6714`) *already proves* `ModArith`. Nine of `ModNum`'s ten fields are already proved or duplicated; only `E02S.NumSpectral` is distinct.
  2. **`NumUCanonOC` (`LemmaU/PUQLinkC.lean:325`) still assumes 24 closed-form route-`[L]` scalar inequalities** (`D28phi28`, `phi28`, `ell1_lo`, `Fa_0_base`, `Fa_0_ramp`, `deltaU_0..2`, `exp_0p6`, `U1_84`, 14 `U1_c*`, `pU1_3795`) alongside its 74 `[C]` B&B certificate leaves. All 24 are provable in Lean using the rational Taylor `log`/`exp`/`rpow` machinery already built in `Z3D/Arith.lean`.
  3. **`FluxShellNumW.W57` (`Flux3/Window.lean:71`) and `HJW.HJWCert` (`HJW/Statement.lean:94`)** bundle elementary/analytic facts (`W(x) ≤ W(57)` on `[57, 60]`, 1-D Sturm comparison, radial change of variables, `ψ'` monotonicity) inside certificate structures.
  4. **[Addressed in the paper text, FIX_MAIN1, 2026-12-17; compile pending]** **`paper/hairclip.tex` has 7 stale pre-takeover citations:** it names 4 top-level structures (`Cert1_ShrinkerS1`, `Cert2_LinearCoercivity`, `Cert3_PointwiseTables`, `Cert4_Step4Handoff`) not yet defined in `Main/Statement.lean`, and still cites superseded/false hypothesis modules (`Flux2.NumFlux2`, `LemmaU/Closure.lean`, `Zone3/Assemble.lean`, `SA_level_statement`, `SA_leaf_statement`, `ModM.NumNl`, `out_v38/v39`).
  5. **Only 13 Lean files lack an independent second-model (Claude Code) adversarial review:** `Z3D/{Box,Reduce,Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR,Ramp,Core}.lean`, `Main/Statement.lean`, and `CWFlow/HairclipMain.lean`.

---

## Priority Tier 1 — Trust-Boundary Cleanup & Zero-Fail Gate C (Wave 1 Status)

### `P1.1` — [DONE] Strip `ModNum` (`NlPair`, `ModArith`, duplicates) & `Bf` from the external certificate boundary
- **Completed in Wave 1:** `Main.certs_of_123` (`lean/CWFlow/Hairclip/Main/Statement.lean`) constructs `ModM.ModNum` and `ModM.ModHairNum2` inside Lean using `ModM.modArith_hair`, `ModM.nlPair_of_modC3`, `SA.D1.TR.tipEncl_bounds`, `D.f3_cont`, and `by norm_num [e02C]`. Zero `NlPair`/`ModArith` fields and zero duplicate fields remain in `Cert1`–`Cert3`; `Bf` lives solely with `F3Reg` in `Cert1_ShrinkerS1`.

### `P1.2` — [DONE for the Lean side; paper side corrected in FIX_MAIN1] Align top-level theorem signature with `paper/hairclip.tex` (`Cert1`–`Cert4`)
- **Correction (R_MAIN F-1/F-2):** the original claim of a "1-to-1" match with Theorem 1.1 was wrong. The paper's
  theorem stated clauses that are not in the Lean conclusion:
  - embeddedness of `Γ0`;
  - `t₁ ∈ [4.5978574775, 4.5978586144]`;
  - `λ₁ ≥ 6.49e-5`;
  - `ā ≤ 2.14039e-7`, where Lean uses `ā = 1e-6`;
  - the rate on `[0, T)`, where Lean has it on `[t₁, T)` only;
  - the trapping numbers, smooth far convergence and the self-intersection.

  FIX_MAIN1 restates Theorem 1.1 as exactly the Lean conclusion and moves the rest to a labelled proposition. The Lean
  docstring of `HairclipMain.lean` still says "1-to-1". That is a Lean file and was not edited in this text round.
- **Completed in Wave 1:** Defined `Cert1_ShrinkerS1` (11 fields), `Cert2_LinearCoercivity` (5 fields), `Cert3_PointwiseTables` (10 fields), and `Cert4_Step4Handoff` (`ClosureSigns` + `Step4HandOff`), and proved `CWFlow.Hairclip.hairclip_blowup` and `hairclip_blowup_exists` directly over `(Cert1_ShrinkerS1, Cert2_LinearCoercivity, Cert3_PointwiseTables, Cert4_Step4Handoff)`. Verified by `lake.exe build CWFlow.HairclipMain` (`11,139` jobs, `EXIT_CODE=0`, standard axioms `[propext, Classical.choice, Quot.sound]`).

### `P1.3` — [DONE] Turn `numerics_table.py --strict --require-pin` 100% green (`0 FAIL, 0 UNREADABLE, 0 legacy, 0 unpinned`)
- **Completed in Wave 1:** Copied `s1spec/step4/p2/out_v40/FINAL_manifest_v40.json` into the repo, pinned `gpu_gate_run1_cells.json` and `FINAL_manifest_v40.json` in `certificates/MANIFEST_addendum.json`, applied the 3-file docstring-only patch (`LemmaU/Spec.lean`, `TipRay/ChartNum.lean`, `TipRay/RampBoxDefs.lean`), and ran `certificates/verify_all.py`: **ALL PHASE 4 CERTIFICATE CHECKS PASSED in 126.7s** (`1546 OK, 0 FAIL, 0 UNREADABLE, 0 legacy, 0 file(s) not pinned`).

### `P1.4` — [IN PROGRESS — Toolchain fixed; filter internal `proved` theorems next] Lean `Expr` AST polarity audit
- **Wave 1 progress:** Updated `certificates/lean_ast_polarity.lean` for the current Lean toolchain (`args[i]!`, `InductiveVal.numParams`, per-decl `withCurrHeartbeats`, `import CWFlow.Hairclip.Main.Statement`; `rc=0`, extracts `14,749` props & `871` defs) and `ast_polarity_audit.py --selftest` (`6/6 PASS`) + `--composite-only` (`8/8` `ModM` composites + `7/7` `-c2[0]` rows `PASS`).
- **Remaining action for Wave 2:** Filter `audit_with_lean_ast` in `certificates/ast_polarity_audit.py` so it evaluates polarity on the **assumed external trust-boundary `Prop` structures** (`Cert1_ShrinkerS1`–`Cert4_Step4Handoff` and their referenced `Prop` structures) rather than internal `proved` monotonicity/projection lemmas like `Cells.TotSMono : totS al1 x ≤ totS al2 x` (where every constant appears on both sides of `≤`, producing spurious `pols=[-1, 0, 1]`), and add `A15` table cell extraction for `Cells/Table.lean`.

---

## Priority Tier 2 — Discharge Remaining Pure-Math `[L]` Fields Inside Lean

### `P2.1` — Prove all 24 route-`[L]` closed-form scalar fields of `LemmaU/PUQLinkC.lean` in Lean
- **Why:** `QLinkC` (`NumUCanonOC`) still treats 24 closed-form rational/`exp`/`log`/`rpow` inequalities (`D28phi28`, `phi28`, `ell1_lo`, `Fa_0_base`, `Fa_0_ramp`, `deltaU_0..2`, `exp_0p6`, `U1_84`, 14 `U1_c*`, `pU1_3795`) as external premises (`REVIEW_W7LU.md` §2). Note `qlink_Fa_0_base_QHair` and `qlink_Fa_0_ramp_QHair` already exist, and `Z3D/Arith.lean` already has kernel-checked rational Taylor `log`/`exp` and `Uprof_cert_rat` (`x^1.0246`) lemmas!
- **Files:** New `lean/CWFlow/Hairclip/LemmaU/PUQLinkCL.lean` + wire into `Main/Statement.lean`.
- **Action:** Define `QLinkCC` containing **only** the 74 genuine `[C]` B&B fields (`gpu_gate_run1_cells.json`), prove `qlinkC_of_CC : QLinkCC → QLinkC QHair` in Lean, and replace `NumUCanonOC` with `NumUCanonOCC` in `Cert3_PointwiseTables`.
- **Acceptance Gate:** `Cert3`'s Lemma U premise has `74` `[C]` fields and `0` `[L]` closed-form scalar assumptions; `#print axioms qlinkC_of_CC` shows only standard axioms.

### `P2.2` — Prove `Flux3.FluxShellNumW.W57` in Lean
- **Why:** `W57 : ∀ x ∈ Icc 57 60, wW x ≤ FWL.W57` is elementary monotonicity of `wW` on `[57, 60]`, not an external numerical table.
- **Files:** `lean/CWFlow/Hairclip/Flux3/` (small helper lemma) + `Main/Statement.lean`.
- **Action:** Prove `wW_le_W57` in Lean and drop `W57` from the top-level `FluxShellNumW` premise in `Cert3_PointwiseTables`.
- **Acceptance Gate:** `W57` discharged in Lean with standard axioms.

### `P2.3` — [DONE] Dead-hypothesis isolation & `LemmaU/Closure.lean:316` hygiene
- **Completed in Wave 1:** Ran Lean `Environment` constant-reachability BFS from `CWFlow.Hairclip.hairclip_blowup`: `119,562` total reachable constants (`25,973` in `CWFlow.*`), axioms `[Classical.choice, Quot.sound, propext]`, and `0` reachable occurrences of `Flux2.NumFlux2`, `Flux2.flux2_I3p_holds`, `LemmaU.LemmaUHyp`, `LemmaU.LemmaWStep2Hyp`, `LemmaU.ray_to_cyl`, `Zone3.zone3_assemble`, or `sorryAx`.

---

## Priority Tier 3 — End-to-End `arb` Verification of Every External Certificate

### `P3.1` — Run `certificates/verify_all.py` + `cert5_lemmaU` and integrate `cert5` into `verify_all.py`
- **Why:** `verify_all.py` currently runs `arb_print`, `cert1..cert4`, `numerics_table`, and `MANIFEST_addendum`, omitting `cert5_lemmaU/verify_lemmaU.py`.
- **Action:** Execute `verify_all.py` and `verify_lemmaU.py`, record logs/timings, and add `cert5_lemmaU` (and new `cert6` checks below) to `verify_all.py`.
- **Acceptance Gate:** Single command `python certificates/verify_all.py` runs every external verifier cleanly and exits `0`.

### `P3.2` — Independent `arb` verifier (or Lean kernel proof) for `Cells.CellsCert Cells.totS Cells.A15.table`
- **Why:** `sonnet_checks/verify_cells_bnb.py` currently imports legacy `s1spec/step3nl_v4c/verifier/bb.py` (`rhs_iv.py`), whereas Lean's `Cert3` assumes `Cells.CellsCert Cells.totS Cells.A15.table` on **Lean's exact `Cells.totS` definition** over all `18,879` leaves (`17,352` march + `1,527` tail).
- **Files:** `certificates/cert6_cells/verify_totS_arb.py` (and optional Lean kernel discharger).
- **Action:**
  1. Write a standalone `python-flint` (`arb`, 128-bit) evaluator transcribed 1-to-1 from `lean/CWFlow/Hairclip/Cells/TotS.lean` and `Cells/Table.lean`, cross-checked against exact rational evaluation at sample points, and verify all `18,879` leaves of `A15.table` (partition coverage + `totS ≤ U` bound on every leaf).
  2. *(Stretch / high-conviction bonus)* Because `Cells.totS` on each box uses only rational arithmetic and `Real.sqrt`, a chunked Lean proof generator (analogous to `PUBaseDag.lean`, zero `native_decide`) could prove `Cells.CellsCert Cells.totS Cells.A15.table` **inside Lean**, removing `18,879` leaves from `Cert3` completely!
- **Acceptance Gate:** Standalone `verify_totS_arb.py` verifies 100% of `A15.table` directly on `Cells.totS` in `arb` and is wired into `verify_all.py`.

### `P3.3` — Close `PUQLinkC` (`gpu_gate_run1_cells.json`) & `Cert5` `UNVERIFIED` rows
- **Why:** `PUQLinkC.lean`'s 74 `[C]` B&B rows come from `gpu_gate_run1_cells.json`, written after `cert5_lemmaU`, and `cert5_lemmaU` left 44 stored table rows (`Ĝ_jk`, `K_jk`, `Γ_m(Θ)`, `CERT-Z` `ΔR`/`K^o`, `CERT-A` keys) as provenance-only (`UNVERIFIED`).
- **Action:**
  - Verify/wire the `arb` generator/checker for `gpu_gate_run1_cells.json` into `certificates/cert5_lemmaU/` so every one of the 74 `QLinkCC` inequalities is independently re-verified in `arb` against Lean's exact formulas.
  - Audit which of the 44 `UNVERIFIED` rows in `cert5_lemmaU` actually enter `QLinkCC` (many were intermediate `CERT-U` assembly keys now superseded by Lean's kernel proof of Prop. U!) and add `arb` re-checks for the remaining leaf inputs (`Ĝ`, `K`, `Γ_m(Θ)`, `K^o`).
- **Acceptance Gate:** Every numeric leaf entering `QLinkCC` is recomputed in `arb` (0 `UNVERIFIED` leaf inputs to Lean's `QLinkCC`).

### `P3.4` — Audit `Cert1` & `Cert3` shrinker/arm/GS2/chart `arb` coverage
- **Why:** Confirm that every field of `Cert1_ShrinkerS1` (`TipEncl`, `TipS`, `ArmEndS`, `ArmRampS`, `ArmCoreS`, `GS2Cells` [600 cells], `GS2Sups`, `ChartNum`, `DProfFacts`, `DProfFactsC`) and `Cert3` (`NumEIW`, `NumEIT`, `E02Num`, `NumModFF`, `ShellProfNum`, `FluxShellNumW`, `NumD1`, `NumD1L2`) is backed by outward-rounded `arb`/CAPD verification from `(prof_tight.txt, in_br2.txt, slow-mode splines)` with zero floating-point gaps.
- **Action:** Map every field of `Cert1`–`Cert3` in a machine-checked coverage script `certificates/check_cert_coverage.py` to its verifying script/assertion in `cert1..cert6`.
- **Acceptance Gate:** `check_cert_coverage.py` reports 100% field-level mapping across `Cert1`–`Cert4`.

### `P3.5` — Expand `cert4_step4` to verify `Γ₀` embeddedness & full `out_v40` Step-4 hand-off summary
- **Why:** Currently `cert4_step4/verify_gamma0_and_curvjets.py` verifies `L0 > 103.65`, `ClosureSigns` (`C(b2_lo) > 0`, `C(b2_hi) < 0`), Krawczyk uniqueness of `b2*`, and 2 symbolic compiler checks, **not** `Γ₀` embeddedness (Prop. 2.2(c): 701 sub-arcs) or the `out_v40` slab-180 hand-off assertions (`(H1)`–`(H5)`, `(H2f)`, `(GS)`, `λ₁ ≤ 6.75e-5`, `C1_ke.json` `sup|κ̃ e| ≤ 1.743e-3`, `hfar_assert` for `HandOffFar`, and slab-180 self-intersection).
- **Action:**
  - Add a fast 256-bit `arb` check of `Γ₀` embeddedness (701 sub-arcs on `[0, π]`: per-arc turning `< π/2`, adjacent-pair turning `< π`, non-adjacent `L^∞` box separation `≥ 8.8e-3`, slot half-gap `≥ 0.0248` off endpoints) directly in `cert4_step4/`.
  - Add an `out_v40` hand-off audit check in `cert4_step4/` verifying every inequality of `Step4HandOff` (`HandOffH1`, `HandOffH2`, `HandOffH2f`, `H3`, `H4_true`, `H5`, `GS`, `λ₁ ≤ 6.75e-5`, `C1_ke`, `hfar_assert`, and slab-180 crossing) against the SHA-256-pinned `out_v40` artifacts.
  - *(Bonus)* Notice `ClosureSigns` is a statement. Correction (R_MAIN F-2): Lean's `Main.ClosureSigns` (`Main/Statement.lean`:168) is the weaker non-strict disjunction `(C(lo) ≤ 0 ∧ 0 ≤ C(hi)) ∨ (C(hi) ≤ 0 ∧ 0 ≤ C(lo))`; the arb check proves the strict form `C(lo) > 0 > C(hi)`, which implies it. The statement about a single explicit 1-D integral of `3,762` dyadic modes in Lean — already verified in 256-bit `arb` by `cert4_step4`. Keep in `Cert4_Step4Handoff` with exact `@cert` metadata.
- **Acceptance Gate:** `cert4_step4` verifies `Γ₀` closure + embeddedness + all `out_v40` hand-off thresholds and passes inside `verify_all.py`.

---

## Priority Tier 4 — Independent Second-Model Adversarial Lean Review

### `P4.1` — [DONE 2026-12-17: `TAKEOVER/R_MAIN/REVIEW_MAIN.md`, SOUND WITH FIXES, 0 blocking Lean findings; text fixes F-1..F-4 in `TAKEOVER/FIX_MAIN1/`] Claude Code adversarial review of `Z3D/*`, `Main/Statement.lean`, and `CWFlow/HairclipMain.lean`
- **Why:** All prior waves (`W1`–`W7`, `LN`, `N2PAD`, `Zone3V2`, `LU_M11`) underwent independent second-model adversarial review (`TAKEOVER/R_*`). The final 13 files (`Z3D/{Box,Reduce,Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR,Ramp,Core}.lean`, `Main/Statement.lean`, `CWFlow/HairclipMain.lean`) were authored by Antigravity and need an independent Claude Code (Opus) review.
- **Checklist for Reviewer:**
  1. Verify `CWFlow.Hairclip.hairclip_blowup` and `CWFlow.Curve.EndgameConclusion` match Theorem 1.1 of `paper/hairclip.tex` with no vacuous hypotheses, weakened quantifiers, or real-division/rpow junk-value artifacts.
  2. Line-by-line audit of `Z3D/{Arith,Member,T1Slope,Point,L2Piece,IntIII,LemmaR,Ramp,Core}.lean` against `ZoneIIICore` (`Z3D/Box.lean`) and `lemmaU_v44.tex` Step 8 (`[253, 379.5]λ₁`, `b₀, b₁, b_z`, `Δ^R`, `n^III`).
  3. Audit `Cert1`–`Cert4` structures in `Main/Statement.lean` after `P1.1`–`P1.2` to confirm zero hidden non-certificate premises.
- **Acceptance Gate:** Signed review report `TAKEOVER/R_FINAL/REVIEW_FINAL.md` with `0` blocking findings (or all findings fixed and re-verified).

---

## Priority Tier 5 — Paper & Proof-to-Code Synchronization (`paper/hairclip.tex`)

### `P5.1` — Update `paper/hairclip.tex` to match the completed Lean proof & `out_v40`
- **Why:** `paper/hairclip.tex` currently contains 7 stale pre-takeover module/certificate citations that contradict the actual Lean codebase.
- **Concrete edits in `paper/hairclip.tex`:**
  1. **Flux (§4.1, Fig. 1, §6.1, Table 4):** Replace `Flux2/Flux2.lean` (`NumFlux2`, `flux2_I3p_holds`) with `Flux3/*` + `FluxM/*` (`ShellProfNum`, `FluxShellNumW`, `fluxObligation_bsCanon`), keeping `Flux2/{U1cKGuarded,ReflZ}` where actually used.
  2. **Lemma U (§4.3, Table 2, Table 4):** Replace `LemmaU/Closure.lean` with `LemmaU/PU/*` (`PropU.lean`, `PUQLinkC.lean`/`PUQLinkCL.lean`) and `Glue/PropUCanon.lean`.
  3. **Zone III & Lemma N (§4.3, Table 2, Table 4):** Replace `Zone3/Assemble.lean` with `Zone3V2/*`, `Glue/LemmaNCanon.lean`, and `Z3D/*` (`ZoneIIICore` proved in `Z3D/Core.lean`).
  4. **Trust boundary (§6.1 lines 367–371 & Table 4 lines 386–410):** Sync `Cert1_ShrinkerS1`–`Cert4_Step4Handoff` field-for-field with `Main/Statement.lean` (removing `SA_level_statement`, `SA_leaf_statement`, `Flux2.NumFlux2`, `ModM.NumNl`, and adding `ClosureSigns`, `HandOffFar`, `QLinkCC`, `NumD1`, `NumD1L2`, `ChartNum`, `ShellProfNum`, `FluxShellNumW`, `NumNl0`, `GS2Cells`, `GS2Sups`, `Arm*`).
  5. **Manifest version (§2, §6.1, Table 4):** Update `out_v38` and `FINAL_manifest_v38/v39.json` citations to `out_v40` / `FINAL_manifest_v40.json`.
  6. **Checker & LaTeX build:** Fix the `lean/.style` TeX false-positive regex in `certificates/sonnet_checks/check_paper_refs.py`, run `check_paper_refs.py`, and compile `paper/hairclip.tex` to PDF with `0` undefined references/citations.
  7. **(R_MAIN F-1, added 2026-12-17)** Theorem 1.1 must state exactly the Lean conclusion of `hairclip_blowup`. Clauses outside Lean go in a separately labelled part. **Text done in FIX_MAIN1; compile pending.**
- **Acceptance Gate:** `check_paper_refs.py` exits `0` with `0` missing/pending paths; `paper/hairclip.pdf` builds cleanly and matches `Main/Statement.lean` declaration-for-declaration.
- **Status 2026-12-17 (FIX_MAIN1):** items 1–5 and 7 are edited in the text. Item 6 (checker run and LaTeX build) is still open, because there is no LaTeX in WSL. Only a brace/environment/ref balance check was run.

### `P5.2` — Explicit C-1 & Step-4 trust-boundary prose check
- **Why:** Ensure §5.2 and §6.1 of `paper/hairclip.tex` state with 100% precision what is kernel-proved in Lean (`Γ₀` smoothness/symmetry/periodicity/IVT closure, `(P1)` gauge PDE, unconditional `L²` uniqueness `p1_uniqueness`, maximal symmetric CDF existence, `T_* > t₁` from bounded bending energy, automatic `H6`, and `shifted_maximalCDF`) versus what `Cert4_Step4Handoff` imports from the validated CAPD/`arb` P1+P2 trajectory integration on `[0, t₁]`.
- **Acceptance Gate:** Zero ambiguity or overclaiming in §1.3, §5.2, and §6.1.

---

## Priority Tier 6 — High-Value Stretch Goals (Further Shrinking the Trust Boundary)

- **`P6.1` — Prove `HJW.HJWCert` analytic fields in Lean:** Discharge the 3 analytic fields of `HJWCert` (`mode_s` Sturm comparison on `[10.25, 60]`, `radial` change-of-variables identity, and `psi_mono` monotonicity of `ψ'`) + 6 rational constants inside Lean so `HJWCert` disappears completely from `Cert2_LinearCoercivity`.
- **`P6.2` — Lean `(P1)/(P2) → IsFlow` geometric bridge in C-1:** Formalize the reconstruction theorem showing that a `C^4` solution of `(P1)` (`C1/GaugePDE.lean`) with `L > 0` pushes forward to `IsFlow` (identifying `Φ` on `[0, t₉₆]` directly with the enclosed `(P1)` solution via `p1_uniqueness`), and similarly for the `(P2)` normal-graph PDE on `[t₉₆, t₁]`.
- **`P6.3` — Kernel-prove `Cells.CellsCert` in Lean:** Generate chunked rational/`sqrt` interval-arithmetic Lean proofs (no `native_decide`) for all `18,879` leaves of `A15.table`, eliminating `CellsCert` from `Cert3_PointwiseTables`.

---

## Suggested Two-Agent Execution Split (Antigravity + Claude Code)

| Wave | Antigravity (Carbon High) | Claude Code (Opus) |
|---|---|---|
| **Wave 1 (Immediate)** | `P1.1` + `P1.2` (`Cert1`–`Cert4` refactor in `Main/Statement.lean` & `HairclipMain.lean`, dropping `ModNum`/`NlPair`) + `P1.3` (`LEAN_TAG_FIXES_v40.md` + `FINAL_manifest_v40.json` → 100% green Gate C) | `P4.1` (Independent adversarial review of `Z3D/{Box..Core}` [11 files] while Antigravity edits only `Main/` + 3 `@cert` docstrings, or staggered via `HANDOFF_RELAY.md`) |
| **Wave 2** | `P2.1` + `P2.2` + `P2.3` (Prove all 24 `[L]` fields of `PUQLinkC` + `W57` in Lean; run constant-reachability check) + `P1.4` (`ast_polarity_audit.py --run-lean`) | `P3.2` + `P3.3` + `P3.5` (Write `cert6_cells/verify_totS_arb.py`, wire `gpu_gate_run1_cells.json` + `Γ₀` embeddedness + `out_v40` checks into `verify_all.py`) |
| **Wave 3** | `P5.1` + `P5.2` (Sync `paper/hairclip.tex` to `Cert1`–`Cert4`, `Flux3`, `LemmaU/PU`, `Zone3V2`+`Z3D`, `out_v40`; run `check_paper_refs.py` & `verify_all.py`) | Final adversarial sign-off `R_FINAL` on `Main/Statement.lean`, `HairclipMain.lean`, `verify_all.py`, and `paper/hairclip.tex` |
