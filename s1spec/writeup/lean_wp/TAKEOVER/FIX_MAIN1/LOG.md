# FIX_MAIN1 log (2026-12-17)

1. Read `TAKEOVER/R_MAIN/REVIEW_MAIN.md` (F-1..F-4) and `TAKEOVER/PUNCHLIST_CLOSEOUT.md` §0 item 4.
2. Read the Lean statement myself:
   - `lean/CWFlow/HairclipMain.lean` (`hairclip_blowup`, `Cert4_Step4Handoff`);
   - `lean/CWFlow/Hairclip/Main/Statement.lean` (`Cert1`–`Cert3`, `ClosureSigns`, `Step4HandOff`);
   - `lean/CWFlow/Curve/Endgame.lean` (`IsMaximalCDF`, `EndgameConclusion`);
   - `Hairclip/M1Assemble.lean:36` (`hairclipConsts`: abar 1e-6, Cp 1e-6/(1/4-1e-6), Theta 6.782, ell 20.53,
     rhotip 13.2, R 130);
   - `HairclipGlue/FlowIend.lean` (`constsOfL`);
   - `Hairclip/Numerics.lean` (`rate_const`, `tip_energy_const`, `time_const`).
3. Checked the module import closure of `CWFlow.HairclipMain` with a regex script over `import` lines. These modules are
   all imported: `H6/EndFace`, `LemmaU/Closure`, `Zone3/Assemble`, `Flux2/Flux2`. That does not mean their theorems are
   used: the P2.3 reachability audit (punchlist) says `NumFlux2`, `zone3_assemble` and `LemmaUHyp` are unreachable.
   The paper now cites the modules of the actual chain:
   - `Flux3`/`FluxM` (`flux2_I3p_traj`, `fluxObligation_bsCanon`);
   - `LemmaU/PropU` (`uCrude_holds`, `uFine_holds`) and `Glue/PropUCanon`;
   - `Z3D` (`zoneIIICore_bsCanon`, `lemmaR_h4_cone`) and `Glue/LemmaNCanon`;
   - `Zone3V2` (`h6GeomCone_v2_holds`, `h6GeomFar_v2_holds`, `ufineStrip2c_holds`, `h6_strict_v2`).
4. Sources for numbers moved to the "outside Lean" proposition (none of these values changed):
   - t1 interval: `s1spec/step4/STEP4_RESULT.md`:66, 138, stage t1clock in `s1spec/step4/p2/out/FINAL_manifest.json`;
   - lambda1 interval: `archive/s1spec/writeup/paper_v1/numbers/R10_REPORT.md`:28 (t1clock.json [6.4920e-5, 6.7401e-5]);
   - abar 2.14039e-7: `SA/Consts.lean`:166-168 @cert (`modsups_fin13v4c`);
   - trapping numbers: `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`:170, i.e. `rate_table_fin13v4c_*.json`
     `tail.*`;
   - self-intersection: `STEP4_RESULT.md`:60 (t9_axis_crossing, pinned in the closed `FINAL_manifest.json`).
5. Numbers changed in the paper, each to match Lean:
   - B^fine (4.8722e-6, 2.6267e-4, 0.025848) -> (4.87165e-6, 2.62614e-4, 0.02582). Source: `LemmaU/Spec.lean`:46-54,
     @cert `bhat101 facts.ufine`. The old values were larger, so they were a valid but non-Lean bound.
   - Zone-III box (b1, bz) (0.41974, 0.014291) -> (0.42016, 0.014306). Source: `LemmaU/Spec.lean`:136-141
     (`zoneIIIBox_input`; u_export minimal pad). The old values were smaller than what Lean proves, so they were an
     overclaim.
   - The rate constant is now displayed as the Lean expression `Theta/(ell (1+4abar)^{1/4})`. I computed it as
     0.330345505 with mpmath (30 digits). The quoted lower bound 0.33 is unchanged.
   - The new cone-slope margin x1.53 and the K3 values come from `Zone3V2/Numbers.lean` `h6_strict_v2` and
     `Zone3V2/Lit.lean`.
   - The v44 numbers (x1.85 etc.) are kept, but labelled as the earlier route.
6. No LaTeX in WSL (`which pdflatex latex lualatex xelatex` found nothing). I ran `balance.py` (braces, environments,
   `\[ \]`, `$` parity, ref/label, cite/bibitem) on the pre and post versions: both are clean (`balance_post.txt`).
   The compile is pending.
7. No Lean file was edited or compiled. Nothing was committed or pushed.

## Edit index (verbatim old/new text in EDITS.md)

| file | id | reason |
|---|---|---|
| `paper/hairclip.tex` | P1-abstract-1 | F-1: abstract stated clauses not in the Lean conclusion (embeddedness, rate without time range, smooth far convergence, certified loss of embeddedness) as proved. |
| `paper/hairclip.tex` | P1-abstract-2 | F-3/F-4: the certificates are not all pure numerics; Cert4 carries the C-1 hand link. |
| `paper/hairclip.tex` | P2-main-theorem | F-1: Theorem 1.1 restated as exactly the Lean conclusion (hairclip_blowup + EndgameConclusion, constants hairclipConsts: abar=1e-6); clauses not in Lean moved to Prop. 'Established outside the Lean theorem' with [C]/[H] labels and sources. Rate now on [t1,T) only. Lambda1 lower bound, t1 interval, abar 2.14039e-7, embeddedness, trapping, smooth far convergence, self-intersection moved. |
| `paper/hairclip.tex` | P3-G0-a | F-2 (P3.5 wording)/F-1: Lean ClosureSigns is non-strict; uniqueness outside Lean. |
| `paper/hairclip.tex` | P3-G0-c | F-1: embeddedness labelled as certified computation outside Lean. |
| `paper/hairclip.tex` | P3-G0-note | F-1/F-3: self-intersection is a certified computation applied via C-1, outside Lean. |
| `paper/hairclip.tex` | P4-fig-c3 | Stale citation (punchlist §0.4): Flux2 route superseded by Flux3/FluxM. |
| `paper/hairclip.tex` | P4-fig-s3 | Stale citation: Zone3 -> Zone3V2 + Z3D; Lemma U via PropU; final glue endgame_handOff_8. |
| `paper/hairclip.tex` | P4-tab-EI | Stale citation: Flux2 -> Flux3/FluxM. |
| `paper/hairclip.tex` | P4-tab-mw | Stale citation: LemmaU/Closure.lean -> PropU/PropUCanon. |
| `paper/hairclip.tex` | P4-tab-strip | Stale citation. |
| `paper/hairclip.tex` | P4-tab-z3 | Stale citation: Zone3/Assemble -> Z3D, LemmaNCanon. |
| `paper/hairclip.tex` | P4-tab-cyl | Stale citation: Zone3/Assemble -> Zone3V2. |
| `paper/hairclip.tex` | P4-sec-title | Stale citation in title. |
| `paper/hairclip.tex` | P4-flux-head | Stale citation. |
| `paper/hairclip.tex` | P4-flux-body | Stale citation: Flux2/Flux2.lean (NumFlux2, flux2_I3p_holds) is superseded. |
| `paper/hairclip.tex` | P4-flux-nums | Clarify that the quoted numbers are not the Lean literals (no number changed). |
| `paper/hairclip.tex` | P4-LU | Stale citation. |
| `paper/hairclip.tex` | P4-LU-bfine | Number matched to Lean BhFine (Spec.lean, @cert bhat101 facts.ufine). |
| `paper/hairclip.tex` | P4-Z3-head | Stale citation + numbers matched to the Lean zone-III box (padded b1, bz). |
| `paper/hairclip.tex` | P4-Z3-tail | Stale citation: the Lean route differs from the quoted v44 numbers; cite actual Lean route and its margin. |
| `paper/hairclip.tex` | P5-p1p2 | F-1: label t1 interval as outside Lean. |
| `paper/hairclip.tex` | P5-c1-intro | F-3: C-1 is a hand link inside Cert4; was presented as formalized. |
| `paper/hairclip.tex` | P5-c1-c | F-3: T*>t1 is taken from Cert4 in the Lean theorem. |
| `paper/hairclip.tex` | P5-endgame-T | F-1: Lean uses abar = 1e-6 and lambda(t1). |
| `paper/hairclip.tex` | P5-endgame-smooth | F-1: smooth far convergence moved outside Lean. |
| `paper/hairclip.tex` | P6-trust | F-2/F-3/F-4 + stale citations: rewrote trust-boundary list field-for-field from Main/Statement.lean; removed SA_level_statement, SA_leaf_statement, Flux2.*, NumFlux2, ModM.NumNl, E02S.NumE0T/NumE0N/NumGard/NumE02T (now inside E02Num); labelled analytic fields; noted maxRecDepth; C-1 in Cert4; manifest v40; removed 'reduces exclusively' overclaim. |
| `paper/hairclip.tex` | P6-intro | F-4: 'cleanly separates' overstated. |
| `paper/hairclip.tex` | P6-tab-EI | Stale citation: Flux2/Flux2.lean (flux2_I3p_holds) -> Flux3/FluxM. |
| `paper/hairclip.tex` | P6-tab-EI-name | Stale citation. |
| `paper/hairclip.tex` | P6-tab-far | Stale citation: LemmaU/Closure, Zone3/Assemble, H6/EndFace -> actual chain modules; cite their pinned records. |
| `paper/hairclip.tex` | P6-tab-boot | Cite the final glue theorem and the conclusion structure. |
| `paper/hairclip.tex` | P6-tab-s4 | Stale citation: manifests v38/v39 -> v40 (+ closed step-4 manifest); F-3 C-1 hand proof listed. |
| `paper/hairclip.tex` | P6-tab-C1 | F-3 + manifest version. |
| `paper/hairclip.tex` | P6-tab-top | Point to the conclusion structure. |
| `paper/hairclip.tex` | P7-name-subscript | Lean name is endgame_handOff with subscript 8. |
| `paper/hairclip.tex` | P8-sec43-title | Stale citation in section title. |
| `paper/hairclip.tex` | P8-ufine | Stale citation: Lean route. |
| `STATUS_TAKEOVER.md` | S1-header | F-2: stale header ('No HairclipMain', 'No Lemma U theorem'); added current status and dated R_MAIN note. |
| `STATUS_TAKEOVER.md` | S2-1to1 | F-2: '1-to-1 with paper' overclaim. |
| `STATUS_TAKEOVER.md` | S3-forbidden | F-2: overrides list omitted maxRecDepth. |
| `STATUS_TAKEOVER.md` | S4-cert4 | F-3. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L1-header | F-2: dated note pointing to R_MAIN. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L2-overrides | F-2: '0 overrides' omitted maxRecDepth. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L3-item4 | Status of §0 item 4. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L4-P12 | F-2: '1-to-1' overclaim. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L5-P35 | F-2: ClosureSigns wording. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L6-P41 | Status. |
| `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md` | L7-P51 | F-1 added to P5.1; status. |
| `STATUS_TAKEOVER.md` | S5-P41 | Status of P4.1. |
