# NUMD1: Lean Num structures for the (D1) export (levels 0, 1) — log

27 Nov 2026. Input `s1spec/step3nl_v4c_d1export/out/d1_export.json` (sha256 b0851f5b…, tag v4c_d1export, **not pinned yet**).
New files only (no existing file edited), all in `CWFlow/Hairclip/SAD1/`. Step 3 and (D1) are not closed by this.

## Files (Lean, snapshot `snap/` + `snap/SHA256SUMS`)

| file | sha256 | content |
|---|---|---|
| `NumD1Basis.lean` | 3a168d3e… | generated: basis `DR`(1,0),(1,1),(2,0),(2,1),(3,0); `D3R`(1,0),(2,0); `DO`(1,0),(2,0),(3,0); `DO3`(1,0); `rhoR`, `rhoO`, `dS2`; `yR`, `yO`, `epsOmY`, `W2`, `convY`, `prof` (log 2 symbolic) |
| `NumD1Comps.lean` | 03bb8f07… | generated: 37 coefficient lists, verbatim export `comps`, comps_sha256 in each docstring |
| `NumD1.lean` | a3dc2e87… | generated: field functions (`RampTab`, `RampQ`, `RampYoung`, `OuterT2`, `OuterT3`, `Yz` with π, log 2, log(7/5) symbolic, `RepsF`), structures `NumFab`(32) `NumRamp0`(8) `NumRamp1`(12) `NumRampAux`(5) `NumZone`(1) `NumOuter`(2) `NumOuter0`(2) `NumOuter1`(5) `NumSliver`(4) `NumForc`(3) `NumUprof`(3), `NumD1`; each field = export function ≤ export lit, with its export cert tag |
| `NumD1Link.lean` | 90fed6d5… | hand: link lemmas (below), 14 `#guard_msgs` axiom guards |

Tools (`tools/`): `gen_numd1.py` (generator; asserts export sha, all 77 comps_sha256, basis = chain lambdified at 9 points;
refuses to overwrite non-generated files), `fc_numd1.py` (fidelity, 296 checks).

## Compiles (all via `lean_bridge/tools/lq.sh <file> 4000`, 1 thread; logs `logs/raw_*.log`)

| time (PT) | file | sha256 at compile | result |
|---|---|---|---|
| 07:31 | NumD1Basis | 0a37a4ca (run 1) | rc=0 |
| 07:32 | NumD1Comps | 03bb8f07 | rc=0 |
| 07:32 | NumD1 | e392ce30 (run 1) | rc=1: `zeta` resolved to `SA.D1.zeta`; `Cut.om` not imported → generator fixed (`Step3.zeta`, import Cutoff) |
| 07:33 | NumD1Basis | 3a168d3e (run 2) | rc=0 |
| 07:33 | NumD1Comps | 03bb8f07 | rc=0 |
| 07:33 | NumD1 | 82d8d5a8 (run 2) | rc=0 (header contained a literal `@` `cert` → numerics_table UNREADABLE row; header reworded, run 3) |
| 07:38 | NumD1 | a3dc2e87 (run 3 = run 4) | rc=0, no messages |
| 07:39 | NumD1Link | (pre-edit) | rc=0, one deprecation warning (`push_neg`) |
| 07:39 | NumD1Link | 90fed6d5 | rc=0, no messages |

Generator run 4 byte-identical to run 3 (all three outputs and the log). No lean.exe left running (tasklist checked).
Light imports: closure of NumD1Link's imports 4175 modules, 2893 MB, heavy=[] (`import_closure.py`); no bare `import Mathlib`.
Scans: int_lint 0, int_plus_lint 0; no sorry / axiom / native_decide / implemented_by / maxHeartbeats.

## Checks

- `numerics_table.py --strict --require-pin --lean-dir …/SAD1` (`logs/numtab_3.log`): the 77 NumD1 rows are **OK**, 0 FAIL,
  0 UNREADABLE, all **UNPINNED** (expected: the export stage is not in a manifest yet). Exit 1 only from `--require-pin`
  (the 2 other unpinned rows are `SAD1/TipCert.lean`, another agent's).
- `fc_numd1.py` (`logs/fc_numd1_run3.log`), 296 PASS: FC-A Lean basis text parsed back = chain formula (exact sympy);
  FC-B Lean lists = export comps and sha256(function, Lean list) = comps_sha256 (37 lists + F3); FC-C each field carries the
  export tag and literal in the right structure; FC-D (sanity, not a certificate) point max of each Lean field function
  over 4000 cells ≤ raw and ≥ 0.96·raw (the cell enclosures overestimate by 0.01–4 %), I_int and F7 closed forms = raw.

## Link lemmas: proved (NumD1Link.lean)

- F1: fields are on Lean's `coefA…Coef.coefB3` themselves (no link needed).
- Basis = cutoff calculus of `SAD1/Cutoff.lean`, `Xi3.lean`: on the ramp `s = ln 14 + t ln 2`: `eta_sR`, `eta3_sR`;
  `DR_1_0 = rem1`, `DR_2_0 = rem2`, `DR_1_1 = rem1′ − rem1`, `DR_2_1 = rem2′ − rem2` (t ∈ (0,1)), `DR_3_0 = rem3`,
  `rhoR`, `dS2/ln 2 = rem1`, with `hasDerivAt_rem1` (everywhere), `hasDerivAt_rem2` (off `brk`); outer `s = ln 350 + t ln 2`:
  `eta_sO`, `eta3_sO`, `DO_1_0`, `DO_2_0`, `DO_3_0`, `rhoO`, `HF_eq`.
- Young/T3: `prof_DR_eq`, `prof_DO_eq`, `rampYoung_ratio` (field = `(Σc|D|/S)²…` on (0,1]), `outerT3_ratio`.
- Weights: `yR_eq_exp`, `epsOm_sR`, `om_eq`, `W2_eq_wW` (on [0, 30.25]).
- `tab_of_field`, `rampTab_link`, `rampQ_link`, `rampYoung_link`: each ramp field gives exactly the `htab` hypothesis
  `F y · y^(2M−1)/wW(y + yShift) ≤ tab M` of `Conv.ConvRampStatementT` for any weight `F ≤` the field profile.
- `prof_major`: entrywise `|c_true| ≤ c_lit` (same keys) ⇒ `|Σ c_true D| ≤ prof D l`.
- F5 `sliver_link` / `sliver_link_tip`: NumSliver ⇒ the sliver hypothesis of `ConvRampStatementT` (i ≤ 3, σ ∈ [14 − eR, 28 + 2⁻¹⁹],
  c = −σ_tip), via ζ = 1 on [16.25, 57].
- F6 `Rforc_split` (Rforc = non-ε part + `RepsF α`), `I_int_eq` (closed form). F7 `Uprof_abs_le`.

## Link lemmas: owed (the Lean object does not exist yet)

1. **True coefficient ≤ literal** for every F2 ramp / F4 outer entry: the (D1) class coefficients (jets of `A_i` × table
   rationals, Leibniz/IBP weights, folds by sup|z₀|, sup|z₁|; `ramp_rep.level_terms`, `outer_L2.level_classes`) are not
   Lean objects (units U3/U7/U9 not written). Statement to prove, per field: the class weight `F` satisfies
   `F y ≤ prof DR l (tOfR y)·epsOmY y` (+ extra for q-tables), via `prof_major` with `|c_true| ≤ c_lit` derived from
   `NumFab` + `SA/Consts` literals + d9 `log 2`. Then `rampTab_link` etc. deliver `htab`.
2. q-tables' extra: `Ĝ_jk·εωS²` and `Y_C·εω|ρ_R|/2` — the Lean `Ĝ`, `Y_C` nodes (derived tree) do not exist; the exported
   `Ghat`, `YC` literals are used as is.
3. `infl_tab`, `frm_tab`: `tab_of_field` applies directly (g = `|dS2/ln2 · 28/y|`, g = `εω`); their consumers (level-1 foot)
   are not in Lean.
4. F3 `Yz`: the level-1 `[250,350]` z₂² coefficient (`weights_t2.alloc`) is not a Lean object.
5. F4 `HF`, `sup_rho`, outer classes: consumers (outer annulus bounds, U9) not in Lean; `HF_eq`, `rhoO_eq`, `outerT3_ratio`
   give the cutoff reading.
6. F6: `F2_j ≤ (r₀′p^j√I_int + √Feps2_j)²` (Minkowski + non-ε bound `forcing_nonEps`) feeding `LevelBound.forcing_le`.
7. F7: the box inclusions U(α₁,60) ≤ 1/20 etc. (consumers of `Uprof_abs_le`).
8. Pinning: export stage + this generator in a later manifest stage.

## Final report

NUMD1 done (27 Nov): new SAD1/NumD1Basis, NumD1Comps, NumD1 (generated by tools/gen_numd1.py from d1_export.json b0851f5b; all 77
comps_sha256 re-checked; basis = chain lambdified) and NumD1Link (hand). 77 fields in 11 structures + NumD1, each = export function ≤ lit
with its cert tag; log 2, π, log(7/5) symbolic. All 4 compile rc=0 via lq.sh (sha 3a168d3e/03bb8f07/a3dc2e87/90fed6d5), light imports,
no sorry/axiom/native_decide/maxHeartbeats, 14 axiom guards, int_lint 0, int_plus_lint 0. numerics_table --strict --require-pin: 77 OK,
0 FAIL, 0 UNREADABLE, 77 UNPINNED (expected). fc_numd1: 296 PASS. Generator double run byte-identical.
Proved links: F1 on Lean's coefA..coefB3; basis = Cut.rem1/rem2/rem2′/rem3 (ramp, outer) with HasDerivAt; Young/T3 = (Σc|D|/S)²;
W2 = wW; every ramp field ⇒ the htab hypothesis of ConvRampStatementT (tab_of_field); prof_major; F5 ⇒ its sliver hypothesis at
c = −σ_tip; Rforc split, I_int closed form, |U| ≤ U(α₁). Owed (objects missing): true class coefficients ≤ literals (needs U3/U7/U9
coefficient lists from NumFab+Consts), Ĝ/Y_C nodes, F3 zone coefficient, outer/foot consumers, F2_j assembly, F7 box uses, pinning.
