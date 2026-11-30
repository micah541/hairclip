# UNITM_S1b: unit M stage 1, fix round after REVIEW_UNITM_S1

29 Nov 2026, Opus. Lean: `CWFlow/Hairclip/ModM/` (edited: Core, Statement, E0Facts, Pieces/Exports/Bridges (doc only),
All; regenerated: Assemble, Final; new: FromHyp, E02Hair, ContSetM, FFields, FFDerive). Pre-copies `pre/` (+SHA256SUMS),
generators `tools/` (originals `tools_pre/`), snapshot `snap/` (+SHA256SUMS), logs `logs/`, real times in `LOG.md`.
All compiles `lq.sh … 4000`, one at a time, autoImplicit false, final pass `logs/compile_final.log`. No sorry/axiom/
native_decide/implemented_by/maxHeartbeats/set_option, no lake, no commit. E02S/, U1P/, Cells/ untouched.
Nothing here says step 3 is closed.

## Fixed

| item | what | where |
|---|---|---|
| **B-1** | `NlPairV` Gram clause → `∃ t, |t| ≤ offab ∧ ∀ y₁ y₂, (y₁λ₀+y₂λ₁)² ≤ (m_a²y₁² + 2t·y₁y₂ + m_b²y₂²)(αA)²`. **Weakening, recorded**: the old clause (t = off) claimed more than the certificate (which bounds only `|T₀₁|`). `la_vec` uses `quad2_le` with `q := t`, `la_bounds` any `t`. No constant changes. | Core:122; generators `gen_assemble.py` (Assemble:224 and the two `obtain`s), `gen_final.py`/`gen_final_ab.py` (Final:62 and 8 `obtain`s); regenerated, double run byte-identical |
| **M-1** | `ModHyp.numT : NumEIT S D B CE` (field `FN`) | Statement |
| **M-2** | `ModHyp.d1core : ∀ x ∈ [16.25, x_χ₀], |w′ x| ≤ 0.02` | Statement |
| **M-3** | `EBox` two zones: `|α| ≤ 1e-3 ∧ |w| ≤ 0.01 on [0, x_χ₀] ∧ |w| ≤ 0.02 on [x_χ₀, x_χ₁]`; certificate = `lem_integrals.py` (core) + reviewer's `R_UNITM_S1/tools/fe_strip_k.py` (strip). **Owed**: that check as a recorded certified addendum or in pin stage R-7 (Micah's OK). Not created. | Statement |
| **M-5** | `NumModE0.h2c` two-sided (`|⟨χĥ₂, f₃⟩| ≤ h2chi`) | E0Facts |
| **F-T** | `numerics_table.py` def-literal regex `-?` upstream (backup `numerics_table_pre_signed.py`, `test_numerics_table_pre_signed.py`); new test `SignedDefLiterals` (dir=down / dir=up negative literals + two wrong-side FAILs; fails on the old script); 25/25 tests OK; `--strict` on ModM: 148 OK, 0 FAIL (was 14 FAIL) | lean_plan/tools |
| R-4 | `Pieces.lean:13` `lin3_of` reference fixed (now in FromHyp); `E0Facts` rc=0 log (`logs/final_E0Facts.log`); doc pointers in Exports, Bridges (`contSet_modBound_statement` marked superseded, kept unused), Statement header | |

## Proved (guards std `[propext, Classical.choice, Quot.sound]`)

* **FromHyp.lean (M-1/M-2):** the three exports **from `ModHyp` directly**: `modBounds_holds : modBounds_statement`,
  `modBoundsR2_holds`, `modFine_holds`. New links: `ipRho_pMod` (linearity of the `χM` pairing; `A₁(u), B₁(u)`
  continuity via `cont_MAt` at (1,0,0), (0,1,0)), `sys_of` (`MPieces.sys0..2` from `split_generic` + `ModEq`),
  `lin3_of` (G-c + Cauchy–Schwarz with the `L²(ρ)` `u₃`), `forc_of`, `mbox_of` (from `ValidityBox`), `stripSup_of`
  (`S_r = min(P.·, 0.02)`, `S₃ = P.supv2`; `vOf w = w′` on [16.25, 57]; interior `derivWithin`/`iteratedDerivWithin`
  forms of `ValidityBox.strip`), `nlBox_of`, `pieces_of_hyp`. For R2 the strip bound `S₃` comes from compactness.
* **ContSetM.lean (M-6):** `contSetM_modBound Bbar : contSetM_modBound_statement Bbar` — `ContSet.modBound` on unit M's
  `𝔅` with explicit `c̄ = cbarM B̄` (closure form at |α| ≤ 2.5e-4, A, W₁ ≤ 1e-3, B ≤ B̄; `B ≤ B̄` from `Λ ≤ Λ̄ ≤ ε_E B̄²`),
  **given the bridge (`ModEq` at `AMod`, `b_graph = −b_frame`) and the regularity on `𝔅` as hypotheses** (no U-1 glue
  used); `alphaBound_M` (`α_max = 2.5e-4`, F-U).
* **FFields.lean / FFDerive.lean (M-4, M1b):** `NumModFF` = G-e/G-f as **fixed-function integral fields** (+ `agC`,
  `agS` α_g fields, `AGL` = exact double of `ag_min`, R-2 field `kapR` + regularity field `f3c1 : f₃ ∈ C¹` near the
  strip). Derived: `row_core` (generic Cauchy–Schwarz/core/strip row bound), `EA_of_FF`, `EB_of_FF`,
  **`Ge_fields_of_FF`** (exactly the six `NumMod.EA*/EB*` field types), `pComm_eq4` (C⁴ version of
  `E2Comm.pComm_eq`), **`SU_of_FF`, `Gf_fields_of_FF`** (exactly the three `NumMod.SU*` types). The `Pq0, Pc0, ISqk,
  ISck` terms are unused nonnegative extras on this route.

Exact-rational precheck before the numeric proofs: `tools/precheck_ff.py` → `out/precheck_ff.json`, 48 nodes, all OK
(AGL exact; agC room 6.5e-17 absolute [the script's kpsi/kmax are float glue: recheck in the pin stage]; agS huge;
every e/Pq/Pc/IS/κ/κ′ literal ≥ its certificate; Pq1², Pc1² ≥ cert²). ContSetM uses no numeric node (monotonicity only).

## Statements needing review (#print in `logs/final_ContSetM.log`, `logs/final_E02Hair.log`)

1. `NlPairV` (B-1 form) — Core:116.
2. `ModHyp` new fields `numT`, `d1core`; two-zone `EBox` (the NumMod G-e fields now quantify over the larger box).
3. ContSetM: `BmodM` (= 𝔅_mod ∩ {t∈I, λ>0} ∩ {c_j=0} ∩ `CoreBoxes`), `CoreBoxes` (E0Box ⇒ |α| ≤ 2.5e-4, JetBox16,
   d1core, EBox), `ModNum`, `cbarM`, `bridgeM_statement` (sign convention `ModEq … a (−b_frame) β`: please check),
   `subM_statement`, `contSetM_modBound_statement`.
4. E02Hair: `E0_mod_hair_statement`, `E2_mod_hair_statement` (under `ModHyp + NumModE0 + SupHyp + EIBox`; RHS
   `rhsE0mod/rhsE2mod e02C eiC`). Proof route (in the file doc): `Assemble.xsys` + pieces, not `modFine`.
5. `NumModFF` fields (fixed-function forms vs `lem_integrals.py`, `r2_strip_ibp.py`), `AGL`, `agC/agS`.

## Open

* **Not proved:** `bridgeM_statement` (needs U-1 `w_eq` at fixed P, U1P), `subM_statement` (same identity as
  `m = −(G+E)` row-scaled, plus `‖HEᵀ‖_d ≤ ν < 1` (proved) and GS° on 𝔅), closedness of the `CoreBoxes` clauses on
  slabs (GS-4 limit argument), the E0/E2 hair statements (M3), `NlPair` (stage 2).
* **R-2 strip derivation** from `NumModFF.kapR` + `f3c1` (one IBP) not done; so `ModHyp` still carries `NumMod`
  (pairing-level `SR*` fields). Once done, `ModHyp` can take G-a..G-c + `NumModFF` (the G-e and U-3 G-f fields are
  already derived).
* **M-3 recorded check owed** (fe_strip_k as certified addendum / pin stage, Micah's OK); R-1 G-b export; pin stage R-7
  (144 certificate files unpinned per numerics_table).
* **Chain errata to record** (no coded constant changes; Lean proves the corrected forms):
  - F-C1 `step3nl_v4c/agent_mod/ibp/ibp_final.py:63` (sha aab5921e…): `dlead = (n3+AL·n4)·SREF·tauA0·fac` omits the
    strip × `tauA1·|α|A` feedback; correct factor `tauA0 + tauA1·α_max`; costs 1.04e-2 of the BETA0_dlead room
    (1.98e-2 → 9.4e-3).
  - F-C2 `ibp_final.py:57`: `sQ = (n0·AL + n1·WMAX + n2·AL·AMAX)·fac·tauQ` omits the strip parts `n3·SREF + n4·AL·SREF`
    (compare `gam`, :64); effect < 1e-6, QB room unchanged (9.03e-3).
* Stray `ArithTest.olean` in the build dir left untouched (not mine to delete without need).
