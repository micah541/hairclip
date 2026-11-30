# REVIEW_UNITM_S1b (RM1b): unit M stage 1, fix round

29 Nov 2026. Fable, independent review. Read-only on the proof tree, Lean and `UNITM_S1b/`; files only in this
directory. No Lean compiled. Python only (nice 19, < 100 MB). Labels: [cert] exact-rational recheck of mine on the
certificate's own boxes; [read] read off code/logs; [run] run by me; [hand] my derivation, not machine-checked.
Nothing here says step 3 is closed.

Target: `UNITM_S1b/snap/` = live `CWFlow/Hairclip/ModM/` (20 files, byte-identical, SHA256SUMS verifies) [run].

## Verdict

**GO WITH FIXES. Nothing blocking.**

- **Stage 2 (`NlPair`): GO.** B-1 is fixed correctly.
- **M3 (E0/E2 hair): GO after F-1** (a statement-level item: the hair block statement and a replay gate; no proof of
  this round is affected).
- All six RM1 items (B-1, M-1..M-6) are fixed as asked. The three exports are now proved from `ModHyp` alone.
- The tight node `agC` is **true in exact arithmetic** (room 6.67e-17 absolute), see F-2.

## 1. The fixes

| item | result | basis |
|---|---|---|
| B-1 | correct. `∃ t, |t| ≤ offab ∧ ∀ y₁ y₂, …2t·y₁y₂…` is what the certificate gives: `ibp_run.py:45–46` sums `W·mag(κ_i)²` (→ `m_i`) and `W·mag(κ_a)·mag(κ_b)` (→ `offdiag_ab`), i.e. only `|T₀₁| ≤ off`; witness `t = T₀₁` (true cross term), diagonal by `T_ii ≤ m_i²` [read, hand]. Diff = exactly `Core:123–124`, `la_vec` (+`ht`), `la_bounds`, 10 `obtain`s; generators reproduce the snapshot (`out/run1,2`) [run]. No constant changed. | |
| M-1 | `numT : NumEIT S D B CE`; `hFn_of` uses `FN` (`|α| ≤ 2.5e-4`) [read] | |
| M-2 | `d1core` on `[16.25, x_χ₀]`; `nlBox_of` uses `e0box`, `jet16`, `d1core` [read] | |
| M-3 | two-zone `EBox` matches `fe_strip_k.py` and more: per box, exactly, `|k|(10⁻³|ψ̂₃| + 10⁻⁶|ĥ₂| + η) ≤ 1 − AGL` with `η = 1/100` on the 3125 core boxes and `1/50` on the 300 strip boxes [cert, `tools/ag_exact.py`] | F-2 |
| M-4 | `NumModFF` fixed-function fields + Lean derivation of the six G-e and three U-3 G-f field types | §3 |
| M-5 | hair statements written; `h2c` two-sided | F-1 |
| M-6 | `BmodM`, `cbarM`, `contSetM_modBound` (proved), `alphaBound_M` (2.5e-4) | §2 |
| F-T | regex `-?` only [diff]; 25/25 tests pass [run]; the new test fails on the old script [run]; `--strict` 148 OK | |

Availability of the new `ModHyp` fields to consumers [read]:
- `d1core`: `EIBox.Bc` (`[16.25, 60]`), `B1cBox.d1` (`wD1` form). `valid`: `EIBox.Bf`, `B1cBox.valid`.
- `ebox` core (`|w| ≤ 0.01` on `[0, x_χ₀]`, `x_χ₀ ≤ 31.25`): `JetBox16`/`B1cBox16.ir16` + `B1cBox.d2a` or `H8Box`; strip:
  `ValidityBox.strip`/`E0Box`. Note: `EIBox` alone and `E2_block`'s list (no `H8Box`) do **not** give the core part;
  the bootstrap (`B1cBox16`) and `E02_hair_statement` (has `H8Box`) do.
- `numT`: present on the `E_I` side and in `ModNum`; **not** in `E02_hair_statement` (has `NumEIW` only) → F-1.

## 2. Exports and new statements

- `modBounds_holds`, `modBoundsR2_holds`, `modFine_holds`: the statements are those of S1 (unchanged text) with the
  enlarged `ModHyp`; proofs take only the statement's hypotheses; guards std; rc=0 [read]. No hidden extras.
- Consumers: `EIS.ModBounds` exact type; `Cells.alpha_ode` as RM1; `ContSet.modBound` via `contSetM_modBound`;
  E0/E2 need M3 (F-1).

| statement | faithful | true | non-vacuous | note |
|---|---|---|---|---|
| `NlPairV` Gram clause (new) | yes | yes (`t = T₀₁`) | yes | = `ibp_run.py:46` |
| `EBox` (two zones) | yes | – | yes | [cert] |
| `CoreBoxes`, `BmodM`, `ModNum`, `cbarM` | yes | – | yes (bootstrap states) | `ModNum` duplicates the constant part of `ModHyp` |
| `contSetM_modBound_statement` | yes | proved | yes | bridge + regularity as hypotheses |
| `bridgeM_statement` | yes | yes [hand] | yes | sign below |
| `subM_statement` | yes | plausible [hand] | yes | not proved |
| `E0/E2_mod_hair_statement` | conclusion = `E02S` at `(e02C, eiC)` | **not checked** | yes | F-1 |
| `NumModFF` fields | yes | yes for the certificate's boxes | yes | §3 |

**Sign in `bridgeM`: correct.** `U1.mMod` row 2 is `−λ∂_ξc_j`, `Lift.frameField` has `ξ′ = −λ·Ab`, so
`AMod · 1 = b_frame`; `ModEq`/`wRHS1`/`MAt` take the graph parameter (`+b·B₁(u)`), `b_graph = −b_frame`
(`GraphOpStatement:28`, `BSMembers:32`). Same convention as `U1P/Join.lean:36` `(Aa, −Ab, Aβ)`. No junk-value problem:
`P ∈ 𝒪` gives (GS°), which contains `|k u| < 1` on `[−60, 60]` (`DefsChart:92`). `EIReg` of `w(P)` is a hypothesis
(to come from U-1).

## 3. `NumModFF`, `AGL`, `agC`/`agS`, the derived fields

- Fields against `lem_integrals.py` [read]: `e1`/`e2` = lines 90 (`u0a + q·u1a/AGM`, `c·u1a/AGM`; the script's
  `AMAX` is the double above `10⁻³`, safe side); `pq1`/`pc1` = `q2n`/`c2n` on non-strip boxes (`χ = 1`);
  `isq`/`isc` = `ISq`/`ISc`; `kap` = lines 101–104 and `comCoef0..3` (`E0TDefs:49–62`) term by term; `kapR` =
  `r2_strip_ibp.py` (`f = χg`, `f′ = χ′g + χg′`), `r2Coef = 2fχ″ − 4f′χ′ + 4φ′fχ′` [hand: same result].
- `Ge_fields_of_FF`, `Gf_fields_of_FF`: token-identical to `NumMod.EA0..EB2`, `SU0..SU2` after whitespace
  normalisation [run, `tools/field_types.py`]. Extra inputs: `ModArith` (signs), `SigmaTipBox`, `Continuous D.f3`
  (all in `ModHyp`).
- Literals: all 33 linked literals are ≥ raw + 1 ulp [run]. This matters: at `ctx.prec = 100`,
  `float(z.upper())` rounds to nearest, not up [run] (F-3).

## 4. Items

**F-1 (before the M3 proofs).** The hair statements do not plug into the existing assembly.
`E02S.E0_block_of_pieces`/`E2_block_of_pieces` take the generic `E0_mod_statement` (`∀ CE C`), and
`E02_hair_statement` has no `NumMod`, `NumModE0`, `NlPair`, `NumEIT`, `Continuous D.f3`. Owed:
(a) a hair block statement (`E02_hair` + these numeric hypotheses) with a hair assembly lemma (split, lin, comm,
`E0_nl_hair`, hair mod);
(b) `ModHyp` from the E02 hypothesis list (state fields are derivable: `valid ← EIBox.Bf`, `d1core ← EIBox.Bc`,
`ebox ← JetBox16 + H8Box + E0Box`; needs `H8Box`, so E2 only in the combined form);
(c) the consumer `Cells/E02SLink` picks up the new hypotheses;
(d) a replay gate of the E0-lemma arithmetic (parts of `N(α)`, `Π₃`, `MODA − C_DR_CORE`) at the Lean-shaped pieces
before proving. I did not check that the two hair statements are true.
`EIBox` in the hair statements is redundant next to `ModHyp` (harmless).

**F-2 (`agC`, record).** Exact recheck on the certificate's boxes, arb upper ends converted exactly to rationals,
decimals exact: core need `0.016944208907398938…`, `1 − AGL = 0.016944208907399005…`, **room 6.670e-17** (0.6 ulp
of 1), maximum at `x ≈ 0.005`; strip need `7.13e-20`. The script's float chain reproduces `ag_min` bit for bit. The
precheck's 6.59e-17 used float products (`fe_strip_k.json`), so it was not exact, but its conclusion holds. Safe, but
only by how three float roundings fell: the chain computes `ag_min` without outward rounding. `AGL` must not be
changed (it is the divisor in every integral of the certificate). Owed: this check as a recorded certified addendum
(`tools/ag_exact.py` can serve), together with M-3, in the pin stage; then `@cert` tags on `agC`, `agS`.

**F-3 (record).** `lem_integrals.py` and `r2_strip_ibp.py` export `float(z.upper())` at 100-bit precision: rounded
to nearest, up to half an ulp low. The Lean literals are 1 ulp outward, so no field is affected. One erratum line
for the chain records.

**F-4 (open list, additions).** The report's list is right but misses: F-1(a)–(d); `ModHyp`/`CoreBoxes` from the
bootstrap member `B1cBox16` (incl. `wD1` → `deriv`); the `ContSet` instance for `BmodM` (analogue of
`U1P.contSet_BmodIZ`: slab lemma + closedness of the box clauses); discharge of `f3c1` (SlowData) and of `EIReg` on
`𝔅`; switching `ModHyp` from `NumMod` to G-a..c + `NumModFF` after R-2; removal of the false schema
`Bridges.contSet_modBound_statement` before a commit; aggregator in an `All*.lean`, `lake build`, commit.

**F-5 (R-2 plan): sound.** One integration by parts of the `4χ′w‴` term against `ρf_j`; boundary terms vanish
(`χ′ = 0` at both strip ends); needs `f_j ∈ C¹` (`f3c1` for `j = 3`) and `w ∈ C⁴`; `κ_{j,0}, κ_{j,1}` unchanged,
`κ′_{j,3} = 0`. `kapR` is exactly the script's integrand.

## 5. Hygiene

| check | result |
|---|---|
| snapshot = live (20 files), SHA256SUMS | pass |
| unchanged files (Arith, Const, Chain, HDefs, Iv, Solve) = S1 snapshot | pass |
| `int_lint`, `int_plus_lint` | 0 hits / 20 files |
| forbidden tokens | none |
| guards | 71, all `[propext, Classical.choice, Quot.sound]`; cover the new main theorems |
| compile logs | final pass rc=0 for the 14 changed/new files; warnings only (unused section vars, one unused name) |
| oleans | all newer than sources, in dependency order |
| LOG times | consistent with file times (RM1 R-4 fixed) |
| `numerics_table` | diff = regex only; 25/25; `--strict` 148 OK / 0 FAIL (144 files unpinned, known) |

## 6. Tools (this directory)

- `tools/ag_exact.py` → `out/ag_exact.json` (exact `agC`/`agS`; 3 s)
- `tools/field_types.py` (stdout)

Not checked: the Lean proofs line by line (compiled by the author); truth of the two hair statements; the hulls and
box cover behind `lem_integrals.py` (as in every certificate of the chain).
