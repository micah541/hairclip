# WP-0 report: light prelude, MaxCDF, endgame core, glue (24 Nov 2026)

## Bottom line
- **Light part compiled, sorry-free, axiom-clean.** `Prelude.lean`, `MaxCDF.lean`, `EndgameCore.lean` in
  `CWFlow/Hairclip/`, each linted (`heavy=[]`, 2,874 MB, 4,131-4,133 modules) and compiled one at a time via
  `lq.sh … 4000` (rc=0, no messages in the final versions). 7 `#guard_msgs in #print axioms` checks pass with
  `[propext, Classical.choice, Quot.sound]`.
- **Glue written, not compiled** (heavy, for batch H1): `CWFlow/HairclipGlue/OfFlow.lean`, 112 lines. It contains the
  WP-0 acceptance check: `endgame_via_core` (the old `endgame` re-proved from the light core) and two `example`s, one
  with the 7dd55a8 statement written out, one `example : type_of% @CWFlow.Curve.endgame := @endgame_via_core`.
- Text scan: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`, `unsafe`, `opaque`, `admit`.
- Nothing committed; no existing file edited (git status: only new `CWFlow/Hairclip/`, `CWFlow/HairclipGlue/`).

## Files (snapshot `snap/SHA256SUMS`)
| file | lines | sha256 | compile log |
|---|---|---|---|
| Hairclip/Prelude.lean | 34 | 838ec45e… | raw/raw_Prelude_1.log (185 s) |
| Hairclip/MaxCDF.lean | 100 | ac8ae48f… | raw/raw_MaxCDF_1.log (20 s) |
| Hairclip/EndgameCore.lean | 435 | 264ec8aa… | raw/raw_EndgameCore_2.log (25 s) |
| HairclipGlue/OfFlow.lean | 112 | 33e27a9b… | not compiled (H1) |

## Contents
- **Prelude**: imports `CWFlow.Curve.{Energy, EndgameScale, EndgameTurn}` and Mathlib `ODE.{Gronwall, PicardLindelof,
  ExistUnique}`, `Calculus.{ImplicitContDiff, Taylor, TaylorIntegral, ParametricIntervalIntegral}`. Closure 2,874 MB
  (limit 3,000).
- **MaxCDF**: `MaxCDF Tmax γ` exactly as PLAN R4; `curv_bdd` (κ bounded on `[t₁,T]×ℝ` if `[t₁,T] ⊆ I`, for `IsCDF I γ`);
  `MaxCDF.isCDF_of_lt`, `MaxCDF.slice` (slice smooth, regular, 2π-periodic), `MaxCDF.curv_bdd`.
- **EndgameCore**: `EndgameConstsL`, `TrappedCoreL`, `TrappedL`, `EndgameConclusionL` (fields of the M1 structures with
  `lift (Φ t)` → `fun θ => γ (t, θ)`; `not_extendable` omitted because it quantifies over `IsFlow`);
  `endgame_core : MaxCDF Tmax γ → TrappedL … → ∃ T p⋆, EndgameConclusionL …` (port of Endgame.lean:175–430; IsFlow uses
  replaced by `MaxCDF.slice/crit/curv_bdd/cdf`); also `TrappedCoreL.trappedL_of_frameLaw`, `endgame_core_of_frameLaw`,
  `endgame_core_hairclip` (the paper's numbers: 2.1e-17, 0.33, 2.24).
- **Glue** (`CWFlow.HairclipGlue`): `maxCDF_of_isMaximalCDF` (cdf via `isCDF_of_forall_isFlow`, crit via
  `cdf_maximal_shift`), `constsL`, `trappedL_of_trapped` (field-by-field, by defeq), `endgame_via_core`
  (`not_extendable` from `IsMaximalCDF.maximal` + `T_eq`), the two acceptance `example`s, 3 axiom guards.

## Glue pre-check (light, not a substitute for H1)
The glue's body was compiled against a light mock: an `opaque IsFlow`, `sorry`'d copies of `isCDF_of_forall_isFlow`,
`cdf_maximal_shift`, `endgame` with verbatim statements, and Endgame.lean:37–146 structures verbatim
(`attempts/WP0GlueMock_1.lean`, `raw/raw_WP0GlueMock_1.log`). Only the expected errors: the two `#guard_msgs` showed
`sorryAx` (from the mock stubs). So the field-by-field defeq transfer (`lift (Φ t)` vs `fun θ => γ (t,θ)`, `constsL`)
and both acceptance `example`s elaborate. The mock and its olean were deleted.

## For the heavy batch H1 (PLAN §3)
`lq.sh CWFlow/HairclipGlue/OfFlow.lean 6500` (12,017 modules, 8,087 MB oleans; needs Endgame.olean of 7dd55a8 and the
three light Hairclip oleans above). Expected: rc=0, 3 guards pass. Remaining risk is only in the real heavy
environment (e.g. a name clash under `open CWFlow CWFlow.Curve`), not in the logic.

## Notes
- PLAN §1 sketch named the glue lemma `IsMaximalCDF.toMaxCDF`; in namespace `CWFlow.HairclipGlue` dot notation
  would not find it (it resolves in `CWFlow.Curve`), so plain names are used.
- Other agents' files seen in `CWFlow/Hairclip/` (Bootstrap*, Numerics, LemmaO/) were not touched.
- Owed (not WP-0): reviewer line-by-line check of `TrappedL`/`EndgameConclusionL` against M1 (the mock already checks
  mechanical equality with the M1 structures); H1 compile; nightly `lake build CWFlow.Hairclip.All` once an All file exists.
