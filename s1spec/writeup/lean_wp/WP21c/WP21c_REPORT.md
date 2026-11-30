# WP-21c report: the E_I lemma at level 2 (and the full E_I lemma)

Nov 26, 2026. Repo `C:\Users\micahw\agents\lean\CWFlow` (HEAD 40142fe). Everything is in 16 new files in
`CWFlow/Hairclip/EI2/` (3,702 lines, namespaces `CWFlow.Hairclip.EI2` and `CWFlow.Hairclip.EIMod.L2`). No existing file
was edited; nothing was committed. Log: `WP21c_LOG.md`. Fidelity table: `FIDELITY.md`. Snapshot: `snap/` + `SHA256SUMS`.
Compile logs: `logs/final_*.log` (final per-file pass in dependency order, source sha256 at start and end) and the
working logs `logs/raw_*`.

## Result

* **`EI2.ei_level2 : EIS.EI_level2_statement`** — proved, statement used exactly as written (RC1 + fixes), no hypothesis
  added. The only regularity used is `EIS.EIReg D B w`, as at level 0 (RC3 §6).
* **`EI2.ei_lemma : EIS.EI_statement`** (`⟨EIJoin.ei_level0, ei_level2⟩`).
* **`EI2.ei_hair : EIS.EI_hair_statement`** (the form WP-28 consumes; `Num.EI` at `eiC` with `eiArith_eiC`), via
  `EIJoin.ei_hair_of_level2`.
* The three generic statements of RC3 §6 / D-4 (`EI2/Statement.lean`, each with a `#print` of the statement):
  * `T1_level2_statement`, proved by `t1_level2`: one flux identity (`QT1`, the explicit `R/W` of RC3's `R_A + R_B`;
    `tools/d4_flux.py`, residual 0), flux contains `v … v‴` only, end conditions `v″ = v‴ = 0`; **no sixth derivative,
    no density** (D-4 form route). `K6.T1_level0_statement` is not applied to `v″`.
  * `T8_level2_identity_statement`, proved by `t8_level2_identity` (level-2 form of (I5)–(I7); `tools/t8_flux.py`).
  * `energyV2_identity_statement`, proved by `energyV2_identity` (WP-17 with `ζ = 1` plus one flux identity
    `R = W v″q₁ − W(v‴ − ψ′v″)q`); WP-19 should instantiate it for `U1Concl.V2_deriv`, `V2_cont` (RC3 F-7).

Axioms of all of these: `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`; 27 guards in EI2).

## Pieces (file → content)

| file | content |
|---|---|
| Statement, T1, EnergyV2 | the generic statements and their flux-identity proofs |
| Common | `pair_le_gen`, `pair_le_rho` (`L²` factor, no continuity), `ii_D2v_sq`, **`wl2_D2v_le`** (`‖D₂v‖_W ≤ 𝒟_V`), `pairD2_W`, `pairD2_rho` |
| HairT138 | `T₁` hair (`MU2`, `E1`, `E0`; `mu2Hair_eq`, `e1Hair_eq`, `a₁″`, `e₀′`, `e₀″` chains), `T₃` (`c̄`, `C₁`), `T₈` (`T2`, `Q2B`) |
| IRT246 | `T₂` IR (`CF0..3`), `T₄` IR (`R_Q`), `T₆` (`C_{0W}`) |
| ModL2, ModL2b | `T₇–T₁₂`: `FNWd`, `TC2·QUF`, `NAB`, `NP3/NH2/NP12`, `DQ0/DQ1/EA0`, `EA1·RWR`, Hardy `hd_EA1`; **`mod_level2`** |
| Coef9 | calculus of the zone-table coefficients: `Dtot F = Σ ∂ᵢF·rᵢ`, `dU1 F = ∂₅F` when `F` is differentiable; along the state `X′ = X^a + X^b·w″` off `B` |
| NlowD | `F ∈ C²` near the box; `D(d₀₀₀) = A₁w″ + E_{0c}`, `|E_{0c}| ≤ B₀|w| + B₁|w′|` by the MVT (`B0C`, `B1C`); **`hasDerivAt_NlowD`**: `N_low′` = the 12-monomial form (`ei:133`), checked by `ring` against the chain rule |
| T5Prim | `pair_le_sumE` / `pairD2_sumE` / `pairD2_rhoE` (sums of `L²` majorants, finite exceptional set), `abs_NlowD_core`, **(I8)** |
| T5Z1L2, T5IRL2 | `T₅` on `Z₁` (`Σ_Z`) and on IR (`r_{Wρ}R₅`) |
| JoinL2, Level2 | `vtau_split`, integrability of the 8 level-2 pieces, zone bookkeeping, `I2_eq` (`ring`), `ei_level2`, `ei_lemma`, `ei_hair` |

## Remaining hypotheses (those of `EI_level2_statement`, unchanged; same list as level 0)

1. `NumEIW S C`, `NumEIT S D B C`: certified pointwise fields (all `@cert`, pinned). New level-2 consumers: `MU2`,
   `E1`, `E0`, `CF0..3`, `T2`, `Q2B`, `TC2`, `FNWd`, the `_a/_b` rows of all five `d`-coefficients (IR, ZA, ZB),
   `IR/ZA/ZB_B1`, `IR_B0`, `hd_B0`. The V-1 sliver is certified (`step3nl_v4c_sliver/`) but not yet pinned.
2. `EIArith C` (discharged at `eiC` by `eiArith_eiC` in `ei_hair`).
3. `σ_tip ∈ [−2.25, −2.249]` (profile numerics, WP-13).
4. `EIReg D B w` (U-1; the `(−1, 61)` bridge F-2 of RC3 is still open, not needed here).
5. `SupHyp w P`, 6. `EIBox`, 7. `BeBox`, 8. `ModBounds` — as level 0 (WP-20/22/23/24).

## Checks

* Final compile pass (`tools/final_compile.sh`, `lq.sh … 4000`, 1 thread): all 16 files rc=0, source sha256 unchanged
  between start and end of each run (`logs/final_*.log`).
* `int_lint`: 0 hits in 16 files. Token scan (`sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`,
  `admit`, `unsafe`): 0 hits. `import_closure`: all 16 LIGHT (2874–2938 MB), heavy = [] (`logs/import_closure.tsv`).
  The one new Mathlib import is `Mathlib.Analysis.Calculus.Deriv.Pi` (`hasDerivAt_update`).
* `numerics_table --strict --require-pin`: 413 OK, 0 FAIL, 0 unpinned; 19 UNREADABLE = the known legacy rows (none in
  EI2; EI2 has no `@cert` tags, every constant is an `EIC` field). Exit code 1 from the legacy rows, as before.
* `git status`: only the new directory `CWFlow/Hairclip/EI2/` (plus other agents' new dirs); no tracked file changed.
  A scratch file `EI2/ScratchFin.lean` (tactic test, `import Mathlib`) and its build outputs were deleted.

## Findings

* **No statement problem found.** `EI_level2_statement` is provable as written from `EIReg`; no hypothesis is vacuous
  or unused in a suspicious way. `BeBox` is used at level 2 through `sups_tier3` (`s_{g1}`, `s_Z`, `s_G`).
* **D-4 confirmed in Lean**: the level-2 Gårding step closes with `v ∈ Jet4`, `v″ = v‴ = 0` at the ends and `W v⁗²`
  integrable. Text consequence (RC3 T-1): the density paragraph of `ei:129` and item (c) of `ei:151` can be replaced
  by the flux identity; the identity `QT1` should join the sympy identity set.
* **The 12-monomial form of `N_low′` (`s1_identities.json`) is now kernel-checked** as the true derivative of `NlowAt`
  off `B`, with `X^a = Dtot X`, `X^b = ∂X/∂U₁` identified with the partial derivatives of the coefficient
  (`Dtot_eq_pd`). `D(d₀₀₀) = E_{1c}g′ + E_{0c}`, `E_{1c} = A₁`, and `|E_{0c}| ≤ B₀|w| + B₁|g|` by the MVT need the graph
  operator `F` to be `C²` in `(U₀, U₁)` near the box (true where `1 − kU₀ ≠ 0`).
* The `B₁` sign (`max(ZA_B1, ZB_B1) ≥ 0`, `IR_B1, IR_B0 ≥ 0`) is derived at a point of the zone outside `B` (the
  `B0/B1` fields hold only off `B`).
* (I8) is proved globally on `[10.25, 60]` (`v″ = 0` at both ends), then restricted to `Z₁`, as the text says.
* Level-2 pairing needed new primitives (`D₂v` is not continuous: `v⁗` jumps on `B`), and the `T₅` majorant holds
  only off `B` (`N_low′` is a junk `deriv` on `B`); both handled by finite exceptional sets.

## Not done / for review

* Independent review (RC) of the three new generic statements and of `vtau_split`, `hasDerivAt_NlowD`,
  `abs_E0c_le`, the majorant families `GZ`, `cIR`/`fIR`, and the fidelity table. (RC3 asked for statement review before
  proofs; the statements are as drafted in RC3 §6, the proofs followed directly.)
* Adding `EI2/All.lean` to a `Hairclip/All*.lean` and a `lake build`; commit (forbidden here).
* Effort: about 1.7 agent-h (plan 15–30 h), ~45 compiles.
