# W1C report: flux unit, wave-1 part (FluxTraj, FluxPtHyp, FluxShellNum, k0/k2 statements)

## Result
I created four new files in `lean/CWFlow/Hairclip/Flux3/` and edited no existing file. All four compile with
`lq_hc.sh` (rc=0, no messages, `autoImplicit=false`). There are 7 `#guard_msgs` axiom guards, each
`[propext, Classical.choice, Quot.sound]`. No sorry, admit, axiom, native_decide or maxHeartbeats. Nothing is committed.
`numerics_table --strict --lean-dir lean/CWFlow/Hairclip/Flux3`: 44 OK, 0 FAIL, all pinned.

| File | Lines | Content |
|---|---|---|
| `Flux3/Defs.lean` | 53 | `psi2W`, `coefD2 i` (D₂v coefficients), `kap2`, the reduced level-0 pair coefficients `pc00 pc10 pc20 pc21` (= c_ab/W) |
| `Flux3/ShellNum.lean` (generated) | 253 | `FSL.*`: 44 literals with `@cert` tags pointing to `flux2_coef.json`. `mTb`. `structure FluxShellNum (S) (D) (B) : Prop`: table sups on `[57,60]` (`BoxF`, the shapes of `NumEIT.ZB_*`), `z1..z4`, `fa0..fa3`, `kap2`, `G00/G10/G20/G21` (over the `J`, `J′`, `C_eff` ranges), `X0lin`, `k2`, `c0p`, `∫_OR W ≤ ω_W²` |
| `Flux3/PtHyp.lean` | 150 | `FluxPtHyp`, `be_of_BeBox` (proved), `K0form`, `Dform`, `Xform`, `x3form`, `K0Arith`, `K2Arith`, `fsl_facts` (proved by norm_num), `k0_of_pt_statement`, `k2_of_pt_statement` |
| `Flux3/Traj.lean` | 239 | `FluxTraj` (DESIGN1 §4.1, verbatim fields); `fluxTraj_of_pt` (proved); four `_traj` lemmas (proved): `abs_k2_le_split_traj`, `phi2_win_le_traj`, `flux2_I3p_traj`, `trajHyp_flux_fields_traj` |

I used the directory `Flux3/` rather than DESIGN1's `Flux2/FluxTraj.lean`, which DESIGN1 assigns to W4, to avoid a
file clash. `NumFlux2` appears in no hypothesis. `Flux2.Flux2` is imported only for `Flux2Standing`, `Flux2Arith` and
`phi2_continuousOn`.

## Statements (exact)
- `FluxPtHyp S D B FC α a b w` has these fields:
  - `box : EIBox S α w`;
  - `ab : |a| ≤ 1e-6 ∧ |b| ≤ 1e-6`;
  - `be : ∀ x ∈ Icc 57 60, |w′| ≤ 0.0153 ∧ |w″| ≤ 0.6/54.75`;
  - `nbar : NOR w l ≤ FC.Nlbar` for l ≤ 2;
  - `reg : EIReg D B w`.
  - It differs from the GATES §C draft in two places. `reg` is the `EIReg` class rather than `ContDiffOn 5` on `Icc`: `EIReg` is what the U-1 slice provides, and it is what the infrastructure that already exists uses (`hasDerivAt_cAt`, `abs_Nlow_le`, `hasDerivAt_NlowD`, …). `FC` and `B` are explicit parameters.
  - `be_of_BeBox` derives `be` from `BeBox eiC w`.
- `k0_of_pt_statement`: `FluxShellNum S D B → FluxPtHyp … → K0Arith FC → K0OR S D α a b w ≤ FC.K0bar`.
- `k2_of_pt_statement`: `… → K2Arith FC → |K2OR …| ≤ (FC.Dpt + (NOR w 4 + FC.a3*NOR w 3)) * (FC.Xpt + (FC.x3*NOR w 3 + FC.d110*FC.N2bar*s2OR w))`.
  - This is the right side of `FluxTraj.k2_le`, so `fluxTraj_of_pt` composes without any rewriting.
- `K0Arith` and `K2Arith` are the certificate's closed assembly (`flux2_assemble.py:62–71`, `flux2_coef.py:342–356`) on the `FSL` literals.
  - **Non-vacuity, exact rational, at the ConstsR literals (`tools/gen_shellnum.py`):** both hold. The rooms are: K0bar 1.69e-6, Dpt 6.4e-6, Xpt 3.3e-6, x3 2.2e-6, a3 1.6e-6, d110 8.9e-7.
  - A wave-2 one-liner `K0Arith flux2Consts_hairR ∧ K2Arith flux2Consts_hairR` by norm_num is still owed. It was not added, because ConstsR is wave 0's file and is still settling.
- **Deviation from the certificate, on the safe side:** `(a, b)` enters componentwise, so the `(E_A′, E_B′)` terms carry `2ā·EA1` instead of `ā·EA1`. That term is about 2e-69 inside K̄₀.

## Checks
- `tools/check_pairs.py` [sym]: `pc_ab·W` equals the `flux2_forms.pkl` level-0 reduced form (sha 83c2a91d…) for all four pairs (sympy `simplify(diff) = 0`).
  - **Note for F5:** the certificate's single integration by parts gives the (2,1) pair, not (1,1): ∫κ g g‴ = −∫κ′ g g″ − ∫κ g′g″, with κ = 4Wζζ′j. Both boundary terms vanish because ζ′(57) = 0 and ζ(60) = 0. F5 must use this form, since the Γ values are for it.
- **Fixed during the run:** `sup_c0p`. Its `up` double (2.656e-85) lay below the printed arb endpoint (2.66e-85), so numerics_table failed it. The literal is now the printed endpoint, 2.66e-85. It is numerically irrelevant.

## Not done (wave 2, DESIGN1 F5/F6)
I did not prove `k0_of_pt` or `k2_of_pt`; each is roughly 0.8–1.2k lines. The route for F5, and the pieces that already exist, are:
1. **Integrand identity.** `orRest = jK₄ + j′K₃ + k²K₂ + C_eff ζ′g + ζ(c₀′ + aE_A′ + bE_B′)w`, where `−commG = K₄ + k²K₂ + ccH·ζ′g` (K6 `commL1`), `j = 1 − cAt`, and `C_eff = ccH − (aQ_u + bC_u)`.
2. **Integration by parts** of the moved monomial, as in the note above.
   - Needs `hasDerivAt_cAt` (EI/L0Coef) and ζ′(57) = 0.
3. **Pair bounds.** `|pc_ab| ≤ Γ` from the G fields. The ranges come from:
   - `|J − 1| = |cAt| ≤ t_c ≤ cbar`;
   - `|J′| ≤ c_a + c_b s₁ ≤ c1bar` (`fsl_facts`);
   - `|aQ_u + bC_u| ≤ mTb`, from `t_kU` and `|cos θ| ≤ 1`.
   - Then weighted AM–GM with weights 3/4, 3/4, 1/2 gives `Σ kap0F l · N̄_l²`.
4. **K0^nl.** `abs_Nlow_le` (EI/L0Nlow), then Cauchy–Schwarz with `‖ζ²g′ + kap2·g‖_W ≤ N₁ + ϰ₂N₀` (ζ ≤ 1) and `‖w‖_W ≤ ½ω_W`.
5. **K0^w.** Cauchy–Schwarz.
6. **Integrability.** Measurable and bounded on `[57,60]`; `zj 4` is junk only at 57 and 60.

F6 is Cauchy–Schwarz `|K₂| ≤ ‖D₂v‖_W‖X₂‖_W`, using `coefD2` (fields `fa*`, with ζ ≤ 1 for g⁗), the rows of Table `F:tab:X` (`EI2/NlowD` `hasDerivAt_NlowD`, `abs_E0c_le`), `|g″| ≤ s2OR` (le_csSup), and `X0lin`.

**FluxShellNum fidelity (for the field-list review DESIGN1 asks for):**
- The certificate's ζ is S7((60−x)/3) alone. Lean's `zeta` also has a factor smooth7((x−10.25)/6), which equals 1 on `OR`.
- The certificate takes ψ′ = φ′ on `OR`; Lean has `blendW_of_ge`.
- q is enclosed by the step-1 balls.
- These identifications are recorded in the ShellNum header and still need review.

Records: `s1spec/writeup/lean_wp/TAKEOVER/W1C/` (`LOG.md`, `tools/check_pairs.py`, `tools/gen_shellnum.py`, `tools/gen_shellnum.json`, `SOURCES_SHA256.txt`).

## Round 2 (after Fable review R_W1BC): fixes S-1, S-2, P-2; F5 and F6 proved

**Result.** `k0_of_pt : k0_of_pt_statement` (flux lemma v2 (a)) and `k2_of_pt : k2_of_pt_statement` (flux lemma v2 (b)) are
proved in Lean, statements unchanged; `fluxTraj_of_ptHyp` gives `FluxTraj` from `FluxShellNum`, `K0Arith`, `K2Arith`,
`FluxPtHyp` at every time and the three window bounds (F3/F4, open). Final sequential compile of all 8 Flux3 files
rc=0 (unused-variable linter warnings only), 13 `#guard_msgs` std, no forbidden tokens, numerics_table 42 OK / 0 FAIL.
No existing file edited, no commit. Hashes: `SOURCES_SHA256.txt`.

| File | Lines | Content |
|---|---|---|
| `Flux3/K0Base.lean` | ~280 | OR-local regularity from `FluxShellNum` + `FluxPtHyp` only (no `NumEIT`): `Qc ≠ 0`, `1 − ku ≠ 0`, `|c|,|c^a|,|c^b|` bounds, `cAt` C¹ with `|c′| ≤ c₁`, `E_A′,E_B′` continuity and `|aE_A′+bE_B′| ≤ 2ā·EA1`, `|aQ_u+bC_u| ≤ mTb`, `N_low` regularity (`EIJoin.comp_reg`) |
| `Flux3/K0.lean` | ~525 | F5: identity `W v orRest = Q + W g ζ²E w + (κ g g″)′` (single IBP, (2,1) pair kept), boundary term 0 (`ζ′(57)=0`, `ζ(60)=0`), pair bounds + AM–GM (3/4,3/4,1/2), `w` term, `N_low` term (Cauchy–Schwarz, Minkowski) → `K0OR ≤ K0form ≤ K0bar` |
| `Flux3/K2.lean` | ~660 | F6: `|K2OR| ≤ ‖D₂v‖_W‖X₂‖_W`; `D₂v = ζg⁗ + Σ coefD2 i g^{(i)}` (Leibniz); `|X₂| ≤ Xrow` row by row of Table F:tab:X (`orRest` rows + `NlowD` 12 monomials via the pure-real `nlowD_abs_le`, `|E₀c| ≤ B₀|w| + B₁|g|`); integrability = a.e.-measurable + bounded off `B` |
| `Flux3/All.lean` | 35 | `fluxTraj_of_ptHyp` |

**Fixes.** S-1: literals are 17-digit decimals rounded up from the exact `up` double (also ≥ printed arb endpoint);
`gen_shellnum.py` (backup `gen_shellnum_pre_s1.py`). S-2: `cbar`, `c1bar` dropped; the `G`/`X0lin` ranges use
`|J−1| ≤ t_c` and `|J′| ≤ c1F := t_c_a + t_c_b s₁` (inside the certificate's ball `C1_OR`); `Xform` uses `1+t_c`, `c1F`;
non-vacuity at ConstsR re-checked exactly (same rooms). P-2: docstring on `FluxPtHyp.be` (first half unused by (a), (b)).

**Not done.** P-1 (`K0Arith flux2Consts_hairR ∧ K2Arith flux2Consts_hairR`): `WAVE0/LOG.md` does not declare
`Flux2/ConstsR.lean` final; true in exact rationals (`tools/gen_shellnum.json`), a one-line norm_num file once it is.
Nothing false was found.

## Round 3 (after Wave 0 final): P-1, window layer without A6, W(57) field

- **P-1** `Flux3/ArithR.lean`: `arith_hairR : K0Arith flux2Consts_hairR ∧ K2Arith flux2Consts_hairR` (norm_num, compiled).
- **`Flux3/Window.lean`** (compiled, guards std):
  - `FluxShellNumW` = `FluxShellNum` + `W57 : ∀ x ∈ OR, wW x ≤ FWL.W57` (review S-4; existing files untouched).
  - **Statement only (needs A6):** `FluxMData τ₁ τ' w` = `F:lem:data` (a), (b) at the `M` level: `M_l ≤ M̄_l` (`l ≤ 2`) at
    every time, `∫_I M₃² ≤ m₃c + m₃s T`, `∫_I M₄² ≤ m₄c + m₄s T`. This is what F3/F4 must produce from the shell chart,
    (BΦ) and the S(A) conversion; it also carries the `nbar` input.
  - **Proved (A6-free):** `nor_sq_le` (`N_l² ≤ W(57)M_l²`), `nor_le_of` (`nbar` from `M̄`), `win_N` (`win_N3`, `win_N4`
    from the `M` windows), `win_s2` (Agmon from `U1cConcl.agmon`, `2M₂M₃ ≤ M̄₂(1 + M₃²)`), and
    `fluxTraj_of_MData : FluxShellNumW → K0Arith → K2Arith → DataArith → (∀τ, FluxPtHyp0) → FluxMData → FluxWinReg → FluxTraj`.
    `fluxWinReg_of_U1c` gives `FluxWinReg` for the U-1 slice; `dataArith_hairR` proves `DataArith flux2Consts_hairR`
    (rooms 7.2e-7 to 8.1e-6 [exact]).
  - With `arith_hairR` and `dataArith_hairR`, the only open inputs of `FluxTraj` at `flux2Consts_hairR` are `FluxMData`
    (A6) and the trajectory facts `FluxPtHyp0` (boxes, from the bootstrap) and `FluxWinReg` (U-1 (c)).
- Records: `FWL` literals cite `flux_gate.json` (GATES output, not in `manifest_v39`; numerics_table "not pinned", as for
  `Flux2/ConstsR.lean`) and `flux2_coef.json` (`W57`, pinned). A pin stage for the GATES outputs is owed.
