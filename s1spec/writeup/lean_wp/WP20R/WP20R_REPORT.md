# WP20R report: WP-20 continuation, E0_nl units N2–N9

29 Nov 2026. Agent: Opus. Records in this directory: `LOG.md` (resumable, timestamped, successor plan at the end),
`tools/`, `logs/`, `pre/` (+ `SHA256SUMS`), `snap/` (+ `SHA256SUMS`). New Lean files only, in
`CWFlow/Hairclip/E02S/`; edited: `All.lean` (one import line, pre-copy kept). ModM/, U1P/, Cells/ not touched.
Nothing committed. Labels: [cert] exact (sympy/Fraction), [meas] measured. Nothing here says step 3 is closed.

## 0. The evenness question (task 0): no gap

`Step3.SlowData` (`Hairclip/DefsEnergy.lean:71–79`) has the fields `psi3_even : ∀ x, psi3 (−x) = psi3 x` and
`h2_even : ∀ x, h2 (−x) = h2 x` (global). `SlowData5` (U1/Defs.lean) and `SlowData6` (U1P/Misc.lean) extend it. So
`u₀ = αψ̂₃ + α²ĥ₂` is even, and with `EIReg.even` (`w′(0) = w‴(0) = 0`) `u₀ + w` has vanishing odd jets at the tip.
No `SymAbout`/`gsU_even` argument is needed. What certifies it for the real data: the construction (`c4fun.py`
defines ψ̂₃, ĥ₂ on `x ≥ 0` and reflects; `c4fun.py:1–6`); it is an obligation of whoever builds the `SlowData`
instance, not a new hypothesis. Used in `NlHair.u0_even`, `aJ_odd_zero`.

## 1. Proved (all rc=0; every guard `[propext, Classical.choice, Quot.sound]`)

| file | content |
|---|---|
| `NlJet` | N4 (jets): `tc_jet`: `−(H′/ρ)κ = TcC0 W₀ + TcC1 W₁ + TcC2 W₂` (structured `T_c^X` of `tc_weighted.py` (1) = the generated `E0TDefs` coefficients; `field_simp; ring` with `al`, `J` as free atoms; `TcC2` needs `J⁴ = (J²)²`) |
| `NlCurvJet` | N2 (jets): `fcurv_jet`: `GraphOp.Fcurv = −G′/al`, `G = κ′/J` |
| `NlCurvFun` | x-derivatives of `al, J, κ, κ′, G, Φ, Φ′, F, H` (`d_G`, `d_kap`, `d_F`, `d_H`) |
| `NlIBPCurv` | N3 (generic): **`ibp_curv`** `∫₀ᵇρX₀W₀F_curv(U) = ∫₀ᵇρ(TcC0 W₀ + TcC1 W₁ + TcC2 W₂)` via `ibp_two`; boundary terms from tip parity and `X = X′ = 0` at `b` |
| `NlLine`, `NlTaylor` | N6: line derivatives of `TcC_j` (explicit, linear in the direction); **`tco_eq`**, **`lineDeriv_TcXat`**, **`taylor_split`**: `T(a+h)[h] − T(a)[h] = R3 + Σacoef hh + tco(0)[h,h]` with `R3`, `acoef` exactly the `NumE0T` definitions |
| `NlLin` | N5a: `Q0_eq` (`tco(0)[h,h]` = explicit `Q0J`), flux `GflJ`, **`int_Q0`**: `∫ρQ0 = ∫ρXwL_curv w`; `Lop_split` |
| `NlDrift` | N5b: `drift_split`, `dquad_bound`, **`int_dlin`**: `∫ρXwD_lin = ∫ρ c_dr w²` (`cdrF`) |
| `NlHair` | N3 hair instance: `χ²` jets, `aJ`/`UJ`, `NlHyp`, `CurvPt`/`LinPt`/`DriftPt` instances, tip facts |
| `NlIdent` | **`nl_identity`**: `⟨χN(w), w̃⟩_ρ = ∫ρ(R3 + Σacoef wᵢwⱼ) + ∫ρ c_dr w² + ∫ρχ²wD_quad` on `[0, x_χ₁]` |
| `NlCub`, `NlCubData` | N7 generic: `cfGen_le` (½cfSum ≤ six-pair form), `int_qf_le` (Cauchy–Schwarz); seven regions (generated, `tools/gen_cubc.py`) |
| `NlCore` | N7: `reg_cub`, `alin_pt`, `palin_nonneg` (signs from the fields), `core_norm` (`w̃ = w` on the core) |
| `NlStrip` | N8: `strip_pt` (`c3s` + `mstrip`), `int_skf_le` (strip integrals) |
| `NlAsm1` | `chiw1_le` (`‖χw′‖ ≤ W1X`), **`dq_bound`** (`𝓗₂`), integrability |
| `NlAsm2` | **`core_bound`**: `∫₀^{x_χ₀}(F₁+F₂) ≤ cubE0 + alinE0 + C_dr|α|A²` |
| `NlAsm3` | **`strip_bound`**, **`E0_nl_of_IRW`**, **`E0_nl_hair`** |

**`E0_nl_hair`** is `E0_nl_statement` at the verifier's constants `(eiC, e02C)` (the form `E02_hair_statement`
consumes), with no extra hypothesis. **`E0_nl_of_IRW`** is `E0_nl_statement` for every `C` under one extra hypothesis
`0 ≤ C.IRW`. `E0_nl_statement` itself is not proved (next section). No statement was changed or weakened.

## 2. Finding: a sign gap in `E0_nl_statement` (generic `C`)

`NumE0T.strip` gives `∫_strip ρ²/W ≤ IRW²` but never `0 ≤ IRW`, and `E02Arith`/`E02Signs` have no `IRW` conjunct.
The bounds `∫_strip ρ|f| ≤ IRW‖f‖_W` (terms `IRW·S0s²(C201 V₁ + C210 V₀)` of `h8E0` and `(M01V₀ + M02V₁)IRW·S0s` of
`R0nlAdd`) need `0 ≤ IRW`; with `IRW < 0` the right side can drop below the pairing, so the generic statement is not
provable as written. Fix (one line, for the statement owner): add `0 ≤ C.IRW` to `E02Arith` (`e02Arith_hair` still
holds: `IRW = 2.127e-8`, checked exactly in `tools/precheck_wp20r.py`); then `E0_nl_of_IRW` closes `E0_nl_statement`
unchanged. All other table constants used as coefficients get their sign from their own fields (`ALIN_*`, `C_DR_CORE`,
`M_STRIP_*`, `CD0/1`, `RW`) or from `E02Signs`/`E02Arith` (`CF*`, `C3S*`, `XW_COEF`).

## 3. Checks [meas]

- Run Z (`tools/runZ.sh`, `logs/cc_Z.txt`): the 17 new files and `All.lean` compiled one at a time with
  `lq.sh … 4000`, `autoImplicit=false`, source hashes before/after each compile (`logs/sha_*_Z_{pre,post}.txt`).
  RESULT: all 18 rc=0, no error message, every source unchanged during its compile; `snap/` = the compiled files.
- Lints: `int_lint` 0 hits, `int_plus_lint` 0 hits (18 files; one `int_lint` hit in `NlIdent` fixed by parentheses,
  the parse was already the intended one). No `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats`,
  no `set_option`.
- `numerics_table --strict` on `E02S/`: 227/227 OK, rc=0.
- Exact pre-checks [cert]: `tools/precheck_e0nl.py` (WP20Q, rerun: ALL PASS), `tools/precheck_wp20r.py` (ALL PASS).
  Honest note: in this round the numeric nodes were pre-checked by WP20Q before the units and re-checked after; the
  new nodes (IRW sign, region nesting) were checked after the code that uses them.
- sympy [cert]: `tools/size_probe.py`, `size_probe2.py` (N4/N2 identities exact), `tools/lin_flux.py` (linear flux,
  residual 0, boundary values 0, `logs/lin_flux.log`). Python at nice 19, `ulimit -v 800000`.
- Size: 17 new files, about 3.1k lines.

## 4. Open

1. `E0_nl_statement` for generic `C`: the one-conjunct fix of §2 (statement owner's call).
2. `E2_nl`: not started; unit plan E1–E4 at the end of `LOG.md` (Cauchy–Schwarz + `drho`; `N = c w⁗ + N_low`;
   MVT for `d₀₀₀` with joint differentiability of `Fgr` in `(U₀, U₁)`; zone split tip/far-core/strip with the `ND`,
   `NF`, `SRW` tables). Est. 1.5–3k lines.
3. `E0_mod`, `E2_mod`: interface hypotheses (unit M).
4. Records: pin the new generators/logs (`tools/*.py`, `logs/lin_flux.log`) in a later stage (R-1); independent review
   of the N2–N9 files (statements of `nl_identity`, `E0_nl_of_IRW`, `E0_nl_hair` are printed in their files' guards).

## 5. Run Z result

`logs/cc_Z.txt`: NlJet, NlCurvJet, NlCurvFun, NlLine, NlIBPCurv, NlTaylor, NlLin, NlDrift, NlHair, NlIdent, NlCub,
NlCubData, NlCore, NlStrip, NlAsm1, NlAsm2, NlAsm3, All: rc=0, sources unchanged. Raw logs `logs/raw_*_Z.log`
(warnings only: unused simp arguments, unused variables). `snap/SHA256SUMS` covers the 18 Lean files and the tools.

## 6. Round 2 (coordinator-approved, 29 Nov)

**Statement fix (approved).** `E02Arith` (`Hyp.lean`) gains the last conjunct `0 ≤ C.IRW`. Reason: `NumE0T.strip` states
only `∫_strip ρ²/W ≤ IRW²`; the strip bounds `∫ρ|f| ≤ IRW‖f‖_W` in `h8E0`/`R0nlAdd` need the sign (certificate value
`2.127e-8`, a square root). Pre-copies `pre/Hyp.lean`, `pre/E2Comm.lean`, `pre/NlAsm3.lean`, `pre/All_round2.lean`;
diffs `logs/{Hyp,E2Comm,NlAsm3,All_round2}.diff`. `E2Comm.E02Arith.t12` re-indexed, new accessor `E02Arith.irw`.
`e02Arith_hair` re-proved unchanged (`norm_num`). Run Y (`logs/cc_Y.txt`): `Hyp` and its 22 E02S dependants rc=0,
sources unchanged. **ModM/* (8 modules, another agent) import `E02S.Hyp` and must be recompiled by their owner**; grep
shows no positional use of `E02Arith` there.

**Proved (all guards std):**
- **`E0_nl : E0_nl_statement`** (`NlAsm3`, from `E0_nl_of_IRW` and `hc.arith.irw`). E0_nl is closed in full generality.
- **`E2_nl : E2_nl_statement`** (`E2Nl3`):
  - E3 `E2D000`: `FV_diff` (joint differentiability of `Fgr` in `(U₀, U₁)`, `fun_prop`), `hasDerivAt_seg`, `d000_mvt`,
    `d000_bound` (`|d₀₀₀| ≤ K₀|w| + K₁|w′|`, `K` = sups of `A0C`, `A1C` on the segment);
  - E4 `E2Nl1` `nl_pt` (pointwise table form of `N`), `E2Nl2` `zone_le` (Cauchy–Schwarz per zone), `E2Nl3`: zones
    `[0,12]` (ND, `w2tip`), `[12, x_χ₀]` (NF, `supw2f`), strip (NF, `SRW`, `V₀…V₃`, `wstrip`), `drho` for `D_q`;
    table signs from the table fields themselves; `al > 0` on the segment from `NumE0T.drift`.
- Prechecks run **before** the units this round: `tools/precheck_wp20r.py` (before run Y), `tools/precheck_e2nl.py`
  (before E3; boxes and zones), `tools/precheck_e2comm.py` rerun (before E4; strip `W(30.25)` node). All PASS.
- Lints 0/0, no forbidden token, no `set_option`; `numerics_table --strict` E02S 227/227 OK.
- Run X (`logs/cc_X.txt`): NlAsm3, E2D000, E2Nl1, E2Nl2, E2Nl3, All rc=0, sources unchanged. Snapshot `snap/` (+ `SHA256SUMS`).

**Open:** `E0_mod`, `E2_mod` (unit M); recompilation of ModM/* by its owner; independent review of the N2–N9 and
E2 files; pinning the new tools/logs (R-1).
