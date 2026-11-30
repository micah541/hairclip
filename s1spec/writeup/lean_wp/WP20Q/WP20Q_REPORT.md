# WP20Q report: WP-20 continuation (E02SLink fix, level-2 Gårding, E0_nl start)

28–29 Nov 2026. Agent: Opus. Records in this directory: `LOG.md` (resumable, with the successor plan at the end),
`pre/` (pre-copies + `SHA256SUMS`), `diffs/`, `logs/`, `tools/`, `snap/` (+ `SHA256SUMS`). Nothing was committed. ModM/
and U1P/ were not touched. Labels: [meas] measured, [cert] exact rational or sympy-exact, [est] estimate. Nothing here
says step 3 is closed.

## 1. Fixed

- **`Cells/E02SLink.lean`** (pre-copy `pre/E02SLink.lean`, diff `diffs/E02SLink.diff`).
  - `LAMTabs_eq` was false (`rfl` against the old 16-digit literal). It is restated with the exact certificate double
    `0.256153222457746299056680072681047022342681884765625`, proved by `E02S.LAMTabs_eq_exact`. The old statement
    could not be kept, because it is false; the new one states the exact value.
  - `neg_LAMTabs_le` keeps its statement and is now `E02S.neg_LAMTabs_le_lamtAbs`.
  - `lamtRes_near_LAMTabs` keeps its statement (`≤ 1e-18`); proof: `rw [E02S.lamtRes_eq_neg_LAMTabs]; norm_num`.
  - Added an axiom guard for `neg_LAMTabs_le`, and the file now imports `E02S.LamtLink`.
  - It compiles with rc=0. No module imports it (grep), so nothing else needed recompiling.

## 2. Proved (rc=0; every guard shows `[propext, Classical.choice, Quot.sound]`)

**`E02S/Gard2.lean`** (new, about 410 lines). Route **(b)**, the half line, is the cheaper one.
- The EI2 flux `W·QT1` vanishes at `x = 0` from point facts alone, with `v′(0) = v‴(0) = 0` by evenness:
  - `φ′(0) = 0`;
  - `φ‴(0) = 0`, because `φ″` is even;
  - `a₁(0) = 0` and `a₀′(0) = 0`, from `m(0) = 0` (`k` even, `Shrinker.k_neg`) and `q(0) = 0` (`sym` plus `tip_tangent`).
- At `x_χ₁`, `v″ = v‴ = 0` because `v = 0` to the right and `v` is `C³`.
- No parity lemmas on an interval and no symmetric extension are needed.
- Theorems:
  - generic: `T1L2_identity_flux` and `t1_level2_flux` (copies of the EI2 proofs with the hypothesis "boundary flux = 0");
  - coefficients of `L`: `a1R`, `a0R` and their derivatives, with `C1J` lemmas;
  - `mu2R_eq` and `e1R_eq` (the `Gard.lean` coefficients, by `ring`);
  - `rho_wJet4`, `specClass_jet4`;
  - point facts: `m_zero`, `q_zero`, `P3_zero`;
  - general lemmas: `iteratedDeriv_odd_zero`, `iteratedDeriv_zero_of_zero_right`.
- **`garding2 : garding2_statement`**, with the statement unchanged.
- **`E2_lin : E2_lin_statement`**, `:= E2_lin_of_garding2 garding2`.

**`E02S/NlIBP.lean`** (new). This is E0_nl unit N1: `ibp_two`, the generic double integration by parts
`∫F·G₁ = ∫H₁·κ`, valid when the boundary products vanish.

`E02S/All.lean` (pre-copy kept) now imports `Gard2` and `NlIBP`.

## 3. E0_nl: pre-checks and route (no node failed)

- `tools/precheck_e0nl.py` (exact `Fraction`s) checks every box and domain node that E0_nl consumes: the `cf`, `c3s`,
  `drift`, `cdr` and `mstrip` boxes and `α` levels, coverage of the regions and the region sups. **ALL PASS** [cert].
- `tools/route_check.py` (sympy, exact). Lean `GraphOp.Fcore`, parsed from `GraphOpDefs.lean`, is identical to
  `−al⁻¹(κ_x/J)_x` (residual 0) [cert]. The tip facts `κ_x = 0` and `Φ_x = 0` also hold [cert]. So the curvature part
  of E0_nl needs only two integrations by parts (`ibp_two`) plus a pointwise identity for `T_c^X`, not one giant flux.

## 4. Checks [meas]

- Run Z compiled NlIBP, Gard2, All and E02SLink one at a time with `lq.sh … 4000` and `autoImplicit=false`: rc=0, no
  messages, and the sources did not change during the run (`logs/raw_*_Z.log`, `logs/sha_*_Z.txt`).
- `int_lint` and `int_plus_lint` found 0 hits. There is no `sorry`, `axiom`, `native_decide`, `implemented_by` or
  `maxHeartbeats`.
- `numerics_table --strict`: E02S 227/227 OK and Cells 101/101 OK, both rc=0.
- The whole-tree run fails (rc=1) only on 21 rows of `ModM/Const.lean`, which another agent is still editing; WP20Q did
  not touch them (`logs/numerics_table_all.txt`).
- Python ran at nice 19 with `ulimit -v 800000` for the sympy run.

## 5. Open

1. **`E0_nl`.** Only N1 is done, plus the pre-check and the route check. The next units are N2–N9, in `LOG.md`
   ("PLAN for successor"):
   - N2: the functional `F_curv` from `graphGeom`;
   - N3: the hair-clip integration by parts and its boundary terms;
   - N4: the pointwise `T_c^X` identity, with a sympy generator;
   - N5: the linear and drift parts;
   - N6: the Taylor/chain-rule step to `R3 + acoef`;
   - N7: the core region bounds;
   - N8: the strip;
   - N9: assembly.
   - Estimate: 2.5–5k lines [est].
2. **`E2_nl`.** Not started; it comes after E0_nl.
3. **`E0_mod`, `E2_mod`.** These stay interface hypotheses until unit M exists.
4. **N3 needs `u₀ + w` to be even near the tip**, which means evenness of `D.psi3` and `D.h2` (`SlowData`) plus `E02Tip`.
   I did not check whether `SlowData` already carries this.
5. Records:
   - Pin `tools/route_check.py`, `tools/precheck_e0nl.py` and their logs in a later stage (R-1).
   - Not done: an independent review of `Gard2.lean`. The statement is unchanged; the reviewer should check that
     `hRa` really is the EI2 flux at 0.
