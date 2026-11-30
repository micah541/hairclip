# WP20P report: WP-20 fix-and-proof round (E0/E2 inner energy blocks)

28–29 Nov 2026. Agent: Opus. Records in this directory. Lean files: `CWFlow/Hairclip/E02S/` (uncommitted; pre-copies of
the 17 files as received in `pre/`, = `WP20S2/snap`; unified diffs of the 7 edited files in `diffs/`). No file outside
`E02S/` was edited in the Lean tree; `Cells/`, `U1P/` and committed files untouched. Outside Lean:
`writeup/lean_plan/tools/numerics_table.py` (backup `numerics_table_pre_exact.py`) and its test file (backup
`test_numerics_table_pre_exact.py`). Nothing committed. Labels: [meas] measured, [cert] exact-rational / sympy-exact,
[hand]. Nothing here says step 3 is closed.

## 1. Fixes (review R_WP20S2)

| item | what was done | files |
|---|---|---|
| **F-1** | `NumE0T.drift` on `Icc 0 S.xChi1`, `NumGard.gard` on `Icc 0 S.xChi1`, `NumE02T.far` on `Icc 12 S.xChi1` (were `34.25`). Recorded as *claim made to match the certificate* (scripts loop `σ < 32`) | `NumE0T.lean`, `Gard.lean`, `Hyp.lean` |
| **F-2(a)** | `NumEIW S CE` added to `E0_comm_statement`, `E0_block_statement`; `NumEIW S eiC` to `E02_hair_statement` (the only statements using `CE.PHX`, via `stripE0`). `E0_block_of_pieces` passes it | `Statement.lean`, `ProofsA.lean` |
| **F-2(b)** | **Chosen: sign conjuncts in `E02Arith`** (new `def E02Signs C`: 140 `0 ≤ CFr_abc` + 9 `0 ≤ C3S_abc`, generated), not specialisation to `(eiC, e02C)`. Reason: the eight piece statements stay generic over `CE, C`, which is strictly stronger; for the hair instance the added hypothesis is a theorem (`e02Arith_hair`, `norm_num`). Also added (same reasoning, needed by the `D_q` factor for generic `C`): `2.2 ≤ C.t22 ∧ 1.2 ≤ C.t12` (the `drho` hypotheses; literals are 2.2, 1.2) | `Hyp.lean`, `ProofsA.lean` |
| **F-3/X-1** | `LAMTabs := 0.256153222457746299056680072681047022342681884765625` (exact double `576805778605229·2⁻⁵¹`); tag `lit=` updated. New `E02S/LamtLink.lean`: `LAMTabs_eq_exact`, **`lamtRes_eq_neg_LAMTabs : (lamtRes : ℝ) = −e02C.LAMTabs`** (exact), `neg_LAMTabs_le_lamtAbs` | `Const.lean`, `LamtLink.lean` |
| **numerics_table** | new `exact_value()`: `dir=exact` rows compare the literal with the exact rational of the certificate double (JSON number, or a regex match inside a `.json` file); numeric strings (env inputs) and non-JSON text stay exact decimals. 4 new tests (24/24 pass). On the old `LAMTabs` literal it now reports FAIL (the F-3 defect); on the new literal OK. Diagnostic: LAMTabs was the only regex-on-JSON row in the tree, so up/down rows are unaffected | `lean_plan/tools/numerics_table.py` |

**Breakage to flag (not fixed, off limits):** `Cells/E02SLink.lean:21` proves `LAMTabs_eq : e02C.LAMTabs =
0.2561532224577463 := rfl`; this no longer holds. Its two theorems (`neg_LAMTabs_le`, `lamtRes_near_LAMTabs`) follow
from `E02S.lamtRes_eq_neg_LAMTabs` / `neg_LAMTabs_le_lamtAbs`. The owner must update that file before the next build of
anything importing it.

## 2. Proved (all compile, guards show `[propext, Classical.choice, Quot.sound]` only)

| theorem | file | route |
|---|---|---|
| **`E0_split : E0_split_statement`**, **`E2_split : E2_split_statement`** | `Split.lean` (310 lines) | predicate `GA b f` (a.e.-strongly measurable + a.e. bounded on `(0,b]`, closed under `+ − ×`); continuous functions and the `BM` functions (`w̃⁗`, `φ″`) are `GA`; `χM`, `χΦ_F`, `χN(w)` continuous on `[0, x_χ₁]` since `1 − k(u₀+w), 1 − ku₀ ≥ AG_MIN > 0` (`drift` + `E0Box`), via `EIJoin.GP_contDiffAt`, `GN_contDiffAt` and `NAt_eq`; then `ring` pointwise + linearity |
| **`E2_comm : E2_comm_statement`** | `E2Comm.lean` | Leibniz (`pComm_eq`: `[L,χ]w = −Σ coefⱼw^{(j)}` off `{x_χ₀,x_χ₁}`), `pComm = 0` left of the strip, Cauchy–Schwarz per term, `ρ coef² ≤ DS²W` from the field, `w^{(j)} = v^{(j−1)}` near the strip, `W ≤ W(30.25)` on the strip (ψ increasing), `drho` for `‖D_ρw̃‖ ≤ D_q` |
| **`E0_comm : E0_comm_statement`** | `E0CommDefs.lean` (generated), `E0Comm.lean` | divergence identity `(Σ coefⱼfⱼ)c₀f₀ = A f₀² + B f₁² + Dw(G)` with explicit flux `G` (12 monomials; sympy `tools/e0comm_flux.py`, Lean `e0comm_identity` by `ring`, `hasDerivAt_e0G` by a generated product-rule term); FTC on the strip, `G = 0` at both ends (`chi_jet_zero_left` new, `chi_jet_zero_right`); `ρB ≤ SB·W`, Hardy from 16.25 (`Toolkit.abs_le_hardy`) with `IA`, `SA`; `w(16.25)² ≤ K_ρ(16.25)(Φ_X A² + 2AW₁)` (`EI.rho_sob` with `NumEIW S CE`) |
| `lamtRes_eq_neg_LAMTabs`, `neg_LAMTabs_le_lamtAbs` | `LamtLink.lean` | `norm_num` |

With `E0_block_of_pieces` / `E2_block_of_pieces` (S2): the E0 block now needs only `E0_nl` and `E0_mod`; the E2 block
needs `garding2` (for `E2_lin`), `E2_nl` and `E2_mod`.

## 3. Pre-checks (exact)

- `tools/precheck_e2comm.py` (`logs/precheck_e2comm.log`): `t22 = 2.2`, `t12 = 1.2`; strip `x_χ₀ ∈ [31.249, 31.25]`
  (> 30.25, > 16.25), `x_χ₁ ≤ 34.25 < 57`; `3(1+30.25²)⁻² ≤ 6(1+31.25²)⁻²` (ratio 0.5694). ALL PASS [cert].
- `tools/e0comm_flux.py` (`logs/e0comm_flux.log`): residual = `A f₀² + B f₁²` exactly with `A, B = coup_common.AB_poly(5)`;
  `E = resid + Dw(G)`; `G` free of `c₄, P₃, P₄, f₃`; `G|_{c₁=c₂=c₃=0} = 0`. ALL TRUE [cert, sympy]. The derivative
  `e0DG` re-checked against the Lean text of `e0G` by symbolic differentiation (0 difference).
- `E0_split`/`E2_split`, `E0_comm` use no numeric node beyond the meaning fields (`AG_MIN > 0` is in `E02Arith`, which
  holds for `e02C`, room 4.8e-16 in its `CB1` conjunct per R_WP20S2). No node failed.

## 4. Checks [meas]

- Per-file compiles with `lq.sh … 4000`, one at a time, `-DautoImplicit=false`; final clean run Z of all 22 files in
  dependency order (`logs/cc_Z.txt`, `logs/raw_*_Z.log`, source hashes `logs/sha_*_Z.txt`).
- Guards: std axioms only (every `#guard_msgs` passes; no message in the raw logs except linter warnings).
- `int_lint`: 0 hits / 22 files (two false positives, a body starting with unary `−`, were parenthesised);
  `int_plus_lint`: 0 / 22.
- No `sorry`, `axiom`, `native_decide`, `implemented_by`, `maxHeartbeats` (grep). One `set_option
  linter.unusedVariables false in` (generated `ga_comA_form`, unused `P4` slot).
- `numerics_table --strict` on `E02S/`: 227/227 OK, rc 0 (`logs/numerics_table_E02S.txt`). Whole tree: 890 OK, 0 FAIL,
  19 UNREADABLE, 47 legacy (same as before this round; pre-existing).
- `snap/` + `snap/SHA256SUMS`: the 22 `E02S` files as compiled in run Z.

## 5. Open

1. **`garding2_statement`** (owed; gates `E2_lin`). Half-line route blocked: `EI2.t1_level2` needs `v″ = v‴ = 0` at both
   ends, but `w̃″(0) ≠ 0`. Two routes: (a) even extension to `[−x_χ₁, x_χ₁]` — needs parity lemmas `m, q` odd, `p` even,
   `φ′` odd (only `M1Angle.k_neg` exists), `Jet4`/`WJet4` on the symmetric interval for `w̃(|x|)`, and the split
   `∫_{−X}^{X} = 2∫_0^X`; (b) a half-line `T1L2` identity with the boundary terms at 0, killed by `v′(0) = v‴(0) = 0`,
   `φ′(0) = 0` and (if they appear) `m(0) = 0`. Est. 400–800 lines. Not started.
2. **`E0_nl`, `E2_nl`** (not started): Taylor remainder for the `cf`/`c3s` fields (needs `1 − kU ≠ 0` on the segment),
   the weighted divergence form `∫ρXwF_curv = ∫ρ(TcC0 w + TcC1 w′ + TcC2 w″)` (an IBP identity as in `E0Comm`, now with
   the generator pattern available), region sups. Est. several thousand lines.
3. `E0_mod`, `E2_mod`: interface hypotheses (unit M), unchanged.
4. `Cells/E02SLink.lean` must be updated (§1).
5. Records: R-1 pin stage (unchanged); new generators `tools/gen_e0comm.py`, `tools/e0comm_flux.py` and their outputs
   should be pinned with it.
