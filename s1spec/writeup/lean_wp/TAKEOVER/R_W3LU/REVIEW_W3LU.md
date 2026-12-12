# R_W3LU: adversarial read-only review of LU_W3 (PUAJets fix, PUOuterCoef, M6a InnerSpec)

Dec 11, 2026. Read-only review: nothing was compiled and nothing outside `TAKEOVER/R_W3LU/` was edited.
- Repo `/mnt/c/Users/micahw/hairclip`. The files under review are uncommitted, with these sha256 prefixes (they match
  `LU_W3/LOG.md`): `PUAJets c2708760`, `PUOuterCoefAlg 40c1fa4a`, `PUOuterCoef 6e489e31`, `PUInnerAlg a3b41b4f`,
  `PUInnerPt 01a96169`, `PUInner 6ef403d1`.
- For each of the six files the `.olean` is newer than the source (23:05–23:44, Dec 11). That is consistent with the
  reported per-file `rc=0`. I did not recompile.
- Python runs:
  - six scripts, run one at a time with `nice -n 19` and `python3 -I`; peak RSS 19 MB;
  - the five LU_W3 tools were copied unchanged to `R_W3LU/tools/`, with output to `R_W3LU/out/`;
  - my independent check is `check/indep_coef.py`, with output `out/indep_coef.json`.

## 0. Verdicts

| file | main object | verdict |
|---|---|---|
| `PUAJets.lean` | `AJetBox`, `aJ_i_r_le`, `baseAJetBox`, `rampAJetBox` | **OK** |
| `PUOuterCoefAlg.lean` (generated) | `absQ_j_m`, `lvlAlg_j` | **OK** |
| `PUOuterCoef.lean` | `OC.outerCoefPt_of_box … : OuterCoefPt B ρ t j` | **OK WITH FIXES** (producer for `hbox` owed, F-1) |
| `PUInnerAlg.lean` (generated) | `absQI_j_m`, `GI_nonneg_j`, `lvlAlgI_j` | **OK** |
| `PUInnerPt.lean` (generated + hand closing steps) | `OC.innerPt_le` | **OK** |
| `PUInner.lean` | `OC.innerSpec_puTerms … : InnerSpec U B ρ τρ σ (puTerms P B ρ cθ) j` | **OK WITH FIXES** (producer for `InnerHyps` owed, F-1) |

**No finding is blocking.**
- No statement is false, vacuous or weaker than its spec.
- No junk value does real work. The `integral_undef` branch is analysed in §3.
- Both conclusions are literally the predicates their consumers take:
  - `OuterCoefPt` (`PUOuterDefs.lean:120`) is the second conjunct of `OuterPtHyps` (`PUOuterPt.lean:712–713`);
  - `InnerSpec … (puTerms P B ρ cθ) j` is the `hI` argument of `pointSpec_of_parts` (`PUSpec.lean:291`), which
    feeds the `PointSpec` premise of `propU_of_specs` (`PUAssembly.lean:355`).

## 1. PUAJets.lean (OK)

- **Only proofs changed.** `diff` against `LU_W3/PUAJets_pre_w3.lean` (sha `6fea11b5`) shows the following:
  - l.383 and l.596: binders renamed to `_hF` and `_hr`. Both lemmas are private (`abs_iteratedDeriv_dqF_le`,
    `aJ_1_bounds_aux`), so the change is invisible downstream.
  - Every other hunk is inside a `by` block: the `have`s at l.446–448, 490–501, 609–618, the `simp only [Nat.reduceAdd]`
    lines and the `rw` reshapes at l.714 and 758.
  - No theorem or structure statement differs.
- **The majorants are true and match the transcription.** I transcribed `aJ_i_r_le` for r ≤ 2 by hand from the
  statements and used that transcription in my independent script (§4). Points checked:
  - A₀ uses the dq integral representation along `W_θ = U₁ + θ(V − U₁)`, so `|W_θ| ≤ M0` needs `Um ≤ M0`
    (field `hUm_le_M0`);
  - `|W_θ′| ≤ M1` needs `p·Um ≤ M1` (`hpUm_le_M1`);
  - the k-th derivative is `p^k U₁ + θ z_k`, which gives the `p^k Um + |z_k|` terms;
  - `U₁ ∝ e^{ps}` gives the `p^{r−q}` and `(2p)^{r−q}` Leibniz factors.
- **`baseAJetBox`/`rampAJetBox`** take their `Fa/Fb` domains from QLink:
  - base: `Icc(−3/20, 3/20)`, with M1 = 0.52 and Um = 9/100;
  - ramp: `Icc(−11/100, 11/100)`, with M1 = 0.52 and Um = 1/80;
  - `Um ≤ M0` and `pUm ≤ M1` both hold.

## 2. OuterCoefPt (PUOuterCoefAlg + PUOuterCoef): OK WITH FIXES

**Statement.** It is `PUOuterCoef.lean:172`:

    outerCoefPt_of_box (hj : j<3) (h1 : 0<λ₁) (hl : 0<λ(t)) (hle : λ(t)≤λ₁) (hρ : 0<ρ) (hQ : QLink QHair)
      (hN : NumUHair QHair)
      (hbox : ∀ s ∈ Ioo (outLo B t) (supTop B t), ∃ I open ∋ s, ContDiffOn ∞ Vsl I ∧ |Vsl s| ≤ 3/20 ∧
              |Vsl' s| ≤ 52/100 ∧ |U1s s| ≤ 9/100) : OuterCoefPt B ρ t j

- The conclusion is `PUOuterDefs.OuterCoefPt`, unchanged; `PUOuterDefs.lean` is committed and not edited.
- The route is as follows:
  - `XOut_zero` (`remChiJ 0` is an empty sum);
  - `XOut_eq`: `η² = 1` on `(outLo, supTop)`, and `X_m = Θφ·remOut_m(wO, gU, vSh, s)`, at exactly the frame point
    used by `kS` in `coefRhs` (`wO = ln(253λ₁/ρ)`, `vSh = ln(λ₁/λ)`);
  - `aLit_i_r` (base literals, r ≤ 2);
  - the generated `lvlAlg_j`;
  - `.trans_eq` with `congr 1; norm_num; ring` against `coefRhs` with the `comps_*` lists of `NumUOuter`. The
    kernel therefore checks that the generated right side *is* `coefRhs`, so a generator error cannot slip through.

**Is `hbox` true for the real trajectory?** Yes, with margin. For `t ∈ (τρ, σ) ⊂ [τ₁, σ]` and
`s ∈ (outLo, supTop)`, put `y = e^s`, so that `253λ₁ < λy < 379.5λ₁`. Then:
- `Vsl = B.f ∘ exp` (`SAD1/UEq.lean:32`, definitional). `zoneIIIBox_input` gives `|f| ≤ 0.10032 ≤ 0.15`.
- `deriv Vsl s = y f_y`. That equals `B.fD τ y` by `B3bcStrict.fD_eq` plus the derivative of `U1s`. This needs
  `y < Ymax τ`, which `VEqZ.supp_subset` provides unconditionally. `zoneIIIBox_input` then gives
  `|fD| ≤ 0.42016 ≤ 0.52`.
- `ForcingNorm.U1s_abs_le` gives `|U₁| ≤ 9/100`. It needs `|α(τ₁)| ≤ alpha1` and `s ≤ supTop`.
- `C^∞` on an open `I ∋ s`: `Spec.fexp_contDiffOn` restricted to `Ioo(ln14, ln Ymax)`, which is open and contains
  `s` by `supp_subset`.
- The domains are right: `Ioo(outLo, supTop) ⊂` the closed zone-III range `[253λ₁, 379.5λ₁]` of `uBox_zone3` /
  `zoneIIIBox_input`.

`hbox` is not vacuous, and it is weaker than what `UBox.uBox_zone3` already proves. The only missing piece is the
glue lemma (F-1).

## 3. InnerSpec (PUInnerAlg + PUInnerPt + PUInner): OK WITH FIXES

**Statement.** It is `PUInner.lean:233`:

    innerSpec_puTerms (hj : j<3) (hQ : QLink QHair) (hN : NumUHair QHair) (hU : U.P = puLit) (P) (hPf : P.footw = U.P.footw)
      (H : InnerHyps B ρ τρ σ) (cθ) : InnerSpec U B ρ τρ σ (puTerms P B ρ cθ) j

- The conclusion is `PUSpec.InnerSpec` verbatim (`qI + rIn ≤ colD + footD + cubD` on `Ioo τρ σ`).
- `hU : U.P = puLit` holds at every `uLit_*` cell (R_W2LU §3).
- `hPf` is trivial when `P := U.P`, which is the `puTermsU` convention (R_PUT F-3).
- The right-hand side identity `hR` (`colD + cubD = ∫_{ln28}^{ln56} εΘφ·innerRhs_j` at `U.P = puLit`) is proved in
  Lean.
- The `rIn` decomposition `rInPU_eq` matches `PUTerms.rInPU`:
  - the `Y_{j+1}|ρ̂_in|` term;
  - the foot `P.footw j · dRamp 2`;
  - the term `[j=2](lit_W33/3)∫|c_η||z₂|³`.

**The `max(czSum, 0)` device is sound and still gives `InnerSpec`.**
- `qI = ∫_{ln28}^{supTop} C`, where `C` is the `czSum` integrand with `XIn`.
- *Integrable branch.*
  - The integral is split at `ln 56`. On `[ln56, supTop]` the integrand vanishes identically, because
    `XIn_zero_of_ge` gives `(η²)^{(l)} = 0` for `l ≥ 1`, and `czSum_zero`.
  - On `[ln28, ln56]`, `C ≤ max(C, 0)` and the pointwise bound `max(C,0) + R ≤ F` give `∫C + ∫R ≤ ∫F`.
- *Non-integrable branch.*
  - `qI = 0` by `integral_undef`, and `max(C,0) ≥ 0` gives `R ≤ F` pointwise.
  - That is the honest content anyway: `R` and `F` are continuous, hence integrable (`i1`, `i3`, `g`, `g3`, `g23`).
- So the stronger pointwise form only costs proving `F − R ≥ |C|`-type domination, which the abs-majorant route
  provides anyway (`combineM` with `GI_nonneg_j`).
- The junk branch compares `0 + ∫R` with `∫F`. That comparison is true. It never uses a junk value to beat a real one.
- In practice the branch is unreachable: M4b already proves the separate integrability of the `XIn` part
  (R_W2LU §2).

**Is `InnerPtHyp` true for the real trajectory?** It is required per `t ∈ (τρ, σ)`. Each field has a producer:

| field | value needed | producer | certified value |
|---|---|---|---|
| `h1, hl, hle` | | `lam1Pos`, `lamPos_input`, `lam_le_lam1` | |
| `hρ56 : 56λ(t) ≤ ρ` | | `WJ.rho_ge56_of_launched` (`WeightBridge.lean:168`; needs `Launched` and λ antitone) | |
| `hv` (C³ at every `s ∈ [ln28, ln56]`) | | `Spec.vexp_contDiffOn`, interior of `[ln14, ln Ymax]` (`supp_subset`) | |
| `box`, `|V| ≤ 11/100` | 0.11 | `UBox.uBox_core` on the closed `y ∈ [28, 60]` | `|f| ≤ 0.11` (equality of literals) |
| `box`, `|V′| ≤ 52/100` | 0.52 | `uBox_core` + the `fD_eq` bridge | `|fD| ≤ 0.52` (equality) |
| `box`, `|U₁| ≤ 1/80` | 1/80 | `uBox_core` (`y ≤ 56` clause) or `ForcingNorm.U1s_abs_le_ramp` | 1/80 |
| `box`, `|z₀| ≤ 11/100` | 0.11 | `uBox_core` | 0.0154 (a large margin; `z₀ = sDer 0 v = v(e^s)`, `Defs2Far.sDer_zero`) |
| `box`, `|z₁| ≤ 267/500` | 0.534 | `uBox_core` | 0.534 (equality of literals) |
| `box`, `C^∞` on an open `I` | | as in §2 | |

- **Domains.** The hypothesis lives on the open `(ln28, ln56)`. The producer covers the closed `[28, 60]`, which is
  larger, so the domains are right.
- `uBox_core` needs `BS σ` and `UInputs`, both available in the `improve` context where Lemma U is applied, and
  `τ ∈ Icc τ₁ σ`, which holds since `τ₁ ≤ τρ`.
- The fold constants `Z0ramp = 11/100` and `M1zU = 267/500` in `InnerPtHyp` are the same constants that
  `QHFold.Kf_jk` and the certified `lit_K_jk` use. They are not arbitrary.

**Hand edits in `PUInnerPt.lean`.**
- The generated `inner_glue` text and `inner_alg` are contained verbatim (I checked by substring).
- The three per-level bodies differ from `inner_pt_bodies.json` only in their closing steps:
  - the generated `have br : BR_j ≤ RR_j` is replaced by `refine combineM … (GI_nonneg_j …)` + `simp` + `linarith`;
  - level 2 adds a `have cub` that bounds the cubic terms by `lit_c33|z₂|³ + lit_c223 z₂²|z₃|`.
- Both edits are proof-only. `innerPt_le` and `innerRhs` are hand-written statements, and I read both against
  `PUTerms` and `QHFold`.

## 4. Generators, pre-checks, independent re-derivation

**Reruns.** `pre_outer`, `pre_inner`, `gen_outer_coef`, `gen_outer_glue` and `gen_inner` all reran into `R_W3LU/out/`.
- All 8 outputs are **byte-identical** to `LU_W3/out/`: `pre_outer.json`, `pre_inner.json`, `outer_alg.lean.txt`,
  `outer_glue.lean.txt`, `outer_used_ir.json`, `inner_alg.lean.txt`, `inner_glue.lean.txt`, `inner_pt_bodies.json`.
- Both pre-checks PASS, and `T_crosscheck` (Lean CZ tables = `tables_exact.pkl`) is True for levels 0–2.
- `outer_alg` is contained verbatim in `PUOuterCoefAlg.lean`, `outer_glue` in `PUOuterCoef.lean`, and `inner_alg` in
  `PUInnerAlg.lean`.

**Independent re-derivation** (`check/indep_coef.py`, which imports none of the LU_W3 tools):
- **Ingredients:**
  - my own parser of `CZ_j_i` (`SAD1/DivAlg*.lean`);
  - the A-jet majorants transcribed by hand from the `PUAJets` statements;
  - signed merging of identical monomials, which is exact algebra;
  - `X₀` dropped;
  - the Young split forced by the `coefRhs`/`innerRhs` monomial sets.
- **(1) Coefficient domination, exact.** The 35 outer nodes are ≤ the `NumUOuter` comps, with min room 6.225e-16
  (`Ko_23`, m=1). The 35 inner nodes are ≤ the `NumUHairComps` comps, with min room 8.94e-16 (`Kraw_00`, m=2).
  This reproduces the LU_W3 numbers.
- **(2) Folds.** `Kf_jk` (QHFold shares, z₀ ≤ 11/100, z₁ ≤ 267/500) ≤ `lit_K_jk` for all 10 entries, with rooms
  9.6e-4 to 1.6e-3.
  - c33 = `lit_W33·C_eta/3 + Kz_2_222` = 107.876 ≤ 108.02 (room 1.3e-3).
  - c223 = 7.31687 ≤ 7.32832.
- **(3) Exact random-point test.** I tested the final pointwise inequality (majorant of `czSum` ≤ class sum) at 400
  random rational points per level. The `rem_m ≥ 0` take magnitudes up to 100, `z` lies in the boxes, and `z₂, z₃`
  are large. There were 0 violations. The worst lhs/rhs was 0.99999977 (outer, level 0).
- Overall: PASS.

## 5. Margins (~1e-14, 6.2e-16): exact and safe

- The rooms are exact `Fraction` differences between the Lean-route coefficient, evaluated at the `Fa/Fb` literals,
  and the 14-digit comps literals. In Lean, `lvlAlg_j`/`lvlAlgI_j` prove the inequality over ℝ with rational
  constants, and `.trans_eq … norm_num` ties it to the comps lists. It is kernel-checked and involves no float.
- The tiny room means only one thing: the Lean route reproduces the chain's coefficient pipeline exactly, so the
  comps literal is its up-rounding. It is safe as a theorem.
- It is brittle under edits. Any change to `Fa/Fb_*` or the comps literals requires rerunning the generators (N-2).
- The real slack lives in the folds (~1e-3) and in c33/c223.

## 6. Forbidden tokens and guards

- I scanned the six files for `sorry|admit|axiom|native_decide|implemented_by|maxHeartbeats|sorryAx|unsafe|opaque|@[extern|set_option|decide|autoImplicit`.
  There were 0 hits.
- There are 9 `#guard_msgs in #print axioms` guards (PUAJets 4, one in each of the other files). All read
  `[propext, Classical.choice, Quot.sound]`.

## 7. Findings

**F-1 (glue owed, both units).** Two glue lemmas are owed. Neither needs new certified numbers.

- (a) **`innerHyps_of_inputs`**:
  - Statement: `BS σ → UInputs B K σ → Launched … → τ₁ ≤ τρ → InnerHyps B ρ τρ σ`.
  - Built from `uBox_core`, `U1s_abs_le_ramp`, `vexp_contDiffOn`/`fexp_contDiffOn`, `supp_subset`,
    `rho_ge56_of_launched` and `lam_le_lam1`.
  - It also needs the bridge **`deriv (Vsl B t) s = B.fD t (exp s)`**:
    - from `B3bcStrict.fD_eq` plus `HasDerivAt` of `U1s`;
    - and `Vsl = B.f ∘ exp`.
  - Estimated at 80–150 lines.
- (b) **`outerBox_of_inputs`** (the `hbox` of `outerCoefPt_of_box`) needs the same bridge, plus:
  - `zoneIIIBox_input`;
  - `U1s_abs_le`;
  - smoothness.
  - Estimated at 40–80 lines.
- Both are needed at every `t ∈ (τρ, σ)`, and so are the M7 premises `OuterPtHyp`/`OuterTimeHyp` (R_W2LU F-1),
  which are still open.

**F-2 (open-list completeness).**
- `LU_W3/REPORT.md` correctly says CubicSpec is not started. `STATUS_TAKEOVER.md`/HK should list the following as open:
  - `hbox` and `InnerHyps` (F-1);
  - CubicSpec;
  - BaseSpec (M5; still gated on LU_GK item (iii), R_W2LU F-3);
  - the R_W2LU F-1 premises;
  - the UReg producer.
- Nothing in this unit should be described as closing InnerSpec unconditionally.

**N-1.** `LU_W3/LOG.md` is headed "2026-12-12 start", but the file mtimes are Dec 11 23:04–23:44. This is a records
nit (probably a UTC date).

**N-2.**
- The generators are deterministic, and their output is byte-identical on rerun.
- They and `pre_*.py` read the Lean literals directly. The pre-check's `T_crosscheck` reads `tables_exact.pkl` from
  `/home/claude/…` (outside the repo), as in R_W2LU N-9.
- Add the generator byte-identity and the pre-check PASS to the next pin stage.
- Given the 6e-16 rooms, any literal change requires a regeneration.

**N-3.** `InnerPtHyp` asks for `|z₀| ≤ 11/100`, although 0.0154 is available. That is intentional: it matches the
certified fold constant `Z0ramp`. It is not a weakness.

**N-4.** Coverage is limited to these points:
- `outerCoefPt_of_box` uses A-jets with r ≤ 2 only (`outer_used_ir.json`), so no `z₄` and no `aJ_·_3` are used;
  this agrees with R_W2LU §4;
- there is one guard per file on the main theorem;
- extra guards on `lvlAlg_j`/`lvlAlgI_j` would be cheap, but they are not needed, since they are covered transitively.

**N-5.** `PUInner`'s docstring sentence "if the `qI` integrand is not integrable, `qI = 0` and the bound still holds"
is accurate. Consider adding "(unreachable: M4b proves integrability)".

## 8. Producers owed (after LU_W3)

1. `innerHyps_of_inputs` and `outerBox_of_inputs` (F-1), including the `deriv Vsl = fD` bridge.
2. M7 `OuterPtHyp` (`hρ253`, `hv`, `box`) and `OuterTimeHyp` (`Zcont`, `Z3int`) (R_W2LU F-1).
3. **CubicSpec** (Lemma S + space-time Cauchy–Schwarz). It needs a new premise interface: the time-pointwise
   `∫_in ω z₂²` bound by `E^k_2`, `JF/JG/X3`, `L_max/R`.
4. **BaseSpec** (M5), after LU_GK item (iii).
5. **UReg** (E_cont at `τρ = τ₁`, density continuity and nonnegativity, `phi`, `o`).
6. LaunchSpec for late centres (M8b), the cell assignment (M9), and the M8/M11 wrappers (R_W2LU §7, item 6).
