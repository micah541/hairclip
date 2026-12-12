# LU_M5 Report — Step 1 & Step 2 Base Closure (`PUBase*`)

## Status: COMPLETE (11 files, all `rc=0`, 0 warnings, 0 forbidden tokens, standard Lean axioms only)

### Files
1. `CWFlow/Hairclip/LemmaU/PUBaseRate.lean` — Step 2 rate conversion (`baseSpec_of_core`: `BaseCore → BaseSpec` at `j < 3` via `DU ≤ D28pL` for `j ≤ 1` and `(R2)` `R2_PU` for `j = 2`).
2. `CWFlow/Hairclip/LemmaU/PUBaseNorm.lean` — norm-level Hilbert-space & Young inequalities (`cs_w`, `l4_bnd`, `s33_bnd`, `interp_bnd`, `foot_reserve`, `foot_lin`, `interp_young`).
3. `CWFlow/Hairclip/LemmaU/PUBaseAlg.lean` — generated pointwise base algebra at levels `0, 1, 2` (5 / 12 / 20 items, `baseAlg_0/1/2`; generator `TAKEOVER/LU_M5/tools/gen_base_alg.py`).
4. `CWFlow/Hairclip/LemmaU/PUBasePt.lean` — pointwise base algebra instantiated on the trajectory with true `supOn` bounds `FaT`, `FbT`, `GT` (`basePt_0/1/2`).
5. `CWFlow/Hairclip/LemmaU/PUBaseW33.lean` — `W₃₃` identity connecting the `{2,3,3}` true-sup `cB` coefficients (`cB_2_8 + cB_2_10 = W33Out`).
6. `CWFlow/Hairclip/LemmaU/PUBaseGen.lean` — `L²` integration-by-parts / weighted Cauchy–Schwarz wrappers (`cs_w` etc.).
7. `CWFlow/Hairclip/LemmaU/PUBaseWt.lean` — weight `Ξ = εΨ_ρ` (`BW.xi`), cutoff decomposition `xi_eq_XBase`, and true sups `kapT`, `kap2T`.
8. `CWFlow/Hairclip/LemmaU/PUBaseGlob.lean` — global trajectory identities (`glob_cs`, `glob_cs4`, `glob_l4`, `glob_s33`, `glob_interp`).
9. `CWFlow/Hairclip/LemmaU/PUBaseDag.lean` — generated exact `QHGhat` / `QHOuter` DAG wiring (generator `TAKEOVER/LU_M5/tools/gen_base_dag.py`): all 37/37 `cB_j_i_eq` identities, `xBaseG_bnd`, 12 `*_true_le_lit` monotonicity theorems, and `footwOut1_eq` / `footwOut2_eq`.
10. `CWFlow/Hairclip/LemmaU/PUBaseScal.lean` — scalar assembly `baseScal_0`, `baseScal_1`, `baseScal_2` combining `glob_l4` (separate Young for `j = 1`, merged reserve `foot_lin2` / `foot_reserve` + `S33` for `j = 2`) and `glob_interp` into `PE.eval xBaseG E_Ghat_jk` and remainder weights.
11. `CWFlow/Hairclip/LemmaU/PUBase.lean` — M5 N2 final trajectory wiring:
    - `globHyp_of_inputs`, `globHyp_of_launched`, `basePtHyp_of_inputs` from `BS(σ)` + `UInputs` + `QLink QHair` + `K.Bh` + `Launched`;
    - `qB_le_core_pt`: integrates `basePt_0/1/2` via `intervalIntegral.integral_mono_on`, splits into `glob_cs`/`glob_cs4`/`glob_s33`, applies `cB_j_i_eq` + `baseScal_j` + `*_true_le_lit`;
    - `baseCore_of_inputs` (`BaseCore` for `puTerms P B ρ cθ`), `baseSpec_of_inputs_P`, `baseSpec_of_inputs` (`BaseSpec` for `puTerms puLit B ρ cθ`, `j < 3`).

### Axiom Guards (`PUBase.lean`)
- `baseCore_of_inputs`: `[propext, Classical.choice, Quot.sound]`
- `baseSpec_of_inputs_P`: `[propext, Classical.choice, Quot.sound]`
- `baseSpec_of_inputs`: `[propext, Classical.choice, Quot.sound]`
