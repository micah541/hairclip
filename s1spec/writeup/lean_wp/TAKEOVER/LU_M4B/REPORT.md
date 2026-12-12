# LU_M4B Report: Moving-Weight Energy Identity (`M4b`)

Unit M4b proves Step 0 (`EnergyIdSpec` at `puTerms`, `LU:281–289`) for `j = 0, 1, 2`.

## Modules Compiled and Aggregated (`All10`)
- `lean/CWFlow/Hairclip/LemmaU/PUEnergyTools.lean`: `iteratedDeriv` composition (`contDiffOn_iteratedDeriv_open`, `hasDerivAt_iteratedDeriv_open`, `iteratedDeriv_iteratedDeriv'`), slice jets (`iteratedDeriv_slice_eq`, `contDiffOn_pS_iter`), differentiation under a fixed interval integral (`hasDerivAt_integral_const_bound`), `iteratedDeriv_epsU`, and divergence-form quadratic form helpers (`czSum_congr`, `czSum_lin`, `czSum_coef_continuousOn`, `czSum_intervalIntegrable`).
- `lean/CWFlow/Hairclip/LemmaU/PUEnergyLeib.lean`: time derivative `EU_hasDerivAt` (`𝔈_j'(t₀)`) on the fixed chart interval `[ln 28, supTop(t₀) + δ]` via M2 `zT_hasDerivAt`.
- `lean/CWFlow/Hairclip/LemmaU/PUEnergyAlg.lean`: pointwise split `pair_split` matching `SAD1/DivAlg*` (`T_{j,i}`) and Leibniz jets `GJ`.
- `lean/CWFlow/Hairclip/LemmaU/PUEnergyId.lean`: `EdPU`, `EU_hasDerivAt_EdPU`, **`energyIdSpec_puTerms`**, `energyIdSpec_of_UReg`, `edSide`, `energyIdSpec_EdSide`, `E_deriv_EdSide`, and `EU_nonneg`. Splits `psiJ` into `XBase + XIn + XOut` via `czSum_congr` / `czSum_add3` and proves separate interval integrability of the three parts (`R_PUT` F-2(a),(b)). Axiom `#guard_msgs` verified on 6 main theorems.

## Statement-Fidelity Check vs `REVIEW_PUS.md` / `REVIEW_PUT.md`
- Matches `PUSpec.EnergyIdSpec` with `cθ` from `SlopeOn B σ cθ` (`R_PUT` F-3) and exact piecewise split of `qB`, `qI`, `qO`.
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `maxHeartbeats`. All axioms standard (`[propext, Classical.choice, Quot.sound]`).
