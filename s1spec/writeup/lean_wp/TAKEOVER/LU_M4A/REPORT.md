# LU_M4A Report: Transport and Step 7 Coupling (`M4a`)

Unit M4a proves `TransportSpec` (`PUTransport*`) and `CoupSpec` (`PUCoup`), along with the non-editing interface fixes of `REVIEW_PUT.md` (`PUFix`).

## Modules Compiled and Aggregated (`All10`)
- `lean/CWFlow/Hairclip/LemmaU/PUFix.lean`: review fixes F-1 (`W33Out_nonneg`, `W33Out_le_lit`), F-3 (`puTermsU`), and N-1 (`hasDerivAt_chiExp`, `hasDerivAt_chiSqExp`).
- `lean/CWFlow/Hairclip/LemmaU/PUTransportPw.lean`: pointwise real algebraic Lemma T inequality (`pw_main`, `LU:110–126`).
- `lean/CWFlow/Hairclip/LemmaU/PUTransportCore.lean`: abstract integrated transport inequality (`transport_core`) via `F = N + Q'` with `Q = -c Ψ z_j²`.
- `lean/CWFlow/Hairclip/LemmaU/PUTransport.lean`: `transport_at`, `transportSpec_puTerms`, `transportSpec_puTermsU` (`P = U.P`), `gam1_of_qlink`, plus `dInfl_eq`. Axiom `#guard_msgs` verified on `transportSpec_puTerms`, `transport_at`, `itD2`, `dInfl_eq`.
- `lean/CWFlow/Hairclip/LemmaU/PUCoup.lean`: Step 7 pointwise coupling `dCoup_le_D28pL_dDamp` and `coupSpec_holds` (`DU ≤ DU(ln 28) ≤ D28pL` on `s ≥ ln 28`). Axiom `#guard_msgs` verified on `dCoup_le_D28pL_dDamp` and `coupSpec_holds`.

## Statement-Fidelity Check vs `REVIEW_PUS.md` / `REVIEW_PUT.md`
- Matches `PUSpec.TransportSpec` and `PUSpec.CoupSpec` at `puTermsU U B ρ cθ` (F-3 binding `P = U.P`).
- Uses `B.lam t ≤ B.lam1`, `s_ρ ≥ ln 56`, `hasDerivAt_chiSqExp`, `FrameLaw`, and `Q.Gamma1_Theta : PwLe kGam1Theta WtDom Gam1L`.
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `maxHeartbeats`. All axioms standard (`[propext, Classical.choice, Quot.sound]`).
