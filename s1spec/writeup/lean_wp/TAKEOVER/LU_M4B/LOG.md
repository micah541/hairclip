# LU_M4B log (unit M4b: energy identity, three levels)

- Dec 11: started (fresh; LU_M4B was empty after usage reset). Read LU_PLAN M4b, R_PUT, R_PUS, LU_M1/M2 reports, PUSpec/PUTerms, VEqZ, SAD1 EnergyId/DivAlg/DivAlg2, LemmaO cutoffEnergy.
- Plan: files LemmaU/PUEnergyTools.lean (generic: iteratedDeriv on open sets, pS-iterate = slice jets, dominated
  param-integral HasDerivAt with constant bound, epsU jets, czSum linear-in-X / congr (R_PUT F-2a) / integrability
  (F-2b)), PUEnergyLeib.lean (moving-limit Leibniz: EU' = ∫_{ln28}^{supTop}[∂_tΨ z_j² + Ψ·2z_j·∂_t z_j]),
  PUEnergyAlg.lean (pointwise: 2Ψz_j∂^j vRHS = transport + Σ_i T_{j,i} + forcing), PUEnergyId.lean
  (divForm, split by psiJ_eq_parts, EnergyIdSpec at puTerms; UReg.E_deriv).
- Moving limit: Ψ(t,s)=0 for s ≥ supTop(t) (χ=0); integrate on fixed [ln28, supTop(t0)+1/4] ⊂ (ln14, ln Ymax(t)) for t near t0.
  ∂_tΨ bound via Ψ = η²·Gchw(s+lnλ)·Dφ (Gchw C², sstep C²), |c| ≤ 1/4+ā (modAB).
- PUEnergyTools.lean rc=0; PUEnergyLeib.lean rc=0 (EU_hasDerivAt: moving-limit Leibniz proved, clean axioms).
