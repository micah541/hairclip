# LU_M1 log (unit M1 weight jets, Lemma U Lean track)

Plan: TAKEOVER/LU_PLAN/LU_PLAN.md §2 M1. Files: lean/CWFlow/Hairclip/LemmaU/WJ/*.lean (new, untracked).
Compile: hc_tools/lq_hc.sh, one at a time.

## Dec 10
- read LU_PLAN M1, §4 (F-7, F-8), LU:85-140 (weight, Lemma T), LU:278-300 (Step 0 split), Defs2Far PsiU/energyU,
  Weight.lean, QHDefs (ThPhiIn, remIn, etaP/etaSqP), QLinkOuter (ThPhiOut, chiO, remOut), QOuterConsumer (chiC),
  SAD1/DivAlg(2) divForm hypotheses, SAD1/Cutoff + Xi3 (D1 template).
- Finding F-a (wording): divForm's `X m` are the jets of the energy weight (D1: `wA = ω η_A²`, without ε; `e` = ε is
  a separate jet). For Lemma U this is `X m = Ψ_ρ^{(m)}`, e = e^{-4s}. LU_PLAN M4b says "X = jets of εΨ": read as Ψ.
- Design: generic IsJ3 jets (Jet3.lean), Ψ jets = mulJ (mulJ η-jets² χ-jets²) (iteratedDeriv Θφ).
- Jet3.lean rc=0 (135 s)
- WeightJets.lean rc=0 (after fixes: contDiff_infty.1, nested mulJ_zero)
- WeightMisc.lean rc=0 (added 0<lam1 hyp to Gchw_eq/differentiable_Gchw/hasDerivAt_PsiU_tau)
- WeightBridge.lean rc=0 (fixes: etaSqP show, sum-term algebra by div_mul_cancel₀)
- All.lean rc=0, Print.lean rc=0 -> print.log (all #check / #print of new statements)
- forbidden-token scan of WJ/*.lean: 0 hits. 17 axiom guards, all std.
- sha256: see REPORT.md
