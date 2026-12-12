# LU_M7 Report: Outer Step 8 Time Integral and Pointwise Bracket (`M7`)

Unit M7 proves `OuterSpec` (`PUOuterTime`) and reduces `OuterPtSpec` to the named pointwise outer G-K + A-jet premise `OuterCoefPt` (`PUOuterPt`).

## Modules Compiled and Aggregated (`All10`)
- `lean/CWFlow/Hairclip/LemmaU/PUOuterDefs.lean`: defines `Zo`, `epsE`, `sobT`, `cfO`, `bracketM`, `oPU` (`Sd.o`), `coefRhs`, and **`OuterCoefPt`**.
- `lean/CWFlow/Hairclip/LemmaU/PUOuterTime.lean`: `int_epsE_le`, `int_lamRatio_le`, `int_oPU_le`, **`outerSpec_oPU`** (`OuterSpec U τρ σ Sd`), `oPU_continuousOn` (`UReg.o_cont`), `oPU_nonneg` (`UReg.o_nonneg`). Axiom `#guard_msgs` verified on all 4 main theorems.
- `lean/CWFlow/Hairclip/LemmaU/PUOuterPt.lean`: proves `OuterPtSpec` from `OuterCoefPt` (`outerPtSpec_puTerms`), pointwise `outerPt_le`, and algebraic assembly `alg_le` (`DPO = D(253) φ(253)`, `ρ ≤ 253 λ₁`, `QLinkOuter`).

## Statement-Fidelity & Open Premise Status
- `Sd.o := oPU` is continuous, nonneg, independent of `ρ`, and bounded by `DeltaOTrue` at `rampN2`, `bzP = 0.014306`, `z1P = 0.508289`.
- **OPEN premise (not yet proved in Lean):** `OuterCoefPt B ρ t j` (the pointwise outer divergence-form inequality; arithmetic `comps_*` coefficients verified externally by `TAKEOVER/LU_GK/`).
- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `maxHeartbeats`. All axioms standard (`[propext, Classical.choice, Quot.sound]`).
