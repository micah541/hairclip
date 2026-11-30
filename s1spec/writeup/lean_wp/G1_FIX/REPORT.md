# G1_FIX report (saved by main session; the agent's write was refused)

Conversion lemma proved: `conv_ramp2 : ConvRampStatement2` (yShift reading) and shift-parametric `conv_core : ConvCoreStatement`; axioms [propext, Classical.choice, Quot.sound]; no certified number used or added. (D1) still open.

New files (nothing existing edited; ConvStatement.lean d228cfa2, SA/Hyp.lean, SA/Defs.lean unchanged):
- SA/RampChartI.lean (c042589f, 49 lines): RampChart + integrability of W chi_k^2 inside the existential (F-3); rampChart_of_rampChartI.
- SAD1/ConvStatement2.lean (a641a783, 239 lines): ConvCoreStatement (chart shift c, table shift ct; rho, beta bounds, X, W_d parameters; F-4); ConvRampStatement2 (C^4 of B.w D tau on Icc xIR0 xOR1, dProf hyp dropped, RampChartI, tables m <= k; F-1,F-2,F-3,F-5); dProf_contDiffOn, w_contDiffOn_of_SAHyp, vSq_integrand_intervalIntegrable.
- SAD1/ConvCalc.lean (b1fd4182, 333 lines): helpers (weighted L2 domination with Minkowski, Stirling/Leibniz for D to order 3, zeta > 0 inside).
- SAD1/ConvCore.lean (c8196f03, 512 lines): proof, conv_core and conv_ramp2.

F-4: ConvRampStatement2 is the instance c = ct = yShift. Tables and DProfFacts certified for both readings; sliver sups G for the yShift reading; RampChart literals (n1_chart) certified for the true reading c = -sigma_tip only. Discharging RampChartI: (a) apply core at c = -sigma_tip, or (b) recertify in yShift reading.

Checks: 4/4 files rc=0, 0 errors, 0 warnings, dependency order; 12 guards; heavy=[] (2889 MB); int_lint 0/4, int_plus_lint 0/24; token scan clean; lq.sh 4000 only; no lake/commits. #print in logs/raw_RampChartI_F.log, logs/raw_ConvStatement2_F.log.

To do: independent review of core statement + conv_ramp2 instance; discharge RampChartI; new aggregator (All2 does not import these); U11 and rest of (D1).
