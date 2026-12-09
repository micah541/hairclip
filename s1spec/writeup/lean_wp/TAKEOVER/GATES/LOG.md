# GATES log (A0 chart, flux PF)

- 2026-12-08 17:51:13 PST start; read DESIGN1.md in full + tools/.
- 2026-12-08 17:58:03 PST flux gate PF1-PF4 written + run (3 K0 variants wide/cert6/hairK) + flux_cross: PASS; committed N0bar/N1bar/n4c/K0bar/Dpt/Xpt literals fail in Lean shape by <=6e-6 rel; proposal ConstsR passes Flux2Arith exactly.
- 2026-12-08 18:15:22 PST k_decide: sym part done (flat graph-CDF N_low = graph_struct exactly; K0OR quartic coefficient (1-5g^2) W zeta^2 / (3 (1+g^2)^4) > 0); float diagnostic running (delta 0.1: K0OR 0.78 K0bar, |K2|/rhs 0.19). gen_chart.py and replay_chart.py written, waiting (one process at a time).
- 2026-12-08 18:24:35 PST k_decide done rc 0 (k0 generic violated x11.6 at delta .025; k2 nonlinear leading coef 1/8 confirmed (N d^8 1.86e-21 vs 2.03e-21), crossing delta* ~6e-4 extrapolated; low-frequency max ratio 0.39). Starting gen_chart.
- 2026-12-08 18:38:55 PST pass 1 complete in out/ (flux x3 + cross, gen_chart, replay n1/lean4/members, k_decide). Starting pass 2 (GATES_OUT=scratchpad/gates_pass2) for byte comparison.
- 2026-12-08 18:39:14 PST gcommon: env record no longer includes GATES_OUT (output dir); rerunning pass 1 (out/) and pass 2 (scratchpad) from scratch.
- 2026-12-08 18:57:38 PST passes 1+2 done rc 0; all result JSONs byte-identical (flux_cross differs in input paths only). GATES_REPORT.md written.
