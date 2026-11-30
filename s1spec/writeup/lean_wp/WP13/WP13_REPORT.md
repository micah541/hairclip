# WP-13 report: CWFlow/Hairclip/Numerics.lean (skeleton)
File: /mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/Numerics.lean (snapshot here, SHA256SUMS). Imports only Mathlib Real.Basic/NormNum/Linarith (Prelude absent). Lint: heavy=[], 1519 MB. Compile (lq.sh, 4000): rc=0, 10 s, no warnings, no sorry/axiom.
Structures: Endgame, Tip, HandOffH1, HandOffH2, HandOffH2f (+ 5 non-vacuity examples). Theorems (norm_num, kind a): tip_turning/length/energy/curv/radius_const, rate_const, time_const (2.1e-17), H1_*_margin, H2_margins, H2f_margins. TODO comments for H3-H6, Lemma O (WP-5), step-3 constants, Num.Spectral, All.
Fields are plain reals (not yet curve/Shrinker expressions): linking is WP-8. Tip fields are about S1 numbers read by hand from prof_tight.txt/README (no JSON key; X0 key is textual).
Caveats: ledger.json still has fin12f4 NAbarUpper (2.19103e-7); tag cites fin13v4c (2.14039e-7). H2 (f-U1) and H2f values come from FINAL_manifest_v33.json (v38 carries those stages by hash; not rechecked against manifest_v38). NHOneAlphaBase etc. typed bounds are printed roundings up of the raw values. tools/numerics_table.py not written (only table_rows.md, regex-extracted).
## Field <-> certificate
| certificate file | key | value | sha256 (16) | exists |
|---|---|---|---|---|
| s1spec/step3nl_v4c/runs/P/modsups_fin13v4c/final_alpha_points_5e-8.json | 1.5e-4.sup_ab | 2.14039e-07 | 88d568f336dc6f25 | True |
| s1spec/step4/p2/out/t1clock.json | lnlam.1 | -9.604850949657664 | 2ede3d87d9199a56 | True |
| s1_tight/prof/prof_tight.txt | hull of the angle on the last box, in [-3.43242,-3.43211] | 3.4321 | c55625ae0b1356a3 | True |
| s1_tight/prof/prof_tight.txt | X0 | 10.2491 | c55625ae0b1356a3 | True |
| s1_tight/README.md | k(0) in [1.53982063762, 1.53982063822] | 1.5398 | 1b08afb9077fe0fb | True |
| s1_tight/README.md | D in [2.50080627654, 2.50080627668] | 2.5009 | 1b08afb9077fe0fb | True |
| s1spec/step4/p2/out/h1slab/summary.json | alpha_abs_max | 0.00011738738414036986 | 657c751a03411e39 | True |
| s1spec/step4/p2/out/t9_h1_clam_s180.json | sqrtLam_total_Wp | 2.283694843023718e-08 | ac2670ee3a4e45cc | True |
| s1spec/step4/p2/out/t9_h1_clam_s180.json | Ybar_limit_H1 | 1.1252489218183113e-09 | ac2670ee3a4e45cc | True |
| s1spec/step4/p2/out_v33/FINAL_manifest_v33.json | results.M9_H2_tightened_fU1.rows.0.bound | 3.658e-10 | 8bc47e83e370fec3 | True |
| s1spec/step4/p2/out_v33/FINAL_manifest_v33.json | results.M9_H2_tightened_fU1.rows.1.bound | 1.777e-9 | 8bc47e83e370fec3 | True |
| s1spec/step4/p2/out_v33/FINAL_manifest_v33.json | results.M9_H2_tightened_fU1.rows.2.bound | 1.665e-6 | 8bc47e83e370fec3 | True |
| s1spec/step4/p2/out_v33/FINAL_manifest_v33.json | results.M9_H2f.rows.0.with_error | 3.136241956055503e-07 | 8bc47e83e370fec3 | True |
| s1spec/step4/p2/out_v33/FINAL_manifest_v33.json | results.M9_H2f.rows.1.with_error | 1.0033298561582159e-06 | 8bc47e83e370fec3 | True |
| s1spec/step4/p2/out_v33/FINAL_manifest_v33.json | results.M9_H2f.rows.2.with_error | 2.435022378793254e-06 | 8bc47e83e370fec3 | True |
| s1spec/step4/p2/out/h1slab/summary.json | alpha_abs_max | 0.00011738738414036986 | 657c751a03411e39 | True |
