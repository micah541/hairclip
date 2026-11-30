# d1_export_L2b stage log (tag v4c_d1export_L2b)

Purpose: review R_L2S (writeup/lean_wp/R_L2S/REVIEW_L2S.md) §2 F-2 / fix R-2. New directory; step3nl_v4c_d1export_L2/ not modified
(checked: `find step3nl_v4c_d1export_L2 -newer .t0` empty).

- 2026-11-28T00:35 copied tools/l2tree.py, tools/tagcheck.py, lib/d1_replay_v3.py from step3nl_v4c_d1export_L2 (backup of the copied
  script as tools/l2tree_pre_L2b.py, sha ccc891e2 = the L2 original). audit_outer_L2.py / diag_alloc_float.py not copied over
  (unchanged stages; their copies would write into the L2 dir).
- l2tree.py changes (all in the [250,350] zone):
  * halves(): (H3) uses the full g = (kap sqrt(chi2) + q) w_b + sqrt(chi2) w_b' (was (kap sqrt(chi2) + q) w_S); (H4) uses w_b.
  * side-b S33 weight w_b(t) = w_S for t <= 4/5, w_S + (w_O - w_S)(5t - 4) on [4/5, 1]; w_b' = 5 (w_O - w_S)/log(7/5) for t > 4/5, 0 before
    (point evaluations decide the side of 4/5 on the exact rational t).
  * F3 = side a as before + side b = w-independent quadratic form (row b) + K_g g(t)^2 (row g = [g, Kg, wS, dW]),
    K_g = (3/2)/(2 mu33) + (1/2)/(2 mu23) + Z1 mu_g/4 (O constants). Decomposition asserted against the full cell function at
    5 (chi, q) x 5 (w, w') points (rel 1e-9); side-b B, C are 0 up to cancellation radius (literals 1.57e-9, 1.25e-12 kept, safe side).
    Point fidelity vs direct alloc_arb cell function with exact w_b, w_b' at 201 points: rel in [2.98e-14, 4.77e-11].
  * crude one-cell zone [250,350]: side b with S33 in [w_S, w_O], S33' in [0, 5(w_O - w_S)/(1 - 250/350)]; B_c re-picked.
  * export mode asserts that every field except F3 equals d1_export_L2.json (sha 752798be) after normalising the cert_tag file path.
- First run errors fixed before any output: A() on arb (wrapper), negativity assert on the exact-zero side-b B, C (relaxed for those two
  only), fidelity at t = 4/5 (ball straddle; point evaluation now uses the exact rational).
- Production (one process, nice 19, ulimit 800 MB, PYTHONHASHSEED=0; 112 MB peak, 12 s per run):
  * export run 1, run 2: identical except the timing string "base replay ... 2.3s/2.6s" in `log` (out/run1/ = run 1);
  * replay v5 (mode replay, every level-2 field substituted from the export) run 1, run 2: byte-identical (4479792a);
  * u0 d9: ALL PASS; tagcheck 67/67.
- Results: F3 = 5663.1530503167 (512 cells; argmax cell 409 = t ~ 0.8) vs Ytilde_O 8036.3070959966, room x1.4191 [cert]; review
  chain-mode 5663.153079 (agrees to 7 digits). K_g 0.093380108272694, w_S 8.0014218296859, w_O - w_S 6.8055271469067 (literals, up).
  66 other fields identical; all 10 level-2 targets, nodes, parts identical to d1_export_L2; only tree.zones.chi_250_350_seg_halves
  changed: B_c 276589/200000 -> 641731/500000 (avail 1.38295 -> 1.28346), z4 half 0.00195 -> 0.00669 a_s, rate ratio 0.0243 -> 0.0261.
