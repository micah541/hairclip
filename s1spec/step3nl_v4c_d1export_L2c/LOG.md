# d1_export_L2c stage log (tag v4c_d1export_L2c)

Purpose: ROUTE_OUT2 §2 (option 1, approved by Micah), Lean side: re-export the level-2 outer block with the Leibniz factor 4**p,
the re-chosen free parameters and the combined-sup T5. New directory; step3nl_v4c_d1export_L2b/ and _L2/ not modified (find -newer .t0 empty).

- 2026-11-28 copied tools/l2tree.py, tools/tagcheck.py, lib/d1_replay_v3.py from step3nl_v4c_d1export_L2b (backup tools/l2tree_pre_L2c.py
  = the L2b original, sha 61217325).
- l2tree.py changes (outer level-2 block only, §4 of the script):
  * level_classes_4p = outer_L2.level_classes verbatim with c0 = A(v*mult*4**p*co) (Lean-mode A tables At_o_le as before);
  * T2 mixed mu: mu02 = 131/20, mu12 = 463/100; T3 delta_(2,4) = 423/10000; chain mu = 131/1000, delta_T5 = 93/10^7 (read from the
    addendum json, asserted equal to these exact rationals);
  * new field F4/outer/2/T5comb = sup_t eps om (t^4/(1+3t+6t^2)^2/(4 delta_T5 a_o) + |auxTh2|/2) (1200 outer cells); the chain cost
    uses it in place of SUP_TQ/(4 dl a_o) + SUP_T2/2;
  * regression references of the five changed class fields and T5comb: step3nl_v4c_outer2_addendum/out/outer2_addendum.json (e7f369c2,
    asserted), chain tables; rule as before (chain <= raw <= chain (1 + 1e-9); T5comb two-sided 1e-15);
  * export asserts: all fields except cls02/cls12/cls22 sup_w, cls23/K, cls222/K equal d1_export_L2b.json (eba872f0) after normalising
    the cert_tag path; T5comb is the only new field (68 fields).
- Runs (one process, nice 19, ulimit 800 MB, PYTHONHASHSEED=0; 112 MB, 12 s each):
  * u0 d9: ALL PASS (logs/u0_d9_run1.log);
  * export run 1, run 2: byte-identical (out/run1/ = run 1); 62 fields identical to L2b, 5 changed (as expected), 1 new;
  * replay v6 run 1, run 2: byte-identical; all level-2 targets PASS with every field substituted from the export;
  * tagcheck 68/68.
- Results [cert]: outer kappa (Lean mode) 6.226823411952608e-9 / 3.911188671140550e-8 / 1.221376101286521e-5 vs SAlit kap20/21/22:
  ratio 0.99930 / 0.99916 / 0.98378 (equal to the addendum to ~1e-12); reserve used 0.249523; chainA 323767.7874.
  Changed fields: cls02 1.901320125787e-9, cls12 1.689498346065e-8, cls22 1.4553567035549e-7, cls23/K 2.2730345983907e4,
  cls222/K 1.1366649077025e5; new T5comb 1.5598212566782e-10. Other level-2 targets unchanged (gp2, Dsrc2 0.8121 pad, Ds2, F2_2, G20, G21).
