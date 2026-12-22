# C1_AUDIT log (resumable)
- Read: C1_identification_v44, GS_lemma_v44, step4_handoff_v44, step4_proof_v3 (P1, base, switch, P2, T9, Lemma O), T3_DESIGN section 6, t3/slab.py, run_p1.py, p2/switch.py,
  t1clock.py, t9h/clam.py, v33 cone scripts, h4_true.py, hfar_assert.json; Lean Main/Statement, HairclipMain, HandOff, Defs2*, C1/*, C1Main, Curve/*.
- F-1 found (tip parameter 0 against pi). Evidence: checks/tip_location_float.py [float]; switch.py:121.
- checks/cone_ray.py -> cone_ray.json: ok (25 s, 134 MB). F-3 closed.
- checks/se_switch.py -> se_switch.json: ok with the sharp a1, a2; the first run with the crude sups FAILED (recorded in C1_AUDIT section 5). F-2 closed.
- Written: C1_AUDIT.md, CERT4_SPLIT.md, INDEP_SOLVER.md. Nothing outside this directory was changed. No Lean compile, no commit.
- Open for others: the Lean edit of F-1; clam.py rerun on a widened box (F-4); pin the two checks; correct PREMISE_AUDIT "0 found".
