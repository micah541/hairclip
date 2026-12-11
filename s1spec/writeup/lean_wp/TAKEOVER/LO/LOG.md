# LO log: late_open at bsCanon (F1 open, B3U(a) open, assembly)

- Dec 9: read ZG_REPORT, LU_SCOPE (U14), A3/A4 reports, ZGlueB4/F1, LemmaU/Spec, LateClosedInst, ContRay, A4Wire.
- Plan: LOF1.lean (gF1 joint continuity from U1dV, bsOfMod window, F1OpenObl at bsCanon via saHypT_bsCanon_wired +
  SA_theorem_holdsT (b) k=1,2 + leaf R2), LOB3.lean (memB3Ua variant with a<=1/4 instead of modAB; B3UaOpenObl at
  bsCanon with uCrude_statement+NumU premise), LOMain.lean (late_open_bsCanon).
- LOF1.lean: gF1_contOn_of_U1dV, gF1_contOn_bsOfMod. rc=0 first try.
- LOF1b.lean: xA_eq_gF1 (rfl), f1Window_of_SAHypT, a_le_quarter_ext, f1Open_bsCanon. Fixes: SA.N2supR2_nonneg name;
  hR name clash (ArmRampS vs MemReg) -> hRg. rc=0.
- LOB3.lean: lam_antitoneOn_q, lam_le_lam1_q, memB3Ua_eventually_of_le_q, b3UaOpen_bsCanon. Fix: missing hl1 (0<lam1)
  for a linarith. rc=0.
- LOMain.lean: late_open_bsCanon at bsConsts A15 tau1 hairK. rc=0 first try.
- Final per-file recompiles all rc=0, no messages (logs/); 9 guards std; token scan clean; snap/ + SOURCES_SHA256.txt.
