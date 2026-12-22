# LOG (resumable)
- Dec 21: dir created. Plan: common.py (pins, exact compare, Lean text snapshots), s1_arms.py (TipEncl, TipS, Arm*, GS2*, agC/agS), step4_clock.py (lam1, t1), misc_checks.py (launch c2/c3 direct cover, LAMT/MODA, hd_* step majorant), run_all.sh (double run).
- s1_arms.py done, first run OK: TipEncl 2, TipS 5, ArmEndS 2, ArmRampS 3, ArmCoreS 4, GS2Cells 1, GS2Sups 8, NumModFF.agC/agS: all certified, 0 fail (out/s1_arms.json, 57e26166498e673b, 8 s, 148 MB). (th0 assert rad relaxed 1e-15 -> 1e-11: a normalisation check; the value |th0| is subtracted from the turning bound.)
- next: step4_clock.py, misc_checks.py (launch c2/c3, LAMT), run_all.sh double run, tags, report.
- step4_clock.py (4 rows), misc_checks.py (43 rows), mk_tags.py done; run_all.sh double run identical; 74 tag trial OK; PREMISES_REPORT.md written. DONE.
