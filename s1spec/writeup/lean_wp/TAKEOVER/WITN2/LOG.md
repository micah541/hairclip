# WITN2 log (P2W2)
- Dec 26: start. Items 0-3 of the round; new files only in L/P2W2, T/WITN2.
- F-1: scripts/c4n2.py, out/c4n2_run1.json = run2 (sha b600bafa...), l1/sup l - 1 = 8.379e-9, l1_ok true. F-3, F-4: appended to P2CERT/REDUCTIONS.md.
- Item 1: P2W2/Row.lean (`Row.OK` decidable), RowData.lean (179 rows, `decide +kernel` in 6 groups, 255 s wall); scripts/rows.py = generator and exact replica; rerun identical.
- Item 2: Cells.lean (cell sums), Wt.lean (`WtCert`; scripts/wt2.py, two identical runs, 508400 comparisons), Refl.lean (reflection), TimeM.lean, TimeC.lean (cells -> SupCertN, Zone0F, Cert0F, Cert4F).
- CertM.lean `baseCertN_of_M : BaseCertM -> P2W.BaseCertN`; Main.lean `hairclip_blowup_finiteM`; scripts/compare2.py: only `hP2` differs, conclusion identical (out/compare2.txt).
- All nine files rc=0 through lq_hc.sh, guards [propext, Classical.choice, Quot.sound]; no lake build, not in an aggregator, not reviewed, not pinned. Snapshot snap/.
- Item 3: DESIGN.md (C6, C7: 1500-2200 lines [est]) -> stopped after the design. DESIGN.md also has the clause list with the program outputs.
- c1h.py/out/c1h_run1.jsonl: single run, not used by anything (c1.py gives the window bounds).
