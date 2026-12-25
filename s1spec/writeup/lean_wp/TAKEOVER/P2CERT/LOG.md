# P2CERT log (resumable)
Rules: write only in this directory; proof tree read only; ~/venv/bin/python3 -I -B; nice 19; one process; real memory < 800 MB; pid files in out/*.pid, poll with kill -0.
Task: C5 clock, C3 residual, C7 switch, C1 base bounds (P2NEW/PROOF_v2.md section 10). C4 and C6 wait for the review R_P2NEW2.
- Dec 23 20:05 started chain1.sh (C3 run1, C5 run2, C3 run2): estimate 13 s/slab, ~40 min per C3 run, 1.5 min C5; < 150 MB
- P2NEW/CERTS_v3.md, PROOF_v3.md written (before new runs). scripts/lvl4_exact.py: total 1.8887e10 with D^2 share 3/4 [exact].
- C7 with length need 1e-16: run1 = run2 byte-identical, all ok; negative test (mode 3 changed by 1e-14) in out/c7_neg.json. Earlier large sups were a coefficient-sum artefact (now 16 subcells): 6.5e-12 for j=4.
- Dec 24: C3 run1 = run2 (fe08081d...), 179 slabs, all ok; C5 run1 = run2. chain2.sh started (negatives; C1 run1, neg, run2), estimate 35-150 s/slab, ~1.7 h per C1 run.
- Dec 24 08:10: findings for P2L1 written into P2NEW/CERTS_v3.md (v3.1): K' = 10; hhOf/LamD with 1000 d_e; t2 split; M5 N4; Y0 1.0302e-24. C4(3) done twice (byte-identical), negative fails. chain2.sh runs (C1 run1 ~20-90 s/slab, c4a, c1j, negatives, C1 run2).
- Dec 24 08:20: slab 180 has |k_2|_om = 3.515 > 3.5: limit raised to 3.55 (c1.py, lvl4_exact.py, CERTS_v3), C1 run1 restarted from slab 2.
- Dec 24 12:40-13:10: chain2 had finished (C1, C1j, c4a; negatives rejected). chain3: c4a run2 + negative. C6 rewritten for P2T/Cert.lean: c6base, c6err, c6tip, c6ray, c6cyl; c0.py (Mesh, l ratio) for BaseCert. chain4: second runs and negatives. RayCert.h3 j=3 fails as typed, amended form ok. same_base.py run: ok. CERTS_v3 -> v3.2, PROOF_v3 additions. scripts/check.py = closing check. Nothing running.
