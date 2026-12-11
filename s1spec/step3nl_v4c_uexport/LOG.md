# u_export stage log (tag v4c_uexport)

Real timestamps from `date`.

- 2026-12-09 18:08:00 Started. Read U_GATE_REPORT.md, u_replay.py, u_exact.py, u_sweeps.py, base/gate_core.py, g_K.py, g_ghat.py, d1_export format. Created step3nl_v4c_uexport/{tools,out,logs}; frozen copies of U_GATE tools (sha256 = U_GATE SHA256SUMS / base_SHA256.txt, asserted at runtime). Wrote tools/u_export.py.
- 2026-12-09 22:56:12 dev1 done (rc 0, 485 s, 86 MB): kill PASS, K2 min 1.0100703, U-fine rooms 1.0000022/1.0000102/1.00077, Ghat22 342768.35, Z1R 0.508289. Testing replay_v2 + gen_numu.
- 2026-12-09 22:57:29 Fixed two replay-check artifacts (printed ball 1e-20 wider than raw double; Gamma1 literal finer than a double -> exact decimal raw). Added make_spec_patch.py (dry-run applies). Starting production chain tools/run_all.sh.
- 2026-12-09 23:04:13 run1 aborted at Gamma1 raw: UX.dec_up starts from a float (cannot go below 4+2^-50). Added exact dec_exact (arb man_exp). Restarting chain.
- 2026-12-09 23:23:28 Production chain done: u_export run1/run2 (497/500 s, 86 MB) identical mod argv; replay_v2 x2 PASS identical; gen_numu x2 identical; Spec patch written (dry-run applies). numerics_table read_raw: 164/164 tags ok. Manifest v39 72bf1de5, bhat101 348425e4 unchanged.
- 2026-12-09 23:24:10 UEXPORT_REPORT.md written. Verdict PASS. Not pinned.
