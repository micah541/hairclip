Sat Dec 26 15:53:02 PST 2026
- own_lib.py, check_run.py written; selftest OK; first run (v0) reached slab 42, slab 56 raised: python-flint (0 +- r)**2 = nan. Fixed (x*x), code frozen, full rerun from slab 68 down (out/run1; v0 in out/run1_v0_partial).
- neg.py: 26 cases; the s4 case had a perturbation (1e-6) below the driver's own pad (1e-4), changed to 2e-4.
- 20:15 full run finished 17:55 (69/69, all_ok); neg.py rerun: BAD tests 0; hashes identical after the run; REVIEW.md filled. (pgrep -f used once to read my own neg.py PID, checked through /proc.)
