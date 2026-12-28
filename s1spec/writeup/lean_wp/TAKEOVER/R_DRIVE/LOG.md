# R_DRIVE LOG (independent review of the P1X driver before the long run)
- Read [read]: Main/Chain/Step/Level0/Level5(defs)/Time(defs), drive, core2, rate2, ricc, arith, cert, base, gam0, check_p1data, slab.py (N_arb, cheb_arb, teval_arb).
- Pilot = copy of drive.py with loose accuracy, no rates (scripts/mkpilot.py -> scripts/pilot.py, run dir out/pilot): measures distance of the true centre at sigma96 to thbar96 (field `last`), slab count, length block. Resume: `python3 -I -B scripts/pilot.py out/pilot`.
- Finding F-A: python-flint gives nan for `x**2` when x has midpoint exactly 0 and radius > 0; drive.py:132 l2u uses `abs(c)**2` -> false stop ("non-finite ball"). Seen in the pilot at slab 0. Not unsound. Patch: arb(c.abs_upper()) before squaring.
- Pilot finished: 48 slabs, 935 s, 287 MB. final.json in out/pilot.
- ckpt:90 test abandoned: the old checkpoint is off the smooth manifold (plateau in time coefficients); not a driver fault.
- out/late45: real drive.py resumed on pilot slabs 0..44 (A,Y set by hand, Aend=1e-17): timing of rates at the end, resume, failing `last`.
- late45: slab 45 (T0~150-180) ok in 187 s; slab 46 rate certificate FAILS at 2x64, 4x64, 8x64 sub-pieces with Nb=16384 (gate_95 used Nb=32768). Stopped; testing Nb directly: scripts/nb_test.py
- Done: late45 patched run, final_test, time_check; REVIEW.md written. Verdict GO WITH FIXES.
