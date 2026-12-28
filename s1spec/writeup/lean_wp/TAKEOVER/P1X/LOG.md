# P1X LOG
Dec 23: read all inputs. Idea under test: replace Fourier/Lohner P1 by L2+H^m energy comparison (same equation (T), c=<w^2>). scripts/g0.py = growth exponent.
Route decided (15:40): ENERGY route, no Fourier modes, no Lohner, no spectral certificate. z = th - centre on [0,pi].
 level 0: q(z) = -|z''|^2 - int(k^2 z+2wZ)z'' + int loc z^2, loc=w^2/2+k k''+m/2, Z = zero-mean primitive of k z. Weighted Hilbert-Schmidt bound (functions d,p). 
 total growth exponent sum mu*h [float]: true L2 48.2 (g0), weighted HS 89.8 (g3), constants d 143 (g2), crudest 199/524 (g1). True unstable 14.9.
 => price is DIGITS (cheap): start/early residual ~1e-58, late slabs ~1e-17. Residual is a coefficient sum. 
 level 5: H=d^3F0 = -t1^2 t5-6 t1 t2 t4-4 t1 t3^2-3 t2^2 t3-3 m t3+t4 S; interpolation Y_j^2<=Y_{j-1}Y_{j+1} constant 1 (parity); crude sup constants suffice.
 b2 must be localised (2 numbers at the midpoint + 2nd order Taylor), first slabs graded (3762 modes).
Next: gate scripts (scripts/gate.py), DESIGN.md, then Lean Hairclip/P1X.
g4: CONSTANT d per time piece is enough (p = mu-loc-(1+d)k^4/4 a formula): exponent ~100-130 [float]. No certificate functions at all. Adopted.
Level 5: no Gronwall, barrier: Y5<=max(previous, Q). Y_j <= L^j max(Y_0,Y_7/L^7) (log-convexity).
Dec 23 evening, after limit reset. t3 (first slab h=1e-13,K=48,M=5600,384 MB, ~12 min): r0*h=8e-49, limited by M (plateau of Gamma_0 1e-25 squared reaches n=7500). With HS rate (total 121-134, start 1e-75) M~10000 needed => run ~20 h. 
=> CHANGE: level-0 rate by a Riccati certificate (4x4 P(x), state z,z',Z,W=int Z), near true optimum 48 => start ~1e-45, middle ~1e-33. Lean side is SIMPLER (integrate a pointwise 5-variable quadratic inequality). scripts/ric.py float test first.
Lean: Jets (fixed, queued), Level0 (HS version, to be changed to Riccati: keep level0_id + nonlinear part), Level5 written. scripts/lean.sh = queued compile.

## Dec 24 (state for resuming)
- Route: energy method (levels 0 and 5) on the closed curve, Riccati rate. DESIGN.md written (sections 1-8), numbers to be completed.
- Riccati verifier works after changing the terminal weight to (3,1)K^3 and choosing slack `dl` and grid (`fine`) per slab. `scripts/gate.py` = one complete slab
  (solve, residual, sups, rate, closing, distance to checkpoint); `chain.py: close` = structure `Arith` of Lean (c2 has 2 pi now);
  `t5.py i Nb fine Q` = scan of the slack; `fore.py` = [float] exponent of the whole run (first run with the loose slack: 97.7, too large; tight slack is needed).
- Gate so far [cert]: slab 48 closed (K=48, M=1000), slab 47 closed (loose slack), slab 95 rate ok with loose slack, first slab: residual, start and rate ok.
  To redo: closing of 95 and of the first slab with the new chain.py, joint 47 -> 48.
- Lean written in Hairclip/P1X: Jets (compiled), Level0, Level5, Step, Time, Chain, Sol, Main (`enclosure_of_data : P1Data .. -> EnclosureCert`), not compiled yet.
  `scripts/scratch.py` joins them into Scratch.lean to see all errors in one compile (`scripts/lean.sh Scratch`, log out/raw_Scratch.log). Delete Scratch.lean at the end.

## Dec 24, later
- Slab 47 and 48 (M=1250, K=52): joint done: 48 starts at the end of the centre of 47; jump 2.4e-56, r0 h 4.9e-48 against the budget 2e-42 at that slab. [cert]
- `gate.py` took h from rounded time stamps: end of slab 95 was 3e-12 off checkpoint 96. Now h = `history[i].h` (exact). Slab 95 to be redone (g5.sh).
- First slab redone with M=7800, K=60 (g4.sh); budget there: r0 h below about 1e-54.
- Tight slack: exponent of the whole run about 72-75 [float] (fore.py).
- Scratch.lean: second round of fixes made after 30 easy errors of the first compile; result in out/raw_Scratch.log.

## Dec 24, 17:50
- Gate finished: first slab, 47, 48, 95 all close (DESIGN §9). len.py: length data OK. Scratch.lean rc=0, no sorry.
- Main.lean changed after that: length field uses L2 norms (`dm`, new field `w2`), Chain.lean got `run_nm`. Separate compile of the seven files queued: scripts/lean.sh Level0 Level5 Step Time Chain Sol Main (out/lean.log).
- Left: compiles, token scan, sha256, delete Scratch.lean + its olean/ilean, REPORT.md, handback. NO long run.
- Dec 24 18:05: all 8 Lean files compile separately, Scratch removed, REPORT.md written. DONE; wait for decision on the run.

## Dec 24 evening, round 2 (driver, checker, speed; coordinator message): long run waits for review R_P1X + user decision

## Dec 25 (Step 4 verification & R_P1X closeout; long run NOT started)
- Closed `R_P1X` F-1 (`fin()` non-finite ball rejection in `base.py`, `cert.py`, `core2.py`; 48-case `test_f1_nan.py` -> `out/f1_nan_test.json` `"all": true`), F-2 (exact `Fraction` `tau(96) == sigma96_q` assertion + rejecting `cent:47,48` in `drive.py`), and `R_P1X` §6 records (`init.json` at `N=32768, prec=512`, `prev_sha256` chain, exact Chebyshev Gram-matrix sub-piece length balls `Lsub`, `final.json`).
- Eliminated slab-0 memory/retry spike by streaming `core2.residual3` Lobatto rows one at a time and setting default initial `h = 5e-14` in `drive.py`.
- True-chain + resume test from `Gamma_0` (slabs `0..3`, `819.25 s`, peak RSS `581 MB`) passed on try 0 for every slab (`A = 8.86e-57` vs `allow = 3.35e-54`, `Q = 1.16e-37`), verified by standalone `R_P1X/scripts/check_p1data.py` (`R_P1X/out_test_chain_check.json`, `"ok": true, "bad": []`, 2 negative mutations rejected).
- `R_P1X/REVIEW.md` completed with **GO** verdict. **Waiting for Micah's explicit yes before starting the 15-22 h full run.**
