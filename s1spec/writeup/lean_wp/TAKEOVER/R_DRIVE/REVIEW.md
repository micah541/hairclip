# R_DRIVE: review of P1X/scripts/drive.py before the long run (Dec 26)

**Verdict: GO WITH FIXES.** No soundness error found in the certifying lines. Patches 1 and 2 go in before the start; 3-5 before or during the run (3 before).
Labels: [cert] = computed in arb by the scripts; [float]; [read] = by reading.

## What was run (about 55 min, one process, at most 310 MB)
1. Pilot (scripts/pilot.py = copy of drive.py made by scripts/mkpilot.py: same centre solver, jumps, controller, final block; looser accuracy; NO rates, NO error chain) from Gamma0 to sigma96_q: 48 slabs, 935 s, finished.
2. Real drive.py resumed on the pilot's slabs 0..44 with A = 3e-18 set by hand (out/late45): slab 45 closed in 187 s; slab 46 did not get its rate certificate at 2x64, 4x64 or 8x64 sub-pieces; I killed it by SIGTERM.
3. The patched copy (scripts/drive_patched.py) resumed the same directory: same centre residuals as before the kill, rate found with 16x16, 457 s, reached sigma96_q, and refused the final block as it must (A too large on purpose).
4. Checker's final block on both, and two mutations (out/final_test.txt).

## Field by field [read, plus the tests above]
| Field of P1Data | Driver | Result |
|---|---|---|
| tn | exact Fraction sum, last h = end - s | equal in pilot and late45 |
| beta_mem, close, slope, start0 (+2e), start5 (+64e) | gam0/init | ok |
| run: jump0, jump5 | exact dyadic centres, M may differ | ok |
| run: r0, r3 | residual3: all 3M modes, Lebesgue factor, aliasing tail, n >= K+1, third derivative | ok, every ball through fin() |
| run: T | l1 sums | ok |
| run: rate | rate2/ricc: interval LDL, real pi end cell | ok; weak point of the search, see F-1 |
| run: Arith | checked in arb after the float search | ok |
| w2, mean, len_lo, len_hi | arb balls plus dm | ok; final block tested |
| last | l1 bound of the centre difference + s_j | ok; final block tested |
Resume: pkl then json, each atomic; json is the done mark; the kill test passed.

## Will it close?
- Centre at the end [cert, for the pilot's centre]: distance to thbar96 = 1.04e-19, 1.07e-17, 1.73e-15, 7.8e-13, 1.45e-9 against e96 = 4.58e-15, 4.68e-13, 6.86e-11, 1.28e-8, 2.96e-6. Room x2000 at j=4. This was the untested risk; it is gone.
- Length [cert, pilot]: room 1.46e-15 on each side. The error term uses about 2 % of it [float, pessimistic].
- Error growth [float, scripts/chain_sim.py]: exponent 57-64, worst-case injection on every slab: s4 = 1.9e-7 to 6.8e-7 against 2.96e-6 (x4 to x15). At 72: up to 1.5e-6 (x2). Thinnest end constraint is j=4.
- Jumps enter once per slab and are already in the injection budget; precision at the end (128-145 bits) is enough.
- After the early slabs A may exceed `allow` (only a target, not a stop); this is seen in the simulation too and is harmless while s4 at the end fits.
- NOT shown by a run: rates together with the tight error target over the whole middle and end. That is what the long run does.

## Runtime
[float] 80-150 slabs, 60-450 s each: about 5-12 h; I expect less than the 15-22 h quoted. Disk below 150 MB. Memory: 310 MB in my runs (M <= 4200); the early slabs with M = 7800 were not rerun by me.
Checker with 3 nodes: 6-8 s per slab, under 20 min in all; with 65 nodes about 4-5 h.

## Findings and patches (none applied to P1X or R_P1X)
**F-1 (before start; not a soundness matter).** Near the end the rate search fails at the first or last sub-piece of a group. On pilot slab 47, group 1/2 fails, 3/4 and 7/8 pass; doubling Nb changes nothing. So the group length matters most, and the driver refines Qg first. It wastes many minutes per slab and can end in `Stop` (limit 2048 sub-pieces), which would repeat on resume.
```
-    while mh/G>.7: G*=2
+    while mh/G>.35: G*=2
-            if Qg<64: Qg*=2
-            else: G*=2
+            if G*Qg<1024 and G<32: G*=2
+            else: Qg*=2
```
Tested on one slab (46 of late45): works, still two failed attempts first.

**F-2 (before start).** python-flint gives nan for `x**2` when the midpoint is exactly 0 and the radius is positive; `l2u` then stops falsely.
```
-def l2u(v,p): return ub((arb.pi()/2*sum(((abs(fin(c))*arb(n+1)**p)**2 for n,c in enumerate(v)),arb(0))).sqrt())
+def l2u(v,p): return ub((arb.pi()/2*sum(((arb(fin(c).abs_upper())*arb(n+1)**p)**2 for n,c in enumerate(v)),arb(0))).sqrt())
```
**F-3 (before start).** The group count G is not stored, so the matrices P of the rate certificate cannot be regenerated from the records. In `rec=dict(...)`: `Q=Q,` -> `Q=Q,G=G,`.

**F-4 (checker; before its verdict is used).** check_p1data.py is separate code, no imports from P1X, but it does not cover every field:
- the `rate` field is not checked at all;
- r0, r3 are compared at 3 times only, not as a sup;
- it does not tie the numbers in N to the slab: r0 = 0 and mu = 0 in N passed its Arith check [test]. The driver does pass the right numbers [read]. Add in the sub-piece loop:
```
            Nq=Nlist[q]
            if not (Nq['r0']>=j['r0'] and Nq['r3']>=j['r3']): fail(f'link_r_{k}_{q}','N.r0/r3 below the slab value')
            if not Nq['mu']>=j['mu'][q]: fail(f'link_mu_{k}_{q}','N.mu below the certified rate')
```
  (T is already passed from the slab.)
- `ok` can be true for an unfinished run: require final_checked and sigma_reached == sigma96_q.
Until a separate rate checker exists, the rate field rests on rate2.py/ricc.py alone (read here, not recomputed independently).

**F-5 (minor).** If all 8 tries end in ArithmeticError, `rk` is undefined and the driver dies with NameError (resumable). Resume does not compare script hashes with init.json; do not edit scripts during the run without a note.

## Not checked
Lean files not compiled; no independent recomputation of the rate certificate; the true slabs 0-3 of the earlier test are not on disk; F-1's patch only on one slab; patches 3 and 4 not run; full-accuracy middle part.
