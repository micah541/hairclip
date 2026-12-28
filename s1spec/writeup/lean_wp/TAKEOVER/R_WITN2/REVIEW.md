# R_WITN2: review of L/P2W2 and T/WITN2 (Dec 26, 2026)

**Verdict: SOUND WITH FIXES. No wrong or false clause found; one small coverage gap in the programs (F-1), closed here by a separate certified check.**

## Findings
- **F-1 (small, fix the program; Lean unchanged).** `TimeM.dO` asks, for y in [16, 1.9 l], the damping inequality with the `Q` term dropped. The knots do not contain 16: the element [15.3484, 16.5245]
  is treated only by `damp_in` of c1.py, i.e. with the `Q` term kept. For y > 16 that is the weaker statement, so no program certifies `dO` on [16, 16.5245]. DESIGN.md:89 says `dO <- damp_in, damp_out`.
  My check `scripts/dO16.py` [cert, all 179 slabs, whole slab time, the programs' Taylor models]: left side minus right side <= -3.03. So the clause holds with large room; add this check to c1.py or to the chain and pin it.
- **F-2 (records).** WITN2/snap/*.log carry no source hashes. The 9 files equal snap/SHA256SUMS and the oleans are newer than the sources, but the logs alone do not prove which text was compiled. A `lake build` settles it.
- **F-3 (wording).** `rows.json` ratios 1.0 for mu, Lb, uk, z1, z3, z4, zd are upward roundings of the same formula, correct. The smallest true room of a row condition is hD 1.0005, l1 1.0027, gk 1.0101, hPhi 1.0204.

## The seven questions
1. **Clauses vs programs.** By reading, every clause matches its program in function, index, powers of l, weight, range and rounding, except F-1. By numbers: item 7.
   *One grid*: enough. My evaluation uses ONE grid per time (common refinement of elements, weight nodes, 0.1 l, 0.98 l, l, 1.02 l and reflected points) for all clauses at once and all hold.
   By reading: integrals are additive; sums with `wA (x j)`, `u`, `kw` only decrease under refinement, because end values and window suprema improve; zone ends are grid points at each fixed time.
   *Base definitions*: my own evaluator, written from P2K/Base.lean and Spline.lean, reproduces the norms; the relation d theta_e/dtau = int dk/dtau + k(l) l' holds to 1e-124.
2. **Satisfiable, no hidden quantifier.** BaseCertM quantifies over slabs, times, points, cells and finite data only. Dropped against BaseCertN: `slab`, `size`, `finWt`; all three are derived in `baseCertN_of_M`. The other 14 fields are the same text (own diff).
   Still not finite tables: coer, joint, clock, rate, start, fin (unchanged, reviewed earlier).
3. **Rows** [exact, own code, all 179 slabs]: `Row.of` covers the 50 fields once; all rows satisfy my transcription of `Row.OK`; every entry is on the safe side of the certified decimal it comes from. The numbers taken from c4n2 (m, rm, f, j2, dX, g1..g4, a2) are exact rationals built from upward values, not floats.
   Extra check: c4n2 computes the zone majorants with its own factor, not with the row's `Lb`; it is larger than the Lean factor on every slab (smallest ratio 1.00006), so the tables cover the Lean majorants.
4. **WtCert.** All 27 formulas transcribed again. Own maxima [float] lie just below those of wt2.py (ok3: 0.997777 against 0.998558). Own adaptive interval check [cert]: all 27 fields hold, 1055 boxes.
5. **Reflection.** The hypotheses of `RB` follow from `tk 0 = 0` and the mesh condition for every SlabData: k'(0)=k'''(0)=0 and k'(l)=k'''(l)=0 hold by definition of the nodal values; no extra premise.
6. **NaN, axioms, tokens.** c4n2 raises on non-finite balls; wt2 counts a NaN as failure. No sorry, axiom, native_decide, set_option, heartbeat or recursion change in the 9 files; guards list only propext, Classical.choice, Quot.sound. Conclusion of `hairclip_blowup_finiteM` identical to `finiteN` (diff: only name and the premise hP2).
   Double runs of c1, c3, c1x, c4n2, wt2 are byte-identical.
7. **Own evaluation of TimeM** [float], slabs 2, 3, 25, 80, 130, 174, 180, 3 or 4 times each (27 times, ends included): all clauses hold. Thin ones as expected, value <= row: K3, gk, kwn, s1, s2, R2, gx down to 1+1e-7 or less (these are sharp norms rounded up at 7 digits); H2 1.017, H1 1.012, kk2 1.012, g4 1.0033, kap 1.018, dI margin 0.0197, br margin 0.0012.
   Negative control: at a time before the start of slab 2, 7 clauses fail.

## Not checked
- No rerun of c1, c3, c4n2 themselves; suprema over time between my sample times rest on them.
- No Lean compile or lake build; proofs in TimeC and Refl read, not re-derived line by line.
- Premises unchanged from BaseCertN (coer, joint, clock, rate, start, fin).
- The stored numbers were read through lean_link.lean_data; dO16.py uses the programs' own Taylor models.
- L/P2W3 and T/WITN3 ignored as instructed.
