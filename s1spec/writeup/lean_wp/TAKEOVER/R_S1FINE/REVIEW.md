# R_S1FINE: independent review of S1Fine (Lean) and T/S1FINE (rows), Dec 26

**Verdict: SOUND WITH FIXES, nothing blocking.** S1_fine is proved from S1Facts alone and says what is claimed; the Cert1-3 rows (1035 PASS, 1 HAND, 0 FAIL) hold and reproduce. The sentence "the Newton step outside Lean is gone" is true for Cert1-3 only (F-1).

## 1. Lean (checked)
- `S1_fine : Fine S1`, S1 = the same `Classical.choose exists_S1` used in F3Ex/Main, ThetaL/R7Final, Main/Final. Only hypothesis of `fine_of_facts`: `S1Facts TailSet S`.
- `Fine`: (sig) |sigma_tip - c| <= DT/2^103 (2.8e-19); (tube) on each of the 115 pieces |k,m,p,q - mean polynomial| <= Rad (max 4.0e-19, 1.8e-19, 1.1e-18, 2.2e-18); (tail) TailSet from Sx=3375/128 with an amplitude of relative radius 3.2e-19. PM, PP, Wf, Rad all have length 115 by kernel evaluation, so no clause is vacuous.
- Data.lean holds no polynomials: PM/PP are those of S1Ex. Its numbers are checked by the kernel; where they came from does not matter.
- 8 source hashes = out/lean_sha.txt; logs rc=0 in dependency order; axioms propext, Classical.choice, Quot.sound; no forbidden token.
- I read Check, Cert, Cert2, Final, Tip, All in full, Sound only in part (the kernel checks it). I did not recompile. No aggregator imports S1Fine; no lake build; logs carry no hashes.

## 2. Changed programs
base, chart, e02, eit2, nl0 differ from S1LINK; every other row program is byte-identical.
- theta, q - sigma, ray deviation from the far end: same functions, correct bounds. 1500 points and balls against the S1LINK Newton profile: 0 misses.
- Tolerances 1e-20 -> 1e-8, 1e-40 -> 1e-12, nl0 midpoints: used in code self-tests only, never in a verdict. They could hide only a formula error below the tolerance; formulas unchanged. Acceptable.
- Adjoint in sigma: same ODE and data as Lean (Adj.lean). My own 400-bit integration: 2192 coefficients, all inside adj_A.pkl, difference <= 1.3e-34, ball radius 1.9e-20 [est: midpoint computation].
- tubecheck rc=1: explanation right. True |q-sigma|/(vr en^2) <= 0.978 for x = 29..46 (Newton profile). Leaving a script at rc=1 is poor practice (F-4).

## 3. Profile
- Built from the Lean numbers only, Taylor steps with a-priori box and order-101 remainder. No non-finite coefficient. My own reader of the Lean text (own.py) overlaps it at every compared point; it also overlaps the Newton profile everywhere on [0,80] (where one is not contained in the other, x > 70, values below 1e-50).
- Range: pieces to x=80; evaluation beyond raises an error.

## 4. Own recomputation (own.py, rows_own.py; profile read straight from Lean polynomials, no Taylor steps; psi3, h2 from the author's reader of the Lean text)
| row | own value | literal | room (rel) |
|---|---|---|---|
| CA1 | 32.000000000000000000 +- 6e-19 | 32.00000000001086 | 3.4e-13 |
| TipEncl | 2.249077651121063614 +- 6e-19 | [2.2490776505754, 2.2490776515195] | 2.4e-10 / 1.8e-10 |
| m00 | 3.3456459905126301 +- 9e-17 | [3.34564598129.., 3.34564600194..] | 2.8e-9 / 3.4e-9 |
| IR_d300 | all 1.7M cells <= literal; largest point value 3.0000144 | 3.000934511423112 | true room 3e-4 |
| nf12 | 2.0619608366013631 +- 9e-17 | 2.061961890736084 | 5.1e-7 |
| m01, m11 | -1.605722149605486, 1.405943254441864 | inside their Lean intervals | |
All PASS. IR_d300's "1.1e-8" is only where the author's subdivision stopped.

## 5. cells.py
True: it reads only Lean tables; those files are unchanged since the S1LINK run.

## Rerun of all row programs with NaN and disjointness made visible
All 16 jobs rc=0 (Dec 26, 17:03-18:11). Same 39 files, 1064 rows, every status and value identical to out4 (out/cmp_rerun.txt). Marker for a dropped NaN cell or disjoint enclosures: 0 times. The 5 UNDECIDED rows are first attempts with a PASS row for the same field in a refined file.

## Findings
- **F-1 (medium, scope of the claim).** The Newton step is gone for the Cert1-3 rows only. P2CERT C6 (part of the late-phase BaseCert) still reads S1LINK `prof_sf1.pkl`, `adj4.pkl` (c6base.py:2,11,109; check.py:32), i.e. chain.py. Rerun C6 on prof_A/adj_A. By the comparisons above no value should move visibly.
- **F-2 (minor, code).** chk.py sup1 (lines 49, 51) and bx.py bsup (71, 73, 76): `hi=h if hi is None or h>hi else hi` drops a NaN cell at the finest level, so a row could pass on it. base._tf keeps the first enclosure when two are disjoint. Inherited from S1LINK. It did not happen in any row (instrumented rerun). Make both an error.
- **F-3 (minor, rigour).** f3fine.py: for x = 0..3/16 the step runs backwards up to 0.249 out of piece 8, where the order-101 remainder was not enclosed. Size about 0.249^101; my integration agrees at these nodes to 1.3e-34. Start the grid at n=4.
- **F-4 (records).** tubecheck rc=1; not in an aggregator, no lake build, no pins; Lean logs without hashes; S1LINK summary still names the old source.
- Inherited, reviewed earlier: 153 rows have room <= 0 (literal identities, and drift coefficients covered by the room of another row).

## 6. What still rests outside Lean for S1 and f3
1. Taylor steps and ball arithmetic from `S1_fine` (python-flint).
2. Values of f3: integration of the linear adjoint equation (existence, uniqueness and definition are in Lean).
3. The row programs: transcription of Lean statements (leanx reader), their hand reductions (Taylor quotients at alpha -> 0, coefficient majorants, monotonicity).
4. The chain.py profile, still behind P2CERT C6 (F-1).
Existence of S1 and f3, sigma_tip, the tail and `int_W_integrable` (the HAND row, CertRed) are in Lean.

## Not checked
No Lean compile; Sound.lean not read in full; unchanged row programs not re-reviewed; compare.py's 1036 fields not mapped again to Lean by me; psi3/h2 reader shared with the author; f3 rows not recomputed beyond W itself.
