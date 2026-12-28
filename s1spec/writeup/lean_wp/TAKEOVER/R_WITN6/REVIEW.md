# R_WITN6: review of M-1, L-1..L-4 (L/P2W6, T/WITN3 round 4), Dec 27, 2026

**Verdict: SOUND, nothing blocking.** Reading + own programs; no Lean compile (logs of the author: rc=0, sources = snap6, axiom guards standard, no forbidden tokens).

## 1. TipH.toD (reading)
- `TipD.lamv` (P2W3/Tip.lean:231) asks for `lamI` at `V s + v`, `b.ft j (X s) + p j` with |p j| <= D j, |v| <= Du. Its only consumer (Tip.lean:381) puts p j = a j - ft j (X s), v = (normal value) - V s, bounded by `TipCell.jets` and `TipCell.foot`.
  The move of the foot (|x - X| <= Dx) is already inside D j = u j + K j Dx and Du. So the exact foot, sx, dd in TipE/TipG were a detour that counted this move twice. Nothing real is dropped; `TipD` is unchanged.
- The new proof of `lamv`: |ft j(X) + p j - thP j(X)| <= D j + eps j (clause `jc`, X s in J c by `XJ`); tan_diff, factors q1, q1^2 <= Lp, Lp^2; UJ_near on the box P around the printed point; `val` at its centre. All hypotheses are clauses of TipH or of the cell. Correct.
- `val`, `box`, `tb`: explicit functions of (s, q) and, for `box`, four real numbers. They still contain k, m, p, theta of S1 and psi3, h2 with 3 derivatives (closed form pieces).
- `TipNum` still has the fields sx, dd; no clause of TipH uses them (cosmetic).

## 2. H tables (own parser and evaluators, exact D, whole cells, read from file)
| table | sha256 | cells | result |
|---|---|---|---|
| c6tipH | f2156854.. | 1005 | 101,265 comparisons, 73 kinds, 0 failures, no unused key; `val` 1.0009999, `G` 1.0010000, `P0`-`P3`, `W`, `M`, `tb` 1.001; lam room 316.0 |
| c6rayH, c6cylH, c6UH | 87bbcf39.. (ray) | 666 (chain 807) | 932,011 comparisons, 0 failures; yL 1.0002787, y0 1.00622, y1 1.00464, cyl y >= 1.00124, h3_3 2.411 |
| c7H | 6af0e540.. | 7100 | 0 failures; lam 1.0000202, t0 1.008768, t4 1.025424, c0 1.199, c4 1.110, V0/V4 1.000001 (L-2 done) |

Rooms of 1 + 1e-12 (hDx, hDu, jetD, hd, hdx, lo, hi) belong to numbers computed from printed numbers by upward rounding; the inequalities are exact there.
Unchanged numbers were rechecked too (nothing assumed from the G tables).
Negative tests (out/neg.log, neg2.log), one changed number each: 13 tip mutations and 4 of 5 ray mutations were flagged in the expected clause. The fifth (300.K.0 divided by 400) was not: the K bounds are loose (room >= 376 on every cell), so it was a badly chosen test; repeated in neg2.log: 665.K.0 / 400 and 300.K.0 / 1e6 are flagged; 665.K.1 / 1e5 is not, and rightly (own sup of |kappa'| there 7.5e-9 <= 1.3e-8; kroom.log). No mutation of the C7 or cylinder tables was tried.

## 3. One D (L-1): right, C2 included
Own exact reader (scripts/dx.py: pickle centres, 9 dyadic nodes, exact rationals; not t6/base.py, not exbase). scripts/chkD.py, all 179 slabs, 0 failures:
- data_baseD files = centres of the pickles; hashes of files and sources match baseD.json;
- 128-bit loader contains D: 1,661,751 coefficients (largest radius 9.9e-27);
- **C2 reader (STEP4_RECHECK/mybase.py) contains D**: l, ln lam, c~, 314,145 nodal and 734,616 element coefficients (elements 0..37). The element coefficients are formed with the Lean text of `ec`. The outer part of C2 (outq.py) uses the 128-bit loader.
Uniformity over the balls: every bound is made in arb with these balls as input, so it holds for each point of the balls. I searched the programs for places that drop a radius (`mid()`, `float`): cert.py uses it only for the exact centre of a time interval and for exact knots; tp.py and leaneval.py use centres as approximations with proved remainders; c1.py only for reported numbers; c1j.py uses the same centres (D itself). None found that breaks it.
So one D serves C0-C7; no rerun needed. This is containment of data; it is not a new check of those programs.

## 4. finiteFH
- finiteFG -> finiteFH: one token (`P2W5.BaseCertG` / `P2W6.BaseCertH`). Conclusion = hairclip_blowupF3S token for token (166 tokens). Premises: Cert1F, Cert2FS, Cert3_PointwiseTablesLM, P1CertF, BaseCertH, SignsF.
- CertForG -> CertForH: only TipG -> TipH in `fin`. LamG -> LamH: sx, dd, foot out; tb, box, val in; P0-P3 smaller.
- No clause of the six premises is universal over functions with a hypothesis on them. `RayG.val` has `p : N -> R`, only p 0..p 3 enter.
- Functions still occur existentially (the prover supplies them): Tay/TaySup/TayInt, ChartNum.ramp_chi, NumEIT.hd_*, RemL1 K1-K3. Integrals, sups and the S1/f3 enclosures: list of R_WITN5 item 5, minus LamG.foot.

## Findings
- LOW-1 (records): the base is not in the repository. Of the 179 pickles only slab_180.pkl is tracked; data_baseD (28 MB, 34 MB on disk) is planned to stay out as well (WITN3/LOG.md). BaseCertH is about this D, so a reader of the repo cannot rerun C0-C7. Commit data_baseD or publish it with baseD.json as its hash list.
- LOW-2 (records): out/SHA256SUMS_round4 checks (13/13 OK) only when run inside WITN3/out; say so in the LOG.
- LOW-3 (cosmetic): dead fields sx, dd in TipNum.
- Open as before: M-2 of R_WITN5 (S1 and f3 finer than S1Facts come from programs).

## Not checked
Lean compile / lake build; time clauses, C2-C5, joints as programs (earlier rounds); the readers of S1 (prof_A), f3 and psi3/h2 are partly shared with the author; the rows of the other five premises.
