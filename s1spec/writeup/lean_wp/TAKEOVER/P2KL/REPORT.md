# P2KL: the coercivity lemma in Lean (Dec 24). Unreviewed; per-file compiles only, no lake build, no commit

**Result.** `lean/CWFlow/Hairclip/P2K/Main.lean`: `coer_P2`, `coer_zeta` (reserve 1/20, rate 3/50, feedback 8: statement C2 of P2NEW/FORMS_v3.md), `coer_P2_th` (reserve 1/2 for x >= 35).
20 files, 3579 lines (855 by hand, the rest tables), all rc=0, `#print axioms` = [propext, Classical.choice, Quot.sound], no forbidden token. Copies and hashes: snap/.

## Hypotheses of coer_P2
- `CoerCert k c X` (Defs.lean). For each of 466 listed time pieces and every s in it: `CellCert`, a 4x4 matrix inequality at every point of 70 cells of [0,35); `OutCert`, 35 < X, c >= 1/4, al >= 0 and five scalar bounds on [35,X].
  It mentions only k and its derivatives, c, X and the table numbers; no test function.
- 2 <= i <= 180, s in [-1,1]; that the pieces cover all these times is proved (`pieces_cover`).
- `Jet 3 X k`: k, k', k'', k''' continuous on [0,X], across the reflection point too.
- v: `Jet 2 X v`, v(0) = v(X) = v'(X) = 0. In `coer_zeta` v = zeta u with zeta twice continuously differentiable, zeta(X) = zeta'(X) = 0, u(0) = 0. The smoothstep cut-off of FORMS_v3 is of this kind.

**Fit.** The proof applies `P2.coer_of_tables` (P2/Coer.lean, unchanged); the conclusion uses `P2.Fint`, `P2.gf`, `P2.zjet` as they stand. The weight (Weight.lean) is proved to be a `P2.LogWgt`.

## The outer region
The 1.07 million interval tests of P2KA are gone. On [35,X] the table is an explicit formula, and Outer.lean + `psd_out` prove the 4x4 inequality for all x from:
|k| <= 7/125, |x k'''| <= 3/1000, |k k''| <= 1e-5, Q <= 17/25, (137/20) x k^2 <= al sqrt 35 + be x, c >= 1/4, al >= 0.

## Certification of the premise [cert, arb]
- scripts/cert_lean.py reads tables and pieces from the Lean files (hashes in the first record; equal to the final files). 179/179 slabs, 466 pieces, 97164 matrix tests, 1504434 scalar tests on intervals.
  Smallest relative margin of the outer inequalities .01276 (slab 67); largest Q(35) .65841 (limit .68). So the scalar tests are not fewer; they are now one-variable bounds outside Lean, and the matrix step is a theorem.
- Second run identical (out/cert1.jsonl = cert2.jsonl, f6bbe4c6...).
- scripts/check_defs.py: second transcription of the Lean matrix against the program at 6912 entries, largest difference 3.7e-29 (consistency check at points, not a certificate).
- scripts/neg.sh: be halved, or wrong table, in slab 67: the program reports failure (out/neg.log).

## What remains
1. Discharge of `Jet 3` for the real base: k'(l) = k'''(l) = 0 is needed at the reflection point. Checked at one time in slabs 2, 80, 180 only (values <= 1e-34).
2. The link "k, c of the Lean theorem = stored step-4 base" is the reader program (P2KA/scripts); not in Lean. The premise is certified for X = 1.9 l.
3. P2L1's BaseSlab works on a fixed interval [0,X_i] with 1.9 l <= X_i; the theorem here is on [0,1.9 l]. zeta u vanishes beyond, so the integrals agree, but that step belongs to the assembly.
4. Review; aggregation (`P2K/All.lean`), lake build; pin of out/cert1.jsonl and the scripts.
