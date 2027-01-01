# R_REDUX3: independent review of L/Redux3 (finiteFJ, finiteFK), 2027-01-01

**Verdict: SOUND, with small fixes to records and wording. Nothing blocking; no false or vacuous clause found.**
No Lean was run here. The lake build HK26 (Redux3.MainK) was still running and had no result when this was written.

## Findings (all low)
- F-1 `REDUX3/scripts/breaks.py:29-30`: piecewise definitions are excluded by a file prefix and by short name, and the search does not look for max/min/abs. That can hide a new one.
  My own closure (`pw.py`) found no missed real breakpoint today. Fix: full names, and include max/min.
- F-2 `REDUX2/REPORT.md` 7a, F-2 item: says "all |alpha| <= 2.5e-4". Clause (`Redux2/AlphaFields.lean:142`) and program (`tame60.py:5`) use |beta| <= 1e-3. The program is right, the sentence is not.
- F-3 `REDUX2/REPORT.md` 5b says "completely listed"; missing: (a) splitting of domains at breakpoints, on which all Taylor/quadrature remainders rest; (b) collapse of a box to one end when a derivative has a sign
  (bx.py bsup, numu.bnb, `sliver_cert.py:53`); (c) trust in sympy (item 3) and in the Lean kernel with its big-integer arithmetic. The sentence "items 3, 4, 5, 6, 7 disappear together" is too strong: a generic
  evaluator still needs (a), (b) and a derivative rule. hP1, hP2, hSigns stand only in section 6; they belong in this list, as they are the largest part left outside.
- F-4 `HULL45/theta7/scripts/cert7.py:45`: the input filter looks for '/INDEP_CHECK/scripts/', so cert7_A.json records no hash of the S1FINE modules or of the profile. hash_records.json supplies them; fix before pinning.
- F-5 `REDUX2/out/e02_alin.json` still has two UNDECIDED rows (ALIN_W1B, ALIN_BB); the valid rows are in e02_alin2.json. `REDUX3/out/sliver_x3.json` mixes 20 negative controls (FAIL/UNDECIDED) with 4 real PASS rows. Mark both before pinning.
- F-6 (previous reviewer's tool) `R_REDUX2/e0t.py`: the log shows that `alin` and `c3s` crashed; and `R_REDUX2/lib.py km` has a crude tail (k 6.6 % too large at x = 34.25). Redone here with a better tail.

## Checked
1. **Statements** (script stmt.py + reading). Conclusions of FH, FI, FJ, FK token-identical. FI->FJ: hNET, hSW in square form, rest same. FJ->FK: only hHJW and hCells gone, no new hypothesis.
   `cellsCertN_A15`, `hjwCertN` have exactly the old types; CellsCertN/HJWCertN files unchanged against HEAD 2888d79.
2. **Squares** (reading + float). 10 of 84 fields and hd_EA1 of NumEIT, 1 of 41 of FluxShellNum changed; same domains; sq* are the old radicands; literals >= 0 proved, so sqrt_le_iff has no loophole.
   Own float sups: ratios to l^2 0.29-0.84 (out_sq.txt), all below the author's certified values.
3. **Quad** (reading, grep). Rounding upward, leaves cover the root boxes, conclusions are the fields themselves; only `by decide +kernel`; no native_decide, sorry, set_option, implemented_by, extern, unsafe; axiom guards standard.
4. **F-1..F-6 of R_REDUX2**: done. F-1: box 1/2 on cells reaching 26; own hd_EA1 h 6.00e-12, H 9.55e-10 [float] below certified 7.28e-12, 1.162e-9 and literals 7.98e-12, 1.303e-9. hd_A0, hd_B0: only the previous reviewer's float check, room 0.96.
   F-2: own max |k u0| on [0,60], |beta| <= 1e-3: 1.5403e-3 [float]; certified 1.5444e-3 < 1.
   Sweeps: own float recomputation of all 4 x 2817 entries and the 4 tail clauses: largest ratios 0.99774, 0.99729, 0.99990, 0.99037; no gap between grid and tail.
5. **The 68 clauses without comparison** (list: out_list68.txt, which also has the 6 partial ones). For each the producing program was read against the clause: none that I cannot confirm. In addition
   - own ball arithmetic: 18 c3_* (tightest 8.1e-8 relative), qD, int_W_em2s;
   - own exact comparison: theta tables (70 nodes, 69 cells) and all 9 multipliers of SpecCert equal the JSON data of the programs;
   - own float: sweeps, hd_EA1; previous reviewer's evaluator rerun with a better tail: alin, cdr, mstrip 01..22, c3s hold. M_STRIP_00, C3S_201/210/300 are below double precision; for them only the previous reviewer's 500-bit samples and the author's certified rows;
   - ALIN_W1B: my first value 7.0424 exceeded the certified 7.0405; it was a majorant, the real quotient is 6.8606.
   By reading only: ramp_chi, shell A0..A4/B22..B44/EQ4, core/sl/rm/sg2, alpha sums, C0Hb, strip, t_A0/t_B0, sliver (R_SAT sampled it earlier). hTh pivots and cf: previous reviewer's floats exist.
6. **REPORT 5b**: honest, nearly complete; see F-3.

## Not checked
Result of HK26; the certified programs were not rerun (their logs and reruns `*_x3` were read); S1 profile enclosure (R_S1FINE did it); hP1, hP2, hSigns; rows outside the lists above; clauses marked "agree" were not repeated.
