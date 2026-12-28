# Independent review of unit P1F / P1FIN (finite early-phase premise)

**Verdict: SOUND, no blocking finding.** `P1F.P1CertF` is a finite premise, it implies `P1X.P1Cert` as used in the main theorem, and the programs test the formulas that the Lean text states.
My own program confirms run1 on every clause of the slabs it covered (section 4). `rate`, `r0`, `r3` on the other slabs rest on the author's programs plus my reading of them.
I did not recompile Lean.

## 1. Lean text -> programs
Line numbers: L/P1F and T/P1FIN/scripts. "=" : same formula, index, range, sign, constants and rounding direction, compared by reading; the last column says whether my own program also evaluated it.

| Lean clause (Cert.lean) | program | result | own program |
|---|---|---|---|
| shape, n_pos, h_pos, inS, a, b (77-84) | fields.slab 60, 92 | = ; the pieces of one slab tile it, slab ends meet exactly | all 69 |
| t0, tn (78, 79) | 90, 95 | = exact rationals | all 69 |
| arith (82; P1X/Step Arith, eps = 1/1024) | arith 35-54 | = all clauses, incl. cc1..cc5, `s 5 = 0` | 4920 pieces |
| T (85, l1T) | 63 | = weight n^(j+1), +1 only at j = 0 | all 69 |
| Nd, r0, r3 (86-89, rs 72; Resid coefficients) | 9-18, 77-86 | = nodes 0..Nd inclusive, factor Nd/(Nd-3K), all modes 1..3M | see 4 |
| sp, rate (90, 91; dl 66, sm 68) | rate_f.slab, piece 90-103 | = all r < sp, mu of the piece, step 1/(Q sp) | see 4 |
| jump0, jump5 (92, 93) | 75, 93 | = ; inside a slab dl2 = 0 because both sides are the same centre at the same time | all 69 |
| Nq, tau, close, slope (95-98), beta_mem | closure.py | = midpoint nodes, rerr with cutoff 7800 | yes, other Nq and tau |
| start0, start5 (99, 100) | 90, 91 | = factors 2e and 64e | yes |
| w2, mean, len_lo, len_hi (101-104) | 64-74, lens 99-124 | = incl. x/0 = 0 in the primitive; hi with +dm in the lower bound | all 69 |
| last (105) | 95 | = 5 levels | yes |
| SignsF | closure.py | = same b2_lo_q, b2_hi_q as ClosureSigns | yes |

| Lean (RateF, RateQ) | rate_f.py | result |
|---|---|---|
| Wk, t2, a0, a1, ar (73-95), me, mv (170-173) | Slab.cell 21-41 | = |
| fp, fe (115-119): order 6, hh^6/720, lp(p+6), a1 at p, p+1, l1 p+2 | certify | = |
| herm (206), Pc (237) with min/max index, xc, hw (234, 235) | certify | = |
| pb, pa, pS, eb, er (RateQ 142-155), EE = 1024/1023 | certify | = |
| mc, rd, low, Piv order 1, 0, 2, 3 (67, 93, 156-161) | certify | = strict positivity of all four pivots |
| H0, xi0, xin, mono, left, right (EndOK), cell (259-265) | certify, endok 45 | = nodal test in exact rationals |

No mismatch found. The strict/weak inequality is `upper < lower` or `upper <= lower` in the safe direction everywhere.

## 2. P1CertF
- `P1CertF = exists D : DataF, D.OK`. `DataF` holds numbers, sequences of numbers and slabs of coefficients. Every clause is an inequality between finite expressions in them (sums, cos, sin, exp, pi, sqrt).
  No quantifier over functions or over a continuous variable, no derivative, integral, measurability or continuity clause.
- Witness: centres and numbers are run1. The nodal data (V, V1, V2), grids, q and the time splits are not stored; rate_f.py makes them again in floating point and certifies them in ball arithmetic.
  This is acceptable: any floats that pass are a witness and are used as exact dyadics. It is not a stored witness: another BLAS or numpy can give other floats. My rerun with the same proposal
  routine gave the same cell counts and the same smallest pivots to 9 or more significant digits. See F-2.
- `SignsF -> ClosureSigns` is proved, with the same interval, so SignsF is the stronger premise. It holds: value +1.62494e-23 at b2_lo, -1.62508e-23 at b2_hi, quadrature error 1.1e-169.

## 3. Lean side
- By reading: `node_sup_vec` needs degree < nodes, given by clause Nd; the rectangle rule needs only Nq > 0, tau > 0, with the aliasing term in rerr; EE needs eps < 1; q > 0 and hw > 0 are clauses or follow from mono and H0.
- `finiteF` is the P2W3 theorem with `P1X.P1Cert` replaced by `P1F.P1CertF`; `finiteFS` also replaces `ClosureSigns` by `SignsF`. All other premises and the conclusion are textually identical.
- Hashes: all files match T/P1FIN/snap/final/SHA256.txt. No forbidden token. 12 axiom guards with the three standard axioms. No source is newer than its olean and the import order of the oleans is consistent.

## 4. Own program (scripts/base, light, close, resid, rate, extra)
Written from the Lean text; does not import fields.py, rate_f.py, closure.py, fcore.py or own_lib.py. `rate.py` imports only `riccati` from R_RATE/rate_own.py, as an untrusted proposal. Its fields, cell matrices,
pivots and end tests are my own. (`extra.py` imports rate_f and fcore only to test them.) Lean data are parsed by an own token scan (3761 and 2800 modes, every chunk used once).

- **light.py**: 69 of 69 slabs, 4920 pieces, all pass. Jumps, start and last use exact integers. Closest rows: growth 9.3e-10 relative, QLam 4.7e-9, Qr 9.3e-10, int 1.7e-5
  (numbers the driver chose just above the bound; arithmetic error is far smaller). Length window: room 1.460e-15 on each side of a width 2.92e-15. last: at most 2.2e-3 of the bound.
- **close.py**: Nq = 40000, tau = 1/100: |C| = 3.0826e-124 <= e = 1e-123; slope 1.99703672549 >= 3/2.
- **resid.py** (self-test: exact rational double sums, and the PDE residual evaluated directly at a point): slabs 0, 1, 2, 23, 45, 49, 58, 63, 66, 68 pass, 4K+1 nodes each.
  The largest sqrt(rs)/r is 0.565. The bound agrees with the author's to 14 digits.
- **rate.py**, all pieces of slabs 0, 2, 23, 38, 41, 45, 49, 55, 58, 60, 63, 68: 653 887 of 2 766 974 cells, all pass. Smallest pivots as in the author's file (slab 49 piece 37: 0.00119668; slab 68 piece 112: 0.00197169; slab 38 piece 44: 0.00147602).
  Largest relative radius of a pivot: 1.6e-16, so the thin rows are decided by 12 or more orders.
- Independent of Lean's cell formulas: the quadratic form `Rate.form` sampled from first principles at 4000 random (t, x, piece of time) of slab 49 piece 37: largest scaled eigenvalue -2.3e-4 [float].

## 5. The thin pivot 0.0012
The "slack" is only the scale in which the program reports the pivot, and the source of q = 1/sqrt(slack). In Lean the clause is `q > 0` and four pivots `> 0`; nodal P, grid, q and the split sp are existential.
So it is a free choice. Checked: for the same piece (slab 49, 37) the ladder step with finer grid gives 0.293, with two time cells 0.657, with four 0.691. The value 0.0012 is the first ladder step that passed, not a limit of the problem.

## 6. NaN and negative tests
- python-flint: `arb(0,1)**2 = nan` confirmed. fcore uses x*x (gives [+/- 1.01]); `**2` on balls occurs only on exact doubles. fcore `le`, `lt`, `sq` raise on a non-finite ball.
- Rejected by both programs: smaller mu, mu = nan, bumped P node, nan in V, wrong end sign, reversed V1, first and last grid node moved, grid out of order, nan in k0, a jet, a1. nan in me, mv, lr: rejected by the author's program.
  (Try 1 put a nan at an index that no cell reads; both accept, correctly.)

## Findings
Blocking: none. Major: none.
- **F-1 (minor, records)** T/P1FIN output has no per-piece minimum and does not name the thin piece; only the slab-wide worst is stored.
- **F-2 (minor, records)** The witness for `rate` is not stored or hashed. For a pin stage, record numpy/BLAS and python-flint versions, or store sp, ladder level and a hash of (grid, V, V1, V2) per time cell. Today a rerun is the witness.
- **F-3 (minor, wording)** "run1 satisfies P1CertF" is a certified computation outside Lean. The coefficients are not in the Lean files. The trust base is python-flint, the programs and the reading Lean -> program.
- **F-4 (owed)** P1F is not in an aggregator that I saw built; a full lake build is still to do. The files are not committed.

## Not checked
- No Lean recompilation; axioms and statements were read from the text and guards.
- Own `r0`, `r3` and `rate` on the remaining slabs (author's programs and R_RUN1, R_RATE cover them).
- The proofs inside L/P1X and later units; the theorem's other premises.
- That `riccati` is good: not needed, it is only a proposal.
