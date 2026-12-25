# R_P1X: adversarial review of P1X before the long run (Dec 24, 2026)

Labels: [cert] interval arithmetic, [float] estimate, [read] by reading. No Lean was compiled by me.
@@VERDICT@@

## 1. `P1Data`: finite, checkable, true? Yes [read + own checks]

| field | finding |
|---|---|
| `run` (`Run (1/1024)`) | centres are polynomials in time times finite sine series: `cJ`, `csJ`, `dc` are automatic; `T`, `r0`, `r3` are sups over closed cells |
| `rate` (`Rate`) | one `P(x)` per time piece, 5x5 inequality for every x and s; "for all (y,v)" is over R^5, so it is a matrix inequality; `P` exists by the stored recipe. No "for all functions" |
| tip, normalisation | parameter pi, `theta(x) = x + odd series`, total angle 2 pi; length enters only through `mean`, `len_lo`, `len_hi`; same convention as `C1/Gamma0` |
| `β_mem`, `close`, `slope` | own [cert]: beta lies in the box, 8.1e-24 from both ends; closure integral 3.083e-124; slope integral 1.99703672549 >= 3/2 |
| `start0`, `start5` | own [cert]: 1.337e-118 and 7.758e-111, with 2e and 64e included |
| `tn` | sum of the 96 `history.h` = `sigma96_q` exactly [exact] |
| `last` | e96 with the sup of the centre difference; thinnest j=4 |
| junk values | `1/(1-eps)` with eps=1/1024 and `L>0`, `Lam>0`, `Q1>0`, `mu>=0` are fields; derivatives occur only for the explicit centres and for `P` with a differentiability field; integrands continuous. No trap found |
| contradiction | none: own data on two slabs satisfy the fields |

## 2. Lean proof
All eight files read; sha256 = `P1X/out/SHA256.txt`; logs rc=0; no `sorry`/axiom/`native_decide`; guard of `enclosure_of_data`: the three standard axioms.
The conclusion is the committed definition `EnclosureCert`, not a copy. `P1Sol` is the class of `Cert4Split/Statements.lean`; length comes from `(log l)' = -m` through `L_formula`.
The level-5 step is a first-touch barrier (all inequalities strict: `Q0<Q1`, `L^5 A1<Q1`, `2 r3<L^2 Q1`), so Q never decreases along the chain. No gap found [read].

## 3. Gate programs against the fields
Agree with the Lean text: sign conventions, the third x-derivative in `r3`, index shift of `T`, Lebesgue bound for the vector-valued polynomial, all modes up to 3M in the residual, whole (s,x) cells in the rate.
Findings:

- **F-1 (must fix before the run). A non-finite ball becomes residual zero.** `cert.residual2` and also the new `core2.residual3` use `max(m, g(..))`; in Python `max(0., nan) = 0.`.
  Test (`scripts/nan.py`, `nan2.py`): one NaN or infinite coefficient turns r0 = 1.7e4 into 5e-324, and `finite(r0,r3)` accepts it.
  In the new driver integer centres and `finite(T)` probably stop it, but nothing in the residual itself does. No stored gate number is affected (recomputed here). Repair: test every ball with `is_finite()` before `max`.
- **F-2 (stale data). The stored centres C_47 and C_48 use step lengths taken from rounded time stamps** (relative error -6.7e-16 and +4.4e-16), so their `int m` is off by 7.4e-18 and 5.1e-18, against an old radius of 4e-22 and a whole length budget of 3.0e-17.
  C_95 has the exact step and agrees with the old run to 2e-28. `gate.py` is corrected. Do not reuse C_47, C_48; assert sum h = `sigma96_q` as Fractions, per slab and at the end.
- **F-3 The gate checks one averaged rate per slab, Lean wants `Arith` for each sub-piece.** Costs below 1 %. Fixed in the driver draft (sub-pieces, propagated A and Q).
- **F-4 The rate grid ended at the double nearest pi**, Lean needs the real pi. Fixed in the draft (`rate2.py`: last node a ball, cell widths asserted positive).
- **F-5 Start constants 2e, 64e missing in the gate** (1e-122, harmless). Fixed in the draft.

## 4. Own recomputation (own code from the Lean text, `scripts/own.py`, e1, e2, e3) [cert]

| field | own | theirs |
|---|---|---|
| slab 47 `r0` | node maximum 6.3701e-38 (313 nodes), sup <= 9.01e-38 | 2.6875e-37 (their node maximum times Lebesgue factor 4.22: the same number) |
| slab 47 `r3` | sup <= 1.756e-31 | 5.238e-31 |
| slab 47 rate, time piece 0 of 32 (the worst, mu/K^4 = .333) | own Riccati function, own 5x5 elimination, 119911 cells to the real pi: verified at .3333 | .3333 |
| first slab `start0`, `start5` | 1.337e-118, 7.758e-111 | 2.751e-118, 1.690e-110 |
| first slab residual, 3 time nodes | 4.590e-43 (times 4.31 = 1.98e-42) | 1.978e-42 |

## 5. Forecast @@FORE@@

## 6. What a run must store
DESIGN section 10 (centre + gate json) is almost enough; the driver draft is better. Needed per slab: exact integer centre, scale, K, M; exact start and step as dyadics; Q; per sub-piece mu, L, Lam, A0, A1, Q0, Q1, s_0..s_4 as doubles;
r0, r3, T_1..T_5, jumps, w, lo, hi as balls. `P` need not be stored: my own P passes at the stored rate, but only because mu is not at the edge; keep the 0.3 % reserve in mu and store the slack index and grid width.
Missing in the draft: (a) one global record with beta, e, closure and slope values, hash of `Gamma0Data.lean`, `sigma96_q`; (b) the final block `len_lo`, `len_hi`, `last` (five numbers with their sups); (c) sha256 of the scripts and versions of python-flint, numpy, scipy;
(d) each record should contain the hash of the previous record. Size about 1 GB [est].
A checker then needs about 2-3 min per middle slab and 40 min for the first with my code [est from the runs here].

## 7. Not checked
Lean not compiled; `last` for a true final centre; the rate on the first slab and on slab 95 with own code; `r3` on the first slab beyond 3 nodes; whether `rate2`/`core2` are outward rounded in every line (drafts, they changed while I worked); second kernel.
