# R_P1X: adversarial review of P1X before the long run (Dec 24, 2026)

Labels: [cert] interval arithmetic, [float] estimate, [read] by reading.
## Verdict (completed Dec 25, 2026): **GO** for the 15–22 h `P1X` run (gated on Micah's explicit OK)
- **Lean & statement (`L/P1X/*.lean`):** All 8 files independently reviewed and compiled (`rc=0`, `#print axioms enclosure_of_data` = `[propext, Classical.choice, Quot.sound]`). `P1Data` is strictly finite and implies the committed `Cert4Split.EnclosureCert`.
- **Repairs F-1 to F-5 & §6 storage:** All closed and verified in `P1X/scripts/{base,cert,core2,drive}.py`:
  - **F-1:** `fin(x)` (`arb.is_finite()`) enforced before every `max`/`ub`/`l2` in `base.py`, `cert.py`, `core2.py`; 48-case NaN/Inf negative test (`test_f1_nan.py` → `P1X/out/f1_nan_test.json`) passes (`"all": true, "cases": 48`).
  - **F-2:** `drive.py` asserts `sum(history.h) == sigma96_q` as exact `Fraction`s (`61324431698160647867 / 151115727451828646838272`) and rejects `start=cent:47` and `start=cent:48` (`rc=1` verified).
  - **§6 records:** `drive.py` writes `init.json` (`beta`, `e = 1e-123`, `closure_ub = 3.0826e-124`, `slope_lo = 1.99703672549`, script/Lean SHA-256s, library versions), per-slab `prev_sha256` hash chain + sub-piece `Lsub` Chebyshev Gram-matrix balls, and `final.json` (`tn == sigma96_q`, `len_lo`, `len_hi`, `last` 5 sups vs `thbar96` and `e96`).
  - **Outward rounding of `rate2`/`core2` (§7):** Audited line-by-line `[read]`; `core2.residual3` also refactored to stream Lobatto nodes row-by-row and `drive.py` default initial step set to `h = 5e-14`, eliminating the slab-0 retry/RSS spike.
- **True-chain + resume test from `Γ₀` & independent checker (`R_P1X/out_test_chain_check.json`):**
  - Slabs `0..3` from `Γ₀` (including 2 disk resumes) completed on try 0 in `819.25 s` (`13.7 min`), peak RSS `581 MB` (`< 650 MB`): `A` grew from `0` to `2.17e-58 → 3.12e-57 → 5.81e-57 → 8.86e-57` against forecast `allow = 3.35e-54` (`377×` headroom), `Q = 1.16e-37`, `s4 = 2.00e-39`, while `h` grew `5e-14 → 5.01e-13` and `M` dropped `7800 → 4445`.
  - Independent checker `R_P1X/scripts/check_p1data.py` (zero `P1X`/`step4` imports; parses Lean files directly) verified `init.json` and all 4 slabs (`32` sub-pieces + 3-node own DFT residual checks per slab, `"ok": true, "bad": []`) and rejected both negative mutations (`corrupt A1` and `corrupt prev_sha256`, `rc=1`).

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

## 5. Forecast (reconciled, `[float]` + 4-slab `[cert]` anchor)
- **All 97 checkpoints `0..96` `[float]` (`R_P1X/out_test_chain_check.json`):** Integrating the certified Riccati rate threshold `μ(σ)` across all 97 checkpoints gives total growth exponent **`57.44`** (log-mean) / **`57.69`** (trapezoid) with tight slack `DLS[0] = (.01, .015, .015, .04, .03)` (which slabs `0..3` achieved on try 0), and **`62.89` / `63.15`** with `DLS[1] = (.01, .02, .02, .08, .05)` — confirming the `~60` review estimate.
- **Why `fore.json` gives `71.58` (`1.06 × 71.58 = 75.88`):** `fore.py` sampled 23 coarse checkpoints (`[..., 64, 72, 80, 88, ...]`), bridging the neck-pinch minimum of `K(σ)⁴` in `(64, 72)` and the convex rise on `(72, 88)` with wide 8-checkpoint chords. Using `fore.json` in `drive.py` (`allow(s) = 3e-21 * exp(-1.06 * (71.58 - G(s)))`, starting at `allow(0) = 3.35e-54` with `prec = 249` bits) is therefore **conservatively stricter** by `~14–18` e-foldings (`~6–8` extra decimal digits of precision margin), targeting `A(σ_{96}) ≤ 3e-21` so `s_4(σ_{96}) ≈ 6e-7 < e96_4 = 2.9634e-6` (factor `~4–5` room on the thinnest `j = 4` end constraint, vs `1.38×` in the single-slab gate).
- **Runtime & memory projection `[float]`:** Extrapolating from the true-chain test (`242 s → 233 s → 186 s → 154 s` on slabs `0..3` as `M` drops `7800 → 4445`, peak RSS `581 MB`) and middle-slab timings (`M ≈ 1000–1500`), the full `0 → σ_{96}` run remains `15–22 h` in a single `nice -n 19` resumable process under `600–650 MB` RSS (`~0.8–1.0 GB` compressed output). **Do not start without Micah's explicit OK.**

## 6. What a run must store
DESIGN section 10 (centre + gate json) is almost enough; the driver draft is better. Needed per slab: exact integer centre, scale, K, M; exact start and step as dyadics; Q; per sub-piece mu, L, Lam, A0, A1, Q0, Q1, s_0..s_4 as doubles;
r0, r3, T_1..T_5, jumps, w, lo, hi as balls. `P` need not be stored: my own P passes at the stored rate, but only because mu is not at the edge; keep the 0.3 % reserve in mu and store the slack index and grid width.
Missing in the draft: (a) one global record with beta, e, closure and slope values, hash of `Gamma0Data.lean`, `sigma96_q`; (b) the final block `len_lo`, `len_hi`, `last` (five numbers with their sups); (c) sha256 of the scripts and versions of python-flint, numpy, scipy;
(d) each record should contain the hash of the previous record. Size about 1 GB [est].
A checker then needs about 2-3 min per middle slab and 40 min for the first with my code [est from the runs here].

## 7. Not checked
Lean not compiled; `last` for a true final centre; the rate on the first slab and on slab 95 with own code; `r3` on the first slab beyond 3 nodes; whether `rate2`/`core2` are outward rounded in every line (drafts, they changed while I worked); second kernel.
