# Verification of the finished early-phase data P1X/run1 against `P1X.P1Data`

**Verdict: run1 passes. r0 and r3 hold for all times of all 69 slabs [cert]; every clause of `P1Data` is covered by an independent program or by a stated elementary hand step.
"P1Cert holds, certified by computation" is justified, with the trust base of section 4.** It is not a Lean theorem without premises: the data are not checked by the Lean kernel.

Program: `scripts/own_lib.py`, `scripts/check_run.py` (hashes in `out/scripts_frozen.txt`), written from the Lean text only; no import from P1X, R_P1X, R_RATE, step4.
Everything is Arb with outward rounding; a non-finite ball raises and the slab fails.

## 1. r0 and r3 for all times [cert]

Centre `u = sum_{n<=M} c_n(s) sin nx`, `c_n = sum_{k<=K} C_kn T_k(s)`, C exact dyadics, `s = 2(sigma-s0)/h - 1`.
`res 0 = u_sigma - Rj c 0 = u_sigma + u'''' - F`, `F = k0 (S - k0 k1)`, `k0 = 1+u'` (even), `k1 = u''` (odd), `S` odd. Hence
`res 0 = sum_{m=1}^{3M} rho_m(s) sin mx`: a finite series, all 3M modes are used. `res 3` is its third x-derivative (`Rj_der`, `Fj_der` in Lean), so
`nm(res 0)^2 = (pi/2) sum rho_m^2`, `nm(res 3)^2 = (pi/2) sum m^6 rho_m^2`.
At one time the products are exact Laurent polynomial products in ball arithmetic (`arb_poly`), no DFT, no aliasing.

All times: `rho(s)` is a vector polynomial of degree `d <= 3K`.
*Lemma (M. Riesz).* `g` real trigonometric polynomial of degree d, `|g| <= g(p0) = 1`. Then `g(p0+t) >= cos(d t)` for `|t| <= pi/d`.
Let `R = sup_s |rho|_2`, attained at `s* = cos p*`, `e = rho(s*)/R`, `g(p) = <rho(cos p), e>`: `|g| <= R`, `g(p*) = R`. The points `p_j = j pi/N`, all integers j, have
the values of the nodes `j = 0..N` (g even, 2pi-periodic), and one lies within `pi/(2N)` of `p*`. So `R <= max_j |rho(cos p_j)|_2 / cos(d pi/(2N))`.
Used with `N = 6K = 2d`: factor `sqrt 2`, `6K+1` nodes per slab. The same with weights `m^3`, for `w` (degree K, factor `1/cos(pi/12)`), and for the l1 norms.
The driver uses another argument (K+1 nodes, Lebesgue constant, aliasing tails) and another evaluation (acb.dft).
Self-test (`out/selftest.txt`): `rho` against the literal Lean formulas (`Ff`, `Fj 3`, `Sx`, `mm`, `Rj`) with 40-digit quadrature, difference < 1e-29; the term `-3 mm t2` is visible.

**Result (`out/run1/fields.jsonl`, `summary.json`, frozen code):** 69 of 69 slabs, 4920 sub-pieces, final block: all pass, no undecided case. M = 500..7800, 187..373 time nodes per slab
(22437 in all), all 3M modes. 5724 s, largest RSS 261 MB.

| | stored / own upper bound, min | median | max | largest own bound |
|---|---|---|---|---|
| r0 | 2.281 (slab 15) | 2.527 | 22.2 (slab 65) | 2.44e-16 |
| r3 | 2.281 (slab 15) | 2.527 | 15.2 (slab 63) | 1.19e-5 |

The own bound contains the factor sqrt 2, so the stored values exceed the largest node value by at least 3.2. Link: `N.r0 >= r0(slab)`, `N.r3 >= r3(slab)` and `N.r >=` own bound on all 4920 sub-pieces.
Thinnest rooms of the other clauses (upper-rounded inequalities, so thin is not a risk in itself): Q01, QL, Qr 1+9.3e-10; QLam 1+4.7e-9; box 1.0001; A1/A0 growth 1.0022.
Final block: `|closureInt| = 3.0826e-124 <= e`; slope 1.99703672548876 >= 3/2; `last` room x460 or more (j = 4 smallest); length room 0.49999 of the box on each side.

Negative tests (`out/neg.txt`): 2 controls accepted, 25 falsified inputs all rejected, by the expected clause (3 cases: rejection by any clause required).
The most relevant one: an error added to the centre whose value and time derivative vanish at the three times s = -1, 0, 1. The residuals there are unchanged to all printed digits
(R_P1X's three-point test cannot see it); this program rejects r0.

## 2. P1Data clause by clause

Assembly. Index i = (slab k, sub-piece q), n = sum Q_k = 4920. `t i = s0_k + q h_k/Q_k` exact rationals; `c i`, `cs i` = the centre of slab k and its sigma-derivative, the same
functions for all q of a slab and defined for all sigma in R; `N i` = record N[q] of the slab with `a = t i`, `b = t (i+1)`, `T` = the slab's T, `s j`, `T j` = 0 for j >= 5
(Lean uses `s` for j <= 4 and T for j <= 4: `V 0..V 2` in `cc`); `w i = w_k`; `[lo i, hi i]` = end points of the ball `Lsub[q]`; beta, e from init.json. Bounds per slab (T, w, r0, r3) hold on
every sub-piece. This is what Lean asks for; `Nums` is not required to be equal inside a slab, and `mean`, `growth`, `jump`, `len` are taken per sub-piece.

| clause | content | this program | others | range | status |
|---|---|---|---|---|---|
| run.t0, a, b | t 0 = 0, piece ends | exact Fractions, `s0_{k+1} = s0_k + h_k` | R_P1X, R_RATE | exact | covered |
| run.arith: ab, eps0, mu0, r00, L0, Lam0, A00, Q00, s0 | signs, finiteness | yes, every sub-piece | R_P1X | exact numbers | covered |
| run.arith: small, growth, box, QLam, Q01, QL, Qr, int | with exact h/Q, T at Lean index | yes, own code, every sub-piece | R_P1X | exact numbers | covered |
| run.cJ, csJ | JF: jets, odd ends, joint continuity | no computation: finite sine series, polynomial in sigma | - | all sigma, x | hand (trivial) |
| run.dc | `cs j = d/dsigma c j` | by definition of cs; the factor 2/h is used in res | - | all sigma, x | hand (trivial) |
| run.T | `|k_j| <= T j`, j = 0..4, k_j = delta_j0 + u^(j+1) | l1 bound with n^(j+1), or node maximum with Riesz factor | R_P1X | all sigma, all x | covered |
| run.r0, r3 | nm(res 0), nm(res 3) <= N.r0, N.r3 | section 1; also slab r0, r3 and N.r >= slab r | R_P1X: 3 times only | all sigma, all modes | covered (gap closed here) |
| run.rate | Riccati certificate at N.mu | read, not recomputed | R_RATE (all slabs) | whole time cells x whole x cells, end = real pi | covered |
| run.jump0, jump5 | n^0, n^5 L2 difference at joints | yes; inside a slab the difference is 0 and A1 <= next A0, Q1 <= next Q0 | R_P1X | exact numbers | covered |
| n_pos, tn | t n = sigma96_q | exact equality | R_P1X, R_RATE | exact | covered |
| beta_mem | beta in [b2_lo_q, b2_hi_q] | exact | R_P1X | exact | covered |
| close | `|closureInt beta| <= e` | shifted trapezoid rule, 32768 nodes, strip 1/80 | R_P1X (same formula as gam0.py) | whole integral | covered |
| slope | `>= 3/2` | same | R_P1X | whole integral | covered |
| start0, start5 | with 2e, 64e | L2 of the coefficients, n^0, n^5 | R_P1X | all x | covered |
| w2 | nm(k_1) <= w | abs. sum of the Gram matrix, or Riesz | R_P1X | closed slab | covered |
| mean | integral of mm over the sub-piece in [lo, hi] | Gauss rule with K+1 nodes (exact for degree 2K+1) | R_P1X | exact integral | covered |
| len_lo, len_hi | with dm(N, w) per sub-piece | yes | R_P1X | exact numbers | covered |
| last | j = 0..4, all x, plus s_j | l1 of n^j (difference) + s_j <= e96_j, at the exact end time | R_P1X | all x | covered |

No clause is left without an independent program.

R_RATE by reading: I compared `rate_own.py` line by line with `structure Rate` (sign and factor of the v-terms, `A^T P + P A` for `y' = (y1, v, k0 y0, y2)`, `loc`, `mm`, time variation
terms, Taylor remainders, `left`/`right` on y0 = y3 = 0, continuity and derivative of the Hermite pieces, pivots). No discrepancy. Its 69 records belong to the present json files and the present code.

## 3. Hash chain (`out/hashes.txt`)

All 8 run scripts = `SCRIPTS_SHA256.txt` = `init.json`; the 37 scripts pinned in `init.json` and the 11 Lean files are unchanged since the run; the chain of 69 json/pkl pairs and the link to `final.json` hold.
sha256: `init.json` 03d4ccc3..., last slab a9d1bba7..., `final.json` 4ea7dd2d.... The driver was resumed once, after slab 2, with the same scripts. Checked before and again after my run: identical.
My own records carry the json hash of each slab (rechecked at the end) and the hash of my code.

## 4. Remaining trusted items

1. python-flint 0.9.0 / FLINT / GMP and Python. All checkers and the driver use this one library; the algorithms differ, the arithmetic kernel does not.
2. Transcription Lean -> programs (this one, R_P1X, R_RATE), made separately in three programs; there is no Lean term for the data and no kernel check of `P1Data`.
3. Parsing of `Gamma0Data.lean`, `End96Data.lean`, `Statements.lean`: here strict (each chunk must be fully consumed, each chunk used exactly once, no mode twice; 3761 and 2800 modes,
   mode 2 absent from `gamma0Modes`), not done by Lean.
4. Small hand steps: Riesz lemma, exactness of the Gauss rule, trapezoid error in a strip, orthogonality of sin nx, parity of F, cJ/csJ/dc for finite series, the assembly of section 2.
5. The rate certificate has one independent program (R_RATE) besides the driver.
6. Main theorem side, outside this review: `P1X.enclosure_of_data` compiled per file earlier (not recompiled here), the late phase, Cert1-3, ClosureSigns.

Quirk found: python-flint returns nan for `(0 +- r) ** 2`. This can only cause a rejection (all programs test finiteness), not a false pass. My first run stopped on slab 56 for this reason;
squares are now formed by multiplication and all slabs were redone with the frozen code.

## 5. Is "P1Cert holds, certified by computation" justified?

Yes, in this sense: there are explicit data (the centres, `cs`, `N`, `w`, `lo`, `hi`, beta, e assembled as in section 2) for which every clause of `P1Data` has been verified in outward-rounded
arithmetic by a program independent of the driver, or is one of the elementary facts of section 4 item 4. The inequality clauses hold for the whole time and space ranges, not only at sample points.
A correct wording is "P1Cert: certified by computation (ball arithmetic, three separately written checkers), not kernel-checked". For the rate clause the independent evidence is R_RATE alone.
"Proved in Lean" would be wrong.
