# R_SAT: are the six premises of `hairclip_blowup_finiteFH` satisfiable by the real data, as typed?

Repository HEAD da10609. `T/REDUX2/SWEEP.md` was not opened. `L/Redux2/SliverFalse.lean` and `SliverFixed.lean` were read.

## Verdict
- **Cert3 is FALSE as typed**, through one field only: `hND1.sliver` (`NumD1.NumSliver`, clauses G0-G3). So `hairclip_blowup_finiteFH`
  is at present a true implication with a premise that cannot hold.
- **P1CertF, BaseCertH, SignsF, Cert1F, Cert2FS and the rest of Cert3: no false clause found.** This is "no refutation found after reading
  every quantifier domain", not a proof of satisfiability.
- The defect is a missing upper bound on the chart shift `c`. The use of the field is only at `c = -sigma_tip = 2.249...`; bounding `c` repairs it.

## Finding 1 (blocking): NumD1.NumSliver
`forall c, X0lo <= c -> forall s in [14-eR, 16.25-X0lo], |sDer i (1/zeta(.+c)) (log s) - delta_i0| <= lit_i`.
zeta is the cut-off with an inner ramp [10.25,16.25] AND an outer ramp [57,60]. For s = 14 (literal values, `scripts/sliver.py`):

| c | x = s+c | left side of G0 | bound |
|---|---|---|---|
| <= 43 | <= 57 | 0 | 1.95e-14 |
| 44 | 58 | 0.2096 | violated, without any junk value |
| 45 | 59 | 4.77 | violated |
| 46 and more | >= 60 | 1 (Lean 0^-1 = 0) | violated |

So the field is false already mathematically, not only through 0^-1 = 0.
Cause: `INDEP_CHECK/scripts/nd1.py` cuts x to [xl, 16.25] with the note "zeta = 1 for x >= 16.25"; the original producer says "any chart shift c >= X0lo".
Both PASS results are right on the restricted domain and wrong on the typed one.
Repair `NumSliver26` (X0lo <= c <= 26; x <= 42.25 < 57): true where zeta = 1; on the remaining sliver my sampled sup / literal =
0.999994, 0.999923, 0.999815, 0.999590 for i = 0..3 [sampled, 41x41 points; not certified]. No refutation of the repaired form.
Own Lean refutation of the whole premise `Cert3_PointwiseTablesLM S1 DF3` with c = 46: `L/RSat/Cert3False.lean` (compiled, rc=0, axioms propext, Classical.choice, Quot.sound).

## Table
"ok" = domain read in Lean, no refutation; the value evidence is named. "domain =" : the domain in INDEP_CHECK's program equals the Lean one.

| premise / clause | status | why |
|---|---|---|
| P1CertF | ok | existential over finite data; every index bounded; inverses guarded; no unbounded real parameter. Values: certified run1 data, second program (R_P1FIN) |
| SignsF | ok | finite rational comparison; rule values +-1.62e-23 against error ~1e-169 |
| BaseCertH, base scalars (finL, finLam, lamLow, clock, jumps, rate) | ok | own evaluation on the exact base, all 179 rows, arb: 0 bad; sup/inf of the length scale per slab <= 1.0386 (limit 20/19); own jump of log-scale at the joints <= 4.0e-59 (limit 1e-29); clock 7.5e-6 +- 3.1e-8 <= 8.074e-6; both finL inequalities and finLam hold |
| BaseCertH, whole-cell clauses, C6/C7 | ok | one witness set for all clauses; evaluated on whole cells with the Lean domains in R_WITN5/6, 0 failures; not repeated here |
| Cert1F ArmEndS, ArmRampS, ArmCoreS, GS2Cells, GS2Sups | ok | compact x-ranges, domain = |
| Cert1F ChartNum | ok | sigma <= 60, 57.76 gives x up to 62.25, 60.01: only psi3, h2 (closed far form) and k, m are used there, never 1/zeta; divisors sigma, Y, P0 stay near sigma, sigma, 1; boxes bounded; domain = |
| Cert1F DProfFacts, DProfFactsC | ok | y in [14-2^-19, 60]; at most 4 derivatives of psi3, h2, which are C^4: no junk; domain = |
| Cert2FS ThetaCert | ok | 69 cells; table has exactly 70 rows (Y) and 69 x 15 x 5 (C), so no getD default is reached; x <= xChi1 |
| Cert2FS SpecCert, NumSpectralS, NumModS, h2c | ok | finitely many comparisons of integrals of continuous functions on compact intervals; no quantifier over functions |
| Cert2FS NumNl0 | ok | alpha <= 5e-4, compact x, bounded remainder box; `3 - s` only for s <= 3; domain = for the part of nl0.py read (first 150 lines) |
| Cert2FS HJWCertN; Cert3 CellsCert | ok | nonnegative states with D4, V4 UNBOUNDED; cells.py covers the unbounded directions by an outer-face test with growth degree <= 2, so the program proves the typed domain; polynomial, no junk |
| Cert3 NumEIW, NumEIT | ok | domain =; clauses of the form <= C|alpha| hold at alpha = 0 since A1, B1, Phi_F vanish there; 1 - k u0 bounded away from 0; at the joints where a 4th derivative is junk 0 the clause is an upper bound of an absolute value; 5th derivatives only off the exceptional set BU1 |
| Cert3 E02Num | ok | domain =; the cubic form is unbounded in one variable, every monomial containing it has the needed degree; |chi'| <= 35/48 holds with equality at one point |
| Cert3 NumModFFR | ok | index types Fin 3, Fin 4; compact integrals; agC, agS on compact ranges |
| Cert3 ShellProfNum | ok | [57,60], alpha <= 2.5e-4, up to 5 derivatives there, smooth; domain = |
| Cert3 FluxShellNum | ok | [57,60]; J, J', mt bounded and the forms are affine in them, corners suffice; domain = |
| Cert3 NumD1 except sliver, NumD1L2 | ok | t in [0,1] or bounded alpha; divisors positive |
| **Cert3 NumD1.sliver G0-G3** | **FALSE** | Finding 1 |
| Cert3 NumUCanonOLR | ok | s, s_rho, w, v, U, Y UNBOUNDED; all limits finite and below the literals; own evaluation of 136 quantities up to 1e4-1e15: max ratio 1 to 10 digits (Gamma1_Theta: sup 4 is only a limit, literal 4+5.4e-22; analytically below 4) [sampled] |

Joint consistency: S1 and DF3 are fixed closed terms in Cert1-3, so those clauses cannot conflict other than by one being false.
P1CertF, SignsF: no shared existential with the others. BaseCertH: its witness has to satisfy all clauses at once; the stored one does (R_WITN5/6).

## Finding 2 (method, minor)
Unbounded real parameters occur in only four places: NumSliver (c), CellsCert/HJWCertN (D4, V4), the cubic form of E02Num, NumUCanonOLR.
The first is false; the others are covered. A checker row should state its domain and compare it mechanically with the Lean binder list;
comments such as "any chart shift" were accepted by all earlier reviews.

## Not checked
- Cert1-3 table values were not recomputed here, except NumUCanonOLR, the sliver and the base scalars. They rest on INDEP_CHECK, S1LINK, S1FINE,
  whose domains I compared with the Lean text by reading.
- NumD1/NumD1L2 profile clauses: domain read, values not re-evaluated. nl0.py after line 150 not read. ThetaCert values not re-evaluated.
- Integrability of integrands was judged by reading (continuous on compact intervals), not proved.
- P1 and P2 whole-cell clauses: earlier programs' results, not rerun.
