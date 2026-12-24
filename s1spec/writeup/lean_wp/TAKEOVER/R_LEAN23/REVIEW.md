# R_LEAN23: adversarial review of `hairclip_blowupF3S` (S1Ex, F3Ex, ThetaL, CertRed)

**Verdict: SOUND, nothing blocking the commit.** The theorem states what is claimed, conditional on its premises. No premise found
false, vacuous, or about a different S, D or f3. The hypotheses hEnc (`EnclosureCert`) and hP2 (`Cert4P2`) were out of scope and are
still hand proofs, so the theorem is not yet a proof modulo computation.

Labels: [read] Lean text read; [float] my own evaluation, not certified; [report] claim of another record, not rechecked.

## Findings (none blocking)
- **F-1 (trust statement, medium).** `S1 := Classical.choose exists_S1`, so all that is known about S1 is `S1Facts`. A straight line satisfies
  `Shrinker` but not `S1Facts` (k(0) = 1.5398 +- 2e-13, turning >= 3.43). The exported radii (1e-13) do not by themselves decide the
  f3 rows, `ThetaCert`, the gq rows of `NumNl0`, `ChartNum` and 9 far rows (S1LINK: about 1e-21 to 1e-29 needed) [report]. These rows are
  statements about S1 only through an external interval Newton step from the `S1Facts` tail fields (`S1LINK/scripts/chain.py`), which has had no
  independent review. My Newton iteration converges to one point, 1e-15 from the centre [float], so I see no doubt about truth.
  Repair: review chain.py, pin it, and name this step in the paper's trust list.
- **F-2 (classification, medium).** "Finite certified computation" is too short a description. Most table fields quantify over a continuum
  (x, alpha, jets). Several cannot be decided by plain enclosure because both sides vanish together: `NumE0T.cf, alin, cdr, mstrip, c3s`,
  `NumE0N.ra2, rb2`, `NumNl0.lin*, off, sl*`. A program must first divide by alpha or use a Taylor remainder; that reduction is an analytic
  step outside Lean. Under the goal "no hand proofs" these reductions belong in Lean.
- **F-3 (classification, medium).** `CellsCert` (`march`, `anchor`) quantifies over states with D4, V4 unbounded: `lyap` does not contain them.
  The program needs a radial argument. `HJWCertN` already has the split form (compact box + radial test, radial lemma in Lean);
  the same split for `CellsCert` would remove this.
- **F-4 (existentials, small).** `ChartNum.ramp_chi` (exists M) and `NumNl0.sm0-2` (`RemL1`: exists K1, K2, K3) ask for majorant functions. The witness
  is the program's step function; satisfiable, but it should be listed. L^1 majorants carry integrability, so no junk value there.
- **F-5 (small).** The conjunct |chi'| <= 35/48 in `NumE0T.strip` is an exact equality at the maximum: true (140/(3*64) = 35/48), but not decidable by enclosure.
  INDEP_CHECK argues it by hand. A few Lean lines remove it.
- **F-6 (small, optional).** `NumSpectralS.nf12` and `NumE0N.gabn` still say "for all y1, y2": a 2x2 matrix test. `SpecCert` style fields would do.

## The seven questions
1. **S1Ex** [read]: intended profile; line excluded as in F-1; `TipEncl`, `TipS` follow from `S1Facts`. My values: k0 1.539820637871968101, p0 -2.500806276619851492,
   sigma_tip -2.249077651121063614, all inside the boxes [float].
2. **F3Ex** [read]: F solves the linear ODE that is `uOp S slowLAMT F = 0`, four exact data at 32 - sigma_tip; f3 = chi F - a eta1 - b eta3 with f3'(0) = f3'''(0) = 0
   (2.4e-31, 1.2e-30 at 0 [float]); depends on S only; the same f3 stands in `ThetaCert`, `SpecCert`, `NumModS`.
3. **ThetaL** [read]: signs, boundary terms, W_aa(0) >= 0, last cell (chi1 = 34.24908 <= 34.5), even class, multipliers are kernel-proved and agree with the premises.
   gb and q2 correctly use only f1, f2; proj and qfull use f1, f2, f3. All 13 `SpecCert` rows and `ThetaCert` hold [float], hence no vacuity from them.
4. **CertRed, Reduce, Plug** [read]: removed fields are consequences of theorems with the standard axioms; kept fields verbatim (read, not machine-diffed).
5. **Own evaluation**: table below. 97 comparisons plus `ThetaCert` at 1712 points and `ClosureSigns`, no failure.
6. **Traps** [read]: integrability of the ThetaL and SpecCert integrands is proved; `rAdj`, `sAdj`, `uOp` take junk values only at finitely many points;
   `iteratedDeriv 4` of the cut-offs is 0 at the C^3 joints, harmless in upper bounds; AGL > 0; rho > 0; `sSup` in `LaunchLink` has proved boundedness; the integrals in `NumNl0` get
   integrability from a theorem. `x not in BU1` in B0/B1 rows removes finitely many points.
7. **Premises by kind**: next section.

## Premises by kind
| kind | fields |
|---|---|
| finite numbers (integrals, point values) | `SpecCert` (13), `NumModS` (12), `NumSpectralS.g0norm, u3n, u3g`, `h2c`, `NumModFFR` integrals (e1, pq1, isq, e2, pc1, isc, kap, kapR), `NumE0N.nh2r`, `ArmEndS`, `KWIR, PHI34`, integrals in `NumE0T.strip/comm`, `FluxShellNum.omW2`, `ClosureSigns` |
| finite after a 2x2 test | `nf12`, `gabn` |
| for all x in a compact set (cells) | `ThetaCert`, `ArmRampS, ArmCoreS, GS2Cells, GS2Sups`, `agC, agS`, `NumGard`, `NumEIW`, `NumD1, NumD1L2` sups |
| for all x, alpha, jets in a compact box | `NumEIT`, `NumE02T`, `FluxShellNum`, `ChartNum`, `DProfFacts`, `DProfFactsC`, `ShellProfNum` (alpha), `NumE0T.drift, comm`, `NumNl0.gq, mc, sg`, `HJWCertN`, `LaunchLink` |
| same, but needing division by alpha or a Taylor remainder (F-2) | `NumE0T.cf, alin, cdr, mstrip, c3s`, `NumE0N.ra2, rb2`, `NumNl0.lin, off, sl` |
| unbounded domain (tail argument) | `CellsCert` (D4, V4), `QLinkLR` weight rows on `WtDom` (two half-lines) |
| exists a majorant function | `ChartNum.ramp_chi`, `NumNl0.sm` |
| for all functions v | **none left** in hC1, hC2, hC3 |
| qualitative | none in hC1, hC2, hC3; hEnc, hP2 not classified here |
| definitional | none (f3, psi3, h2, lambda~, S1 are Lean terms; S1 by choice, F-1) |

## Method of the numbers
`own_eval.py`, `own_rows.py`, `own_extra.py`: written from the Lean text, literals and tables parsed from the Lean files, no project code imported. Profile and F by Taylor series
(60 digits), Gauss quadrature in double precision, sups on grids (1/64 or 1/24 of a cell). All values are **float**, none is certified; a grid maximum is a lower bound of the sup.
Full output: `own_rows.txt`, `own_extra.txt`.

| field | mine | literal | rel. room |
|---|---|---|---|
| gb00 | 174.194395 | [174.193993, 174.195055] | 2.3e-6 |
| gb01 | -89.591993 | [-89.592262, -89.591691] | 3.0e-6 |
| gb11 | 46.1434043 | [46.1433422, 46.1434609] | 1.2e-6 |
| proj | 43.19279 | 43.40427 | 4.9e-3 |
| q2 (1 - A12^2/(A11 A22)) | 4.97e-5 | >= 0 | |
| qf, 8 rows (same quantity) | min 8.9e-3 | >= 0 | |
| ThetaCert, 1712 points | min scaled eigenvalue 0.237, raw 2.1e-4 | >= 0 | |
| u3n | 4.67402e-5 | 6.6452e-5 | 0.30 |
| u3g | 6.98e-9 | 1.02385e-5 | 1.0 |
| m00 | 3.34564599 | box | 2.7e-9 |
| nf12 | 2.06196084 | 2.06196189 | 5.1e-7 |
| g0norm | 7.696899 | 7.696981 | 1.1e-5 |
| agC | 0.0169385 | 0.0169442 | 3.4e-4 |
| R143 | 14.342535 | 14.343003 | 3.3e-5 |
| MU1, MU2 | 0.155877, 0.655878 | 0.155523, 0.655521 | 2.3e-3, 5.4e-4 |
| GS2Cells | 5.38965e-4 | 5.40e-4 | 1.9e-3 |
| PHI34 | 9854656.458 | 9854657.569 | 1.1e-7 |
| AG_MIN | 0.9688186 | 0.9688183 | 3.5e-7 |
| closureInt at b2_lo, b2_hi | 1.625e-23, -1.625e-23 | opposite signs | second alternative holds |

The remaining NumModS, NumModFFR, NumEIW, drift and strip rows evaluated also hold (see the text files).

## Not checked
- hEnc, hP2; the Lean proofs below S1Ex's interface line by line; no compile, no axiom rerun (the R7Final log says rc = 0; `ThetaL` sources equal the THETA and THETA7 snapshots).
- Not evaluated: `NumEIT, NumE02T, NumE0T.cf, alin, cdr, mstrip, c3s, comm`, `NumNl0`, `NumE0N`, `FluxShellNum` except omW2, `ChartNum`, `DProfFacts(C)`, `ShellProfNum`, `NumD1, NumD1L2`,
  `NumUCanonOLR`, `HJWCertN`, `CellsCert`, `kap, kapR`.
- The project's certified programs (theta_cells.py, the SpecCert program, S1LINK) were not reviewed.
