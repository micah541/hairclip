# SWEEP: every premise field of Cert1F, Cert2FS, Cert3 (LM) against the domain its program covers

Lean text: HEAD da10609 (before the edit round below). Programs: `T/S1FINE/scripts/*.py` (line numbers of the files as of this sweep) unless a path is given.
Structures: `L/F3Ex/Main.lean:30` (Cert1F), `L/ThetaL/R7Plug.lean` (Cert2FS), `L/CertRed/Cert.lean:38` (Cert3 LM).
"covered" = the program's domain contains the Lean domain, read line by line. It is a statement about domains, not a new proof of values.
`T/R_SAT/REVIEW.md` is a separate review of the same question by another agent; I read it only after my own table was complete. Same result.

## Result
**One defective field group: `Cert3.hND1.sliver` = `NumD1.NumSliver` G0-G3, false as typed** [Lean: `L/Redux2/SliverFalse.lean not_numSliver`,
`SliverFixed.lean not_numD1`]. All other fields: covered. No field where Lean asks more than the program covers was left over.
My own rows `NumSliver.G0..G3` were PASS in S1LINK, S1FINE and the v45 rerun. That was wrong.

## The one edit round
**Applied in the working tree by the coordinator on Dec 28** (`T/SLIVERFIX/pre` = old files; lake build HK25: NumD1Link rc=0). The three refutation files are now in
`T/REDUX2/records/` with their hashes; they compile only against the old NumD1.lean (da10609).
Certified rerun of the repaired clauses: `scripts/sliver_cert.py` -> `out/sliver_cert.json`. It reads both intervals, the order and the literal from NumD1.lean;
c in [2.2490776505, 26], sigma in [14 - eR, 16.25 - X0lo], x in [16.249078, 40.000923]; value 0 for x in [16.25, 57].
G0-G3 PASS [cert], bound/literal 0.999994, 0.999924, 0.999861, 0.999590. Negative controls: c = 44 FAIL for all four; c up to 44 FAIL for all four; literals times 0.99 and
c from 2.2 never PASS (FAIL or undecided).
| what | change |
|---|---|
| `L/SAD1/NumD1.lean:292-` G0, G1, G2, G3 | insert `c ≤ 26 →` after `X0lo ≤ c →` (then x = sigma + c <= 40.01 < 57, only the inner ramp is met) |
| `L/SAD1/NumD1Link.lean:409-414` (`sliver_link`) | pass the hypothesis `hc1 : c ≤ 26`, which the theorem already has: `h.G0 c hc0 hc1 σ hm`, same for G1-G3 |
| docstring of `NumSliver`, module doc of NumD1Link.lean:32 | "every shift c ≥ X0lo" -> "X0lo ≤ c ≤ 26" |
| generator `s1spec/writeup/lean_wp/NUMD1/tools/gen_numd1.py` | same text change, so that a regeneration does not undo it |
| `L/Redux2/SliverFalse.lean`, `L/Redux2/SliverFixed.lean`, `L/RSat/Cert3False.lean` | after the edit they no longer compile (they refute the old statement): drop them or keep them outside the library as records |

- Consumers of the field: only `sliver_link` uses the clauses. `ramp_tr`, `ramp_tr0..3` (Asm0Time, Asm1Time, Asm2Time) and PW2PhiTrue reach them through
  `sliver_link_tip`, whose statement does not change, at c = -sigma_tip = 2.249... Everything downstream needs recompiling, no other edit.
- Numbers: none change. The literals were certified for x in [14-eR+X0lo, 16.25] and zeta = 1 on [16.25,57], i.e. exactly for the repaired statement.
- The repaired statement implies the link: `SliverFixed.sliver_link26` (compiled, conclusion identical to `sliver_link`).
- The Lean premise is weaker after the edit (less is assumed), so the main theorem becomes stronger.

## Conventions used in the check
- J1 A derivative that does not exist is 0 in Lean. Joints: zeta, chi are C^3 (joints 10.25, 16.25, 57, 60 and xChi0, xChi1), psi3, h2 are C^4 (slow breaks),
  f3 is C^3. At such a point |0| <= bound is implied by the bound; it matters only for lower bounds, differences and reciprocals. None occurs at a joint.
- J2 An integral of a non-integrable function is 0. All integral clauses are upper bounds or two-sided enclosures; the enclosed integrands are continuous or
  bounded with finitely many jumps on a compact interval [by reading].
- J3 sSup of an unbounded or empty set is 0. sSup is used in `launch` only, over continuous functions on nonempty compact sets.

## Cert1F
| field | Lean domain | program, line | endpoints, junk, parameters | verdict |
|---|---|---|---|---|
| hA ArmEndS | point x = 60 | cert1.py:37 | none | covered |
| hR ArmRampS | [0,15]; [15,60] | cert1.py:38-39 | closed cells | covered |
| hCore ArmCoreS | [28,60] | cert1.py:38,40-41 | none | covered |
| hGC GS2Cells | [0,8] | cert1.py:42 | none | covered |
| hGP GS2Sups | [8,16.25], [16.25,60], [0,60] | cert1.py:43-46 | psi3', h2' continuous | covered |
| hCN ramp_chi, ramp_jet | sigma in [14-2^-19, 28+2^-19], abs(alpha) <= alpha1, RampBox | chart.py:138,163,184 | divisors sigma >= 13.9, P0 near 1; order <= 4 of psi3, h2: exists | covered |
| hCN core | [28,32] RampBox; [32,60] box 1/2, 0.02, 0.6/31 | chart.py:190-193 | as above | covered |
| hCN shell | [54.75,57.76], abs(alpha) <= 2.5e-4, box .5, .0153, .6/54.75 | chart.py:194-203 | x up to 60.02: far form of psi3, h2 holds there, zeta is not used | covered |
| hDP, hDPC ramp | [14-2^-19, 28+2^-19], k < 4 | cert1.py:51-64 | shift c is the fixed number -sigma_tip (hDPC), yShift (hDP); not free | covered |
| hDP, hDPC core | [28,60], k < 4 | cert1.py:51-64 | none | covered |
| hDP, hDPC wnorm | m < 4 | cert1.py:51-64 | none | covered |
| agC, agS (part of hFF) | [0,xChi1], alpha box | cert1.py:65-67 | none | covered |

## Cert2FS
| field | Lean domain | program, line | endpoints, junk, parameters | verdict |
|---|---|---|---|---|
| hTh ThetaCert | cells n < 69, n/2 <= x <= (n+1)/2, x <= xChi1; 0 <= xChi1 <= 69/2 | T/THETA/scripts/theta_cells.py:3,22,89 (grid split at xChi0, contiguity asserted) | tables have 70 and 69 rows: no default entry is read | covered |
| hSC SpecCert proj, gb00, gb01, gb11, q2, qf_* | integrals over [0,xChi1] | T/THETA7/scripts/cert7.py:2,26 | order 4 of chi, f3 missing at finitely many points inside integrals; rho > 0 | covered |
| hSpec g0norm, u3n, u3g | integrals over [0,xChi1] | f3.py:40 | order 4 of f3 only inside integrals | covered |
| hSpec nf12 | all real y1, y2 | f3.py + `nf12_of_mod` (Gram form, L/Redux2/Forms.lean) | quadratic form, so unbounded y is covered by the matrix condition | covered |
| hMod m00..gB (12) | integrals over [0,xChi1] | f3.py:40 (IN) | as g0norm | covered |
| h2c | integral over [0,xChi1] | f3.py:40 | none | covered |
| hNl0 lin0-2, off | [0,xChi0], integrals | nl0.py:106-117 | none | covered |
| hNl0 sl0-2 | [xChi0,xChi1] | nl0.py:118-125,128 | chi'''' = 0 at the ends, upper bound (J1) | covered |
| hNl0 gq0-2 | [0,xChi0], abs(alpha) <= 5e-4 | nl0.py:88 (AMX), 200-205 | none | covered |
| hNl0 mc0-2 | [0,xChi0], abs(z0), abs(z1) <= 0.02, alpha box | nl0.py:216-239 | 1 - k u0 near 1 | covered |
| hNl0 sg0-2 | [xChi0,xChi1] | nl0.py:265-284, 324-341 | as sl | covered |
| hNl0 sm0-2 | closed cells of the step majorants, z box | nl0.py:289-323 | both neighbours checked at a joint | covered |
| hHJW HJWCertN | lyap = hi, rad2 <= Q2; radial faces; alpha in [0,aup]; all states >= 0 | cells.py:346-360 | D4, V4 are bounded by rad2 <= Q2 | covered |

## Cert3
| field | Lean domain | program, line | endpoints, junk, parameters | verdict |
|---|---|---|---|---|
| hNE, 43 fields | [10.25,16.25], [10.25,60], [16.25,57], [16.25,34.25], [0,34.25], [0,12] and parts | eiw.py:9 (cells), 22-49 | zeta'''' = 0 at 10.25, 16.25: only in abs upper bounds; wW, rho > 0 | covered |
| hNET IR_*, ZA_*, ZB_* | zones [10.25,16.25], [16.25,34.25], [34.25,60]; abs(alpha) <= 2.5e-4, zone boxes for w0, w1 | eit.py:21-23 (zones, boxes), 31 | `_a`, `_b` clauses with abs(alpha) factor: both sides 0 at alpha = 0; B0, B1 use order 5 and carry x not in B | covered |
| hNET hd_A0, hd_B0, hd_EA1 | [16.25,57], existential majorant | eit2.py:82-104 | step function, measurable | covered |
| hNET C0Hb, C0P, NP3, NH2, NP12 | integrals over [34.25,57] or [10.25,60] | eit2.py:75-76 | order <= 1 | covered |
| hNET NAB | abs(alpha) <= 1e-3 | eit2.py:10 | alpha = 0 gives 0 | covered |
| hNET FN, FNW, FNWd | abs(alpha) <= 2.5e-4 | eit2.py:78,106 | as NAB | covered |
| hE02 t.cf | h0, h1, h2 real, h2 UNBOUNDED | e02.py:52-91 | degree <= 2 in h2 for each monomial, `cf_of_tab` (L/Redux2/CfCells.lean) | covered |
| hE02 t.alin | all y real | e02.py:118-157 | quadratic form, `alinQ_of_det` | covered |
| hE02 t.cdr, mstrip, c3s, drift | [0,xChi1] and strip [xChi0,xChi1] | e02.py:12-18, 131-136 | none | covered |
| hE02 t.strip | abs(chi') <= 35/48 for ALL real x | Lean theorem in L/Redux (ChiDeriv); no program needed | equality at one point | covered |
| hE02 t.comm | [xChi0,xChi1] | e02.py:21-25, 160-209 | chi'''' = 0 at the ends (J1) | covered |
| hE02 n gabn, nh2r, ra2, rb2 | integrals, all y1, y2 for gabn | e02.py, end of file (e0n) | `gabn_of_num` | covered |
| hE02 g gard | [0,xChi1] | e02.py:21-25 | none | covered |
| hE02 e2 | same as hNET FN | f3.py, eit2.py:106 | none | covered |
| hFF e1, pq1, isq, e2, pc1, isc, kap, kapR | integrals over [0,xChi1], [0,xChi0], strip | f3.py:130-141 | none | covered |
| hSP dDint, Pint, P2sq | [57,60], abs(alpha) <= 2.5e-4 | shell.py:9, 49-70 | both signs of alpha through abs of the cross term | covered |
| hSW t_* | [57,60], abs(alpha) <= 2.5e-4, abs(w0) <= .5, abs(w1) <= .02 | shell.py:11-17 | none | covered |
| hSW z1-z4, fa0-3, kap2 | [57,60] | shell.py:21-26 | zeta'''' = 0 at 57, 60 (J1) | covered |
| hSW G20, G21, G10, G00, X0lin | [57,60], bounded J, J', mt | shell.py:27-46 | affine in J, J', mt, so corners suffice | covered |
| hSW k2, c0p, omW2 | [57,60] | shell.py:47-48 | none | covered |
| hND1 fab, ramp0, ramp1, rampAux, zone, outer* | t in [0,1], abs(p) <= X; y = 14*2^t etc. | nd1.py:62-72 (domain read from the Lean text) | branch t = 4/5 is a cell end (:41-43); 10-15t+6t^2 and 1+3t+6t^2 > 0; y >= 14 | covered |
| hND1 forc Feps2_0,1 | all abs(alpha) <= alpha1, integral over [log 14, log 700] | nd1.py:77-95 | none | covered |
| hND1 forc I_int; uprof | fixed numbers | nd1.py:144-147 | 2p-1 > 0 | covered |
| **hND1 sliver G0-G3** | sigma in [14-eR, 16.25-X0lo], **c >= X0lo UNBOUNDED** | nd1.py:96-128 covers x = sigma+c <= 16.25 and uses zeta = 1 beyond, true only up to 57 | c = 44: x = 58, 1/zeta = 1.21, no junk value involved; c >= 46: zeta = 0, inverse 0 | **FALSE** [Lean] |
| hND2, all substructures | t in [0,1], abs(p) <= X, abs(alpha) <= alpha1 | nd1.py:62-72, 77-95 | no shift parameter in this file | covered |
| hNumU Gamma1_Theta .. kap2_Theta_phi | s >= ln 28, s_rho >= ln 56, UNBOUNDED | numu.py:140-155 (closed form, two compact charts z in [0,1/16], e in [0,1/28]; r in [0,2], c in [0,1]) | sup is a limit for Gamma1; strict room 5e-22 | covered |
| hNumU C_eta, Kraw_*, Kz_* | s in [ln 28, ln 56], w >= 0 UNBOUNDED, g in [3e5, 6.4e5] | numu.py:78-80, 125-134 (u = e^-w type variable in [0,1]) | end u = 0 included; order 3 of the step at s = ln 56 is 0 (J1) | covered |
| hNumU outer Ko_*, Kzo_*, CXI | s - ln 253 - v in [0, l1], w >= 0, v >= 0 UNBOUNDED, g in [3e5, 6e5] | numu.py:81-83, 262-270 | order 3 at t = 0 (J1) | covered |
| hNumU Fa_*, Fb_* | slope in [-0.15,0.15] (base), [-0.11,0.11] (ramp) | numu.py:135-139 (both signs, 64 cells) | none | covered |
| hNumU L_max | s in [ln 28, ln 56], w >= 0 UNBOUNDED, g fixed | numu.py:130 | as Kraw | covered |
| hNumU CA_D | [28,350] | numu.py:156 | none | covered |
| hNumU cprime_* | U in (0, 1/10] | numu.py:157-171 | U = 0 excluded in Lean, included as a limit in the program | covered |
| hNumU launch (36) | sSup over [a,b] x [28,60], k <= 4 | numu.py:179-188 | nonempty compact, continuous (J3) | covered |
| hNumU qD | tsum | numu.py:192-194 | summable: proved (`qD_summable`) | covered |
| hNumU Delta_in_* | [ln 28, ln 350] | numu.py:196-201 | none | covered |
| hNumU int_W_em2s | improper integral | numu.py:202-204 | integrability proved in CertRed | covered |
| hNumU sweeps SW_*, ST_* | Y in closed cells of uGrid, y in [28,56]; Y >= uYN UNBOUNDED | numu.py:217-261 | tail: monotone in Y after the factor Y^4 | covered |
| hCells CellsCert (9-10 cells + anchor) | lo <= lyap <= hi, all states >= 0 with D4, V4 UNBOUNDED, alpha in [0,aup] | cells.py:317-322, 337-345; radial faces at size 256 with degree <= 2 check :100-109, 326; no subtraction :327 | step list nonempty | covered |

Unbounded real parameters occur in: sliver (c), CellsCert (D4, V4), E02Num.cf (h2), alin, gabn, nf12 (y), the all-x clause of chi', NumUCanonOLR (s, s_rho, w, v, Y).
Every one except the sliver has a program step or a Lean lemma that treats the unbounded direction.

## Smoke test at extreme and degenerate points [float; no proof]
Scripts `REDUX2/scripts/sweep_smoke.py` (Lean text parsed and evaluated), `sweep_smoke2.py` (fields with special forms). Lean junk rules J1 and x/0 = 0 are built in.
Points: both ends of every closed interval, joints, box corners with both signs, the literals of the box plus 0 and 10^6 (points outside a hypothesis are skipped),
unbounded variables at 0 and at large values. Logs in `REDUX2/out/`.

| group | points | result |
|---|---|---|
| hNE (all fields except 2 integrals), gard | `sweep_smoke.py NumEIW NumGard`; Q2B (0.889) separately, smoke_G.log | largest left/right 0.99997 (sup) ; KWIR is an equality to 16 digits; no violation |
| hNET tables | smoke_part1.log, smoke_B.log (B0, B1) | no violation, largest 0.99979 |
| hE02 cf (h2 up to 10^6), alin, cdr, mstrip, c3s, drift, comm | smoke_all.log, smoke_alin.log | no violation: cf 0.967, cdr 0.99938, c3s 0.090, drift 1 - 3e-13 (the literal is the value at the end point), strip 0.9933, comm 0.9994 (its 2 integral clauses skipped); alin 0.9944, mstrip 0.269 (difference quotients at interval midpoints) |
| hSW tables, z, fa, G, k2, omW2 | smoke_all.log | no violation |
| hND1, hND2: all 134 non-integral fields | smoke3.log | largest 0.99999997; no violation |
| sliver G0 at sigma = 14, c = X0lo, 26, 43, 44, 45, 46, 1000 (negative control) | smoke3.log | c <= 43 fine; c = 44: 0.21, 45: 4.8, 46 and more: 1, against 1.95e-14: VIOLATION found, so the test does detect this kind of defect |
| Cert1F Arm*, GS2*, DProf*, agC, agS | smoke3.log | no violation; the printed cell ranges equal the Lean intervals |
| ChartNum | smoke3.log: sigma = 14-2^-19, 28, 28+2^-19, 32, 60, 54.75, 57.76 with box corners | program value = literal chart derivation to 1e-8 |
| hNl0 | smoke2.log, smoke_nl0b.log: x = 0.01, 0.5, 20, 28.7, 31.2, alpha = +-5e-4, z = +-0.02, 0 | 30 of 30 points: value of the Lean expression = value used by the program; x = 0.001 not usable (difference stencil) |
| hNumU PwLe fields (87, incl. outer) with s, s_rho, w, v at 0..20 beyond the end | smoke2_numu.log | no violation; Gamma1_Theta reaches its literal to 12 digits (sup is the limit 4) |
| hNumU sweeps: every 37th cell, tail Y = uYN * (1, 2, 10^3, 10^9) | smoke2.log, smoke2b.log | no violation; cells: inn 0.9942, E 0.9973, X 0.99988, rs 0.9901; tails 0.9942, 0.9973, 0.99988, 0.9775 |
| hNumU launch c2 at corners | smoke2.log | largest 0.9999989 |
| hCells, hHJW: D4, V4 in {0, ..., 10^6}, alpha in {0, aup}, both faces of lyap | smoke2b.log | 50688 states, 0 violations; largest (totS + F0 - U lyap)/lyap = -0.0011 (anchor), HJWCertN -0.0032; table A15 only, A125 not run |

Not evaluated separately: clauses whose left side is an integral (one number each, or a polynomial in alpha that the program bounds for the whole alpha range),
the three existential fields hd_*, ramp_chi's integral part, and the all-x clause of chi' (proved in Lean).

## Limits
- The comparison of domains was done by reading Lean and Python side by side. It is not mechanical except for hND1, hND2, whose domain is taken from the Lean text.
- J2 (integrability) is by reading, except where a Lean theorem is named.
- P1CertF, BaseCertH and SignsF were not in this order; `T/R_SAT/REVIEW.md` covers them (no false clause found there).
- Lesson for every checker row: print the domain it covers and compare it with the binder list of the Lean clause.
