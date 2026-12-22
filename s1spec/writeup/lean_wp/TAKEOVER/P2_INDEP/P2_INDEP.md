# Independent check of Theorem P2, Steps 2-6 (Dec 21-22, 2026)

Labels: [sym] sympy residual 0; [hand] derived by hand; [num] double arithmetic from certified inputs (factor 1.001 where it feeds a bound), not a certificate; [est] estimate.
Order of work: own derivation (LOG.md s.1, d1, d2) before opening Steps 2-6 or the code.
"Final" sources: step4_proof_v3.tex, t7/, p2/t8se/, p2/ycomp.py, constants_b1 / n3_b1 / amp_A1_w180 (my rerun of n3far + camp reproduces the pinned amp values exactly).

## Verdict
The structure is right: graph equation, modulation signs, weighted identities, moving-end cancellation, far-field energies, Lemma B, Lemma J and the comparison lemma all agree with my derivation.
Theorem P2 as WRITTEN is not fully proved: one bootstrap box is assumed and never closed (H1), and several linear terms are missing from the certified closure (G1-G4, G6).
With the missing terms put in, the numbers still close with large room [num]. H1 needs a written repair (route below, est. room large). No wrong sign and no dropped window-edge term of the Lemma S(B) kind was found in the far field.

| Step | Verdict |
|---|---|
| 1 representation | correct [sym] |
| 2 modulation | correct form; "strip" term named in the text but has no number (G2); harmless |
| 3 clock | correct |
| 4 energy inequalities | identities correct; linear terms G1, G3, G4 and residual terms G6 missing; closure survives [num] |
| 5 comparison (Y) | correct lemma; level 3.22e-14 becomes 4.33e-14 with corrections; Ybar = 1e-12 unchanged [num] |
| 6 far field | identities and constants correct; N1 small slip; GAP H1 in the input box of N3' |
| 7 closing | "strict inequalities for all of B u B'" is not established for x^2|e'''| on y < 28 (H1); order of quantifiers otherwise correct |

## H1 (moderate; proof gap, repairable) - the e''' box below y = 28 is never closed
B' contains x^2|e'''| <= eta_F = 1e-2 on y in [14,28). n3far.py uses it (Z3 = etaF/x_lo^2). n3boxes.py and boxes.py check e''' only for y >= 28. T7_REPORT.md l.285 says "that is T8's flag"; nobody took it up.
Step 7 and (P2-a)(c),(f) both rely on it being strict.
- y in [22,28]: closes from F2, F3 (C4 on an interval of length 6): x^2|e'''| <= 5.2e-5 (6.8e-5 at Ybar_box), room > x140 [num].
- y in [14,22]: T3 vanishes at the foot and V3 is controlled only in L^2 in time, so there is no pointwise-in-time bound in the present proof.
- Sensitivity [num]: N3' and camp rerun with eta_F ten times larger (both e'' and e''') still close: E3 limit 1.576e-11 -> 1.473e-11, all theta_j, lambda_j > 0. At x100 it fails (lambda_1 < 0). Ramp increments with the present box are only <= 0.15% of k_jj.
- Repair route [est, not a proof]: drop the e''' box on the ramp; use |e'''|^2 <= (2/W)V2V3 + (1/L)V3^2-type trace terms, V2 <= Lam^(1/2)/(mu_e eps_I)^(1/2) and V3^2 <= V2V4 + c V2^2, so V3 is in L^4 in time by J4. The term quadratic in the box then costs <= 3-15% of what the box version charges (leading term only), i.e. ~2e-4 of k_33. Terms linear in the box: up to ~40% of the charge. The two other uses (sup form in A'', a_flat) must be redone the same way. Alternative: one more local level-3 energy with cutoff in [10.25,16.25].

## Linear terms missing from the certified closure (none is in closure_cert.py, merge.py or nlterms7.py)
| Id | Where | Missing term | Size | Severity |
|---|---|---|---|---|
| G1 | (E2) strip | (chi''''-b2chi''-b1chi')e; tip7 computes d0 = 0.0528, no script reads it | norm <= 0.391 Lam^(1/2), times eps | minor |
| G2 | (M) strip | <[L,chi]e, phi_j>: written "strip", never bounded | |x_strip| <= 1.2e-3 Lam^(1/2) vs C_x 7.8 | minor |
| G3 | (I0) | b0' e on the zeta-ramp [10.25,16.25], and the boundary term of the Hardy step at 16.25 | <= 5.2e-4 Lam^(1/2) V0 | minor |
| G4 | (I2) | (c1''+2c0')v' + c0''v and (zeta b0'e)'' | coefficients <= 1.2e-3, 5.4e-4 | minor |
| G5 | (E0) strip | s_A0 lacks factor Phi_1 = 1.083 and the 2AW1 split | 8e-8 | negligible |
| G6 | (I0) residual | (W zeta v)'' also gives zeta', zeta'' terms; and S1(l)e''(l) flux at the far end is not zero (e'' is even there) | in Lemma Y level | minor |
| G8 | (I0),(I2) residual | T6's R1, R^I_s use W = (1+x^2)^-2, T7's energy uses the flattened, larger W: factor <= 1.2831 | in Lemma Y level | minor |
| N1 | camp.cascade | w0 = exp(-lam(tau0_m - tau0_0)), but data sit at the switch, ~0.14 later: w0 low by <= x1.036 | hidden by data at 0.386 Ybar^2 | negligible |
| T1 | text | "W_inf = (1+x^2)^-2 on all of [10.25,l]": with that weight a flux |W'(l)| e''(l)^2 of the bad sign would remain. The code uses the flattened, even weight and is right | text only | wording |

Combined tests:
- q_linear_gaps.py: G1-G5 added to T7's own nonlinear closure, re-optimised and re-certified by its LDL test on all 25 intervals: min rho_c 0.04711 -> 0.04481. G6 + G8 in the level: 3.22e-14 -> 4.33e-14 against Y0 = 6.21e-13. [num: the added coefficients are doubles from certified hulls; chi-derivative and |phi_j| sups sampled/taken from nlterms7]
- q_camp_corr.py: all corrections in Lemma J and Corollary C: per-slab sqrt(F_j) amplification grows by <= 1.2%; E3 limit 1.576e-11 -> 1.571e-11 (room x15.7), K4 limit 2.891e-11 -> 2.881e-11. Boxes keep x1.69 and ~x1.97.
Fix: add these terms to closure_cert / merge / camp in a new version; no design change.

## Term by term, agreeing items
| Item | Text | Code |
|---|---|---|
| Graph equation, L, b1 closed form, M+Q split (including -(theta c + x1)e, 5 theta k k' e') [sym/hand] | same | same |
| L^2 identity, commutator [chi,L], levels 1-3, adjoint l_j [sym] | same | cert7/r3core same |
| Moving far end: b1(l) = -l_tau cancels transport flux; defect D kept (Lemma B) [sym] | same | cconst same |
| Fourth-order end fluxes: vanish iff weight even at l; Phi'(1)=Phi'''(1)=0 [sym] | far: same; near: T1 | same |
| Garding functions (I0),(I2),(E2); G12, G02; psi_tau/2 of the time-dependent weight | same | same |
| Strip and zeta-ramp quadratic forms A, B [sym]; ramp c_0..c_3 | same | same |
| (I_j): P_j, q_j, p_ji, e-terms; the -cv from (b1v)' cancels +c in b0 | same | cforms same |
| S1-S6: 1/(4 delta), a n/2, a n/8, a n/4, 8/a, 1/nu, delta_s; self-coupling 2A2 at j = 0 | same | same |
| d_tau T_j + cyT' + (1-2j)cT = -cT + defect (exact cancellation) | same | same |
| Lemma J (1)-(6), M(lambda), C_res; C1-C5; Stirling | same | same but N1 |
| N3' : Psi pairs, Young weights, a_flat counting, transport g with top jet, level 0 | same | same, safe side; box H1 |
| Pointwise boxes for y >= 28 (6.75/28, 3/28, 0.8828, 1.0804) | same | same |
| Window edges: ramp foot order 8, dyadic windows are sub-integrals of F_j (no cut-off energy, so no edge flux) | - | none dropped |

## Bootstrap, domains, rounding
- N3' is certified at Ybar_box = 1.7e-12 > 1e-12 and is monotone in Ybar; Lemma J needs Ybar >= 1e-12, met with equality; boxes other than H1 are strict on the closed interval; the start is strict (6.21e-13). (P2-a) set/closed/open argument has the right order.
- Tip box covers y <= 32, core box starts at 28: they overlap. x|e''| for y < 28 is closed from Lam_e (Lemma 4a).
- cconst, n3far, camp, n3boxes: outward arb. tip7, merge, ycomp have a few sums and products in round-to-nearest doubles (IA, sA, sA0, products C_x*g): relative 1e-15, far below the 0.5% rounding-down of rho_c; not strictly outward, records item.

## Not verified
- The certified constants themselves: c_I (rank-3 Garding, cert7/c2r3), T6 jets and residuals, C_x, m_bar; I checked formulas, not reruns.
- The 55 nonlinear terms of Lemma 4c: identities and structure read, partly rederived; not every sup re-evaluated.
- Generated files n3forms.py, n3qforms.py: relied on their own symbolic checks; the N+Q split was rederived.
- The switch lemma, the (SE) correction (Lemma SE), base regularity across slabs, window/shell chart maps (t9), h4loc: not reviewed.
- H1's repair is a sketch; G1-G8 tests are [num], not certificates.

Files: d1_graph.py, d2_energy.py, d3_checks.py (.out), q_linear_gaps.py (.out, .json), q_farbox.py, q_etaF.out, q_camp_corr.py (.out), LOG.md.
