# Second adversarial review of P2NEW/PROOF_v2.md (sections 6-10) and P2KA/LEMMA.md

Verdict: **SOUND AFTER FIXES**. No wrong step in the argument of sections 6 to 9. Some constants typed in C1 are false as stated (easy to raise), and the certificate list is incomplete.
Labels: [exact] rational arithmetic, [hand] derived by me, [read], [float]. Nothing here is certified. Scripts and outputs: `scripts/`, `out/`.

## Findings, ranked
**F-1 (must fix; C1 is false as typed) [float].** Five rows of C1(1) are too small. The maxima sit at the end of the reflected zone, x = 1.9 l~ (y = 0.1 l), and the grid of `v2num.py` stops short of that point.
 At slab 2: K0 5.604 > 5.6, K3 390.2 > 384, K4 2759 > 2740, (k^2) 31.41 > 31.4, (k^2)''' 4322 > 4230 (`kwhere.py`). Own scan of [1.5 l~, 1.9 l~] on slabs 2-180, rows 0 and 8: only slabs 2 to 4 violate (K0: 2, 3; K3, K4, (k^2)''': 2-4; (k^2): 2).
 Two slopes of C1(2) are also too small: with the weight as written, zeta^{2+3a/2}, sup gives s'_1 = 1.801 > 1.6, s'_2 = 2.467 > 2.4; s'_3 = 3.135 <= 3.2 holds.
 *Repair:* 5.61, 10.4, 31.6, 392, 2770; 31.5, 71.3, 262, 4340; s' = 1.81, 2.47, 3.2. Own evaluation of Lemma 6.3: constant 5.96e9 instead of 5.91e9, total 1.89e10 <= 2e10. The chain n1..n3 becomes 4.14e-11, 1.49e-9, 4.96e-8. Everything still closes.
 The certificate run must include the closed end point.
**F-2 (must fix; certificates incomplete) [hand].** `Cert4P2 S D` depends on the shrinker S and on the slow data D (f3, psi3, h2). C1-C7 speak only about the base. C6(tip), (frame), (Lam) and the ray direction need an enclosure of S (`S1Facts`) and of D.
 For arbitrary S and D the target is false, so the theorem must be stated at the concrete S, D or carry these premises.
 C6(frame) also lacks the existence of P*: `|I - A DG~| <= 1/4` does not give a zero. *Repair:* certify |A G~(P_c)| <= r at one centre and contract from P_c for the true curve directly; then T5 needs no P* and no IFT output.
**F-3 (T4, wrong citations) [read].** `Lift/WindowRoot.window_root` assumes a continuous root on a compact set and returns a branch of unspecified radius. It gives neither existence nor "exactly one zero". `tip_inner` presupposes `IsTipChart`.
 The proof itself is right (g' < -1/2, |g(sigma_j)| <= delta_j: intermediate value theorem and monotonicity). *Repair:* new single-time Lean lemma "Lemma T". My reading of the tex proof found no error. Estimated 400-800 lines with the mirror half and the parameter map.
**F-4 (level 4 bookkeeping).** (a) The D^2 terms are spent exactly: -1/4 + .2 + .05 = 0, while the first NL group times E and the 1e-3 terms need a little more. The ratio lemma really uses .39 of D^2 (own evaluation), while the ledger allots it .75. So a reserve exists; write it into the ledger.
 (b) "N4 <= M4" is false: N4^2/M4^2 reaches 1.5e7 (slab 2) and 6e18 (slab 180). I found no use of it; delete it.
**F-5 (x1.16 group: artefact) [float].** Own pointwise evaluation of the third NL group at bootstrap norms (slabs 2-19 and every 8th): at most 2.4e-13, against 8.6e-8 in `nl2.py` and 1e-7 needed. The script multiplies a global K1 (attained at x = 1.9 l~) by a zone sup of u'''.
 *Repair:* certify with products taken cell by cell, all slabs. Then this is not a thin place.
**F-6 (C7 wording).** |L/(2 lam~) - l~| <= 1e-12 l~ alone allows |x k|_w 1e-12 = 1.9e-12 in N0, above 1e-14. *Repair:* 1e-16, or put the length ball into the comparison of jets in x (its radius is 3e-17, so the data suffice).
**F-7.** The outer part of C2 as formalised in P2K needs c~ >= 1/4 at every time. It holds with 6e-6 to spare at slab 180 [float, P2NEW rows]; add it to C1 as an explicit row.
**F-8.** `t9_h1_0_coh_tip32.json` is in neither manifest v42 nor v44. Pin it, or drop it by the repair of F-2.

## 1. Section 6
- Identity of Lemma 6.1: correct. [hand] every commutator, cut-off, moving cut-off, nonlocal and boundary term; [exact] `id4.py` evaluates both sides on polynomials with independent code: difference 0 with every group nonzero.
- Boundary: v(0) = 0, (u_tau)''(0) = 0, omega'(0) = 0; omega and omega' vanish at 1.9 l~. Correct.
- Regularity: k in C^4 in x with moving C^1 knots suffices. No further derivative of the flow or of the base is needed. u^(6), rho'' are piecewise continuous; reflection preserves this.
- Interpolation (Lemma 6.2) with this weight and cut-off: proof and powers of zeta correct. s3, s4, s5 = .932, 1.494, 2.179 [float], bounds hold.
- Rate: (d + 9/50) sigma^2 <= .436 <= .45 at slabs 2-8, 90, 120, 180. Constant by the ratio lemma: 5.91e9 with stated, 5.96e9 with corrected bounds.
- Sharp constant of the whole linear part (eigenproblem in splines, slabs 2, 90, 180): about 9.6, 8.4, 9.0. The proved 5.9e9 is about 6e8 times too large, so C4 is no real risk. Slab 180 is not converged in the third digit.

## 2. Transfer, sections 7-9
| clause | verdict |
|---|---|
| lam, t, T | ok; needs F-2 frame |
| tip chart, gs_ku, gs_du | mathematics ok; F-2, F-3 |
| ray chart, link, dir | ok (`rayPt_rayY_rayH`, `invCoord_*` exist; they need a `MonoArc`, orientation reversed since the parameter decreases) |
| h1_constr, h1_alpha, h1_Lam | ok after F-2 |
| h2, h2f, h3 | ok; the third jet of the difference is controlled by n3 and is taken in L2 |
| h3_K4, h5 | ok; sups over the whole reachable range, so no centre is sampled; ArcAt by `MonoArc` |
| far_end, HandOffFar | ok (`far_end_pi_of_decreasing` states what is used) |
All true-curve quantities are covered: base plus N0, N4 through T1-T3, not only the base. The reused outputs concern the same stored curve and contain t_c = 1 of slab 180 [read: ift_31, t9_h1_0_coh_tip32, win_arb_v32_31].
T3: h'''' and h^(5) re-derived symbolically, equal. Own values at the end of slab 180: far |h5|_L2 .053 (limit .15; author .041), H3 j = 3 at most 3.1e-6 (limit 1e-5; author 5.6e-6). H3 j = 3 remains the thinnest transfer clause (scales as N4).

## 3. First touch
Members: N0, N4, |l - l~|/l~, |ln lam/lam~|. Each has a strict improvement and an initial value; jumps at joints are allowed in the Lean `closing`; quantifiers there are right. eps0 and the bracket use N4 at its bootstrap value only, so the order N0, then N4, then the side members is triangular. The condition of KC5 on the far tip is supplied on every solution interval. No circle found.

## 4. Certificates
C1 after F-1, F-7; C3, C4, C5: sufficient, about an abstract base, no unknown functions. C2: must be supplied as the finite table certificate of P2K (`coer_P2`), not as the "for all z" sentence of section 10. P2KA used a stronger reserve than v3, so it implies the v3 form.
C6: incomplete (F-2). C7: F-6. With these repaired, existence of the base is only data: the stored piecewise polynomials, extended by reflection, with the C^4 matching at knots as an exact statement about the coefficients.

## 5. P2KA/LEMMA.md
Correct: nonlocal state, sign of W_bb(0), end block at 1.9 l~, unstable mode through K g^2. The base is enclosed over whole time pieces, the mixing parameter is constant in each, and the tables agree at x = 35. `coer_of_tables` states the lemma.

## 6. What may start
Lean now: KC3, KC5, KC7, KC8, KC9 (statements with the constants as parameters), Lemma T, T3, T7, T8. After restating C6: T4, T5, T6 and the assembly.
Certificates now: C1 with corrected constants, C3, C5, C4 with cellwise products. C6 and C7 after F-2, F-6.

## Not checked
All suprema at intermediate times (only rows 0, 4, 8 of selected slabs); C3 norms; the zone polynomial of Lemma 4.4; P2KA interval code; the tip-chart cells numerically; the frame matrix; first jets of T3 over the shrinker; the other transfer clauses numerically; Lean files were read, not compiled; anything before section 6 beyond consistency with sections 6-9.
