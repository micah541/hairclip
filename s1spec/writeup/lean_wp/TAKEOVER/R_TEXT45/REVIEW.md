# Referee review: step4_proof_v4.tex (51 pp) and C1_identification_v45.tex (11 pp)

Read only. No Lean compile, no certificate rerun. [C] = compared with a certified JSON or exact; [H] = argument re-derived by hand; [F] = float.
Line numbers: S = step4_proof_v4.tex, C = C1_identification_v45.tex.

## Verdicts
* **C1_identification_v45: sound after fixes.** One proof (Lemma P2-a) has a hole in the definition of its continuation set (M-1; one-line repair).
* **step4_proof_v4: sound after fixes.** The statement of Theorem 4(c) is not the statement the chain needs (M-3).
* **Chain to Cert4_Step4HandoffPi:** every clause has a source, but one clause (`h1_Lam`) rests on a factor that is asserted, not proved (M-2).
  With M-1 to M-3 repaired I see no other missing step. The analytic steps of Theorem P2 remain hand proofs.
This is not a statement that step 3 or step 4 is closed.

## Major
**M-1. Lemma P2-a omits the energy hypothesis (C, part (b)/(c)).** The set S asks for the decomposition, F = 0 and the boxes only. Part (c) then
applies Steps 1-6, which assume sqrt(Lambda_e) <= Ybar on the whole interval (S:386; Step 5 "improves the hypothesis"; Lemma J and Proposition
"ramp" use it too). As written (c) assumes what it concludes. S Step 7 has the condition in its set T, so the two texts also disagree.
*Fix:* add "sqrt(Lambda_e) <= Ybar on [tau_a, tau']" to the definition of S; in (e) it passes to the limit (Lambda_e involves e up to order 3, convergence is C^4);
in (f) it stays because Step 5 gives 6.21e-13 < 1e-12.

**M-2. `h1_Lam`: the factor 1.01 for the full Lambda has no proof (S Lemma H1(iv), O8; C section 8 item 2).** Both texts say so openly. Lemma "distortion of the graph map"
controls only the rho-norm of u_t - u_b, while Lambda contains second and third derivatives. "Room over 1000" is not an argument until some finite
factor is proved. It is the only clause of the premise whose stated bound is not derived.
*Fix:* prove any crude factor. Since d_s u_s = e cos(del)/(lam cos d) and dsigma/dx are explicit, differentiate twice and three times and use the certified sups
(|k u| <= 0.0066, |d| <= 0.0538, boxes for e, L2 norms for e'', e'''), for instance C <= 50. The transfer then gives sqrt(Lambda) <= 2.29e-8 + 50 * 2.5e-11 < 5e-8.
The e''' part must use V_2, not a pointwise box (there is none on y < 22). A 20-line lemma; no new certificate expected.

**M-3. Theorem 4(c) states the superseded hand-off list (S:117-135, Table 1).** It has the shell thresholds (2e-7, 1e-4, 0.2) and the cone family L = r_c/4, r_c in [200,380]. The Lean premise
needs (1e-8, 1e-6, 1e-3), (H2f) on [60,700], and L = 50, X = 3, centres [300,380]. These are only in bullets of section 10.1. C Theorem (iv) and Proposition cert4 cite "Theorem 4(c)".
*Fix:* move the 10.1 bullets into Theorem 4(c) as (H2'), (H2f), (H5'); keep the v3.2 list as a remark. In C's `h5` rows print numbers for the fixed-L family
(slope <= 0.08, |h''| <= 0.03, ||h'''|| <= 0.004, jets 1..4 <= 0.12; far: 0.08, 0.04, 0.004, 0.15) with bounds and files. If the L = r_c/4 jets are used, add the scaling sentence:
L = 50 < r_c/4 and 150 < 0.75 r_c for r_c >= 300, so each fixed-L datum is at most the v3.2 datum.

## Moderate
**m-1. Regularity of e (S:392; C P2 intro and Lemma P2-a).** "e in W^{7,inf}" is false in general. With khat in C^4, khat^(5) only bounded, the graph equation has the term
khat' e e' / (1 - khat e) in e'' (small.py), so e is in W^{6,inf} and no better. The level-3 identity needs e^(6) in L^inf only, in weak form, so nothing breaks.
*Fix:* write W^{6,inf} and say that the j = 3 identity is tested weakly. The same sentence stands in LEMMA_F.md 1.5.

**m-2. "C^1" in Theorem P2 (S, statement).** lambda, c, t are only continuous, and C^1 on each base slab (C, Remark "regularity in tau"). *Fix:* use that wording in S.

**m-3. Window range.** S (H3), Table 1 and section 7.4 say y in [50,253]; Lean asks y_w up to 253.125. The code covers starts up to 253.5 (win.py `sliding`, step 0.5; same in win_arb.py) [C]. *Fix:* print [50, 253.5].

**m-4. Tip parameter (C, proof of HandOffFar and the tip-chart row).** "By symmetry theta(0) = pi": symmetry gives theta(0) in {0, pi}. *Fix:* add "it is pi at the switch (alpha = pi - s x),
and the foot-point parameter is continuous in tau, so it stays pi". The same fact fixes theta(l) = 0 and the decreasing orientation.

**m-5. Global graph at the switch (S Lemma switch; C (b)).** Lemma P2-a starts from the statement G(tau_a, p_a) on the whole closed base. The switch lemma does not state it. *Fix:* add
"e is defined on all of [0, l] and is even about both ends (1902 cells cover it), with |k e| <= 1/2" to the lemma, and carry it through Lemma "change of base".

**m-6. Alpha shift in (H2), (H2f), (H3).** S says how the true-curve shift of (x_c, lambda) enters; it says nothing on alpha, although U contains alpha and camp43/t9 have no such term. The effect is
negligible [F]: sqrt(E_j) changes by about 1e-10, room 2e-3 (windows) and 3e-2 (shell j = 2); see small.out. *Fix:* one sentence with this number.

## Minor
1. C Prop. P2: T_* <= t96 + int lambda^4 drops (1 - vartheta); write 1.001 int lambda^4.
2. C (a): D_pF is M + E only after an invertible change of parameter directions (the t-direction is a combination of the g_i), not a "fixed scaling".
3. The letter c is both the centre and 1/4 - a~ (S Steps 1-2; C (d), formula a = a~ + x1 + vartheta c). Rename one.
4. C (e): "F_j" denotes both the constraints and the far energies; rename the constraints.
5. S 1.6 is a heading with no text (page 8; its table is on page 10); page 7 and 9 are single tables. Add a sentence and `[tb]`.
6. S Table 10 (page 49): columns touch the vertical rule; two long names collide with the hashes. Set in two stacked blocks.
7. C page 11 holds three lines; S prints the placeholders "manifest v42: hash pending" and the AI-use note. S still calls itself a rewrite with a Galerkin lemma "no longer needed"; move that lemma to the appendix.
8. S "(Y)" paragraph: sentence starts "the script" after a full stop.
9. Records, all stated in the texts: v43, base_change, graph_factor, cone_ray and the lambda_1 bound are unpinned; lambda_1 has 0.147% room, so pin that assert first.

## Checked and found correct
* First-exit lemma and Prop. P1 [H]: signs of z', mode 1 (no decay), monotone Duhamel bound, only finitely many modes can exit since smooth coefficients beat T n^-6; reaching sigma_96 uses only the Lean blow-up criterion and
  L nonincreasing. Uniqueness, smoothness, symmetry come from the Lean flow, not from the enclosure. No circularity with step 3.
* Base change [H]: the ODE for D and the transport removal are right; bars 2, certified ratio 1.48.
* Lemma J(1), Lemma Y, Lemma kP2 [H]; the order (Y) -> J -> F_0..F_3 -> boxes has no circle once M-1 is repaired.
* Brouwer step F-4 [H]: map continuous, box 7.8e-12 inside the widening 1e-10, matrix hull invertible by 0.4091 < 1. Fixed point is an exact zero.
* b2 quantifier [C]: Lean's b2_lo_q, b2_hi_q equal b_j_closing_interval digit for digit. P1 is seeded with the whole interval, so the enclosure holds for every admissible b2.
* t = 0 to past t1, T_max identification, HandOffFar ordering, orientation and far_end [H, given m-4].
* Shells, H2f, windows, K4, alpha, lambda_1, gs_ku, gs_du thresholds against Lean's text [C].
* Numbers: check_numbers.json is current for both files (176 rows, 0 bad). The other 636 decimals were value-matched against 402 JSON files (scan.py): 33 without a hit, all explained (S1 tip data are in s1_tight/ext_tip;
  products, history, arXiv ids). Headline values were compared by key with status, t1clock, summary, t9_far, t9_h6_v32, t9_lemmaO_far, amp43, graph_factor: no error found. A value match does not prove
  the right key for 2-digit numbers.
* Table 10: 32 of 33 hashes match the disk; the other is the documented check_outA5.json exception.

## Not checked
The suprema behind Lemma 4c, T7, T8; T6; the P1 engine; whether S and D of Lean are the coded objects; page layout beyond a thumbnail pass and two enlarged pages.

# Delta check (22 Dec 2026)
Compared: `step4_proof_v4.tex`, `C1_identification_v45.tex` against their `*_reviewed.tex`. Texts not edited. Script: `lamt_check.py` / `.out`.
**Verdict: every finding is fixed; nothing blocking or major is left. One small omission (D-1) and four wording points.**

| finding | state |
|---|---|
| M-1 energy condition in the continuation set | fixed: in the set, closed under limits, strict by Step 5 |
| M-2 factor 1.01 for the full Lambda | fixed by Lemma `lem:lamt`, checked below |
| M-3 Theorem 4(c) list | fixed except D-1 |
| m-1 regularity | fixed, checked below |
| m-2, m-4, m-5, m-6; minor 1-8 | fixed (minor 9, pins, is stated as open) |
| m-3 windows | fixed, checked below |

**Lemma `lem:lamt`: correct as a crude bound.**
* Formulas for u'', u''' [sympy, my own derivation]: u'' exact; in u''' the whole dependence on kappa, kappa_s is the printed one.
* Steps 2-3 [H]: foot shift |e| sin d/(1-ku), and the kappa_t, kappa_s difference terms in the script, re-derived; no term missing. `zeta|e''|^2` is legitimately split with one factor bounded.
* Step 4 [H]: zeta(sigma) <= zeta_inf(x) is used in the right direction. The outer ramp [57,60] is included (V1, V0 with 2.1875/3, 7.53/9), as is the strip.
* Sum, recomputed in my own code from the c_ji [F]: parts 1.005, 1.1156, 4.808, 4.726, total 6.907 (script 6.926 [C]). With 22.885: C_Lambda 29.79 (script 29.811 [C]); sqrt(Lambda) 2.2843e-8. The printed 6.93, 29.82, 2.285e-8, x2.18 stand.
* Direct test [F, 40 digits]: S_1 by its ODE, a **model** base of hand-off size, 60 random e, true graph by root solving. |q^(j)| over its bound: at most 0.996 (tip, j<=2) and 0.999 (ramp [10.3,16], j<=3). This tests the inequalities, not the certified zone maxima.
* I did not rerun `lambda_factor.py`; its input hashes are current. The parameter part 22.885 was taken from `clam_wide` as reviewed before.

**Weak level-3 identity under W^{6,inf}: correct [H].** e'' is in W^{4,inf}, so e is in W^{6,inf}. In 2 int (T_3 w_3)'' d_x^2(.) both factors stop at d^6 e; the coefficients, d^2 r after pairing and the ee'(kappa''' - r') term stop at kappa^(5). All are bounded, so mollifying in x is enough.

**Windows to 253.5 on the error side: justified [H, code reading].** `t9.py` puts the frame (x_c, lambda) explicitly into y_h, so the slack is *not* used twice: it only covers |e| and the end of the range. The last bin starts at y = 250.17 and takes all cells up to 380.5; the window from 253.5 ends at 380.25. That leaves 0.25, against |e| about 1e-3. A_j and B_j come from the whole-far-field F_j and have no upper limit in y. `KCH` is a maximum over all cells up to 380.5.

**Theorem 4(c) against `Step4HandOffPi` / `HandOffWith`.** h1 (three parts), h2, h2f, h3, h3_K4, charts (H4), h5 (both families, own units, L, X, M, all thresholds, centres to the far axis point), h6 and HandOffFar all match, with the right thresholds. Printed values agree with the JSON files of the v43 rerun and are rounded outward (own-unit far values recomputed: 0.020305, 3.3344e-4, 0.010478, 6.669e-4). t_1 > 0 and t_1 < T* follow from (b) and (H6).

* **D-1 (small, fix).** 4(c) says it lists "the clauses of the Lean premise", but **lambda_1 <= 6.75e-5 is missing**; it says only lambda_1 > 0. C-1 has it (6.7401e-5, room 0.147%, unpinned). Add it to 4(c) and to Tables 1 and 2: it is the thinnest hand-off margin of all.
* **D-2 (wording).** (GS) in 4(c) prints no requirement; add "(required: 1/2 and 1)". The clauses `link`, `dir`, `far_end` are only in C-1; say so.
* **D-3 (wording).** "holds for Ybar <= 9.12e-10" (Table 1, Lemma H1(iv)) is the arithmetic limit. `lem:lamt` is proved only for sqrt(Lambda_e) <= 1.7e-12.
* **D-4 (wording).** Step 1 says the identities for B, V_2, F_2 "are of lower order". In strong form they still contain d^6 or d^7 of e; they too need the weak form (LEMMA_F section 6, j <= 2). One clause suffices.
* **D-5 (wording).** Section 8 speaks of the eight cone rows only; that the row [200,210] covers the K_4 cylinder with *ray* centre 200 is said only in C-1 (F-3). Add a pointer.

**Nothing new broke.** No undefined or duplicate labels, no "??" in either PDF (52 and 11 pages); `check_numbers.json` 204 rows, 0 bad, all hashes current; `lambda_factor.json` and `alpha_shift.json` input hashes current; pages 3-6 and 34-37 viewed. Neither step 3 nor step 4 is called finished.
Not checked: LaTeX logs (none kept), the remaining pages at readable size, and the items under "Not checked" above.
