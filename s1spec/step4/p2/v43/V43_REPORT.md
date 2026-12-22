# V43 report: repair of Theorem P2 (Dec 21-22, 2026)

**Result: the repair closes.** Ybar = 1e-12 and all boxes stand, no hand-off threshold is missed. H1 is closed by a time-integrated argument. Proof text: `P2_REPAIR.tex` (pdf compiled with MiKTeX, 0 errors). Not independently reviewed, not pinned, no closed file edited.

## 1. Claims of P2_INDEP, checked against proof and code
All confirmed: H1, G1-G6, G8, N1 (time offset in camp.py), T1 (W_inf text omits the flattening), weight mismatch (factor <= 1.2831), round-to-nearest sums (absorbed by 1e-12 relative inflation).
Two more found here:
- Lemma J, items (3),(4), used (I0),(I2) without their nonlinear parts N_I0, N_I2 (`camp.cascade`). Now included.
- T_j starts at y = 14, i.e. x = 16.24908, where zeta_inf < 1 on a sliver of length 9.2e-4. Relative cost <= 3.3e-11, charged as 1e-9.

## 2. Numbers [cert, conditional on the hand steps of the text]
| quantity | pinned | v43 | limit / room |
|---|---|---|---|
| min rho_c | 0.04711 | 0.04492 (interval 24) | > 0 |
| residual level sqrt(Lambda_e) | 3.214e-14 | 4.175e-14 | Ybar 1e-12: x23.9; with the switch datum 6.21e-13: x1.61 (unchanged) |
| A_0..A_3 | 6.5782e3, 6.1636e4, 1.1237e6, 1.1238e8 | 6.5782e3, 6.3048e4, 1.1633e6, 1.1823e8 | |
| Ybar limit from E3 (binding) | 1.576e-11 | 1.498e-11 | x15.0 |
| Ybar limit from K4 | 2.891e-11 | 2.760e-11 | x27.6 |
| far boxes (e, e', e'', e''') | 6.42, 4.69, 1.99, 1.69 | 6.43, 4.57, 1.92, 1.70 | rooms at 1e-12 |
| x^2 e''' on y in [22, 28] | unchecked | 6.9e-5 | 1e-2, x145 |
| x e'' on y in [14, 28] | unchecked | 2.1e-5 | 1e-2, x499 |

The Ybar limits are indicative (the Lemma 7 excess is evaluated at Ybar = 1e-12).

## 3. H1
No pointwise e''' bound for y < 22 is used any more. In N3' the ramp e''' enters at most affinely, so the excess over the reference box costs (t^2-1)^+ <= t^4/4, and sup|e'''|^4 is integrated in time through V_2 (uniform) and the dissipation V_4, which is controlled from the switch label on. The excess is <= 9.3e-6 of the inflow. (P2-a)(c),(f) need only the boxes that remain.

## 4. Hand-off
- `|alpha|`, `sqrt Lambda`, `t1`, `lambda1`, switch: none of their transitive inputs changes (`out/inputs43.json`). The bound on the modulation speeds stands.
- 34 runs of the amp-dependent stages, unmodified, in a private overlay with the new amplification: all rc 0, no pass flag flips (`out/handoff43.json`, `down/final/`). With the pinned amplification 28 output files reproduce (two only to 1e-9 / 5e-7: `t9_axis_crossing`, `t9_lemmaO*`, independent of amp).
- Margins old -> new: H2 unchanged; H2f x3.1885, 4.9834, 4.1067 -> 3.1885, 4.9834, 4.1065; H3 windows 5.700, 79.27, 26.51, 7.800 -> 5.700, 79.27, 26.50, 7.703; K4 on the v33 cone x143.5 -> x137.6; H4 far x15.59 -> x14.41, H6 record H4 cone 4.18 -> 3.88, far 5.68 -> 5.26; cone slope x1.39768 (same); sup|k~e| 1.74285e-3 (same); GS, hfar, Lemma O: same to 3 digits.
- GZ_H6 replay: every literal identical.
- **One Lean literal is now too small:** `Numerics.lean:108` `HandOffH2f.NHThreeErrTwo : G2 <= 2.4351e-6`; the new value is 2.43518e-6 (over by 2.9e-5 relative). No theorem outside `Numerics.lean` uses that structure; Cert4's threshold 1e-5 is met x4.1. Suggested literal 2.4352e-6. Not edited.

## 5. F-4
The enclosure on P_hull widened by 1e-10 stays invertible (||I-RM|| <= 0.4091), the shift is <= 7.8e-12 < 1e-10: Brouwer closes. sqrt Lambda <= 2.2837e-8, |alpha| <= 1.1913e-4 on the widened hull. The factor 1.01 (graph-map distortion) in it is a hand estimate, inherited from clam.py.

## 6. Reproduction
Terms off: closure (25/25 rho_c), ycomp rows, amp_A1_w180.json and clam reproduce the pinned values. `run43.sh DIR`, `dbl.sh`; sympy: `sym43.py` (15 identities, all 0).

Double run: the 11 outputs of `run43.sh` and the 33 outputs of the downstream reruns are identical apart from timing/args. Proof tree: every pin of manifest v41 (1078) verifies; the closed manifest verifies except the known `check_outA5.json` exception and two log files whose pass-A hash was overwritten by pass B on Nov 12. No data or script outside v43 changed; Python wrote `__pycache__` files in `t7/` and `p2/t8se/`.

## 7. Open
- Independent review of P2_REPAIR.tex and the v43 scripts; pin stage; step4_proof / C-1 texts to cite it; the Lean literal above.
- [hand]: Lemmas 2 (inequalities), 4, 5, 7, 8, Prop. 9. Parts of Theorem P2 not named in the tex were not re-reviewed.
