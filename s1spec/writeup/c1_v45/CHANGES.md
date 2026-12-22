# C1_identification_v45 (22 Dec 2026): changes against v44

Source: `lemmaU/bulk/fix27_texts_v44/C1_identification_v44.tex` (sha256 208e64c1..., unchanged). Built by `tools/build_v45.py`. MiKTeX: 11 pages, 0 errors, 0 undefined references, 0 overfull boxes.

- **P1 (audit F-6).** New Lemma `C1:lem:exit`: the smooth flow itself stays in the certified enclosures (first-exit argument; high modes cannot exit because a smooth function has coefficients O(n^-7) and the box is T n^-6). No Galerkin limit and no uniqueness theorem in a rough class. Prop. `C1:prop:P1` also proves that the flow reaches sigma_96. The old route is kept as a remark. Lemma kP1 and the L^2 uniqueness lemma are dropped as no longer needed.
- **P2.** Boxes and constants of step4_proof_v4; `|x| <= C_x A + 0.0177 Ybar`; chi = 1 only up to x = 31.249 (was 31.25). Remark on regularity in tau: the point left open in v44 is settled by hand.
- **Tip (F-1).** The tip is p = -1, i.e. theta = pi; p = 1 is only the base point of the gauge.
- **New section** on F-2 (base change), F-3 (cone centres), F-4 (Brouwer).
- **New Prop. `C1:prop:cert4`**: every clause of Lean's `Cert4_Step4HandoffPi`, with source certificate, value against threshold, and whether it holds on all of slab 180 or at the good time. Includes a proof of `HandOffFar`.
- Lean status updated (Curve library built in full, commit 3130aef). DKS is not used.
- Numbers: `step4_proof_v4/checks/check_numbers.py` covers this file too.

Fix round after the referee review (reviewed state: `C1_identification_v45_reviewed.tex`; edits in `tools/edits_C.py`):
- M-1: the continuation set of Lemma P2-a contains sqrt(Lambda_e) <= Ybar. It holds at the start (6.21e-13), passes to the limit (closed), and is strict at tau_e by Step 5 (open).
- M-2, M-3: rows `h1_Lam`, `h2`, `h2f`, `h3`, `h5` print the current values and thresholds; the 1.01 item is gone.
- m-1: W^{6,inf}. m-3: windows. m-4: theta(0) is a fixed point of the symmetry, continuous in tau, and pi at the switch, so it is pi; the same for the far end and the orientation. m-5, m-6 as in step4_proof_v4.
- Minor: T_* <= t_96 + 1.001 int lambda^4; D_pC = (M+E) times an invertible matrix; centre xi; constraints C_j, far energies F_j.

Open: section "What is taken from elsewhere, and what is open" of the text. Main items: P2's analytic steps (hand), pins, and the identification of Lean's objects (S_1, p, f_3, weights) with the scripts' objects, which was read and float-tested but not proved formally.
