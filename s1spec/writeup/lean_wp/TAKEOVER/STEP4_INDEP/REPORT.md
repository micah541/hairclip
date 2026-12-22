# Independent float check of step 4: from Gamma0 to the hand-off

**Everything computed here is [float]; nothing is validated.** Stored step-4 numbers are quoted as [cert] or [float, step 4].
Result: the flow was integrated all the way to and past the hand-off (k_tip = 2.4e4). No disagreement with a certified enclosure was found.

## Method
- Initial curve: parsed from `lean/CWFlow/Hairclip/C1/Gamma0Data.lean` (3761 modes; b2 = midpoint of its bracket) (`g0.py`).
- Equation: curvature in relative arclength on the half curve, `k_t|sigma = -k_ssss - k^2 k_ss - (w(s) - w(l)s/l) k_s`, `w = k k_s - int k_s^2`,
  with separate ODEs for the half length and the two axis points. Galerkin B-splines (degree 7; 9 as a check), nested refinement toward the tip,
  Radau IIA of order 5 (`cdf.py`, `sym.py`). Length, position, closure and area are not imposed, so they are independent checks.
- S1 profile and adjoint eigenfunction f3 are my own (`s1own.py`, `frame.py`); psi3 and h2 are read from the Lean data.
- Independence: step-4 solver code was not used. While comparing, I read docstrings and parts of the stored-output producers (`t1/handoff.py`,
  `p2/t9h/win.py`, `ift.py`, `p2/v33/*`) to learn what the stored numbers mean. That was after the own results were logged in LOG.md.
  Before that I had already seen t96, k96, the slab-180 k range and the alpha and sqrt(Lambda) margins in the head of STEP4_RESULT.md.
- Clock: t = 0 at Gamma0. Step-4 text labels Gamma0 "t = 0.001"; its certified t1 is elapsed time.

## Convergence (`out/conv.txt`; 14 runs)
- **Time:** loose ladder T5 (tol 1e-5; steps split 1, 2, 4, 8), at late k: orders t 5.19 then 4.31, l 4.96 then 4.51, x_tip 5.02 then 5.02. Order 5 is seen.
  The tight ladder T7 gives a muddled 2.2 for t because it is already at the floor.
- **Space:** (h ratio 1.5) x_tip order 7.7, x_far 4.7. **No spatial order is visible for t, l or k_far:** M0, M1, M2 and M3 differ non-monotonically by
  3e-10 to 7e-10, so they are at a floor whose source I did not isolate. M3 against M3x2 is 2e-12 in t, so this floor is not time error.
- **Error estimates** (spread of the M2, M3, M2x2, M3x2, P9 runs, rounded up): t 7e-10, l 6e-10, x_tip 1.2e-9, x_far 3e-10, k_far 2e-11, alpha 2e-7 relative.
- **Unexplained:** alpha agrees to about 1e-10 relative between runs at k = 300 and 1000, but both halved-step replays (M2x2, M3x2) sit 1.9e-7 (relative) off
  the others from k = 1e4 on. M1, M2, M3, P9, T7x4 and the certified values agree with each other to 1e-8 or so. The cause was not found.
  M3 also shows a passing 5e-6 deviation of alpha at the k = 100 snapshot, gone by k = 300.
- Internal checks (M2): enclosed area conserved to 7e-11, closure 1.2e-11, x_far by ODE against integration 1.2e-10. Peak RSS seen 163 MB (sampled over the late runs only).

## Agreement
Own value: M3x2 for the k = 29.35 row, M2 for the hand-off frame rows (lambda = 6.6129e-5, k_tip = 23285, inside slab 180).

| quantity | own [float] | step 4 | difference / verdict |
|---|---|---|---|
| t at k_tip = 29.3528745453 | 4.59785053930 (est. 7e-10) | 4.597850539485831 [cert] | -1.9e-10 |
| half length there | 24.14666709240 (6e-10) | 24.14666709221 [cert, L/2] | 1.9e-10 |
| far-end x there | 0.84121611134 (3e-10) | 0.84121611133 [cert] | 1.8e-11 |
| t at hand-off (blow-up time to this accuracy) | 4.59785802605 (7e-10) | [4.5978574775, 4.5978586144] [cert] | inside |
| lambda there; lambda k_tip | 6.6129e-5; 1.539813 | [6.492e-5, 6.741e-5] [cert]; S1 tip 1.539821 | inside |
| alpha at equal lambda, 16 points of slab 180 | -1.1725e-4 ... -1.1310e-4 (2e-7 rel.) | certified point enclosures | 1.1e-8 to 2.2e-8 relative |
| sqrt(Lambda) | 6.9e-10 | <= 2.0e-9 at points, <= 2.29e-8 on the slab [cert] | below |
| (H2) energies [14, 60] | 7.6e-11, 3.2e-10, 1.3e-9 | <= 3.7e-10, 1.8e-9, 1.7e-6 [cert] | below |
| (H3) window at y = 253 | 1.39e-8, 5.0e-8, 1.64e-7, 4.5e-7 | <= 3.5e-8, 1.3e-7, 3.8e-7, 1.3e-6 [cert] | below |
| (H2f) [60, 700] | 1.07e-7, 3.4e-7, 9.2e-7 | <= 3.2e-7 (level 0) [cert]; thresholds 1e-6, 5e-6, 1e-5 | below |
| arm slope at y = 700; max angle | -0.12098; 0.1204 | <= 0.12104 near this time; angle <= 0.12782 [cert] | below |
| axis crossing of the arm, arclength / lambda | 33338 | about [3.331e4, 3.342e4] near this time, extrapolated from the neighbouring ball [cert] | inside |

`cmp_alpha.py` infers lambda at the certified points by linear interpolation of ln(lambda) over the slab, so the 1e-8 there includes that error.
**Not compared:** curvature at the far end (own -0.80091650), tip position and the loss-of-embeddedness time have no stored certified value that I found.
For the last, own first contact with the axis is at t = 0.00191558 (label 0.0029156) near x = 23.74, by the open end; four runs agree to 3e-11.
This fits the project's "about 0.003". The half curve does not cross itself before that, by a coarse polygon test.

## Two differences that looked like disagreements
1. Certified (H2f), (H3) energies are up to 3 times mine. They are upper bounds over wide time balls: a stored run on a narrow ball is within about 11% for the window at 253,
   and step 4's own float shell values (`handoff_P11v2.json`) at equal k match mine to 0.4% or better.
2. The same float file has A (about sqrt(Lambda)) 1.70 times smaller than mine, and alpha 7e-7 off. Its script fits the frame by least squares instead of solving
   the three constraints, which lowers A. Against the certified *constrained* alpha the difference drops to 1e-8.

## Finding on wording (not a gap)
Gamma0's slot half-gap is **0.00704** at the neck x = 0.49 and 0.0106 at the other neck (`gap0.py`, [float]). The quoted "half-gap >= 0.0248" holds only on the straight
plateau (T2_REPORT.md says so; STEP4_DESIGN.md:152 and shorthand elsewhere do not). The embeddedness certificate is a separate box test and is not contradicted.

## Limits
- Agreement in float does not validate step 4's error bounds, and says nothing about the hand identification C-1.
- Hand-off frame quantities were computed in double precision; sqrt(Lambda) and w were not checked by an independent route. The (H2), (H3), (H2f) energies were,
  by spectral differentiation (`shellchk.py`), and match.
- A few early scripts ran without `-I`, and some short comparisons ran while my own ladder was running (two processes at once).

To rerun: `ladder2.sh`, `s1own.py`, `frame.py`, then `post.sh`; `cmp_alpha.py` last. Large data: `/home/claude/s1spec/step4_indep_scratch/`.
