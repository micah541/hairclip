# An independent check of step 4

Aim: catch an error of formulation or code in Gamma_0 -> P1 -> switch -> P2 -> T9. The two kits rerun the same code, so they cannot do this. The new code
must share only `gamma0_final.json` and, for comparison, the stored outputs. No import from `step4/`.
All run times are estimates, not measurements, for one core of the i7-10700.

## Different formulation
Step 4 uses the tangent angle in a Fourier sine series, then a normal graph over a base in rescaled time. Use instead **curvature and arclength on the
half curve**, in physical time, on a graded finite-element mesh:

    k_t + w k_s = -k_ssss - k^2 k_ss,   w_s = k k_ss,  w(0) = 0,   half length:  l' = w(l)  (k_s = k_sss = 0 at both ends)

with `w` the tangential velocity that keeps s as arclength from the tip. The k equation is `pt_cKap` (`Curve/Arclength.lean:349`:
k_t = V_ss + k^2 V) with V = -k_ss; still check the transport term symbolically before coding. The position follows by integrating the angle. Quintic Hermite elements, mesh width proportional to `1/k + c s` and moved with
the scale, about 600-1500 elements. Implicit time stepping (Radau IIA, 3 stages), step proportional to `1/max k^4`.

## Tier 1: non-validated independent run (do this first)
Run from Gamma_0 (built directly from the 3762 modes and the closure root) to max k = 2.37e4, in double precision, then repeat with halved mesh and step.
* Compare at 10 P1 checkpoints: `t -> (L, X0, k(tip), k(far end))`; at t96: k(s) on the half curve; at the end: t1, lambda1, and with separate S1 code
  x_c, alpha, sqrt(Lambda), shell and window energies, slopes, Lemma O data.
* **Evaluate every clause of `Cert4_Step4Handoff` from the Lean text on this curve**, including which circle parameter carries the tip. This is the test that
  finds F-1-type errors.
* Expected agreement: 1e-8 to 1e-10 relative in k, L, t; alpha to about 1e-8 absolute (threshold room 3.3e-5). The window energies (3e-8 to 1e-6) need the slope
  to about 1e-5, which is reachable. `sqrt(Lambda)` of about 2e-8 is close to the floor of double precision in high derivatives: use long double or a spectral
  tip element for that row, or treat it as order of magnitude only.
* Cost: about 5000 unknowns, bandwidth about 20; 2e4 to 1e5 steps at 5-20 ms: **2 min to 35 min per run, under 300 MB**. Code about 600-1000 lines of Python
  with numba or C.
* Establishes: the formulation, Gamma_0, clock, scale, sign and gauge conventions, and all hand-off numbers to the stated accuracy, from independent code.
  Does not establish: any rigorous bound.

## Tier 2: rigorous residual of the stored base in the other formulation
Take the stored (SE)-corrected base as data (exact dyadics) and enclose the residual of the curvature equation above with a small independent interval evaluator:
piecewise polynomials in (s, tau), ball coefficients, range bounds by subdivision; no use of T6's `tp`, `engine`, `base`.
* The residual in k is `r_xx + k^2 r` plus transport, with r T6's normal residual. So compare weighted L2 norms of the k-residual with what the jets of r in
  `p2/t6c` imply, on about 12 of the 179 slabs (2, 3, 11, 40, 80, 120, 150, 153, 160, 170, 174, 180) and both slab ends.
* Cost: T6 needs about 30-60 s per slab; an unoptimised evaluator perhaps 5-20 min per slab: **1-4 h total, under 500 MB**. Code 500-900 lines.
* Establishes, rigorously and independently: the base is an approximate solution with the claimed defect on those slabs. Does not establish that the true flow
  stays close: that needs the coercivity.

## Tier 3: the stability constants, float only
Assemble the constrained quadratic form of P2 (Hermite elements, own weights and constraint functions) at the 26 times of the T7 certificates and compute
its smallest generalised eigenvalue. Compare with `c_I >= 0.0528` and `rho_c >= 0.0471`. Dimension about 1000: **seconds per time, under 300 MB**.
Then integrate the scalar inequality for Y with the tier-2 defects. Establishes: the certified rates are plausible and not on the wrong side. Not a proof.

## Why not one fully rigorous small solver
A plain a-posteriori L2 estimate `d/dt norm(d)^2 <= C(t) norm(d)^2 + defect` works for early times only. The crude C(t) scales like `max k^4`, and its
integral up to t1 grows like the elapsed rescaled time times a constant well above 1, on top of a large constant from P1. The amplification then exceeds any
defect in fixed precision. A rigorous independent proof needs either the block propagation of `t3/slab.py` or the constrained coercivity of T7, which means a second
implementation of step 4. That is thousands of lines and tens of CPU hours (P1 alone took 6.24 CPU-h). It is not "small".

A cheap rigorous piece that *is* worthwhile: redo P1 slab 1 and one late slab (for example 90) with a second code that uses the first-exit argument of
C1_AUDIT section 4 and a plain componentwise method at higher precision with short steps. Slab 1 has 1000 modes; estimated minutes to an hour, under 800 MB.
It checks the residual, the nonlinearity and the tail logic of `slab.py`, and not the whole chain.

## Recommendation
Tier 1 first, with the clause evaluator. Then tier 2 on the 12 slabs. Tier 3 is a by-product. Together they remove "one implementation" as the main objection
for formulation errors. They do not replace the hand derivation of P2 Steps 2-6 (C1_AUDIT F-5), which needs a second *mathematical* derivation of the four energy
inequalities, for example by sympy with explicit fluxes, as was done for the E_I identities.
