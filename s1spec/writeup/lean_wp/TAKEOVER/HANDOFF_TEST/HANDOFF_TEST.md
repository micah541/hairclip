# HANDOFF_TEST: do the Lean hand-off clauses hold, convention by convention, on the real step-4 curve?

**Verdict.** With tip parameter `pi`, every clause that can be evaluated on the stored curve holds, and no second convention
error was found. With tip parameter `0` (`Main.Step4HandOff`, `Cert4_Step4Handoff`, still used by `hairclip_blowup`,
`_exists`, `L`, `C`) the hand-off is false for the real clip. This is a [float] convention test, not a certificate.

Labels: [cert] = quoted from earlier step-4 or premise certificates, not recomputed here; [float] = computed here in double
precision (S1 in 70 digits); [hand] = argument.

## Method
* The definitions were transcribed from the Lean text (`lib.py`, `handoff.py`). No step-4 definition is imported.
* Data used from step 4: the curvature polynomials of base slab 180, read through step 4's own loader (`extract_base.py`);
  the P1 checkpoints; the tabulated adjoint profile `step3/outA5.txt` for `f3`.
* S1 was solved again from its ODE: D = 2.50080627661985, k(0) = 1.539820637871968, sigma_tip = -2.249077651121064,
  ray angle 1.861736419016.
* psi3, h2 come from `SDDef/Data.lean`, the graph operator from `GraphOpDefs.lean`.
* The base curve is not the true solution. Certified differences are small but are not added to the values below; the
  [cert] column has the earlier true-curve bounds where I had them.

## Witnesses (tc = -1, start of slab 180) [float]
* Parameter theta = lift angle, `gamma(t, theta) = Phi_t(e^{i theta})`; the uniform-arclength label pi(1 - l/ell) is used as
  representative (l = arclength from the tip in units of e^{lnlam}, ell = 356372.44).
* P1: t = 4.597858 ([cert] t1 in [4.5978574775, 4.5978586144]), lam = 6.740064e-5, alpha = -1.173863e-4.
  xi = 19.19895 is computed at tc = +1; it moves by about 1e-6 over the slab. xi has no threshold.
* theta(x) = pi - pi l(x)/ell, DEcreasing; theta(0) = pi, theta(60) = 3.1410637.
* vartheta(14, 60, 200, 490, 700) = 3.141449, 3.141044, 3.139809, 3.137248, 3.135387; thetaEnd = 0.
* h(14, 60, 200, 490, 700) = -0.01583, -0.30093, -3.43169, -20.91869, -42.89687.
* u(0) = -1.1738e-4, u(5) = -5.869e-4, u(60) = -0.27855; the link is vartheta(14) = theta(x0), x0 = 16.249.

## Clauses at tip pi (tc = -1; tc = 0 and +1 are similar or slightly better, `out/clauses.txt`)
| clause | value [float] | threshold | earlier [cert] bound |
|---|---|---|---|
| lam <= 6.75e-5 | 6.740064e-5 | 6.75e-5 | 6.740068e-5 (room 0.15%) |
| abs(alpha) | 1.17386e-4 | 1.5e-4 | 1.1740e-4 |
| Constraints (three pairings, with f3 even ext.) | <= 1e-16, solved for | 0 | - |
| sqrt(LamOf) | 7.3e-10 | 5e-8 | 2.29e-8 |
| IsTipChart: residual, theta' < 0, evenness | 9e-15, yes, 7e-15 | - | - |
| gs_ku, gs_du | 1.81e-4, 9.76e-3 | 1/2, 1 | 6.52e-3, 0.0542 |
| IsRayChart: residual, vartheta' < 0, max angle | 3e-16, yes, 0.1227 | angle < pi/2 | 0.1279 |
| link, dir | x0 = 16.25; 3.2e-6 >= 0 | [0,60]; >= 0 | - |
| far_end (thetaEnd = pi - pi = 0) | 1.7e-3 >= 0 | >= 0 | - |
| H2 j = 0,1,2 | 8.2e-11, 3.5e-10, 1.5e-9 | 1e-8, 1e-6, 1e-3 | - |
| H2f j = 0,1,2 | 1.14e-7, 3.65e-7, 9.6e-7 | 1e-6, 5e-6, 1e-5 | thinnest x3.19 |
| H3 j = 0..3 (42 windows) | 1.5e-8, 5.4e-8, 1.7e-7, 4.7e-7 | 2e-7, 1e-5, 1e-5, 1e-5 | - |
| K4At, centre vartheta(200) | 2.07e-4 | 0.06 | 5.6e-3 |
| H5 cone (17 centres): derivs 1-4, norm h5, slope, h'', norm h''' | .0264, 1.2e-5, .0264, .0088, 2.4e-5 | .12, .12, .08, .03, .004 | - |
| H5 far (233 centres to thetaEnd, past the axis) | .0398, 5.3e-5, .0398, .0200, 2.7e-4 | .15, .15, .08, .04, .004 | - |
| H5 graph arcs (d xi/d theta > 0, theta increasing) | all | - | - |
| HandOffFar: vartheta(700) between 0 and vartheta(490) | 3.13539 in [0, 3.13725] | - | - |
| H6 at pi: smooth, periodic, immersed | from the flow class | - | [hand] |
| H6 at pi: c(2pi - theta) = conj c(theta) | 1.5e-14 on Gamma0 | 0 | propagated by uniqueness [hand] |

The thinnest margins are lam (0.15%), alpha (x1.28) and far `h''` (x2.0). H3 windows and H5 centres are sampled; the other
sups are on grids. The family constant `K` does not occur in the hand-off data (`OData`).

## Conventions checked
1. **Tip.** At alpha = pi the P1 curve has Re 19.0627 and curvature -29.35 (increasing alpha); at alpha = 0, Re 0.841 and
   +0.801. For tip 0 with this P1, u(0) = -2.7e5 and |k u| = 4.2e5 against 1/2. For any other P1, matching the tip curvature
   at theta = 0 needs lam about 1.9, not 6.75e-5 [float + hand].
2. **Orientation.** S1 has T(0) = -i, nu(0) = +1, k(0) > 0; the clip at pi has tangent +i for increasing theta. So theta(x)
   decreases and no reflection is needed. P1 at t96 agrees with base slab 2 on the side alpha = pi - s l (differences shrink
   to ~1e-2 or less as the times approach) and is off by O(1) to O(30) on the other side.
3. **Far end.** thetaEnd = 0 is forced. thetaEnd = 2 pi violates far_end and HandOffFar.
4. **alpha, u, normal, ray.** alpha is negative, and the tip-chart alpha and the ray-chart slope profile U1 agree. Flipping
   the sign of alpha gives sqrt(Lam) = 1.8e-3 and H2 j=0 = 1.4e-4, both far outside. The same sign flip represents a flipped
   normal or the mirror arm. A x2 for full-line instead of half-line norms would not be noticed by the thresholds; the Lean
   text is half-line, as in `h1.py` [read].
5. **Flow sign, speed and clock.** The normal displacement between P1 checkpoints matches -kappa_ss nu to 0.01-6% where the
   speed is not near zero (coarse steps: trapezoid in time), and dL/dt matches -int kappa_s^2 to 0.03-2%. P1 starts at
   t = 0 from exactly the Lean Gamma0 (all 3761 modes, L0 and X0 identical; b2 to double precision). The "0.001" of the
   snapshot is only a file label.
6. **Frame law.** lam'/lam = -0.250005 and alpha'/alpha = -0.256158 over slab 180 (expected -1/4 and lamt = -0.256153).
   The Lean graph equation agrees with a direct geometric computation at 3 points, with b_graph = -b_frame; the other sign
   of b is visibly wrong.
7. **Slow data.** L psi3 = lamt psi3 with the Lean L (12 points, within 1.1e-5 relative, worst near the tip); Phi_F = O(alpha^3), so psi3, h2, lamt, F and Psi share one
   convention (flipping h2 breaks it for x <= 6.5). The tabulated f3 profile is rho-orthogonal to p and Re nu to ~1e-5.
8. **Units.** [14,700], [48..380] and the L = 50, 113 cylinders are in units of lam1; cylinder derivatives are in units of L.
9. **S1 axis crossings.** S1 meets the axis again at x = 2.33 (Re = -0.830). The tip is therefore fixed by the reflection
   theta -> 2 pi - theta, not by lying on the axis; H6 at pi says this.
10. **Label under the flow [hand].** The flow is equivariant under p -> p^{-1}, so p = 1 and p = -1 stay on the axis: the tip
    stays exactly at pi and the far point at 0 (or 2 pi). The change from step 4's gauge is an increasing reparametrisation
    commuting with the reflection. The clauses use theta only through order, centres named by vartheta, and the reflection,
    so they do not depend on it.
11. **Cert 1-3.** Same S, D and signs as the hand-off, by reading. Evaluated on S1 at grid points, all inside: TipEncl, TipS
    turning and X0, ArmEndS, ArmRampS, ArmCoreS, GS2Cells (5.390e-4 vs 5.40e-4), GS2Sups. The other tables of Cert 1-3 were
    not evaluated here.

**Mutual consistency.** One choice of (P1, u, theta, h, vartheta, thetaEnd) satisfies all evaluated fields together.

## Not evaluated
* The true solution itself: values are for the base curve; true-curve control rests on the earlier step-4 certificates.
* The identification of that solution with the Lean flow Phi (C-1), `t1 < Tstar`, and H6 smoothness/immersion: hand proofs.
* `ClosureSigns`, and the remaining Cert 1-3 tables (ChartNum, DProfFacts, NumSpectral, NumMod, HJWCertN, NumD1, Lemma U, cells).
* b2: only the double value is used, not the certified interval.

## State of the Lean files (read only)
`Main/StatementPi.lean` and `HairclipMainPi.lean` (untracked, by another agent) restate the hand-off at pi. The statement I read
is the one tested here. I did not compile them. The older theorems remain true implications with a false premise.

Files: `s1.py`, `extract_base.py`, `lib.py`, `handoff.py`, `run_f3.py`, `run_clauses.py`, `p1check.py`, `xi.py`, `controls.py`,
`phif.py`; outputs in `out/`.
