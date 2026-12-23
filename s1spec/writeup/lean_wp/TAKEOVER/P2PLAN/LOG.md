# P2PLAN log (resumable)
- Rules: write only here. python3 -I, nice 19, <800 MB, one process, no Lean, no git.
- [start] Read: Cert4Split/Statements.lean (full). To read: step4_proof_v4.tex, c1_v45, LEMMA_F, T7_REPORT, P2_REPAIR, reviews, scripts, Lean modules.

## Session 2
Read: step4_proof_v4.tex lines 246-925 (all of P1, base, switch, P2, first half of hand-off).
IDEA under test (theta route): replace the normal graph e over the base by delta-theta in the gauge "arclength from the tip"
(the P1 gauge). The equation is then SEMILINEAR and cubic: th_tau = -th'''' - c x th' - th'^2 th'' + th' int_0^x th''^2.
No graph map, no quasilinear top term, no translation mode, curves extend evenly/periodically to the whole line (no far end).
Kill check K1: is the linearisation coercive in one weight w on the whole half line, on {x kappa}^perp (and slow mode)?
K1 RESULT [float] (scripts/s1prof.py, k1.py, k1.out): theta-linearisation at S1 reproduces the known even spectrum
1, -0.256153, -0.699890 (translation mode 1/4 absent). In ONE weight on the whole half line the quadratic form is <= -0.0959 |u|^2
on {x kappa}^perp (one constraint, scale only) and <= -0.3125 with the slow mode also removed. So a cutoff-free, one-weight, one-parameter
shadowing argument is possible at level 0. First run had a typo in the zero-order terms (spectrum 0.58,-0.14 exposed it); fixed.
Next: K1b same with actual base slabs; K2 level-m closure; residual and initial size in the theta norm.
K1b RESULT [float] (scripts/base_prof.py, k1b.py, k1b.out): with ONE time-independent weight w (phi' piecewise, tail x^-3.53) the form
<Lu,u>_w + 0.1|u''|_w^2 on {x kappa}^perp is <= -0.058 |u|^2 on all sampled ACTUAL base slabs 0,2,5,10,20,40,80,120,180. (Present proof: 0.0449 after
combining 4 tip/arm energies, 3 constraints.)
Note: difference of two periodic extensions dephases at x >> ell, so the weight must be cut at about 1.25 ell (comoving), far beyond everything.
K2 RESULT [float] (scripts/k2.py, k2.out): linear form of the two-level energy |u|_w^2 + eps |d^m u|_{w (1+(x/8)^2)^m}^2, m=3 or 4, with reserve
0.05|u''|^2 + (eps/2)|d^{m+2}u|^2 stays <= -0.07 for every eps from 1e-3 to 1e-8 (slabs 2, 20, 180). So one high level is enough; no chain of levels.
Lean Toolkit/Toolkit2 lemmas are generic (weights W, cutoff, interpolation, damped comparison). Next: size of the residual rho_theta.
RESID RESULT [float midpoints of the T6 engine] (scripts/resid_th.py, .out): stored base, NO (SE) bump: |S1|_w (S1 = primitive of rho_theta) 3.7e-14..4.7e-14,
|rho'|_w3 1.4e-10..1.8e-10, |rho''|_w4 2e-8..2.5e-8 (all from the tip mesh). So level 0 pairs with S1, high level m=3 with eps about 1e-6.
Session 2, end: k3 (feedback), base size count, HandOff/ThetaL/Toolkit names read; PLAN.md and SUMMARY.md written. Not read: see PLAN section 9.
RESUME: nothing open for the planning task. Next step (coordinator): review of the angle route, then K-A, K-B, K-C.
