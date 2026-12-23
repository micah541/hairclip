# Independent recheck of the step-4 constants (STEP4_RECHECK)

Own code, written from the definitions in `/home/claude/s1spec/writeup/step4_proof_v4/step4_proof_v4.tex`; arb with outward rounding unless marked *float*.
Shared inputs: the stored base (`t1/polished_v2`, 41 stored tip knots of `p2/out_v42/tip_knots.json`), the late base `t7/phi_store.json`, P1's checkpoint 96,
step 3's `c4fun` (psi3^, h2^). `mybase.py` agrees with the original loader to 5.4e-32 in kappa (slabs 2, 100, 180).
**No constant was found on the unsafe side.** Coverage is partial where stated; this is not a full second verification of step 4.

| Item | Covered | Status | Result |
|---|---|---|---|
| Coercivity (C1)+(C2), incl. linear E0 part | slabs 2-180 (179), whole slab in time | certified | holds with c = pinned c_I + 2e-8 on every slab |
| E0/E2/E_I constants (G22, G12, G02, strip, ramp, mu1, mu2), c_phi | 179 slabs | certified | own <= pinned; tightest c0 -2.0e-8, G22 -4.0e-5, mu2 -1.9e-4 (relative) |
| C3 constants, modulation traces | 179 slabs | certified | all confirmed |
| Lemma F constants (cconst: lambda_j, k, c, r, A1, A2, e_j, d30, gr) | 179 slabs | certified (residual jets r, r1, r2, r3 taken from the T6 hulls) | all confirmed; lambda_j to 1e-7 relative |
| re (ramp, j = 0..3) | 179 slabs | certified | own <= pinned, tightest -2.5e-5 |
| gamma_j | 179 slabs | certified | own/pinned at most 0.850, 0.999, 0.700, 0.520 (j = 0..3) |
| Lemma 4a suprema | 179 slabs | certified | all confirmed, tightest -7e-8 |
| Lemma 4b constants | all | certified | reproduced |
| sup A~+, sup abs(kappa e) | 179 slabs | certified, given the pointwise e bound | own/pinned at most 0.966 (kappa e), 0.967 (A~+) |
| Lemma 4c, 55 terms | not term by term | room test certified | closure survives all terms x10 (min rho_c .04493); fails at x100 |
| n3far suprema | not term by term | room test with the original program | increments x2 move limits < 1%; x5 fails |
| Closure | 25 intervals | certified, from published coefficients | own rho_c >= pinned; min .0451 vs .04492 |
| P1 ball norms, j = 0..4 | all | certified | own/pinned = 1 - 1e-10 |
| Switch cell bounds, graph jets (IFT) | 1902 cells, whole curve | cell bounds certified; quadratic factor 1+1e-6 and modulation step by hand | modulated Y 3.413e-13 (used 6.21e-13); F_j below the inputs used |
| H1 | 33 times of slab 180 | float | sqrt(Lambda) <= 7.6e-10 vs 2.01e-9 |
| Windows, shells | 8 times of slab 180 | float | windows <= .49, shells <= .026 of pinned |
| Residual norms R2, Rs, RIs | slabs 2,3,4,10,40,100,150,180 (15 times) | float | .936-.990 of pinned; R1 only for x <= 255 |
| Level 4.175e-14 | 179 slabs | certified formula, pinned residual norms | max 4.174167e-14 (slab 2); room x14.9 vs 6.21e-13 |

Three raw switch numbers (F1-F3 before modulation) come out slightly above the pinned raw values (2.054e-25 vs 1.974e-25; 9.6188e-21 vs 9.6185e-21; 1.88635e-15 vs 1.88597e-15).
These are upper bounds from a cruder route, so they neither confirm nor contradict the pinned raw values; both sets are far below the inputs actually used (3e-22, 5e-19, 3.4e-15).
The own Hardy term is likewise cruder than the pinned one per slab; it was used in the combinations mu1 - hardy and a_f + a_mu, and both are confirmed.

## Method per item
1. **Coercivity (C1)+(C2)** `coer2.py`, `run_coer2.py` (`coer.py` is superseded): hp-Legendre Galerkin block, explicit tail, verified Cholesky, per sub-ball in tc directly at each time (the original
   certifies one late time per interval and transports). Target c = pinned c_I + 2e-8, theta = 0.025, whole slab covered. Identities checked symbolically (`coer_sym.py`).
2. **E0/E2/E_I constants** `garding2.py`, `run_gard2.py` (`garding.py` = first version): G22, G12, G02, strip, ramp, mu1, mu2, per slab.
3. **Closure** `clos.py`: S-procedure (4 multipliers for the interpolation inequalities, 10x10 matrix, exact rational LDL^T) instead of AM-GM plus 6x6. Input: the published coefficients
   of `closure43.json`; their assembly from the lemma constants was not redone here (REVIEW.md of R_P2V43 did that).
4. **Lemma 4c** The 55 terms were not re-derived one by one. Checked: Lemma 4a's sups (`tipjets.py`, own sympy derivation of the graph operator), Lemma 4b's constants (`c4b.py`),
   sup A~+ and sup |kappa e| (`atp.py`), and the room: all 55 terms times 10 still give a certified closure (min rho_c 0.04493); times 100 does not.
5. **n3far** Only A~+ and kappa e were recomputed. Room: all N3' increments times 2 leave every hand-off limit of `camp43` within 1% (E3 limit 1.4936e-11 against 1.4984e-11);
   times 5 fails (theta_3 < 0 on slab 2). The propagation in this test is the original program.
6. **cconst** `far.py`, `run_far.py`, `run_far3.py`, and `run_re2.py` for re: lambda_j, k_jj, c_ji, r_ji, A1, A2, re, e_j, d_30, ramp residual; `far_sym.py`: the identity (I_j), Euler-operator test, j = 0..3; `gam.py`: gamma_j.
7. **C3 / modulation traces** `c3.py`, `farg.py`.
8. **P1 norms and switch** `sw.py`, `swmod.py`: |e|_j by arb sums; P1 centre against base slab 2 by Taylor models on 1902 cells over the whole half-length; graph jets by linearised relations with a factor
   1+1e-6 for the quadratic terms (hand estimate); modulation by the triangle inequality with the trace constants. P1's validated integration itself was not redone.
9. **H1, windows, shells** `h1own.py`, `winown.py` (*float*, 160-300 bit): own S1 by shooting (k0 = 1.53982063787196810, D = 2.50080627661985149), own march of slab 180.
10. **Residual level** `level.py` (formula, all 179 slabs), `resid.py` (*float* residual norms).

## Remarks
- **Wording (S_r).** Lemma `lem:res` says the L2(9.25,17.25) norms are at most rho(17.25)^(-1/2) times R_2, R_s, and states S_r <= 2.5e-16. The code uses the local norm of r there. With the text's bound S_r is
  3.2e-15 and the level 5.38e-14 instead of 4.174e-14; still 11 times below 6.21e-13. The text should name the local norm of r.
- **R1.** The float check of R1 covers x <= 255 only (0.57 of the pinned value on slab 2, less later); its far part, which gives most of the pinned value on late slabs, is not rechecked.
- The switch triangle bound gives Y <= 3.42e-13, better than the 6.21e-13 in use.

- **Failures that were mine.** First runs reported "False" for coercivity (slabs 167-175), G22 (from slab 63), re at j = 3 (slabs 2-5, 10, 20) and gamma_1 (most slabs, up to +1.5%).
  Each time the enclosure was too wide: evaluation at an exact time and/or finer cells brought it below the pinned value, and the refined runs over the full slabs pass. Both versions are kept.

## Not covered
The 55 Lemma 4c terms and the N3' suprema term by term (only their room); assembly of the closure coefficients; P1's 96 validated slabs; certified enclosures for H1, windows, shells and
residual norms (float only, on the listed times); the far part x > 255 of R1; the T6 residual-jet hulls, used as input in item 6; the hand-off error constants (KCH, c_0, shell error constants).
Files: logs and jsonl in `/home/claude/s1spec/step4_recheck_scratch/`.
