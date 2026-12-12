# LU_GK3 report: G-K item (iii), the 25 Ghat DAG inputs

Script `tools/gk3_ghat_inputs.py`; output `out/gk3_ghat_inputs.json` (sha256 6ced1e38...303; two runs byte-identical; 16 s; peak RSS 81 MB).
Question: is each true quantity (the Lean `supOn` definitions of QHDefs, or the closed forms) `<=` the literal `xLit` that QHGhat uses
(and also equal to the NumUHair field literal and the u_export literal; asserted for inputs 0..22)?

**Result: 25/25 PASS, 0 FAIL, 0 unresolved B&B leaves.**

| inputs | true quantity | method | status |
|---|---|---|---|
| 0-8 Fa_k_base, 9-17 Fb_k_base | sup over |f|<=3/20 of |a^(k)|, |b^(k)| (LemmaO.coefA/coefB) | exact rational functions (sympy QQ); c*D -/+ N > 0 on the interval by exact Sturm root counting; sup bracketed by exact bisection (50 steps) | all PASS |
| 18-20 G1,G2,G3 (Theta phi) | sup over WtDom of the Lean kernels | own log-derivative recursion in (p,q,theta,beta), recursion checked against mpmath numerical derivatives of the Lean definitions at 3 points x 5 quantities (rel err < 1e-25); arb B&B in the (sigma, s) plane, 94672 leaves, tails sigma<=-16, sigma>=16, s>=ln28+12 by monotone hulls | PASS |
| 21,22 kap, kap2 | sup |Xi'/Xi|, sup max(0, Xi''/Xi) | same | PASS |
| 23,24 etap, chip | (15/8)/ln 2, (15/8)/ln(3/2) | arb, prec 160, vs exact rationals | PASS |

Tightest rooms (literal / certified upper bound of the true sup): etap 1+3.8e-10, chip 1+2.0e-8, G3 1+3.9e-8, Fa_0 1+9.1e-8,
Fa_2 1+4.1e-7, Fb_1 1+4.1e-7 (Fa_k/Fb_k with even k+... equal the exact sup at f=0 plus the padding). Everything else >= 1+9e-7.
Per-input source, literal (exact fraction), certified upper bound and room are in the JSON `rows`.

Notes and limits:
- The G/kappa bounds are rigorous upper bounds (arb outward) of the Lean sup; the true sup may be lower (G3 B&B bound 64.00218 vs sampled 64.0000027,
  informational float sampling only, not a claim). Room is measured against the B&B bound, so it is a lower bound on the true room.
- Domain used = the Lean `WtDom` with a_W = 3/10 exactly as in Lean `WU`; it is smaller than the chain's a in [0,3/10] domain. Hypothesis in Lean (not checked here): `iteratedDeriv` equals the formal derivative (smoothness), taken by the recursion.
- Item (iii) here is the domination of the *input vector*. The monotone propagation through the DAG (`PE.eval_mono`) and the exact `*_le_lit` values are Lean-side, not re-checked.
- The 23 field literals of QHGhat `xLit` are equal to NumUHair.lean and u_export.json literals (asserted in the script).
- N-9: `tables_exact.pkl` copied to `out/` (sha256 861e3ac8b0bab6edec62221b299e3f80d543a8263fc83baa7fe6804c30e0ce17 = hash recorded by LU_GK). This gate itself does not use it; LU_GK's `TABLES_DEFAULT` can now point to the copy.
- Not done: the outer DAG inputs 23..53 of `inputNamesO` (Ko_*, Kzo_*, CXI, N2_*, ...) are outside item (iii) and covered by LU_GK (outer comps) and the QHO files.
