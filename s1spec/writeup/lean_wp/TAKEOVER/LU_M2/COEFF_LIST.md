# LU_M2: the coefficient list for the G-K gate

Source of truth: `lean/CWFlow/Hairclip/LemmaU/VEqZ.lean` (`A2U`, `A1U`, `A0U`, `calG_decompU`, `vRHS_eq_coef`) and
`VEq.lean` (`U1s`, `vRHS`, `Rhat`). Generator/checker: `tools/gk_coeff_list.py`. Output with the exact jets
`d_s^r A_i` (`r <= 3`): `out/gk_coeff_list.json`. Run: `tools/wd.sh logs_gk.txt python3 -I tools/gk_coeff_list.py`
(nice 19, peak RSS 85 MB). Result: all checks PASS.

## Variables and jet rules (exact)

At fixed `tau`, `s = ln y`. `V = f(tau, e^s)`, `V1 = d_s V = y f_y` (`= B.fD` on the open chart interval,
`UBox.z1_eq`), `U = U1s` (the frozen profile, `U = C_tau e^{ps}`, `p = 5123/5000`), `v = V - U`, `z_k = d_s^k v`.

    d_s V = V1,  d_s V1 = p^2 U + z2,  d_s z_k = z_{k+1},  d_s U = p U     (so d_s^k V = p^k U + z_k, k >= 2)

## The coefficients (Lean definitions)

    a(V) = (1+V^2)^-2   (LemmaO.coefA),   b(V) = -3V(1+V^2)^-3   (LemmaO.coefB)
    A2 = a(V)
    A1 = -a(V) + b(V) (V1 + p U)
    A0 = dqA(U,V) (p^2 - p) U + dqB(U,V) p^2 U^2      (SA.D1.Coef.A0pt at the jets U, pU, p^2 U)
    dqA(U,V) = -(U+V)(2+U^2+V^2) / ((1+U^2)^2 (1+V^2)^2) = (a(V)-a(U))/(V-U)
    dqB(U,V) = -3 qB(U,V) / ((1+U^2)^3 (1+V^2)^3)      = (b(V)-b(U))/(V-U)

    G(V) - G(U) = A2 z2 + A1 z1 + A0 z0,   G(W) = a(W)(W_ss - W_s) + b(W) W_s^2     (calG_decompU)
    d_tau v = -c z1 - e^{-4s} L[A2 z2 + A1 z1 + A0 z0] + Rhat,  c = 1/4 - a - b ctheta e^{-s},  L = d^2 - 5d + 6
                                                                                       (v_equation, vRHS_eq_coef)

The "U_j in the A-coefficients" of `LU:299`: `A1` carries `V1 + pU` (not `z1 + 2pU` separately), `A0` carries the
profile jets `pU`, `p^2 U` of the frozen `U1` (exact, since `U1 = C e^{ps}`), and the box value `U <= U_max`.

## Checks (tools/gk_coeff_list.py)

| id | statement | result |
|---|---|---|
| C1 | calG identity with the Lean `A_i` | PASS (sympy exact) |
| C2 | `dqA`, `dqB` are the difference quotients of `a`, `b` | PASS (exact) |
| C3 | `d^r A2 = sum_k a^(k)(V) B_{r,k}(V1, V2, ..)` (chain `A(2,r)`, `g_ghat.build_At`) | PASS r<=3 (exact) |
| C4 | `d^r A1 = -d^r a + sum_q C(r,q) d^q[b(V)] (V_{r-q+1} + p^{r-q+1}U)` (chain `A(1,r)`) | PASS r<=3 (exact) |
| C5 | `d^r A0 = sum_q C(r,q)(d^q dqA (p^2-p)p^{r-q}U + d^q dqB (2p)^{r-q}p^2U^2)` (Leibniz part of chain `A(0,r)`) | PASS r<=3 (exact) |
| C6 | `d^q dqA = int_0^1 d^q[a'(W_t)] dt`, same for `dqB`, `W_t = U + t(V-U)` | PASS numeric (200 pts x 8, max rel err 7.4e-31) |
| C6' | `p U_max <= M1` (0.0922 <= 0.52) | PASS |

Tables use `r <= 3` at levels 0, 1, 2 (`tables_exact.pkl`: `(i,r)` sets printed in LOG.md).

## Domination the gate must check (what Lean will produce vs the certified comps)

1. `A(2,r)`, `A(1,r)`: identical structure to the chain (C3, C4). With `|f| <= M0`, `|V1| <= M1`, `|U| <= U`,
   `|z_k|` kept symbolic, the termwise absolute-value majorant is the chain's `eval_At` value with
   `F^a_k = sup_{|f|<=M0}|a^(k)|`, `F^b_k` likewise.
2. `A(0,r)`: **one structural point (FLAG for G-K).** The chain's `A(0,r)` replaces `d^q dqA(U,V)` by the Faa di
   Bruno of `a'` at the jets of `V` (`faa(IFA, q, shift=1)`, i.e. `F^a_{k+1}` times Bell polynomials in `V_1 -> M1`,
   `V_j -> p^jU + Z_j`). This is valid **only via the integral representation** C6
   (`dqA = int_0^1 a'(W_t)dt`; Lean has `SA.D1.Coef.dqA_eq_integral`): the jets of `W_t` are
   `d W_t = (1-t)pU + tV1` (`|.| <= max(p|U|,|V1|) <= M1`) and `d^k W_t = p^kU + t z_k` (`|.| <= p^k|U| + |z_k|`),
   and `|W_t| <= max(|U|,|V|) <= M0`. So the Lean M5/M6a route must bound `d^q dqA` through the integral (or prove the
   same majorant otherwise); a direct bound of the rational function `dqA(U,V)` would not be the chain's number.
   `qB`-based `dqB` likewise via `b'`.
3. Boxes per region (Lean `UBox.lean`):
   * base / `Ghat` (u_export `run_levels`): `M0 = 0.15`, `M1 = 0.52`, `U = 9/100`, `z0 <= 0.16`, `z1 <= 0.534`
     — `UBox.uBox` (whole support);
   * inner ramp `Kraw/Kz` (u_export l.281, fold l.317): `M0 = 0.11`, `M1 = 0.52`, `U = 1/80`, fold sups
     `z0 -> 0.11`, `z1 -> 0.534` — `UBox.uBox_core` gives `|f| <= 0.11`, `|y f_y| <= 0.52`, `|z0| <= 0.0154`,
     `|z1| <= 0.534` on `[28, 60]`, `|U| <= 1/80` on `y <= 56`;
   * outer ramp `Ko` (NumUOuter docstring: `M0 = 0.15`, `U = 9/100`, `M1 = 0.52`): `UBox.uBox_zone3` gives
     `|f| <= 0.10032`, `|y f_y| <= 0.42016`, `|z0| <= 0.014306`; `uBox_zone3_Z1R` `|z1| <= 0.508289 <= 0.52`.
4. Signs: `U1` may be negative (`alpha(tau_1) < 0`); every Lean bound uses `|U|`. The chain uses `U >= 0` constants
   with `|coef|`, which dominates.

## Not in this list

The transport (`-c z1`, `c` with `b ctheta e^{-s}`) and the forcing `Rhat` are not table coefficients; they are
Lemma T (M4a) and Step 9 (M3, `Forcing.lean`, `ForcingNorm.lean`).
