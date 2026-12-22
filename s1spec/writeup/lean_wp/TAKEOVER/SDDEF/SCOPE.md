# SDDEF scope: SlowData construction premises into Lean (Dec 21, 2026)

Repo HEAD 5a4fc78. Read-only sources (sha256):
- `step3nl_v4c/agent_int/v3/c4fun.py` 2b9ded5d...
- `step3nl/psi3fun.py` 0e1c49c2..., `step3nl/h2fun.py` 87f88e8f...
- `step3nl/psi3md2_14.json` f0b3348a..., `step3nl/h2md_14.json` d810075b...
- `step3/gen_hs3.py` f786c266... (`LAMT = -0.2561532224577463`)

## 1. What c4fun builds (exactly)
For M = psi3fun (psi3) and M = h2fun (h2), on x >= 0:
- 20 raw pieces P_e(x) = sum_{k<15} c_{e,k} T_k(y), y = 1 - 2(x-a_e)/(b_e-a_e), on [a_e, b_e] with
  breakpoints 0, 1/2, ..., 4, 5, 6, 7, 8, 10, 12, 14, 17, 20, 23, 26, 28 (= `U1.slowBreaksPos`).
  Coefficients: `arb(float(c))` of JSON floats, i.e. **exact doubles**. Endpoints are exact (0.5 multiples, integers).
  Derivatives by `cheb_der_arb` (exact Chebyshev derivative recursion) times `sc^d`, `sc = -2/(b-a)`: these are
  enclosures of the exact derivatives of the exact polynomial.
- Extension for x >= X_C = 28: `ext(x) = C1 * sum_{j<4} AJ_j s^(A-4j) + C2 * exp(-3 (s/4)^(4/3) + 3 (Xs/4)^(4/3))`,
  s = x + STIP, Xs = XC + STIP; STIP, XC, C1, C2 JSON doubles; A = 1 - 4 LAM, LAM = LAMT (psi3) or 2 LAMT (h2);
  AJ_0 = 1, AJ_j = AJ_{j-1} (A-4j+4)(A-4j+3)(A-4j+2)(A-4j+1)/j. Closed form; **does not depend on the S1 profile
  or on S.sigmaTip** (STIP is a fixed double). Smooth for x > -STIP ~ 2.249.
- Degree-9 Hermite corrections (exact rational basis phiL_d, phiR_d, d = 0..4, jets e_d / 0 at h = 0 / 1):
  piece e gets `sum_d Hl[e][d] L^d phiL_d(h) + Hr[e][d] L^d phiR_d(h)`, h = (x-a)/L, with
  Hl[0] = (0, -P_0'(0), 0, -P_0'''(0), 0), Hl[e+1][d] = P_e^(d)(a_{e+1}) - P_{e+1}^(d)(a_{e+1}),
  Hr[19][d] = ext^(d)(28) - P_19^(d)(28), all others 0. The verifier holds these as arb balls, but they are
  enclosures of **exact real numbers defined by the construction**.
- psi3, h2 on x < 0: even reflection.

## 2. Consequence for Lean
C^4 matching at every breakpoint and u'(0) = u'''(0) = 0 are **structural**: they hold for *any* coefficients, by
the Hermite basis jet identities (100 finite rational checks, norm_num). No numerical check of jets is needed, no
certified number is new, and no premise about the S1 profile is needed. Defining Hl/Hr in Lean by `iteratedDeriv` of
the raw pieces and of the extension reproduces the verifier's exact object (the arb balls enclose exactly these).
The numbers (600 coefficient doubles + 4 constants per function + LAMT) enter only the definitions; a Python check
compares the Lean literals with the verifier's doubles exactly and evaluates the Lean formula against the verifier's
arb jets.

Remaining premise after this unit: **none** for psi3, h2 (they become concrete definitions). SlowData.lamt stays a
free parameter of the constructor (the certificates pin it); SlowData6.f3_cont is supplied from F3Def
(`f3_cont_of_def`) or as an argument.

Records remark: psi3md2_14.json `lam` = -0.25615322086922165 and h2md_14.json `lam2`, `A2` are NOT used by the code
(it uses gen_hs3 LAMT); the Lean definition follows the code.

## 3. Units and size estimate (new files `lean/CWFlow/Hairclip/SDDef/`)
| unit | lines |
|---|---|
| Herm: polynomial-in-affine derivative formula, Hermite basis data + 100 jet facts, correction jets | 250-400 |
| Glue: C^n of `if x <= c then g else h` with matching n-jets | 80-150 |
| Spline: generic N-piece construction, C^4, piece equalities, jets at 0 | 250-400 |
| Cheb + Ext: chebT smooth, extension smooth on Ioi(-STIP) | 100-200 |
| Data (generated): 2 x 20 x 15 coefficient doubles, constants | ~120 (long lines) |
| Def: psi3C, h2C, SlowData / SlowData5 / SlowData6 constructors | 150-250 |
| **total** | **~1.0-1.5k** (incl. generated) |

Below the 2.5k stop threshold; no new certified numbers. Proceeding.
