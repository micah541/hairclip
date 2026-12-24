# F3EX report: f3 constructed; ledger R8

## What F is
`W'''' = -k^2 W'' + (km+q/4) W' + (1/2-lamt) W` (L^T W = lamt W), order 4, `F = W/rho`; lamt = -576805778605229/2^51 (exact double,
`SDDef.slowLAMT`); data at x = 32 - sigma_tip = `S.xChi1`: `W^(j) = rho ws_j`, ws = (7672120421526703/2^55, -2183222378806619/2^50,
6564310492207823/2^51, 4495853612601463/2^51), the four doubles of `step3/inA5.txt` (no interval); integrated down to the tip. No later
normalisation. For a given shrinker there is ONE F: the program's intervals are only enclosures of the shrinker. No mismatch found.

## Lean (`lean/CWFlow/Hairclip/F3Ex/`; all axioms propext, Classical.choice, Quot.sound)
| file | content |
|---|---|
| LinODE | order-4 linear system with continuous coefficients on R: `exists_global`, `unique_global`, `smooth` |
| Weighted | weighted jets d_j; `uOp S lam f = -d4 - k^2 d2 + (km+q/4) d1 + (1/2-lam) f`; `(rho f)^(j) = rho d_j` |
| Adj | `Wadj`, `Wadj_unique`; `Fadj` (C^inf); `Fadj_eq : uOp S slowLAMT (Fadj S) x = 0` for all x; `Fadj_data`; `Fadj_unique`; `F3 S := f3Of S (Fadj S)`; `isF3Def_F3 (S) : IsF3Def S (F3 S)` (no hypothesis) |
| U3 | `u3_identity`: for any f3 with IsF3Def (tip box), any lam, all v in SpecClass, `<Lv,f3> = <v,uOp S lam f3> + lam <v,f3>`; `u3_integrable`. The integration by parts is `ThetaL.adjoint_identity` (THETA agent) |
| Local | `u3_F3_eq`: for F3 S, u3 = commutator [L^T,chi]F - a uOp eta1 - b uOp eta3 off breakpoints; `u3_F3_mid`: u3 = 0 on (LF, xChi0) |
| Reduce (generated) | `NumSpectralU` (= `ThetaL.NumSpectralT` with u3res -> `u3n`, `u3g`), `NumModU` (u3 dropped), `u3res_of`, `u3mod_of`, `numSpectralT_of_U`, `numModR_of_U` |
| Main | `Main.DF3`, `Cert1F` (no hF3def), `Cert2F` (`hTh : ThetaL.ThetaCert` instead of `theta`), `hairclip_blowupF3` = `hairclip_blowupPi3` without `f3`, `hdef` |

## Premises after this
`u3res` and `u3` become `nrm S (uOp S D.lamt D.f3) <= EPS1` and `|ipRho S (uOp S D.lamt D.f3) (g0 S D)| <= XU3`
(INDEP_CHECK certifies both: 4.674020e-5 <= 6.6452e-5; 6.9836e-9 <= 1.02385e-5). Integrability and measurability are proved.
All other certificate rows and Cert4P2 are now about the definite function `F3 S1`.

## Open
1. The numeric rows about f3 (and Cert4P2) rest on programs enclosing `F3 S1`. The step-3 CAPD run encloses the tail profile as interval
   parameters per chunk; the evidence that its rows contain F3 S1 is INDEP_CHECK `f3cmp` (3425/3425 rows), itself not in Lean.
2. Remaining 'for all v' premises in Cert2F: proj123, q2lead (NumSpectralU), gb (NumModU), qfull (NumModE0).
3. U3, Reduce, Main import ThetaL (Adjoint, Main, Plug; another agent's new files): recompile them if ThetaL or its dependencies change.
4. Not reviewed, not in an aggregator, no lake build, not committed.
5. check_f3.py is a float check only [est]: ||u3|| = 4.67402e-5, inside INDEP_CHECK's certified interval.
