# THETA: the premise `theta` of `NumSpectralR` from a finite certificate (Dec 23, 2026)

**Result.** `theta` is now a Lean theorem whose only numerical input is `ThetaCert`: 69 matrix inequalities in one variable x. No function v occurs in it.

## Lean (`lean/CWFlow/Hairclip/ThetaL/`, per-file rc=0, not aggregated, not committed)
| file | content |
|---|---|
| Table.lean | generated table of W: 6225 integers over 2^30 |
| Defs.lean | `RTab`, `driftM`, `Qm`, `sigV`, `Nmat`, `ThetaCertT`, `ThetaCert` |
| Alg.lean | `point_identity` (completion of the square), `quadW_hasDerivAt`, continuity of W at the nodes |
| Core.lean | `cell_mono`, `cells_nonneg`, `ell_integral_nonneg` |
| Main.lean | `form_eq` (integration by parts), `theta_of_certT` (any table), **`theta_of_cert`**, `NumSpectralT` (= NumSpectralR without theta), `numSpectralR_of_cert`, `theta_of_cert_slow` |
| Plug.lean | `Main.Cert2_LinearCoercivityLT` (= `Cert2_LinearCoercivityLM` with `ThetaCert` + `NumSpectralT` instead of `NumSpectralR`), `.toLM` |
| Adjoint.lean | `adjoint_identity`, `adjoint_f1`, `adjoint_f2`: <Lv,f_j> = <v, L*f_j>, j = 1,2 |

`theta_of_cert (hf3 : Continuous D.f3) (hC : ThetaCert S D)` has the field as its conclusion; the match is checked by the kernel in `numSpectralR_of_cert`.
`hf3` is a theorem for the slow data of `hairclip_blowupPi2` (`theta_of_cert_slow`, from `TipEncl` and `IsF3Def`).

## `ThetaCert S D`
0 <= 32 - sigma_tip <= 69/2, and for n = 0..68 and every x in [n/2,(n+1)/2] with x <= 32 - sigma_tip the symmetric 5x5 matrix
N = W' + A^T W + W A + Q - (9/8) sigma sigma^T is positive semidefinite. A, Q, sigma are explicit in k,m,p,q,phi',phi'',f1,f2,f3 at x; W is the table
(polynomial of degree 6 per cell). W_aa(0) >= 0 is proved in Lean from the table.

## Certificate (`scripts/theta_cells.py`, arb 200 bits, outward) [certified]
- 1098 sub-cells (step <= 1/32, split at the profile nodes, the end of the f3 bumps, 29 - sigma_tip), no bisection needed, all pass.
- Margin: N - (1/2000)(a^2 + b^2 + |T z|^2) is still positive definite on every cell (T: fixed invertible change of the z variables). Smallest LDL pivots
  after this subtraction: 5.4e-3, 5.4e-3, 3.2e-4, 3.3e-4, 1.6e-4. W_aa(0) = 0.41138. 32 - sigma_tip = 34.24908 <= 34.5.
- Two runs byte-identical (17 s, 322 MB). Negative test (omega = 0.06 instead of 1/32) fails as it must.
- `scripts/check_defs.py`: second transcription of Defs.lean, with the table parsed from Table.lean, agrees at 4275 entries (<= 2e-54) [point check, not a proof].
- `scripts/gen_table.py check`: Lean table = out/table.json. `scripts/solve_float.py` only proposes W (float); nothing rests on it.

## What the certificate rests on
The profile, f3 and their enclosures are the read-only library `INDEP_CHECK/scripts` and its data (`prof.pkl`, `adj4.pkl`; sha256 in out/theta_cells_run1.json).
So the link "these balls enclose the k,m,p,q of the Lean S and the Lean f3" is the same as for all other Cert2 rows (hand cone lemma for the tail; f3 of step 4).

## Open
1. The main theorem still takes `Cert2_LinearCoercivityLM`; a final wrapper over `Cert2_LinearCoercivityLT` (apply `.toLM`) is not written.
2. Aggregator, full lake build, independent review, pin, commit. Two linter-level deprecations in Core.lean, unused simp arguments in Adjoint.lean.
3. proj123, gb, q2lead, qfull: plan in LOG.md (no matrix inverse in Lean; about 30 integrals + 9 small PSD tests; 700-1150 Lean lines [estimate]). Not started.
4. Finding: `INDEP_CHECK/scripts/theta.py` does not split its grid at 29 - sigma_tip; one cell of width <= 1/64 uses the wrong branch of chi on part of it
   (error <= 5e-8, far below its margins). Its `theta` row was therefore not fully covered; theta_cells.py replaces it.

## Final state (2026-12-23 15:03:18)
All 7 Lean files: rc=0 logs in compile/ with matching source hashes (snap/ = same files):
    e1d140bd6b1580bfc57278bc50b8c3468358ea95bbdac8c59eedacf1eaedbdba  Adjoint.lean
    2bab57c438cf23873f8c5910c766c6136328cdb58f109c921971c99cbfd4b379  Alg.lean
    50816429056f084ede128b780e7c00bc67f38dbb97421a93df89c8ef79150caf  Core.lean
    6e0c98b7bf79a64664465494a2ef7d2906a11948c593ea596e8e1c846158f108  Defs.lean
    e83c9b50fcf78f344b76f9824ac8016dedabbe05ccac95fda8d17565e6f35dff  Main.lean
    30785da0d3db3970b2e73562e590064373cbffc09a8e5f8c7b82ba9648651a2a  Plug.lean
    968652db162e522c09cac20146ddd190bfafebf157cc414e3b8a3ca0c5084a9f  Table.lean
