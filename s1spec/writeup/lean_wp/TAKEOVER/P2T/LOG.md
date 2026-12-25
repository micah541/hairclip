# P2T log: transfer part of the new P2 proof in Lean (resumable)

Compile: `bash T/P2T/run.sh X` (queued, log `raw/X.log`). Files: `lean/CWFlow/Hairclip/P2T/`. Source of the statements: `P2NEW/PROOF_v3.md`, `CERTS_v3.md` (read Dec 23 20:20).

## Conventions
Time tau_f <-> physical time t, scale lam > 0 (= lambda(tau_f)); arm parameter `armP γ t lam x = aInv γ π (t, -lam x)` (decreasing), angle jets
`armJ γ t lam j` = -scJ j - (π/2 if j = 0). So with theta := -scJ (P2L1's equation is odd in theta) phi_0 = theta - π/2, z(x) = γ(t, armP x), z' = lam e^{i phi_0}.
Frame P = (xc, L, α): P₁ = ⟨t, lam L, Re γ(t,π) + lam xc, α⟩, curve P₁.curve γ (armP x) = (g(x) - xc)/L, g(x) = (γ(t,armP x) - γ(t,π))/lam = ∫_0^x e^{i phi_0}. Speed v = 1/L.

## Design decision (Dec 23): pointwise balls instead of partial derivatives
CERTS_v3 C6 (frame)/(Lam)/(shells)/(sum) uses base charts u_P, base integrals, sups of partials. Lean uses instead **admissible tuples**: a real tuple (P, x, g, a_0..a_3) with P in B',
|a_j - ft_j(x)| ≤ U_j(x), |g - gt(x)| ≤ dg(x) (ft, gt = base angle jets, base curve; U, dg = error functions). Each clause of the certificate reads:
for every σ (or x) in the range and every admissible tuple (tip part: with <c - Γ(σ), T(σ)> = 0 and |x - r(σ)| ≤ 2δ/v), an explicit elementary expression is ≤ M(σ); and ∫M ≤ number.
So: quantifiers over real numbers only, no function of the solution, no chart of the base, no partial derivatives, no P*. It implies the clauses of C6(sum) by construction (the ball contains the true value).
File `Cert.lean` is the exact list; whoever writes the C6 program must certify that list.

## Units (dependency order; status in the last section)
| file | content | hypotheses taken |
|---|---|---|
| Jets | graphJets (iteratedDerivWithin along a reparametrisation), Arc, T3 jets Hj_deriv | none |
| Tube | Lemma T: lemmaT, lemmaT_sym => IsTipChart is a conclusion | Tube / HalfTube (δ, η, r at one time) |
| Cyl | T7: cylArc, cylBounds, oData_of_arc, k4_of_arc | jet bounds on the window, CylNum/FamNum (rationals) |
| FlowArc | T0: flowArc_of_P1End, flowSym, far_tip | IsCDF, SymAbout 0, P1End at ts |
| UJets | u and its first three derivatives in the tip chart as explicit functions; lam_le | TubeOut |
| Ray | T6: IsRayChart (conclusion) + shells | cos > 0 on [X0,X1], y(X0) ≤ 14, y(X1) ≥ 700 |
| Frame | T5: u_path (d/dq of u_q(σ) at fixed σ), frame_exists (contraction) | FrameNum (explicit integrals) |
| Cert | Base, Adm, TipAdm, TipCert, RayCert, HullCert, CylCert, Near | (definitions: **the list a C6 program must certify**) |
| Assemble | tip_part, hull_rev, handOff_of_near : Near + certificates => ∃ frame, HandOffFar ∧ (H6 → HandOffWith) | TipCert, RayCert, CylCert, Near |
| Link | baseOf, normCert_of, norms_of_p2, energy_norms (link to SlabData and to the norms of P2) | Mesh at s = 1; EN, E4, Mid |
| Norms | cell_sob, near_of_norms (T1 + PROOF_v3 §7), cert4P2_of_energy : HandOffCert → EnergyOut → Cert4P2 S D | NormCert; EnergyOut = output of the energy argument (P2L1), incl. the second alternative |

Notes for the C6 certifier: `r` must be continuous and odd (piecewise LINEAR interpolation of the affine cell maps, not the cell maps themselves); x in `TipCert.ang` can be negative near σ = 0
(then the angle is -π - a₀); `FrameNum.e` contains the base variation over B' AND the error of the true curve; the weights of `NormCert`/`EnergyOut` have to be positive on [0, XB],
XB ≥ (far end of the centre range) + 227 (half window of the far family), i.e. XB ≤ 1.02 l~ where the cut-off is 1.
Float test of the rational inequalities with the C6 hull numbers (scratch): cone slope .0265 ≤ .08, h2 .0088 ≤ .03, h3 L2 1.2e-4 ≤ .004; far .0399 ≤ .08, .0200 ≤ .04, 3.7e-4 ≤ .004.

## Clause -> source
T0 orientation: `P1Gauge.a_pi`, `P1Gauge.tangent` (GaugeLink not used). T1 position: dg from U_0, `pos_err`. T2: not needed (shift is inside the admissible tuple).
T3: `Hj_deriv`. T4: `lemmaT_sym` (neither `window_root` nor `tip_inner` is used). T5: Banach (`ContractingWith.exists_fixedPoint'`), one centre, no P*. T6: Ray.lean. T7: Cyl.lean. T8: `Main.far_end_pi_zero`, `far_tip`, monotone armP.

## Amendment of `RayCert.h3`, j = 3 (Dec 24; `CERTS_v3.md` v3.2, C6)
The first version bounded theta_xxx pointwise; that clause is false for the certified bounds (3.03e-4 against 1e-5). Now in `Cert.lean`:
- `bM` for j ≤ 2 only; `bM3`: majorant of the j = 3 integrand only for tuples with a 3 = b.ft 3 x;
- `h3` for j < 3; `c3`: for every window ∃ C ≥ 0 with 28 y^4 cos^-10 L^5 ≤ C² W3(x) and (√∫M₃ + C n₃)² ≤ H3thr 3 (certified 4.08e-6, room 2.45);
- `Near` carries W3, n3 and `D3 : ∫_0^XB W3 (φ₃ - ft₃)² ≤ n3²`. Proof: `Ray.shell_mink` (Minkowski, change of variables dx = (L y / cos) ds), `Assemble.ray_h3`.

Where n₃ comes from: `P2.sup_bounds` gives `Mid r l u A1 A2 A3` = the interpolated norms of u_x, u_xx, u_xxx from N₀, N₄. `Link.norms_of_p2` turns `EN, E4, Mid` into the
hypothesis of `EnergyOut` (a = 0..4). So n₃ = A3 is legitimate if the strict system S1, S2, S3 of `sup_bounds` holds at n = (1.1e-12, 4.14564e-11, 1.48725e-9, 4.96702e-8, 1.5e-6).
**Obligation:** the `Mid` in the conclusion of `p2_bounds` is at the BOX values J.A1, J.A2, J.A3 (box A0 = 2e-12, A4 = 3e-6), larger than n₁, n₂, n₃; `sup_bounds` has to be applied once
more at τ_f with the final N₀, N₄ (`CertFor.finWt` in `P2A/BaseCert.lean` is the input for that).

## C6 fields against CERTS_v3 v3.2
| Lean | CERTS row |
|---|---|
| TipCert.frame (FrameNum.contr, start), η_le, ku, du, lam, alpha | same names |
| RayCert.h2, h2f, h3 (j < 3), bM3 + c3 | h2, h2f, h3 j = 0,1,2, amended j = 3 |
| CylCert.nK4; nC.(s0, m2, n3, M, M5); nF.(same) | nK4; cone; far |
| HandOffCert: lmax (q₀ 1 + R) ≤ 6.75e-5, Xm ≤ cF.b | lmax; cyl line |
| NormCert.pos, jet, L2 | b.dg, b.U (`c6err.py`), windows |
| NormCert.ft_der, ft_cont, gt_zero, gt_der, W_cont, W_pos | not numeric: theorem `Link.normCert_of` from `SlabData.fixed` |

Base: `Link.baseOf (D 180) U dg 377000` = `P2A.bFin D U dg` (same formula and sign: ft j = th 1 j - π/2 [j = 0]); flow side θ = -scJ γ π t l (`armJ_sub`).

## Exact statements, clause by clause (hypothesis / conclusion)
- **T0** `flowArc`, `flowSym`, `far_tip`, `tan_const`, `p1End_tan`: IsCDF, SymAbout, P1End at ts ⇒ arm from the tip at π with tangent +i, symmetric, reaches parameter 0.
- **T1** `near_of_norms`: NormCert + the five weighted norms ⇒ `Near` (position ball dg, jets U_j, window L² of φ₄, norm of φ₃).
- **T2** not needed: the parameter shift is inside the admissible tuple (|x - r(σ)| ≤ 2δL).
- **T3** `Hj_deriv`, `uJ_deriv`: jets of the ray graph and of the tip graph are explicit in the angle jets.
- **T4** `lemmaT`, `lemmaT_sym`: HalfTube (δ, η, r) ⇒ the tip chart EXISTS on [-60, 60] and is `IsTipChart`; `window_root`, `tip_inner` are not used (review point 3).
- **T5** `u_path`, `frame_exists`: one centre q₀, start residual ≤ R/2, contraction 1/2 ⇒ ∃ q with the three constraints. No P* anywhere.
- **T6** `rayArc`, `ray_shell`, `ray_h3`, `ray_part`: cos > 0 on [X0, X1], y(X0) ≤ 14, y(X1) ≥ 700 ⇒ `IsRayChart` EXISTS, with H2, H2f, H3.
- **T7** `cylArc`, `cylBounds`, `oData_of_arc`, `k4_of_arc`, `cyl_part`: H5 (cone, far) and K4; the arcs are constructed.
- **T8** `Main.far_end_pi_zero`; `HandOffFar` from monotonicity of armP.
- **Assembly** `handOff_of_near`; `cert4P2_of_energy : HandOffCert S D b W n lmax X1 Xm → EnergyOut b W n lmax X1 Xm → Cert4Split.Cert4P2 S D`.
- (H6) is not proved here: `HandOffWith` is concluded from `H6`, exactly as in `Cert4P2`.

## Status (Dec 24)
See `raw/<file>.log` for the result with sha256. Start compiles detached (`setsid nohup bash w.sh ...`), never inside `timeout`.
