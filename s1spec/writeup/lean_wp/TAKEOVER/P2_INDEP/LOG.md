# LOG (resumable)

## 0. Read before deriving (only)
step4_proof_v3.tex: Conventions, chain table, switch lemma, Objects (it states L, b0,b1,b2), statement of Theorem P2 + its status line;
C1_identification_v44.tex: Lemma (P2-a) statement. Section headings of both. First 2 KB of STEP4_RESULT.md. NOT read: Steps 1-7, Lemmas 4a-4c, F, B, J, N3', any code.

## 1. Own derivation (before opening the proof). d1_graph.py, d2_energy.py: every residual 0.
Frame: T'=k nu, nu'=-k T, Gt=q T+p nu, e1=t1 T+n nu, d_tau Gt|_x = V nu + W T, W'=kV (W = varpi), theta_tau=V'+kW.
Graph Gt+e nu, a=1-ke, J^2=a^2+e'^2, K(e):=(1/a)(kappa_x/J)_x. C=c+dc (dc=change of 1/4-lambda_tau.. scalar), b+db, clock t_tau=lam^4(1-th).
EXACT:  e_tau = L e + N - r + M
  N = -(K - k'' - K_lin e) + (e e'/a)(k''' - r')          [all other transport terms cancel exactly]
  M = x1 p + x2 n - th V + th r + dc(e - e' q/a) - db e' t1/a + th (K - k''),   x1=dc+th c, x2=db+th b, x3=-th n_norm.
  So: residual enters as -r; extra terms th*r, dc*(e - q e'/a) (q~x : grows), db t1 e', th (K-k'') must appear in a complete proof.
  b1 = -c x - 6 k k' + Q + A  (from (W-cq-b t1)' = k(-k''+r)-c and vanishing at x=0).
Energy (weight w, any level f=e^(j) or cutoff version):
  int w f(-f''''+b2 f''+b1 f'+b0 f) = -int w f''^2 + int(2w''-w b2) f'^2 + int(-w''''/2+(w b2)''/2-(w b1)'/2+w b0) f^2 + [Flux]
  d/dtau adds 1/2 int w_tau f^2 and 1/2 w f^2 l_tau at the moving end x=l(tau).
END x=l: symmetric end => q=t1=0, kk'=0, b1(l)=varpi(l) = -l_tau, so transport flux cancels moving-end term EXACTLY.
  Remaining flux at l:  f odd (e', e'''):  -w'(l) f'(l)^2  -> POSITIVE for decreasing w (bad sign)
                        f even (e,e''):     w' f f'' - (1/2) k^2 w' f^2 + (1/2) w''' f^2 .
  *** EXPECTED TRAP: these far-end terms must be treated (relative size about 4..8/l, l>=412). ***
END x=0: zero if rho even at 0 with f even/odd (weight rho: check rho'(0)=rho'''(0)=0).
Cutoffs: [chi,L]e = 4chi'e'''+6chi''e''+4chi'''e'+chi''''e - b2(2chi'e'+chi''e) - b1 chi' e. e''' appears: only controlled by V2 (level v''=(zeta e')'').
Levels: (L e)^(j) = L_j e^(j) + lower, L_j: b1+j b2', b0+j b1'+C(j,2) b2''; lower terms as in d2_energy.py.
Modulation: phi_j time independent => 0 = <chi(Le+N-r+M),phi_j>_rho; h=rho chi phi_j needs C^4 support inside; flux at 0 by parity (h even).

## 2. Opened proof (step4_proof_v3 l.357-632, T7_REPORT) after section 1
- Step 1 equation matches (their x_i = -mine; signs of L, -(1-th) r, N identity match).
- (I_j) P_j,q_j,p_ji rederived by hand from L_j: match. Lemma F (S1)-(S6), (S3) constants a n/2, a n/8, a n/4: match. h_j residual constants match.
- FAR END TRAP: T8 weights even at l (OK). T7: tex l."W_inf=(1+x^2)^-2 on ALL of [10.25,l]" would leave +|W'(l)| e''(l)^2; T7_REPORT sec 2 says code uses flattened X with psi_tau term -> check far7.py.
TODO: far7, tip7, farg7, certdata, closure_cert, nlterms7, c2r3, ycomp, cconst, camp, n3far.

## 3. Code compare so far (far7, tip7, farg7, closure_cert, merge, nlterms7, ycomp read in full)
OK: far7 weight flattened, even at l (Phi'(1)=0, Phi'''(1)=0), psi_tau term in, mu formula = my D2 identity; E2 Garding + e1,e0; ibp_AB signs; ramp c_j, a_f, b_f; AM-GM/LDL.
CANDIDATE OMISSIONS (linear closure), to quantify:
 G1 (E2) strip term coef_0*e: tip7 computes d0, NOBODY reads it (closure_cert uses only d3,d2,d1).
 G2 (M) "strip" term <[L,chi]e,phi_j>: written in Step 2, no number anywhere (C_x A only).
 G3 (I0) b0' e: only a Hardy term x>=16.25; ramp part [10.25,16.25] and Hardy boundary e(16.25)^2 not charged.
 G4 (I2) lower-order couplings (c1''+2c0')v' + c0''v + (zeta b0' e)'' not in the closure.
 G5 sA0: rho e^2(16.25)<=Phi1 A^2+2AW1, code uses 1*A^2.
 G6 (I0) residual pairing: S1=int_0^x: boundary -S1(l)W(l)e''(l) at the far end not zero (e'' even); zeta',zeta'' terms of (W zeta v)'' missing.
 G7 text: W_inf stated unflattened "on all of" -> then far-end term would be there; code right, text wrong.

## 4. q_linear_gaps.py run (T7 closure re-optimised + re-certified with G1-G5 terms added; (Y) level with G6 + flattening mismatch G8)
rho min 0.04711 -> 0.04481, all 25 certified; level 3.22e-14 -> 4.33e-14 vs Y0 6.21e-13. => closure survives, Ybar=1e-12 unchanged.
G8: T6 R1, RIs use unflattened W (weights.W_sup) but T7 energy uses flattened (larger, <= 1.647x) weight: norm factor <= 1.2831.
Term checks of nlterms7 (I0) weak identity, (I2) transport identity, Q split, Reducer weights: all agree by hand.
NEXT: T8 (LEMMA_F, cconst, camp, n3far, n3boxes, amp), switch only lightly.

## 5. T8 read: LEMMA_F s.1-5, cconst.py, camp.py, n3boxes.py, boxes.py, cforms.py, lfsym.py
All constants S1-S6, Lemma B, d_tau T cancellation (-c), Lemma J (1)-(6), C1-C5, Stirling, box formulas C4 rederived by hand: agree.
N1 camp.cascade: w0 uses tau0[m]-tau0[0]; the switch is SWF*0.15~0.14 later, so w0 low by <= e^{lam*.14}=1.036 (m>=1). Data actually 0.386 of Ybar^2: covered.
G8 also enters Kres (R1): 0.06->0.1 of K~8: negligible.
OPEN: is Z3 = etaF/x^2 (e''' box) used on ramp y in [14,22] (no pointwise-in-time e''' control there)?
H1 CONFIRMED CANDIDATE GAP: n3far Z3=etaF/x_lo^2 for y<28; n3boxes/boxes check e''' only for y>=28. T7_REPORT l.285 "T8's flag". On [22,28] closes from F2,F3 (est margin ~350). On ramp [14,22] no pointwise-in-time e''' estimate. Need: quantify what if Z3 on ramp enlarged; who else uses it; repair by extra local energy.

## 6. Final: H1 sensitivity (q_etaF.out), corrections in camp (q_camp_corr.out), d3_checks.out all 0; P2_INDEP.md written. DONE.
