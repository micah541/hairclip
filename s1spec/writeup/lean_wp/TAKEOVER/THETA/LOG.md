# THETA log (resumable)
Task: `theta` field of NumSpectralR from a finite premise ThetaCert (TRUST_LEDGER R6).
## 2026-12-23 10:07:26 design chosen
- no v in the premise; 5x5 matrix N(x) >= 0 on cells of uniform nodes n*h; W = explicit piecewise polynomial, shared node values (continuity by construction), stored integers/2^p in Lean.
- basis z_i = int_0^x rho v f_i with f_1,f_2,f_3 themselves (no float basis change).

## Hand proof (complete)
Notation. X = S.xChi1; rho = exp(-phi), phi' = dphi, phi'' = dphi2; r = exp(-phi/2); k,m,p,q the profile; l1 = 5km+q/4; c0 = 1/4-3m^2-kp; th = 1-1/thFM = 1/9, Rc = 1-th = 8/9, om = thOmega = 1/32. Lv = -v''''-k^2 v''-l1 v'+c0 v.
v in SpecClass: C^3 on a neighbourhood of [0,X], C^4 off a finite set with bounded v'''', even near 0, v = 0 for x >= X; <v,f_j>_rho = 0 for j = 1,2,3.

Claim: <Lv,v>_rho + th |v''|^2 <= -om |v|^2.

(A) Integration by parts. F := rho ( v v''' - (v' - phi' v) v'' ). (rho v)' = rho (v' - phi' v), (rho v)'' = rho ( v'' - 2 phi' v' + (phi'^2 - phi'') v ).
 F' = (rho v)' v''' + rho v v'''' - (rho v)'' v'' - (rho v)' v''' = rho v v'''' - (rho v)'' v'' off the finite set; F is continuous.
 F(0) = 0: v'(0) = v'''(0) = 0 (even), phi'(0) = 0. F(X) = 0: v(X)=v'(X)=v''(X)=0 (v is C^3 and zero to the right).
 Hence int rho v v'''' = int (rho v)'' v'' and
   -<Lv,v> - th|v''|^2 - om|v|^2 = int_0^X l,
   l = rho [ (1-th) v''^2 - 2 phi' v' v'' + (phi'^2 - phi'' + k^2) v v'' + l1 v v' - (c0+om) v^2 ].
(B) State. a = r v, b = r v', c = r v'', z_i(x) = int_0^x rho v f_i.
   a' = b - (phi'/2) a, b' = c - (phi'/2) b, z_i' = r f_i a. All C^1 on [0,X] (no exceptional points: only v'' occurs; f_i continuous).
   l = Rc c^2 - 2 phi' b c + 2 Sa a c + l1 a b - (c0+om) a^2, Sa = (phi'^2 - phi'' + k^2)/2.
 s = (a,b,z1,z2,z3), W(x) symmetric 5x5, continuous, polynomial on each [nh,(n+1)h].
   d/dx (s^T W s) = s^T W' s + 2 s'^T W s; s' = A s + c e_b. So with
   sigma_i = W_{bi} + Sa [i=a] - phi' [i=b]:
   l + d/dx (s^T W s) = Rc c^2 + 2 c sigma.s + s^T (W' + A^T W + W A + Q) s = Rc (c + sigma.s/Rc)^2 + s^T N s,
   N = W' + A^T W + W A + Q - sigma sigma^T / Rc,  Q_aa = -(c0+om), Q_ab = Q_ba = l1/2 (else 0).
 N(x) >= 0 on every cell  ==>  l >= -d/dx(s^T W s) on every cell; integrate cell by cell (FTC), W continuous at the nodes:
   int_0^X l >= s^T W s (0) - s^T W s (X).
 s(0) = (a(0),0,0,0,0) (v'(0)=0, empty integrals); s(X) = 0 (v(X)=v'(X)=0; z_i(X) = <v,f_i>_rho = 0). Hence int l >= W_aa(0) a(0)^2 >= 0. QED
Breakpoints: chi, psi3-type pieces and f3 need only be continuous for (B). The nodes of W are the only places where W' jumps. The last cell is cut at X; X <= N h needed.
No multiplier is needed: the constraints enter through z(X) = 0.

## 2026-12-23 10:12:58 certificate stage closes
- scripts/solve_float.py (float candidate W -> out/table.json, 69 pieces of length 1/2, degree 6, integers/2^30); scripts/theta_cells.py (arb certificate). Two runs identical; negative test (omega=0.06) fails as it must; identity self-test ok.
- FINDING (INDEP_CHECK/scripts/theta.py): its grid(0,xChi1,1/64) does not split at xChi0 = 29-sigmaTip, chi there is evaluated by the branch of the midpoint, so on one cell of width <= 1/64 the enclosure misses chi-1 (size <= 35 (1/192)^4 = 5e-8). Harmless against its margins but not covered; theta_cells.py splits at xChi0.

## Plan for proj123, gb, q2lead, qfull (step 4; plan only, no proof started)
Common: r_i := L*f_i (Adjoint.lean: <Lv,f_i> = <v,r_i>), i=1,2. All bounds below replace the orthogonal projection by a subtraction with
FIXED rational numbers, so no matrix is inverted in Lean and every premise is one explicit integral or a small matrix inequality.
1. proj123. v _|_ f1,f2,f3 => <g0,v> = <g0 - sum c_j f_j, v> for any numbers c_j; Cauchy-Schwarz (E02S/K6 wl2 lemma).
   Premise: |g0 - c1 f1 - c2 f2 - c3 f3|_rho <= N3P with stored rational c_j. (one integral)
2. gb. R_i := r_i - sum_{j<=2} c_ij f_j (stored c_ij); v _|_ f1,f2 => h1<Lv,f1>+h2<Lv,f2> = <v, h1 R1 + h2 R2>; square and Cauchy-Schwarz:
   G' := Gram(R1,R2), so (..)^2 <= h^T G' h |v|^2 exactly. Premise: three integrals <R_i,R_j> in the boxes gp00, gp01, gp11.
   (true Gram of the projections = minimum, the stored c_ij change it at second order; room to be checked against the box width.)
3. q2lead. Second adjoint: <f_i, Drho v> = int f_i (rho v'')'' = int (rho f_i'')'' v = <v,s_i>, s_i = Drho f_i (flux f(rho v'')' - f' rho v'' + rho f'' v' - (rho f'')' v;
   zero at 0 by parity, at X by v=..=v'''=0). S_i := s_i - sum d_ij f_j. Unknowns y with M y = (<v,R1>,<v,R2>), M = Gram(f1,f2).
   Key inequality without inverses: for B=(R1,R2,S1,S2), x=(<v,B_a>), Gam=Gram(B), and any stored 4x4 matrix E:
   0 <= |v - sum (Ex)_a B_a|^2 => |v|^2 >= x^T (E+E^T-E^T Gam E) x.
   With x = (M y, t): -(y.t) <= MODE2 |v|^2 follows from  MODE2 J^T(E+E^T-E^T Gam E)J - K >= 0, J = diag(M,I), K the form -(y.t).
   Premise: one 4x4 matrix with entries polynomial in 3+10 certified integrals is PSD.
4. qfull. Same as 3 with constraints f1,f2,f3 and S_i replaced by the functions a_i(c13,c23) (affine in the box variables). For fixed v,y the form is
   affine in (c13,c23), so the maximum over the box is at a corner: 4 corners x 2 signs = 8 matrices 4x4.
Order: 1 (100-150 lines), 2 (150-250), second adjoint + 3 (300-450), 4 (200-350). Needed once: rho-integrability of r_i, s_i (bounded off a finite
set, bd_top) and bilinearity of ipRho on the span. New certified stage: about 30 integrals + 9 PSD tests with INDEP_CHECK/f3.py objects.
Rooms (INDEP_CHECK/out/f3_mod.json, relative to the Lean literal): proj123 2.4e-3, gb 1.2e-6..3.8e-6 (box edges), q2lead 1.3e-4, qfull 3.2e-2: 10-digit c_ij, E suffice (error quadratic).

## Lean files (Hairclip/ThetaL): Table (generated), Defs (ThetaCert), Alg (pointwise identity), Core (cells -> integral), Main (theta_of_cert), Adjoint (r_1, r_2). Logs: compile/raw_*.log
## 2026-12-23 15:03:19 DONE: all 7 files rc=0, hashes match; REPORT.md final. Fields proj123, gb, q2lead, qfull not started (plan above).
