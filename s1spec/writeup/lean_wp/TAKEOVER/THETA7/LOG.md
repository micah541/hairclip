# THETA7: the fields proj123, gb, q2lead, qfull from finite data
Started 2026-12-23 (after TAKEOVER/THETA; same rules). Resumable: read top to bottom; status at the end.

## A. Objects
X = S.xChi1; <f,g> = ipRho S f g = int_0^X rho f g; |f|^2 = <f,f>. v in SpecClass S (C^3 near [0,X], C^4 off a finite set with bounded v'''', v'(0)=v'''(0)=0,
v=v'=v''=v'''=0 at X). f1 = chi p, f2 = chi psi2, f3 = D.f3, g0, gA, gB as in Lean.
r_i := rAdj S f_i = (L^T(rho f_i))/rho (THETA Adjoint.lean: <Lv,f_i> = <v,r_i>).   s_i := sAdj f_i := (rho f_i'')''/rho.
Stored numbers are integers over 10^14: c in Q^3, cg in Q^{2x2}, and 9 multiplier pairs (P in Q^{2x2}, D in Q^{2x2} or Q^{2x3}). Any numbers give a
true statement; good ones make the inequalities close.

## B. Hand proof
(0) Second adjoint. For v in SpecClass and f = chi g, g smooth even: <f, Drho v> = int f (rho v'')'' = int (rho f'')'' v = <v,s>, since the difference of the
integrands is the derivative of  f (rho v'')' - f' rho v'' + rho f'' v' - (rho f'')' v  (C^0 on [0,X], differentiable off a finite set, bounded derivative), and this flux vanishes
at 0 (f'(0)=v'(0)=0, (rho v'')'(0)= rho' v'' + rho v''' = 0, (rho f'')'(0) = 0 by parity) and at X (v=v'=v''=v'''=0).
(1) proj123. v _|_ f1,f2,f3: <g0,v> = <g0 - sum c_j f_j, v>, Cauchy-Schwarz. Premise |g0 - sum c_j f_j|^2 <= N3P^2.
(2) gb. R_i = r_i - sum_{j<=2} cg_ij f_j. v _|_ f1,f2: h1<Lv,f1>+h2<Lv,f2> = <v, h1 R1 + h2 R2>; square, Cauchy-Schwarz, and |h1R1+h2R2|^2 = G11 h1^2+2 G12 h1h2 + G22 h2^2,
G' := (<R1,R1>,<R1,R2>,<R2,R2>). Premise: the three numbers lie in the gp boxes.
(3) Lead lemma (replaces the 4x4 matrix E of the first plan; Lagrange multipliers linear in y). Let M = Gram(f1,f2), y M = rho_i := <Lv,f_i> = <v,r_i>, a1,a2 functions,
T_i := a_i + sum_j P_ij r_j + sum_j D_ij f_j, v _|_ the f_j used, q > 0. Then  y1<a1,v>+y2<a2,v> + y^T P (rho - M y) = <y1T1+y2T2, v> - y^T P M y, the bracket is 0, so
  q|v|^2 + y1<a1,v> + y2<a2,v> = q|v|^2 + <y.T,v> - y^T P M y >= -|y.T|^2/(4q) - y^T P M y = (1/4q) y^T A y,  A := -4q sym(PM) - Gram(T).
A >= 0 (A11>=0, A22>=0, A12^2<=A11A22; three-number test) gives -(y1<a1,v>+y2<a2,v>) <= q|v|^2. No loss in the limit (strong duality for fixed y; the optimal multiplier is linear in y).
(4) q2lead: a_i = s_i, q = MODE2, constraints f1,f2.
(5) qfull: with sg=+1,-1: a1 = sg(-gA + c13 g0), a2 = sg(gB + c23 g0), q = Qfull, constraints f1,f2,f3. For fixed v,y the bound is affine in (c13,c23): enough at the 4 corners. 8 tests.

## C. Finite premise (Lean structure SpecCert S D): 1 + 3 + 9*3 = 31 rows on 34 integrals of explicit functions
  proj: normRhoSq (g0 - c.f) <= N3P^2;  gb00,gb01,gb11: Mem (ipRho R_i R_j) lo hi;  q2, qf n (n<8): Lead (P,D, the functions a): A11>=0, A22>=0, A12^2<=A11*A22.
No quantifier over v, h or y.

## Status 2026-12-23 15:30:57: DONE. Stage closes (13 rows, 0 failures); five Lean files rc=0, hashes match compile/raw_*.log. REPORT.md final.

## 2026-12-23 20:15: R7Final.lean (Cert2FS -> Cert2F, hairclip_blowupF3S) rc=0, 670 s. R7Plug recompiled rc=0. DONE.
