# R_P2NEW log
- read all P2NEW md+scripts, Statements.lean, HandOff.lean, Defs2Families. Eqs (T),(E), clock, moving cut-off, damping count re-derived by hand OK.
- P1End bounds th^(0..4) = theta level 4: OK.
- Suspect: g uses zeta^2, coercivity on zeta*u gives g with zeta^1 -> cross term K(g_w-g)(..) dropped; V-commutator has k''' at the tip; |k'/sqrt w| grid only to x=500; FE rate X=300<l. -> scripts/chk1.py
- chk1 done (out/chk1.txt): true rate WITH cut-off+reflection = 0.0810/0.0818/.../0.0717 (slab 2..180): level 0 confirmed. Dropped cross term K(g_w^2-g^2): |xk zeta(1-zeta)|_w=6.5e-4 -> up to 0.018A^2; repair K_feedback 8.1 vs cert 8 -> 2.7e-4. |k'/sqrt w| is 61.8 not 26.9 (their grid stops at 500).
- next: chk2 level 3,4 constants by eigenvalue.
- chk2: sharp C_3 ~ 9 (180: 41), C_4 ~ 27 vs PROOF 1.1e4, 9.05e4 -> constants safe, very lossy. slab 180 m=4 numerically singular, not obtained.
- chk3: own residual slabs 2,90,180 agrees to <1% (S1 4.49e-14, 3.53e-14, 3.49e-14; rho' 1.82e-10,1.42e-10); D, c vs ln lam ok; joints equal to 1e-17 in double.
- next: chk4 joints at 192 bit, switch data; then transfer reasoning; write REVIEW.
- chk4 (44 inserted joints jump 1e-40..1e-34; switch ok), chk5 (spectrum ok; level 3 can be dropped), chk6 (clock 7.487e-6). REVIEW.md written. DONE.
