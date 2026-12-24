# F3EX log (resumable)

## 1. Which function is f3 (written before any Lean)
Sources read: `step3/gen_hs3.py` (build_A2, ltr, lt_frame/wstar_init, write), `step3/inA5.txt` (d4d51f9d..), `outA5.txt`
(e1c0bd6c..), `lyap_copy.py`, `INDEP_CHECK/scripts/{f3,f3orig,f3cmp,adj}.py`, `F3Def/*.lean`.

* Program variables: `ws_j = e^phi W^(j)`, j=0..3 (`-ws_{j+1} - phi' ws_j` in reversed time t = 32 - sigma), and
  `W'''' = -k^2 W'' + (k m + q/4) W' + (1/2 - lamt) W`  (= L^T W = lamt W, L^T the formal adjoint of L in dx).  F = ws_0 = e^phi W.
* Order 4, linear, coefficients = profile of the shrinker, smooth on all of R.
* Data at sigma = 32, i.e. x0 = 32 - sigma_tip = Lean `S.xChi1` (st is the interval state, so x0 is the EXACT number of the exact S):
  four exact doubles, no interval (box row 0, all doubleton columns 0; asserted by f3orig.initdata):
  ws0 = 7672120421526703/2^55, ws1 = -2183222378806619/2^50, ws2 = 6564310492207823/2^51, ws3 = 4495853612601463/2^51.
  They come from a float shooting (wstar_refined.json) but the stored doubles ARE the definition.
* lamt = -576805778605229/2^51, exact double (the par line has lo = hi) = `SDDef.slowLAMT` = `-e02C.LAMTabs`.
* Direction: backward, from sigma = 32 to the tip. No normalisation afterwards (scale fixed by the data; <g0,f3> in g33P).
* f3 = chi F - a eta1 - b eta3 with a, b from F'(0), F'''(0): `F3Def.f3Of S F`.
* **No family**: for a given S there is exactly one F. The only intervals in the program are enclosures of S (profile and
  sigma_tip). So the right Lean object is `F3 S := f3Of S (Fadj S)`, `Fadj S` the solution of the IVP for the exact S.
* Note (not a gap here): stage B of the CAPD run treats k, m, p, q - sigma as interval PARAMETERS per chunk ("frozen"), which by itself
  does not say that a time-dependent profile is enclosed. INDEP_CHECK f3cmp recomputed W for the exact profile and found it inside all
  3425 rows (3425 rows are what step 4 reads); that is the evidence that the boxes contain `F3 S`.
* check_f3.py [est, float]: with the Lean formulas F'(0) = -2.7e-9, F'''(0) = -3.0e-9; total ||u3|| = 4.674e-5, inside the independent certified enclosure 4.674012e-5..4.674020e-5 (EPS1 = 6.6452e-5); the size -3e-9 of the tip jets is my integration error (INDEP_CHECK: 3e-15).

## 2. Hand proof of R8 (u3)
Notation: b = xChi1, f = f3 (C^3 on R, C^4 off the finite set BfOf S, f'''' bounded on [0,b] off it), v in SpecClass (C^3 near [0,b], C^4 off a
finite set Bv, v'''' bounded, even near 0, v = 0 on [b,oo)). P1..P4 = phi',..,phi''''; rho' = -P1 rho.
L v = -v'''' + a2 v'' + a1 v' + a0 v, a2 = -k^2, a1 = -(5km+q/4), a0 = 1/4 - 3m^2 - kp.
Weighted jets: h = rho f, h^(j) = rho d_j with d_j = (d/dx - P1)^j f:
  d1 = f1 - P1 f0
  d2 = f2 - 2P1 f1 + (P1^2 - P2) f0
  d3 = f3 - 3P1 f2 + 3(P1^2-P2) f1 + (-P1^3+3P1P2-P3) f0
  d4 = f4 - 4P1 f3 + 6(P1^2-P2) f2 + 4(-P1^3+3P1P2-P3) f1 + (P1^4-6P1^2P2+3P2^2+4P1P3-P4) f0.
L^T h / rho = -d4 + a2 d2 + (2a2'-a1) d1 + (a2''-a1'+a0) f0 = -d4 - k^2 d2 + (km+q/4) d1 + (1/2) f0   (profile ODE).
**u3 := -d4 - k^2 d2 + (km+q/4) d1 + (1/2 - lamt) f0.**
Flux: R = rho [ -(f0 v3 - d1 v2 + d2 v1 - d3 v0) + a2 (f0 v1 - d1 v0) - a2' f0 v0 + a1 f0 v0 ]; R' = rho f Lv - rho v (u3 + lamt f) off Bv ∪ Bf.
R is continuous on [0,b] (only third derivatives occur). Ends:
  b: v0=v1=v2=v3=0 (v = 0 to the right, v in C^3).
  0: v1=v3=0 (v even), P1=P3=0, f1=f3=0 (f even) => d1 = 0, d3 = 0; a2'(0) = -2km = 0, a1(0) = 0 (m(0)=q(0)=0). All terms vanish.
Integrands: bounded and measurable off a finite set => integrable. Hence <Lv,f3> = <v,u3> + lamt <v,f3>.
The equation of F is NOT needed for the identity (any `IsF3Def` f3 will do). It gives the smallness: u3 = 0 on (LF, xChi0), and
u3 = commutator [L^T,chi]F on the ramp, bump residual on (0,LF).

## 3. Lean plan (Hairclip/F3Ex/)
LinODE (linear ODE on R, pure), Adj (Wadj, Fadj, F3, uniqueness, equation, isF3Def_F3), U3 (u3Of, identity, integrability),
Reduce (NumSpectral/NumMod with norm bounds only), Main (theorem without f3).

## 4. Progress
- LinODE, Weighted, Adj compiled rc=0 (Adj: Wadj/Fadj/F3, Fadj_eq, Fadj_data, Fadj_unique, isF3Def_F3).
- R8: the integration by parts itself is `ThetaL.adjoint_identity` (THETA agent, general f); not duplicated. U3.lean computes L*f3 and the regularity of rho f3.
- To compile, in order: Local, U3 (needs ThetaL/Adjoint olean), Reduce (generated, tools/gen_reduce.py), Main (needs HairclipMainPi3 olean).
- U3, Reduce, Main compiled rc=0. Local queued (shared lock held by others at 10:39).
- 15:14 Local (after one fix: iteratedDeriv_const), U3, Reduce, Main rc=0; Main now uses ThetaCert (ThetaL/Plug). All 7 files done. REPORT.md final.
