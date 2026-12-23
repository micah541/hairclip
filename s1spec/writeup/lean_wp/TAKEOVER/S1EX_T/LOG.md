# S1EX_T log (far-field part of the S1 existence proof, truncated route F-2). Resumable.
Lean: R/lean/CWFlow/Hairclip/S1Ex/Tail*.lean. Pre-check: tools/pre.py -> pre_out.txt (exact rationals).

## 1. Setting [hand]
(Sys): k'=m, m'=p/4, p'=-kq, q'=1+kp in sigma. mu>=mu0=15/8, sigma=4mu^3, s=3mu^4, s0=3mu0^4, S=Sx=3375/128. t=1/s=1/(3mu^4), t0=1/s0.
E(mu)=exp(s-s0). eta0=E mu k/mu0, eta1=E m/mu0, eta2=E p/(4 mu mu0), r=q-4mu^3.
x:=12mu^3. d/dmu:  eta0'=x(eta0+eta1)+eta0/mu; eta1'=x(eta1+eta2); eta2'=x(eta2-eta0)-eta2/mu-3 r eta0;  r'=48 mu^2 mu0^2 eta0 eta2/E^2.
Ansatz Y_j(t)=sum_{n<=22} a_{n,j}t^n (rational):  -t^2Y0'=Y0+Y1+tY0/4+r0 t^23, -t^2Y1'=Y1+Y2+r1 t^23, -t^2Y2'=Y2-Y0-tY2/4+r2 t^23, r0-r1+r2=0,
r = residual vector, |r|_2<=B=2477814111020053. (dt/dmu=-x t^2, 1/mu=x t/4... since x t=4/mu.)
delta=eta-eps Y(t). dot:=(1/x)d/dmu.  With g0:= r eta0/(4mu^3):
 d0.=d0+d1+t d0/4 - eps r0 t^23 ; d1.=d1+d2 - eps r1 t^23; d2.=d2-d0-t d2/4-g0-eps r2 t^23.   (sign of the residual immaterial)
A:=d0-d1+d2,  V:=d0^2+d1^2+d2^2-A^2/3  (squared length of the part orthogonal to (1,-1,1)).
 A. = t(d0-d2)/4 - g0.
 V. = 3V+(t/2)(d0-d2)(v1+A/3) - 2 v2 g0 - 2 eps(r.v)t^23,   v0=d0-A/3, v1=d1+A/3, v2=d2-A/3.
## 2. Barriers [hand]
th=mu0/mu, rho=th^16 (n=4: rho.=-n t rho).   Claim on [mu0, muL], data at muL = ansatz (d=0,r=0):
 V<6 z^2 rho^2,  |A|<3 al rho,  |r|<vr/E^2.
First exit from the right: at the last t* where one is violated all hold with <=, one with =, and the derivative of (function - barrier) is >0 there,
so it is >0 just to the right: contradiction. No integrals, no clamping in time, constants independent of L.
At such a point: |v_j|<=2 z rho, |d0-d2|<=3.4642 z rho, |r.v|<=2.4495 B z rho, |d_j|<=(al+2z)rho, |eta_j|<=H:=eps Yb+al+2z, |g0|<=k0 t rho, k0=(3/4)vr H mu0
 (needs (mu/mu0)^17<=E^2: x^17<=exp(17(x-1)), 17(x-1)<=2*3mu0^4(x^4-1)), t^23<=t0^22 t rho.
(C1) z(3/2+n t)>t*br, br=(3.48z+3.4642al)/24+k0/3+eps B t0^22 2.4495/6   [V barrier]
(C2) 3 n al > .86605 z+k0                                                  [A barrier]
(C3) vr > 2 mu0 H^2                                                        [r barrier]
(C4) H >= eps Yb+al+2z.
UNIFORMITY IN L: L enters only as the starting point. OK.
## 3. Numbers [exact, pre_out.txt]
z=8.09411e-39, al=6.4753e-40, H=1.56407e-17, vr=9.2013e-34: lhs/rhs .985,.902,.997,.999.
Better than the certificate's zeta (8.703e-39), because the barrier uses the decay rate: al+2z = 1.934 zeta_cert < 2 zeta_cert.
Hence the frozen start boxes errM, errP, errW of S1Ex/Sys.lean hold AS THEY ARE for the truncated family (ratio .967/.967/.99999998). No change of the certificate needed.

## 4. Lean units
Written (08:45): TailAnsatz (lists, identities), TailAlg (point inequalities), TailCore (barrier, derivatives), TailTube (Tube, core), TailMain (tailHyp : TailHyp TailSet).
Interface used: Sys.lean sha b93da7f6... (INTERFACE FROZEN). No issue with it: everything asked is true and proved with room.
Compile order: Ansatz, Alg, Core, Tube, Main.

## 5. Status Dec 23 10:18
Tube.start fixed; all five files rc=0 on final sources, guards pass (logs/). See REPORT.md. DONE.
