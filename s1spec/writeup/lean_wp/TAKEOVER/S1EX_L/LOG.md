# S1EX_L log (finite part of the S1 existence proof in Lean)
Started Dec 23, 2026. Input: ../S1EX/out/cert_mu15_8.json sha256 23d8bc074e3845e087cb4d4841b3d6d4919bb155eff611e823438e222136d786 (frozen; asserted by tools/gen_data.py).
Lean files: R/lean/CWFlow/Hairclip/S1Ex/. Compile: lq_hc.sh CWFlow/Hairclip/S1Ex/X.lean 4000.

## Hand proof of the step lemma (written before the Lean)
Reversed time t = S - sigma, w(t) = u(S-t). (Sys) becomes w' = -F(w), F(k,m,p,q) = (m, p/4, -kq, 1+kp).
Piece i: t in [i/4,(i+1)/4], tau = 8t-(2i+1) in [-1,1]; P(t) = polynomial in tau, coefficients Int/2^150.
CHANGE from the design: the design clamps u-P relative to P (time-dependent field). I use an autonomous field
G(y) = F(cl y), cl = coordinatewise clamp to [-100,100]: bounded (<=10001) and globally Lipschitz (200). One Picard-Lindelof call with
the time-independent form gives a solution on the whole [0,115/4]; Gronwall gives Lipschitz dependence on the start. The design's
"M = max sup|e_j|/W_j" argument needs |c_k|<=R from the relative clamp; with the absolute clamp use the first-exit argument instead.

Step lemma. J=[a,a+h]. e = w-P, |e_j(a)|<=E_j; |P'_j + F_j(P)| <= d_j on J; |P_0|<=K, |P_2|<=Pb, |P_3|<=Q; |P_j|<=99; W_j<=R<=1; and
  (0) E0+h(W1+d0)<W0  (1) E1+h(W2/4+d1)<W1  (2) E2+h(Q W0+(K+R)W3+d2)<W2  (3) E3+h(Pb W0+(K+R)W2+d3)<W3 .
Then |e_j|<W_j on J.
Proof. The left sides are >= E_j, once W>=0; W_j>0 is assumed (checked). So |e_j(a)|<W_j. Suppose the claim fails: Z={t in J: some |e_j(t)|>=W_j} is closed,
nonempty; t*=min Z. On [a,t*) all |e_j|<W_j, by continuity |e_j|<=W_j on [a,t*]. There |w_j|<=99+1=100, so G(w)=F(w), and
e' = -(F(w)-F(P)) - (P'+F(P)). F(w)-F(P) = (e1, e2/4, -(Q~ e0 + (K~+e0) e3), P~ e0 + (K~+e0) e2), with K~,P~,Q~ the values of P; using |e0|<=W0<=R:
|e'_j| <= [W1, W2/4, Q W0+(K+R)W3, Pb W0+(K+R)W2]_j + d_j. Mean value inequality on [a,t*], t*-a<=h: |e_j(t*)| <= E_j + h(...)_j < W_j for every j:
contradiction with t* in Z. QED.
Checked against check.py rhs(): same terms, h=2/(nu 2^rho)=1/16 in t; defects there are tau-defects times 2/nu = t-defects times h. No missing term.
Sub-steps chain with E:=W; pieces chain by exact continuity of P at the joints. Since E_j<W_j, W increases, so the last W of a piece bounds the whole piece.

## Zero
For all eps in [em,ep]: wide tube around P- . On the last piece 1+kp<=-c, so q_t=-(1+kp)>=c>0; q<0 at its start, >0 at its end; unique zero s(eps), continuous (opposite signs at s0+-d
persist, by Lipschitz dependence on the start value). m(s(em))>0>m(s(ep)) from the tight tubes: |s-t~|<=|q(t~)|/c, |m(s)-m(t~)|<=sup|p|/4 |s-t~|. IVT.

## Progress

## INTERFACE FROZEN
lean/CWFlow/Hairclip/S1Ex/Sys.lean  sha256 b93da7f633d626b9022231b47fc8c93b0f6e6d7e1eabe2d0ce79697dc33a9632  (compiled rc=0, 25 s)
Contents for the tail agent: `F`, `G M` (clamped field, any radius), `lipschitz_G`, `norm_G_le`, `exists_sol` (global solution of a bounded Lipschitz autonomous
field on [a,b] from the left end), constants `Sx em ep Yq eS`, `TailFamily 𝒞 L U`, `TailHyp 𝒞`.
Review changes adopted: truncated tail for every L >= L0 (F-2); literal exponential bounds independent of L (F-1): |k| <= 1.57e-17 e, |m| <= 2.94e-17 e,
|p| <= 2.21e-16 e, |q-sigma| <= 9.3e-34 e, e = exp(-(sigma-S)). Lemma T' gives |k| <= H exp(-(s-s0)), |m| <= mu0 H exp(-(s-s0)), |p| <= 4 mu0 mu H exp(-(s-s0)),
|q-sigma| <= rho exp(-2(s-s0)), H = 1.5625041e-17, with s-s0 >= mu0 (sigma-S) and mu/mu0 <= exp((mu0-1)(sigma-S)).
𝒞: any closed set of (eps, sigma, state) the tail unit wants to carry to the limit solution (e.g. the ansatz enclosure); univ allowed.
Yq = ansatz state per unit eps rounded to 2^-200 (|Y - Yq| <= 2^-200 asserted in tools/make_cert.py); eS = (alpha+2 zeta) sc + ep 2^-200, and rho; rounded up to 2^-150.

## Certificate
tools/make_cert.py -> out/cert_trunc.json sha256 510af8f6aee6256cd7f409a5fa9f46f945a163b7b380aab511c37e2a34589c52: polynomials of cert_mu15_8.json unchanged (sha asserted),
start errors +alpha, W recomputed, alpha/zeta/rho/H/Yq/eS stored (F-3). Final W tight 1.1e-19/1.5e-19/9.6e-19/1.0e-18.
First compile of a data file (29 pieces: defects + 2 recursions): 15 s; axioms [propext] only.
Compiled rc=0: Check, Sys, Step, Poly, Tube, DataM0-3, DataP0-3 (15 s each). Written: Cert (gen_cert.py), Zero, Finite, Exist (per-L solution), Limit (compactness, FinSol).
Next: Build (Shrinker from a tip solution), Far (F-1 bounds for sigma >= 8), Facts/Main.

## Dec 23, all own files compiled rc=0 (per file, no lake build): sha256[:16] of the source, seconds
- Check bbcebeed5627916f rc=0 time=5s log hash = source
- Sys b93da7f633d626b9 rc=0 time=25s log hash = source
- Step 240c7991a8449bd0 rc=0 time=25s log hash = source
- Poly 196f976dced3ba0d rc=0 time=25s log hash = source
- Tube ae2f2fc05f8840e6 rc=0 time=25s log hash = source
- DataM0 3a2eb3e0a78d98b7 rc=0 time=15s log hash = source
- DataM1 f10befc583088477 rc=0 time=15s log hash = source
- DataM2 44a60b8fc6344059 rc=0 time=15s log hash = source
- DataM3 a170bcea9fccca44 rc=0 time=15s log hash = source
- DataP0 69a2d01b7afdc286 rc=0 time=15s log hash = source
- DataP1 95a6062ff270b2a9 rc=0 time=15s log hash = source
- DataP2 aa8e464a86a20f84 rc=0 time=15s log hash = source
- DataP3 22b343ebb653d2e9 rc=0 time=15s log hash = source
- Cert 4f461b47398923c1 rc=0 time=30s log hash = source
- Zero e025913fb0013996 rc=0 time=30s log hash = source
- Finite aeaf5ff38338fbbb rc=0 time=25s log hash = source
- Exist 000d722ad351286e rc=0 time=30s log hash = source
- Limit b84c34752244f917 rc=0 time=30s log hash = source
- Cert2 02d5926773d77814 rc=0 time=160s log hash = source
- Facts 41b5236e6958a47b rc=0 time=35s log hash = source
- Build 4b1818db3e3dfa53 rc=0 time=25s log hash = source
- Main aa3ae468eb8d5c2f rc=0 time=30s log hash = source
exists_S1_of_tail proved (Main.lean). Exists.lean (no hypothesis) waits for TailMain.olean of the tail agent: tools/wait_exists.sh.
Exists.lean c13446dc94cf8797 rc=0 25 s, against TailMain 031afbeb14ad725f: exists_S1 : exists S : Shrinker, S1Facts Tail.TailSet S, no hypothesis, standard axioms (guard). DONE.
