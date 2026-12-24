# Certificates of the new P2 proof, version 3 (Dec 23). Replaces section 10 of PROOF_v2.md

This file is what the Lean units use. "Value" = what the certifying programs gave so far, [cert] or [float]; the statement is the "need".
Status: C2 exists (P2KA, P2KL). C5, C3, C7, C1(2), C4(3): certified, see `TAKEOVER/P2CERT/REPORT.md`. The rest: open until that report says otherwise.

**Changes of Dec 24 (v3.1), found when the Lean arithmetic of `P2/Fixed0.lean`, `P2/Slab0.lean` was evaluated with certified numbers. Unit P2L1 must know them:**
 (i) **Feedback constant K' = 10** in c = c~ + K' g (was 8.1); K stays 8. K K'/(K'-K) = 40 instead of 648. With 8.1 the zone cost does not fit. K' is a parameter of `C0`, no Lean change.
 (ii) **`Slab0.hhOf`, `Slab0.LamD` need new constants**: LamD := √w(l) (μ + 1000 d_e) and in hhOf "if m = 0 then 2" becomes "2/1000". With the present definitions level 0 fails (room about .7): the "+2" is
      multiplied by the large μ although it belongs to d_e only. The proof is the same (2 ks d ≤ (2 ks/κm)(μ + d_e), and 2 d_e = (2/1000)(1000 d_e)); `LamNum.δ` gets (1000 d_e)².
 (iii) **`Fixed0.Arith0`: t2 = s2 + sm kw + d1 s1 is too coarse.** sm = sup |S| over [0, 1.9 l] is 5.4e-12 because of the zone, and sm·kw >> 1.2e-14. Needed: |∫ w Z² u k S| ≤ f N0 with a field f (certified f = 2.51e-15,
      from S_core·|k|_w + S_zone·(zone part of |k|_w)); then t2 = s2 + f + d1 s1.
 (iv) Y0 ≤ 1.0302e-24 (1.0301e-24 misses the term 1e-41).

## 0. Objects

S := `S1Ex.S1`, D := `Main.DF3` (slow data with the f3 of `F3Ex`). **No free S, D anywhere**: for arbitrary S, D the target is false. The target is `Cert4Split.Cert4P2 S1Ex.S1 Main.DF3`.

**The base** is one explicit family of functions (definition: `TAKEOVER/P2CERT/BASE.md`; data: polished_v2 pickles + stored tip knots). Slab i = 2..180, slab coordinate s in [-1,1] (slab 2: s in [s_a,1], s_a = 982986695892350/2^50).
Index order as in `P2K.CoerCert`: slab, s, derivative, x.

    structure Base where
      th  : ℕ → ℝ → ℕ → ℝ → ℝ      -- th i s j x = j-th x-derivative of θ~, on 0 ≤ x ≤ 1.9 l i s (reflected beyond l)
      thT : ℕ → ℝ → ℕ → ℝ → ℝ      -- thT i s j x = j-th x-derivative of ∂_τ θ~
      l lT c lam lamT the theT : ℕ → ℝ → ℝ      -- l~, ∂_τ l~, c~, lam~, ∂_τ lam~, θ~(l~), ∂_τ of it
    def dt : ℝ := 5404319552844595 / 2^55         -- the double 0.15; length of every slab; dτ = (dt/2) ds
    def Base.k i s j x := th i s (j+1) x          -- the k of CoerCert; X i s := 1.9 * l i s;  the c of CoerCert is c
    def Base.Q i s x := P2.Qf (k i s) x
    def Base.D i s := lT i s - c i s * l i s + Q i s (l i s)
    def Base.rho i s x := thT i s 0 x - P2.angRHS (th i s) (c i s) x        -- = ∂_τθ~ + θ~'''' + c x θ~' + κ~² κ~' - κ~ Q

`BaseReg` (structure facts, true by construction of a piecewise polynomial base; **to be proved in Lean from the definition or listed as qualitative, not a numeric certificate**), for i in 2..180, s in the range of i:
 R1 `P2.Jet 5 (1.9 l) (th i s)` (so th 5 = k'''' is continuous); off a finite set th 5 has the derivative th 6 (bounded, piecewise continuous). `Jet 4 (1.9 l) (thT i s)`.
 R2 all of th j (j ≤ 5), thT j (j ≤ 4), l, lT, c, lam, lamT are jointly continuous on {s} x {0 ≤ x ≤ 1.9 l}; at fixed x: ∂_s (th i s j x) = (dt/2) thT i s j x (j ≤ 4), ∂_s l = (dt/2) lT, ∂_s lam = (dt/2) lamT.
 R3 th 0, th 2, th 4 and thT 0, thT 2, thT 4 vanish at x = 0;  th 2, th 4 vanish at x = l.
 R4 (reflection) 0 ≤ x ≤ l, 2l - x ≤ 1.9 l: th 0 (2l-x) = 2 the - th 0 x.   the = th 0 at l.   lam > 0, l > 0.
 R5 slabs: 178 joints i = 2..179, joint values are compared in C1(6).  tau_a is s = s_a in slab 2, tau_f is s = 1 in slab 180.

**Weights** (exist in Lean: `P2K.rW, phW, ph1W`, w = rW²). sg x := 1 + x²/64, W := w sg⁴. Cut-off: Z(x/l), Z = 1 - (10z³-15z⁴+6z⁵), z = clamp((x/l - 1.02)/0.88), om := W Z⁸.
Norms: |f|_w² = ∫_0^{1.9 l} w f², |f|_om² = ∫_0^{1.9 l} om f².
"For all τ, x" below: all i in 2..180, all s of the slab, all x in the **closed** interval [0, 1.9 l] unless another range is given.

## C1 BaseNum
(1) `|k_j| sg^{(j+1)/2} ≤ Kc j`, j = 0..4, **Kc = 5.61, 10.4, 31.6, 392, 2770**.  `|(k²)^{(i)}| sg^{(i+2)/2} ≤ KKc i`, i = 0..3, **KKc = 31.5, 71.3, 262, 4340**,
    (k²)' = 2kk', (k²)'' = 2k'²+2kk'', (k²)''' = 6k'k''+2kk'''. The maxima are at the closed end x = 1.9 l of slab 2 (v2 had missed it) [float 5.604, 10.313, 31.575, 390.2, 2759; 31.41, 71.17, 260.7, 4322].
(2) weights only, for every l ≥ 444, all x ≤ 1.9 l:
    |(ln(w sg^{a-2} Z^{2a-4}))'| sg^{1/2} Z ≤ .94, 1.5, 2.2 (a = 3,4,5);   |(ln(w sg^a Z^{2+3a/2}))'| sg^{1/2} Z^{3/4} ≤ **1.81, 2.47, 3.2** (a = 1,2,3);
    |om'/om| sg^{1/2} Z ≤ 2.9;  |om''/om| sg Z² ≤ 7.3;  w''/(2w) ≤ .27. (Multiply out the denominators; at Z = 0 the products are read as their polynomial continuations.)
(3) -(7/2)c + (7/2)k_1² + (1/2)(c x - Q x) W'/W ≤ -9/50 + (.45) sg^{-2}.
(4) ∫k_1²/w ≤ 62²;  |x k|_w ≤ 1.9;  |k|_w ≤ 1.75;  |k_2|_om ≤ **3.55** (largest at slab 180, 3.5152 [cert]);  |x k_4 + 4 k_3|_om ≤ 2.5;  1/(w sg²) ≤ 141.
    Zone numbers for the cost of the cut-off: v2 list (Lemma 4.4) a1 ≤ 6.7e-5, a0 ≤ 3.6e-9, e1 ≤ 2.1e-4, .. . **If P2L1 keeps its own zone estimate (its LOG, R6: constants A1, A3, A4, H_m, e1, e2) those are certified instead**; the program takes a list of
    integrands and sups in w, w', w'', Z, Z', Z'', k_j(x), k_j(2l-x), x. Unit P2L1: put the final list in P2L1/LOG.md. **Decided: the fields of `Fixed0.C0`/`Zone0` are certified**, one row per slab in `P2CERT/out/c1_run1.jsonl`: norms dk, xk, kw, qR, qF, K3, K3z, kz, e1, e2, H0, H1, H2 (H_m = |hhOf m|_w with (ii), κm = 18.9/l, ks m = |k_m| on the window 2e-7 l plus slack (.02, 2.5, 7000)/l^(m+1)), zone A1, A3, A4, d1.
(5) 1.02 l ≤ x ≤ 1.9 l: `x*Q(l)/l - Q(x) - x*D/l ≥ 1/100` (this is `hD` of `level0_ineq` with reserve);  |x-l| ≤ l/500: `l*|k x| ≥ 19`;
    `444 ≤ l ≤ 371000`;  `|D| ≤ 2e-15`;  `|theT| ≤ 1.2e-15`;  **`c ≥ 1/4`** (needed by `OutCert.hc`; smallest value .25000615 at slab 180).
(6) joints i|i+1, i = 2..179, with a = values at s = 1 of slab i and b = values at s = -1 of slab i+1: |th_0^a - th_0^b|_w ≤ 1e-30, |k_3^a - k_3^b|_om ≤ 1e-15 (integral up to 1.9 max l), |l^a/l^b - 1| ≤ 1e-30, |lam^a/lam^b - 1| ≤ 1e-30.

## C2 Coercivity
Premise: `P2K.CoerCert base.k base.c (fun i s => 1.9 * base.l i s)` (finite: 70 half cells x listed time pieces, 4x4 matrices, five scalar bounds for x ≥ 35). It is **not** a sentence about all z; that sentence is the theorem `P2K.coer_P2`, applied to Z u by `coer_zeta`.
Owed by P2KL: the arb run for exactly these Lean tables and pieces; same base file hashes as BASE.md.

## C3 Residual (all τ)
`|∫_0^x rho|_w ≤ 4.6e-14`,  `|(w'/w) ∫_0^x rho|_w ≤ 1.25e-14`,  `|rho''|_om ≤ 2.7e-8`.   rho'' = thT 2 - (second x-derivative of angRHS), exists off a finite set.
Largest [cert] values so far 4.575e-14, 1.224e-14, 2.584e-8 (slabs 2, 3).

## C4 ClosureNum (numbers and base products, no solution u)
(1) zone polynomial, see C1(4).  (2) level-4 form, exact rationals with C1 numbers, r = 12, 17, 37: M2'² constant 5.965e9 with D²-share 3/4; total **1.8887e10 + 1.0e8 ≤ 2e10** [exact, P2CERT/scripts/lvl4_exact.py].
(3) nonlinear sources: with U_a(x) the cell-Sobolev majorant of |u^{(a)}(x)| computed from the chain (bootstrap N0 = 2e-12, N4 = 3e-6) and **products taken cell by cell** (sup over each cell of |k_j| U_a weight, not products of global sups):
    group 1 (multiplies (om v)'') ≤ 1e-10;  group 3 (multiplies om v) ≤ 1e-9;  coefficients of v² and of **M5·N4** (not M5·M4) ≤ 1e-3;  eps0 ≤ 1e-4;  need of the bracket ≤ 1e-4;  |∫ w Z² u k S| ≤ 3.4e-15 N0.
(4) for all A, B ≥ 0: 4.6e-14 (AB+.27A²)^{1/2} + (1.25e-14+3.4e-15+2.3e-16) A - .016 A² - .0145 B² + 1e-28 ≤ 4.12e-26.
(5) with a = .08, β = .05: Y0 := 1e-28 + 4.12e-26/.04 + 1e-41 ≤ 1.0302e-24 (N0 ≤ 1.015e-12);  1e-16 + 4e10 Y0/.05 + (4e10 Y0 + 2 Phi4)/.08 + 1e-18 ≤ (1.2e-6)²,  Phi4 = 4.4 (2.7e-8)² + 1e-17 ≤ 3.3e-15.
    These are `hY0`, `nY`, `nZ` of `P2.closing` (with By = (2e-12)², Bz = (3e-6)²).

    Values: (3) [cert] group 1 1.98e-11, group 3 3.39e-11, v² 4.63e-6, M5 N4 1.12e-7, bracket 2.74e-5, f = 2.506e-15; chain |u^(j)|_om ≤ 7.71e-11, 2.83e-9, 9.68e-8 (j = 1,2,3). The chain used there is
    n3 ≤ max(N4/r, (r+s3)(r+s2+s3)(r+s1+s2+s3) N0), n2 ≤ max(n3/r', (r'+s2)(r'+s1+s2) N0), n1 ≤ max(n2/r'', (r''+s1) N0) for any r, r', r'' > 0, s_a = 1.81, 2.47, 3.2.
    (4) is replaced by the fields of `Arith0` slab by slab: certified numbers and rational Young parameters are in `P2CERT/out/c4a.json`.

## C5 Clock (base alone)
`Σ_{i=2}^{180} ∫ lam⁴ (dt/2) ds ≤ 8.074e-6`;  `lam ≥ 6.4e-5`;  `|c + lamT/lam| ≤ 1e-19`;  `λ~(τ_a) ≤ .0525`.   [cert, first run] 7.48675078116e-6; 6.49201898e-5; 1.65e-20; .05245894.
Consequence: 7.487e-6 e^{4e-9} < 8.075e-6 = `dtP2_q`, room x1.078.

## C6 Hand-off at τ_f (slab 180, s = 1 exactly)
Notation: g~(x) := ∫_0^x exp(i(θ~ + θ_0)) (tip at 0, θ_0 = the vertical direction of S at its tip), P = (x_c, L, α), c~_P(x) := (g~(x) - x_c)/L, B' := {P : |P - P_c|_∞ ≤ R}.
**One centre P_c** (three dyadic numbers near (1.0079e-4, .99999510, -1.1305e-4)) and **R = 1e-9**. No existence statement about a base frame P* is used.
(tip) a finite list of cells [σ_j, σ_{j+1}] covering [0,60] with affine maps x = L_0 σ + b_j and numbers δ_j, η_j, K_j: for all P in B', σ in the (slightly larger) cell: |c~_P(L_0σ+b_j) - Γ_S(σ)| ≤ δ_j; angle difference of the tangents ≤ η_j; |k_S| ≤ K_j on the window |σ'-σ| ≤ 2δ_j.
      The transfer uses δ_j' = δ_j + 1.0001 δ(x), η_j' = η_j + U_0(x), with need η_j' < 1/2, 3K_jδ_j' < 1/2. **Lemma T (cells => IsTipChart, single time) is a new Lean lemma**, see PROOF_v3 T4.
(frame) With u_P the tip-chart function of c~_P (exists and is unique in the tube by Lemma T) put
      G~_i(P) := ipRho S (wTilde S (wOf D α u_P)) f_i, i = 1,2,3 (f_1 = f1 S, f_2 = f2 S, f_3 = D.f3),
      J~(P) := matrix of the explicit integrals of χ f_i ρ times: ∂_{x_c}: -(1/L)(⟨1,ν⟩ - u'⟨1,T⟩/(1-k_S u));  ∂_L: -(1/L)(⟨c,ν⟩ - u'⟨c,T⟩/(1-k_S u)), c = c~_P at the foot point;  ∂_α: -(ψ3 + 2α h2).
      A rational 3x3 matrix A with: |A G~(P_c)|_∞ ≤ r,  sup_{P in B'} ||1 - A J~(P)||_∞ ≤ 1/4,  and for the true curve (from (pos) and the norms) |A (G - G~)(P_c)|_∞ ≤ e, sup_{B'} ||A (J - J~)||_∞ ≤ 1/4,  **r + e ≤ R/2**.
      Lean step: J is the derivative of G; P ↦ P - A G(P) maps B' into itself with factor 1/2, so there is exactly one P_1 in B' with G(P_1) = 0 for the true curve; A is invertible because ||1 - A J|| < 1.
(alpha, lam) for P in B': |α| ≤ 1.1306e-4,  0 < L ≤ 1,  λ~(τ_f) L (1+1e-8) ≤ 6.75e-5.
(Lam) for P in B': LamOf S D α u_P ≤ (2.3e-8)², and the sums over the pieces of E and E_I for the error: sqrt(LamOf) of u - u_P ≤ 2.6e-8 (budget; [float] 3.1e-11).
(ray) for P in B', x_0 ≤ x ≤ x_1: |angle(c~_P', e_ray)| ≤ .1264, y(x_0) ≤ 13.9, y(x_1) ≥ 701, x(y=700) ≤ 730.
(shells) for P in B': the energies `shellE (y ↦ slopeOf 700 h~ y - Uprof α y) j` on [14,60], [60,700], windows [yw,1.5yw]: column B of BUDGET_v2 section 4 (base part), each a certified number.
(cyl) hull sups for x in the stated ranges: cone range [145,540]: |k_0..k_3| ≤ 1.7625e-4, 1.71e-8, 2.33e-10, 3.4e-12;  far range x ≥ 255 (to 1.02 l): 1.7625e-4, 1.06e-8, 7.6e-11, 6.3e-13.
(pos) δ(x) := 1.1e-12 (∫_0^x 1/w)^{1/2}:  δ(62) ≤ 2e-9, δ(725) ≤ 1.5e-7.
(sum) for each clause of the table in PROOF_v2 9b: base number + Σ_i sup_box|∂H/∂A_i| · (error of A_i) ≤ threshold of `HandOffWith`, the sup taken over the box around the base arguments, for all P in B'.
`out/t9_h1_0_coh_tip32.json` is **not used** (it is pinned neither in manifest v42 nor v44); `ift_31.json` is not used either: (frame) replaces both.

## C7 Switch at τ_a (slab 2, s = s_a)
Data: `thbar96` (2800 sine modes, `End96Data.lean`), `e96`, `L96_lo_q`, `L96_hi_q`. For **every** (L, th) with `End96 L th`, with u(x) := (angle of th at arclength x lam~ from the tip) - θ~(x), λ := lam~(τ_a), and the reflected continuation:
`N0 ≤ 1e-14`,  `N4 ≤ 1e-8`,  **`|L/(2λ) - l~| ≤ 1e-16 l~`**,  `|θ_e - θ~_e| ≤ 1e-15`.   [cert, first run] 8.01e-15, 3.08e-10, 3.1e-17, 5.1e-19.
(1e-12 l~ was too weak: it only allows d = O(1e-12), and k*_0 d enters N0 through the zone.)

## What each Lean unit consumes
KC7: C1(1)(2)(3)(4), C3, C4(2)(3).  Level 0: C1(2)(4)(5), C2, C3, C4(1)(3)(4).  KC5/clock: C5.  closing: C1(6), C4(5), C7.  T1-T8: C6.  All numbers enter the lemmas as parameters; they are inserted only in the assembly.
