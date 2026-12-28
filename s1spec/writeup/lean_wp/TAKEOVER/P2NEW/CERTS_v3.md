# Certificates of the new P2 proof, version 3 (Dec 23). Replaces section 10 of PROOF_v2.md

This file is what the Lean units use. "Value" = output of the certifying programs; the statement is the "need".
Status (v3.2, Dec 24): C0, C1, C3, C4, C5, C7 certified as stated (C4(1),(4) in the form of the changes (i)-(iii) below). C6 certified against `P2T/Cert.lean`, `P2T/Norms.lean` **except one clause, `RayCert.h3` with j = 3, which is false for the certified pointwise bounds and needs the amendment in C6**. C2: P2KA, P2KL. Runs: `TAKEOVER/P2CERT/REPORT.md`.

**Changes v3.2:** one existential over `P2K.SlabData` (section 0), new C0, C6 rewritten, |k_2|_om 3.55 (level-4 total 1.8894e10 + 1.0e8 = 1.8994e10), values filled in.

**Changes of Dec 24 (v3.1), found when the Lean arithmetic of `P2/Fixed0.lean`, `P2/Slab0.lean` was evaluated with certified numbers. Unit P2L1 must know them:**
 (i) **Feedback constant K' = 10** in c = c~ + K' g (was 8.1); K stays 8. K K'/(K'-K) = 40 instead of 648. With 8.1 the zone cost does not fit. K' is a parameter of `C0`, no Lean change.
 (ii) **`Slab0.hhOf`, `Slab0.LamD` need new constants**: LamD := √w(l) (μ + 1000 d_e) and in hhOf "if m = 0 then 2" becomes "2/1000". With the present definitions level 0 fails (room about .7): the "+2" is
      multiplied by the large μ although it belongs to d_e only. The proof is the same (2 ks d ≤ (2 ks/κm)(μ + d_e), and 2 d_e = (2/1000)(1000 d_e)); `LamNum.δ` gets (1000 d_e)².
 (iii) **`Fixed0.Arith0`: t2 = s2 + sm kw + d1 s1 is too coarse.** sm = sup |S| over [0, 1.9 l] is 5.4e-12 because of the zone, and sm·kw >> 1.2e-14. Needed: |∫ w Z² u k S| ≤ f N0 with a field f (certified f = 2.51e-15,
      from S_core·|k|_w + S_zone·(zone part of |k|_w)); then t2 = s2 + f + d1 s1.
 (iv) Y0 ≤ 1.0302e-24 (1.0301e-24 misses the term 1e-41).

## 0. Objects

S := `S1Ex.S1`, D := `Main.DF3` (slow data with the f3 of `F3Ex`). **No free S, D anywhere**: for arbitrary S, D the target is false. The target is `Cert4Split.Cert4P2 S1Ex.S1 Main.DF3`.

**The base: one family `D : ℕ → P2K.SlabData`** (`P2K/Base.lean`), bound **once** for all certificates (`P2KL/BASE_LINK.md`):

    def BaseCert : Prop := ∃ D : ℕ → P2K.SlabData, C0 D ∧ P2K.CoerCert (fun i => (D i).k) (fun i => (D i).c) (fun i s => 19/10 * (D i).l s) ∧ C1 D ∧ C3 D ∧ C4 D ∧ C5 D ∧ C6 D ∧ C7 D

No certificate has an existential of its own for the base. Witness: midpoints of the stored balls, time nodes of `t6/base.py`; one page: `TAKEOVER/P2CERT/BASE.md`. All programs of P2CERT read it with `t6/base.py`, one of the two readers of `P2KL/scripts/same_base.py` (run again Dec 24: ok).
Slab i = 2..180, slab coordinate s in [-1,1] (slab 2: s in [s_a,1], s_a = 982986695892350/2^50). Abbreviations used below, all defined from D:

    th i s j x := (D i).th s j x        k i s j x := (D i).k s j x = th i s (j+1) x      l i s := (D i).l s     lam i s := (D i).lam s     c i s := (D i).c s     the i s := (D i).the s
    dt : ℝ := 5404319552844595 / 2^55                                -- the double 0.15; dτ = (dt/2) ds
    thT i s j x := deriv (fun r => th i r j x) s / (dt/2)            -- ∂_τ at fixed x;   lT, lamT, theT in the same way
    Q i s x := P2.Qf (k i s) x                D_ i s := lT i s - c i s * l i s + Q i s (l i s)
    rho i s x := thT i s 0 x - P2.angRHS (th i s) (c i s) x         -- = ∂_τθ~ + θ~'''' + c x θ~' + κ~² κ~' - κ~ Q

Normalisation: `SlabData.th` is 0 at the tip; in C6 (`P2T.Base.ft 0`) the angle is th 0 - π/2.
Structure facts: at one time all are the theorem `SlabData.fixed` (needs only `Mesh`, C0). The time derivatives (existence, joint continuity, parity of thT) are **owed in Lean** (unit T of BASE_LINK.md); they are not numeric certificates.
tau_a is s = s_a in slab 2, tau_f is s = 1 in slab 180; 178 joints i = 2..179, compared in C1(6).

**Weights** (exist in Lean: `P2K.rW, phW, ph1W`, w = rW²). sg x := 1 + x²/64, W := w sg⁴. Cut-off: Z(x/l), Z = 1 - (10z³-15z⁴+6z⁵), z = clamp((x/l - 1.02)/0.88), om := W Z⁸.
Norms: |f|_w² = ∫_0^{1.9 l} w f², |f|_om² = ∫_0^{1.9 l} om f².
"For all τ, x" below: all i in 2..180, all s of the slab, all x in the **closed** interval [0, 1.9 l] unless another range is given.

## C0 Mesh [cert]
For i = 2..180 and all s in [-1,1]: `SlabData.Mesh (D i) s` (first knot 0, all steps > 0; smallest step .2608), and `(D i).l s ≤ 20/19 * (D i).l s'` for all s, s' in [-1,1] (largest ratio 1.03851, slab 5), hence one X_i with 1.9 l ≤ X_i ≤ 2 l.

## C1 BaseNum
(1) `|k_j| sg^{(j+1)/2} ≤ Kc j`, j = 0..4, **Kc = 5.61, 10.4, 31.6, 392, 2770**.  `|(k²)^{(i)}| sg^{(i+2)/2} ≤ KKc i`, i = 0..3, **KKc = 31.5, 71.3, 262, 4340**,
    (k²)' = 2kk', (k²)'' = 2k'²+2kk'', (k²)''' = 6k'k''+2kk'''. The bounds are certified box by box up to and including the closed end x = 1.9 l (v2 had missed it); for |k'|, |k''| the maximum is inside (x = 1.81-1.86 l). Largest values at box centres (lower bounds of the sups, not certified maxima): 5.6018, 10.3026, 31.5637, 387.70, 2753.4; 31.380, 71.142, 260.56, 4287.5 (slabs 2, 3).
(2) weights only, for every l ≥ 444, all x ≤ 1.9 l:
    |(ln(w sg^{a-2} Z^{2a-4}))'| sg^{1/2} Z ≤ .94, 1.5, 2.2 (a = 3,4,5);   |(ln(w sg^a Z^{2+3a/2}))'| sg^{1/2} Z^{3/4} ≤ **1.81, 2.47, 3.2** (a = 1,2,3);
    |om'/om| sg^{1/2} Z ≤ 2.9;  |om''/om| sg Z² ≤ 7.3;  w''/(2w) ≤ .27. (Multiply out the denominators; at Z = 0 the products are read as their polynomial continuations.)
(3) -(7/2)c + (7/2)k_1² + (1/2)(c x - Q x) W'/W ≤ -9/50 + (.45) sg^{-2}.
(4) ∫k_1²/w ≤ 62²;  |x k|_w ≤ 1.9;  |k|_w ≤ 1.75;  |k_2|_om ≤ **3.55** (largest 3.5310 at slab 174 [cert]);  |x k_4 + 4 k_3|_om ≤ 2.5;  1/(w sg²) ≤ 141.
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
Largest [cert] values 4.575e-14, 1.224e-14, 2.584e-8 (slabs 2, 3).

## C4 ClosureNum (numbers and base products, no solution u)
(1) zone polynomial, see C1(4).  (2) level-4 form, exact rationals with C1 numbers, r = 12, 17, 37: M2'² constant 5.967e9 with D²-share 3/4; total **1.8894e10 + 1.0e8 ≤ 2e10** [exact, P2CERT/scripts/lvl4_exact.py].
(3) nonlinear sources: with U_a(x) the cell-Sobolev majorant of |u^{(a)}(x)| computed from the chain (bootstrap N0 = 2e-12, N4 = 3e-6) and **products taken cell by cell** (sup over each cell of |k_j| U_a weight, not products of global sups):
    group 1 (multiplies (om v)'') ≤ 1e-10;  group 3 (multiplies om v) ≤ 1e-9;  coefficients of v² and of **M5·N4** (not M5·M4) ≤ 1e-3;  eps0 ≤ 1e-4;  need of the bracket ≤ 1e-4;  |∫ w Z² u k S| ≤ 3.4e-15 N0.
(4) for all A, B ≥ 0: 4.6e-14 (AB+.27A²)^{1/2} + (1.25e-14+3.4e-15+2.3e-16) A - .016 A² - .0145 B² + 1e-28 ≤ 4.12e-26.
(5) with a = .08, β = .05: Y0 := 1e-28 + 4.12e-26/.04 + 1e-41 ≤ 1.0302e-24 (N0 ≤ 1.015e-12);  1e-16 + 4e10 Y0/.05 + (4e10 Y0 + 2 Phi4)/.08 + 1e-18 ≤ (1.2e-6)²,  Phi4 = 4.4 (2.7e-8)² + 1e-17 ≤ 3.3e-15. Certified: N0 ≤ 1.01494e-12, N4 ≤ 1.1915e-6.
    These are `hY0`, `nY`, `nZ` of `P2.closing` (with By = (2e-12)², Bz = (3e-6)²).

    Values: (3) [cert] group 1 1.98e-11, group 3 3.39e-11, v² 4.63e-6, M5 N4 1.12e-7, bracket 2.74e-5, f = 2.506e-15; chain |u^(j)|_om ≤ 7.71e-11, 2.83e-9, 9.68e-8 (j = 1,2,3). The chain used there is
    n3 ≤ max(N4/r, (r+s3)(r+s2+s3)(r+s1+s2+s3) N0), n2 ≤ max(n3/r', (r'+s2)(r'+s1+s2) N0), n1 ≤ max(n2/r'', (r''+s1) N0) for any r, r', r'' > 0, s_a = 1.81, 2.47, 3.2.
    (4) is replaced by the fields of `Arith0` slab by slab: certified numbers and rational Young parameters are in `P2CERT/out/c4a.json`.

## C5 Clock (base alone)
`Σ_{i=2}^{180} ∫ lam⁴ (dt/2) ds ≤ 8.074e-6`;  `lam ≥ 6.4e-5`;  `|c + lamT/lam| ≤ 1e-19`;  `λ~(τ_a) ≤ .0525`.   [cert] 7.48675078116e-6; 6.49201898e-5; 1.65e-20; .05245894.
Consequence: 7.487e-6 e^{4e-9} < 8.075e-6 = `dtP2_q`, room x1.078.

## C6 Hand-off at τ_f (slab 180, s = 1 exactly)
**The statement is the Lean text** `P2T/Cert.lean` (`TipCert`, `RayCert`, `CylCert`) and `P2T/Norms.lean` (`NormCert`, and `lmax * (q₀ 1 + R) ≤ 6.75e-5`), i.e. the body of `HandOffCert`, with S = `S1Ex.S1`, slow data of `Main.DF3`, and

    b.ft 0 x := (D 180).th 1 0 x - π/2,   b.ft j x := (D 180).th 1 j x (j ≥ 1),   b.gt x := ∫_0^x exp(i b.ft 0),   b.XB := 377000   (≤ 1.02 l~, l~(1) = 369990.405)
    W a := w sg^a (a ≤ 4; Z = 1 on [0, XB]),   n := (1.1e-12, 4.14564e-11, 1.48725e-9, 4.96702e-8, 1.5e-6),   lmax := 6.49201905343e-5,   Xm := 370100
    b.dg x := step function ≥ n 0 (∫_0^x 1/w)^{1/2},   b.U j := step function from the cell Sobolev inequality (`P2CERT/scripts/c6err.py`)

Frame: q = (x_c, L, α), z = (g - x_c)/L **with the tip of g at 0** (older texts put the tip at -2.500806...). R = 2^-32, q₀ = (2.50090698698672, .999995102838341, -1.12961469035e-4), exact integers times 2^-80 in the output.
No base frame P*, no chart of the base, no old output file (`t9_h1_0_coh_tip32.json`, `ift_31.json`, `win_arb_v32_31.json`, `jets_180.npz` are not used).

| clause | certified | need | room |
|---|---|---|---|
| FrameNum.contr | 3.48e-6 | 1/2 | 1e5 |
| FrameNum.start | 1.274e-11 | R/2 = 1.164e-10 | 9.1 |
| TipCert.η_le | .4114 | .9 | 2.2 |
| TipCert.ku, du | .0160, .4362 | .5, 1 | 31, 2.3 |
| TipCert.lam | 6.91e-18 (sqrt 2.63e-9) | 2.5e-15 (5e-8) | 361 |
| TipCert.alpha | 1.12962e-4 | 1.5e-4 | 1.33 (a property of the base) |
| lmax (q₀ 1 + R) | 6.49199e-5 | 6.75e-5 | 1.040 (a property of the base) |
| RayCert.h2 | 7.26e-11, 3.18e-10, 8.19e-9 | 1e-8, 1e-6, 1e-3 | 137, 3.1e3, 1.2e5 |
| RayCert.h2f | 1.023e-7, 3.31e-7, 1.157e-6 | 1e-6, 5e-6, 1e-5 | 9.8, 15, 8.6 |
| RayCert.h3, j = 0,1,2 | 1.346e-8, 4.88e-8, 2.153e-7 | 2e-7, 1e-5, 1e-5 | 14.9, 205, 46 |
| RayCert.h3, j = 3, **as in Cert.lean** | 3.03e-4 | 1e-5 | **.033: FAILS** |
| h3, j = 3, **amended (below)** | 4.08e-6 | 1e-5 | 2.45 |
| CylCert.nK4 | .01921 | .06 | 3.1 |
| cone: s0, m2, n3², M, M5 | .02553, .0085, 2.28e-8, .0256, 2.12e-4 | .08, .03, 1.6e-5, .12, .0144 | 3.1, 3.5, 700, 4.7, 68 |
| far: s0, m2, n3², M, M5 | .0385, .01923, 1.94e-7, .0385, 3.01e-3 | .08, .04, 1.6e-5, .15, .0225 | 2.08, 2.08, 82, 3.9, 7.5 |

**Amendment of `RayCert` needed (unit P2T).** Clause bM bounds a₃ = θ''' pointwise. The only bound available from n is sup|u'''| ~ (2 n₃ n₄)^{1/2}; at y = 380 it gives a change .103 in rayZ 3, about 6 times too much. No choice of M repairs this; n₄ would have to be about 8 times smaller [est].
rayZ 3 is linear in a₃ with factor y³ q⁵ L³ (q = 1/cos). Replace, for j = 3 only:

    bM3 : (as bM with j = 3, but only for tuples with a 3 = b.ft 3 x)   … ≤ M 3 s
    c3  : ∀ yw ∈ Icc yWin0 yWin1, ∃ C ≥ 0, (∀ x ∈ Icc X0 X1, ∀ q ∈ closedBall q₀ R, ∀ g a, Adm b x g a → y := S.rayY (zF q g) ∈ Icc yw (3/2*yw) → 28 * y^4 * (cos (a 0 - β))⁻¹^10 * (q 1)^5 ≤ C^2 * W 3 x)
            ∧ (√(∫ s in log yw..log (3/2*yw), M 3 s) + C * n 3)^2 ≤ H3thr 3

Proof of the use: Minkowski on the window, ds = cos(φ₀ - β)/(L y) dx, and ∫ W₃ (φ₃ - ft₃)² ≤ n₃² (`Near` must then also carry this norm, a hypothesis `near_of_norms` already has). Certified: √∫M₃ ≤ 8.84e-4, C n₃ ≤ 1.137e-3.

## C7 Switch at τ_a (slab 2, s = s_a)
Data: `thbar96` (2800 sine modes, `End96Data.lean`), `e96`, `L96_lo_q`, `L96_hi_q`. For **every** (L, th) with `End96 L th`, with u(x) := (angle of th at arclength x lam~ from the tip) - θ~(x), λ := lam~(τ_a), and the reflected continuation:
`N0 ≤ 1e-14`,  `N4 ≤ 1e-8`,  **`|L/(2λ) - l~| ≤ 1e-16 l~`**,  `|θ_e - θ~_e| ≤ 1e-15`.   [cert] 8.01e-15, 3.08e-10, 3.1e-17, 5.1e-19.
(1e-12 l~ was too weak: it only allows d = O(1e-12), and k*_0 d enters N0 through the zone.)

## What each Lean unit consumes
KC7: C1(1)(2)(3)(4), C3, C4(2)(3).  Level 0: C1(2)(4)(5), C2, C3, C4(1)(3)(4).  KC5/clock: C5.  closing: C1(6), C4(5), C7.  T1-T8: C6.  All numbers enter the lemmas as parameters; they are inserted only in the assembly.
