# Review of S1EX/DESIGN.md (kernel proof that S1 exists)

**Verdict: GO WITH FIXES.** I found no wrong inequality and no missing term. The gate reproduces with my own code. One specification fix is needed in `S1Facts` before
coding (F-1). One simplification is recommended for the main-risk unit U1 (F-2).
Labels: [exact] rational replay by my code; [float] 500-bit non-rigorous reference; [hand]; [read]; [est].

## Findings, ranked
**F-1 (must fix, statement). `decay : ∃ C, …` is too weak for its stated use.** The external link (`s1link.py`, cone lemma) assumes, for *all* σ ≥ 8, |p| ≤ 1.01e-3, |kp| ≤ 1e-3, q ≥ 7.9999.
DESIGN §1 says this "can also be exported from tube/decay". `tube` stops at S = 26.367, and `decay` has an unspecified C, so nothing is known quantitatively for σ > S.
Fix: export the tail bounds Lemma T already proves, with literals. For σ ≥ S (s = 3(σ/4)^{4/3}): |k| ≤ H e^{−(s−s₀)}, |m| ≤ μ₀H e^{−(s−s₀)}, |p| ≤ 4μ₀μ H e^{−(s−s₀)}, |q−σ| ≤ ϱ e^{−2(s−s₀)},
H = 1.57e-17, ϱ = 9.25e-34. So |p| ≤ 2.2e-16 for σ ≥ S. Better: also export the ansatz form (ε ∈ [ε₋,ε₊], errors α, ζs₀/s). It is an actual enclosure of S1 on [S,∞); f₃ on [S,32] and tables beyond S need it.
On [8,S] the tube gives |p| ≤ 9.852e-4, |k| ≤ 1.503e-4 (so |kp| ≤ 1.5e-7) and q(8)−8 = −5.8e-8. The hypotheses then hold with room.

**F-2 (recommended). Replace the improper-integral contraction (U1) by finite truncation plus compactness.** See §2. It removes risk (1) and the need for continuity in ε of an infinite-interval solution.
Cost: α is added to the start error (final W +9 %; sign ratio 1800 → 1670). The same `cert_mu15_8.json` polynomials work.

**F-3 (minor, certificate).** α is not stored in the certificate; `tailgate.zeta` recomputes it (α = 0.3ζ). Store α, ϱ and H as literals. `mklean.py` covers only steps and joints. The start error, T1–3, tip box, signs, slope and
turning are not yet kernel-measured (DESIGN says so).

**F-4 (minor, plan).** Gluing at σ = S is in no unit: a `HasDerivWithinAt (Icc lo S)` and an `(Ici S)` solution give a two-sided derivative at S (U5, ~20 lines). It vanishes if everything is written as one ODE solution (§2).

**F-5 (wording).** "The rows hold for whichever S `choose` returns" is right, but only *through* a hand lemma plus a program: see §4. Do not describe S1EX as closing the link.

## 1. Far field [hand, re-derived]
μ′ = 1/(12μ²), ds/dσ = μ, μ′/μ² = 1/(4s): (T) is correct in all four components.
With η: η̇ = (C+1)η + (I−D)η/(4s) − gη₀e₃. ⟨u,(I−D)u⟩ = 0 and ⟨w,(I−D)w⟩ = 0, so the diagonal is removed exactly. Off-diagonal: 1−λ² = 2−λ = −c₁ and 1−λ̄⁴ = 1+λ̄ = −c₂ (λ²=λ−1, λ³=−1), |·| = √3. The a- and z-equations agree with the design.
- Ansatz: solvability at order n+1 has coefficient −3n on the u-component (n ≥ 1), so it is uniquely solvable. The residual is only εb s^{−N−1}, b ⊥ u, |z_b| = |b|/√6. ✓
- T1: ∫s₀/(6t²) = 1/6 and ∫e^{−2} = 1/2. ✓ T2: |kernel| = e^{−3(t−s)/2}, s₀/t ≤ s₀/s, e^{−2(t−s₀)} ≤ s₀/t. ✓ T3: μ(s₀/s)^{1/2} = μ₀²/μ ≤ μ₀, gives 4μ₀H²/2. ✓ H = εY+α+2ζ uses |w_j| = 1. ✓
- All left sides increase with ε, so one ball serves all ε ≤ ε₊. Integrands are dominated by C/t² or e^{−ct}, so the integrals converge.
- Lipschitz: |δη| ≤ 3d, |δ(gη₀)| ≤ (κH+3ϱ)d e^{−2(t−s₀)}/S, L_r = 12μ₀H/κ = 0.6. ✓ The map is Lipschitz in ε, uniformly on the ball, so the fixed point is Lipschitz in ε, which is what the IVT needs. ✓
- A fixed point is C¹ by FTC and solves (T). The weight e^{2(s−s₀)} in R is harmless. ✓
My exact values: T1–3 = 0.9623, 0.9838, 0.9901; L = 0.2887, 0.0052, 0.6: the same as the gate.

## 2. Simpler tail: Lemma T′ (truncated) [hand; numbers exact]
Fix L > S. Solve (Sys) backward from σ = L with data = the N-term ansatz at L and q = L (so da = dz = r = 0 at s_L). Under T1–3 as strict inequalities, on [s₀,s_L]:
|da| ≤ α, |dz| ≤ ζs₀/s, |r| ≤ ϱe^{−2(s−s₀)}.
*Proof.* In the coupling terms replace (da,dz,r) by their clamps to these (continuous, time-dependent) radii; the field is then linear plus bounded and Lipschitz, so the solution exists on the whole interval. Going backward:
r = −∫_s^{s_L}, so |r| ≤ 2μ₀H²e^{−2(s−s₀)}. |da| ≤ ∫_{s₀}^∞ of the T1 integrand. |dz|·e^{−3s/2} is monotone up to the source, so |dz| ≤ ⅔F̂s₀/s. These are the *same* T1–3, with ordinary integrals. The clamps are therefore inactive. ∎
Difference from the design: a is normalised at L, not at s₀, so at S the errors are ≤ (α+2ζ)·sc_j instead of 2ζ·sc_j. The state at L is linear in ε and everything lives on a compact interval; continuity in ε is `dist_le_of_trajectories_ODE`, already needed in U3.
Then U5 gives, for each L, (ε_L, s_L, k_L, p_L) with m = q = 0 at the tip. These lie in a fixed compact box, so take a convergent subsequence (`IsCompact.tendsto_subseq`). On each [0,X] (Sys) is locally Lipschitz and the approximants are uniformly bounded,
so they converge to the solution from the limit data, which inherits every closed bound (tube, tail, ε ∈ [ε₋,ε₊]) for all X. That solution is global on [0,∞): no contraction, no improper integral, no ε-dependence at infinity.
Checks: truncated solutions for L = 30, 40, 55 give |da|/α = 0.02, |dz|/ζ = 0.65, |r|/ϱ = 0.98 at S [float]; the recursion with E₀+α closes and the signs hold at ratio 1672 / 1729 [recursion exact, last step arb].

Further simplifications:
- Use **μ as the independent variable**: σ = 4μ³, s = 3μ⁴, (s₀/s)^{1/4} = μ₀/μ. Then no fractional powers occur; only one cube root is needed at the end, or none if solutions are stated along σ = 4μ³.
- Avoid ℂ: with v = dη − da·u ⊥ u, C has symmetric part ½ on u^⊥, |v|² = 6|z|² and d|v|²/ds = 3|v|² + …
- Reflection and global flow: Mathlib has the "local on every (−a,a) ⇒ global" integral-curve lemma (Geometry/Manifold/IntegralCurve/UniformTime); (Sys) is autonomous and polynomial.
Size [est]: 600–1000 lines for truncation + limit, against 900–1500 for U1. Risk drops from medium to low-medium.
`BoundedContinuousFunction` + `ContractingWith` is correct and a viable fallback; the Mathlib names I looked up exist.

## 3. Finite part
**Exact lemma.** Let I = [ξ₀,ξ₀+h], P ∈ C¹(I;ℝ⁴), |P_j| ≤ P̄_j, |P′+F(P)| ≤ δ_j, u′ = −F(P+cl_R(u−P)) on I, |u_j−P_j|(ξ₀) ≤ E_j, W_j > 0, and E+hA W+hδ < W componentwise, where (AW)=(W₁, W₂/4, Q̄W₀+(K̄+R)W₃, P̄W₀+(K̄+R)W₂). Then |u−P| ≤ W on I; if also W ≤ R, then u′ = −F(u).
*Proof.* With e = u−P, c = cl(e): |e′_j| ≤ |F_j(P+c)−F_j(P)|+δ_j. The products are Qc₀+(K+c₀)c₃ and Pc₀+(K+c₀)c₂, with |c₀| ≤ R and |c_i| ≤ |e_i|. Let M = max_j sup_I|e_j|/W_j.
If M > 1: |e_j| ≤ E_j+hM(AW)_j+hδ_j ≤ M(E+hAW+hδ)_j. By compactness max_j sup|e_j|/W_j < M, a contradiction. ∎ Correct; no Gronwall.
Checked: time direction (dP/dτ = −rF, defect dP/dτ + rF(P)); the defect scalings; ×2/ν per sub-step; joints equal as integers; start rounding included in E₀; sc = (1, μ₀, 4μ₀²); the wide run adds (ε₊−ε₋)|Y|.
The induction uses E := W. P is only piecewise C¹ but continuous, and each sub-step lies in one piece. ✓

**Zero.** On the last piece σ ∈ [−2.3828,−2.1328], 1+kp ≤ −2.777 on the wide tube (−2.776 in the design), and q goes from −0.329 to +0.378. So for each ε there is one transversal zero in the interior, continuous in ε by strict monotonicity and joint continuity.
q also has other zeros at larger σ; this is harmless because only the last piece is used. The sign bound W₁+sup|m′|(|q̃|+W₃)/c is correct. Run P⁺ is transferred by uniqueness, because both solutions stay unclamped with the same start. ✓

**Fields of `Shrinker`** (q = m = 0 at the tip):
| field | check |
|---|---|
| smooth | the reflection (k,−m,p,−q)(−x) solves (Sys), glues at 0 because m = q = 0, C^∞ bootstrap; ∫k smooth ✓ |
| unit, curv = k | Γ = e^{iθ}(q+ip), Γ′ = e^{iθ} ✓ |
| sym | θ(−x) = −π−θ(x), T(−x) = −conj T(x), Γ(−x) = conj Γ(x) ✓ |
| tip_tangent | e^{−iπ/2} = −i ✓ |
| profile | k″ = p/4, p = ⟨Γ,iΓ′⟩ ✓ |
| sigmaTip, q_asymp | q(σ)−σ → 0 and σ = x+s give q(x)−x → s; sigmaTip = s ≈ −2.249 ✓ |
| rayDir, rayDir_tendsto | k integrable, so θ converges ✓ |
Nothing is missing.

## 4. Exported facts and the external rows
- TipEncl: enough (margins 5.45e-10 / 3.98e-10). TipS: enough: turning ≥ 3.43241994209 by my own sum, k₀, D, X₀ all with room. The literals of k0, p0, sig contain the gate enclosures. ✓ With S := S1 both premises go.
- **`Shrinker` alone is satisfied by the line**: confirmed (`lineShrinker`, ShrinkerSanity.lean). Premises that only bound arm quantities from above are the kind a wrong S could meet; I did not go through them all.
  TipS and TipEncl exclude the line. They do not by themselves pin S1: k₀ and D are one-sided there and only D = |p(0)| appears. No proof of uniqueness from them exists. This is not a soundness problem (S is universally quantified),
  but the link needs the two-sided k0 and the signed p0. `S1Facts` has them; keep them.
- **The link, exactly.** Rows are proved by programs for any solution in a tiny (k₀,p₀) box (radius 1.4e-103). S1 lies in that box by (i) `S1Facts` (step-1 box, decay, and the σ ≥ 8 bounds after F-1) [kernel], (ii) the cone lemma [hand; I re-derived the
  differential inequalities, they are right], (iii) the interval Newton chain in `s1link.py`/`proflink.py` [program]. After S1EX, (i) replaces the CAPD theorem; (ii) and (iii) remain.
- To close it in Lean: the cone lemma plus uniqueness (+400–800 lines [est], plausible) removes (ii) but not (iii). To remove (iii), rerun the external checker with the *kernel-proved tube + explicit tail as its only input*. No box or cone lemma is then needed.
  Its relative accuracy is only ~1e-13, so rows whose literal is within that of the certified value will come out undecided. Test this first. A finer certificate (larger μ₀ and N) is possible; its cost is not measured.

## 5. Reproduction and attempts to falsify (`scripts/indep.py`, `endpt.py`, `q8.py`; outputs `out_*.txt`)
- Own ansatz from a 3×3 linear system, own replay of all steps with own W: final W = 1.005e-19 (tight), 9.588e-14 (wide), as in the gate; all inequalities hold.
- Own nonlinear solution from σ = 55 with a 60-term ansatz [float]: ε* in the middle of [ε₋,ε₊]; k₀ = 1.539820637871968101119078, p₀ = −2.500806276619851491669624, σ_tip = −2.249077651121063614293972. This agrees with INDEP_CHECK's 1e-103 profile in all 25 digits. m at the zero of q: ±6.61e-16 with opposite signs.
- Attack: 8 corners of the start box, |deviation|/W ≤ 0.985 at every sampled point. Start error ×40 leaves the tube (39.4), so the test detects violations.
- Mutations: a joint-preserving bump of 2^−60 or 2^−80 in one coefficient raises W to 8e-8 / 8e-14, which destroys the sign test (6.6e-16); 2^−100 is absorbed, correctly. P⁺ := P⁻ gives W₁ = 1.3e-13: fails, as it should.

## 6. Units and sizes
The split is sound; U2, U3, U4, U6, U7 are realistic. Suggested: U1 → U1′ = finite-interval tail (300–500), U5′ = zero + IVT for each L (250–400), U5″ = compactness limit (200–350). U1′ and U3 share the clamped-field existence lemma, so write that first.
Freeze the certificate including α and the tail literals (F-1, F-3) before U4. Total 2.2–3.6k lines [est].

## Not checked
No Lean was compiled; the kernel timings are taken from `out/kernel_mu15_8.txt`. `mklean.py` was read, not tested. Which rows would survive a rerun from the tube. The CAPD chain's own use of S1. The interval Newton computations of `s1link.py`/`proflink.py` (not rerun).
All other premises on S one by one. §7 (f₃). Line and hour estimates are judgement only.
