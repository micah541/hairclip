# S1EX: a kernel proof that S₁ exists (design + gate)

Verdict: **GO.** The exact gate closes; the whole finite certificate was checked by the Lean kernel in under two minutes.
Labels: [cert] exact integer/rational replay (`scripts/check.py`, `scripts/tailgate.py`); [kernel] measured in Lean; [float]; [hand]; [est].
No Lean proof of the analysis exists yet. Not independently reviewed.

## 0. What the Lean definition says
`Shrinker` (Hairclip/Shrinker.lean): Γ C^∞, unit speed, Γ(−x)=conj Γ(x), Γ′(0)=−i, k″=¼⟨Γ,iΓ′⟩, q−x→sigmaTip, Γ′→rayDir.
With T=Γ′, ν=iT, p=⟨Γ,ν⟩, q=⟨Γ,T⟩, m=k′:

    k′=m,  m′=p/4,  p′=−kq,  q′=1+kp,      k(0)=k0, m(0)=0, p(0)=Re Γ(0)=−D, q(0)=0.      (Sys)

Signs agree with `prof.py` (T(0)=−i gives ν(0)=1, so p(0)=−D).
**`Shrinker` alone is inhabited by the line** (`lineShrinker`, ShrinkerSanity.lean). So `Nonempty Shrinker` is worthless; the content is existence
*together with* the enclosures. Decay k,m,p→0 is not a field; it must be exported separately.

## 1. Target
```lean
/-- the facts the rest of the project may use about S₁ -/
structure S1Facts (S : Shrinker) : Prop where
  tip    : Step3.SA.D1.TR.TipEncl S                       -- −σ_tip ∈ [2.2490776505754, 2.2490776515195]
  tipS   : Hairclip.Num.TipS S
  k0     : |S.k 0 - 1.539820637871967| ≤ 2e-13            -- literals from gate_mu15_8.txt, rounded outward
  p0     : |S.p 0 + 2.500806276619851| ≤ 2e-12            -- signed: excludes the mirror reading of D
  sig    : |S.sigmaTip + 2.249077651121065| ≤ 4e-13
  decay  : ∃ C, ∀ x, 25 ≤ x → |S.k x| ≤ C*exp (-x) ∧ |S.m x| ≤ C*exp (-x) ∧ |S.p x| ≤ C*exp (-x) ∧ |S.q x - S.sigma x| ≤ C*exp (-x)
  tube   : ∀ i < npc, ∀ τ ∈ Icc (-1:ℝ) 1, 0 ≤ cen i - r*τ - S.sigmaTip →
             |S.k (cen i - r*τ - S.sigmaTip) - evalR (Pm i).k τ| ≤ wk i ∧ (same for m, p, q)
theorem exists_S1 : ∃ S : Shrinker, S1Facts S
noncomputable def S1 : Shrinker := Classical.choose exists_S1
theorem S1_facts : S1Facts S1 := Classical.choose_spec exists_S1
```
**Why the external rows stay about this S.** Both certificate chains prove their rows for *every* solution of (Sys) that has a conical end and starts in the
step-1 box k0∈[1.539789,1.539858], D∈[2.500798,2.500813] (`INDEP_CHECK/scripts/s1link.py`, `proflink.py`: hand cone lemma + interval Newton down to the
box of radius 1.4e-103). `S1Facts.{k0,p0,decay}` puts S1 into that class; so whichever S `choose` returns, the rows hold for it. Uniqueness is then not
needed in Lean. It remains a fact inside the external link (cone lemma, [hand]). If wanted in the kernel: +400–800 lines [est], separate unit, not on the critical path.
The hand input of s1link (|p|≤1.01e-3, |kp|≤1e-3, q≥7.9999 for σ≥8), now taken from the CAPD step-1 theorem, can also be exported from `tube`/`decay` (one evaluation per piece;
the piece containing σ=8 must be cut at 8, because its l1 bound on the full piece gives 1.063e-3).
The main theorem then takes `S := S1`; premises TipEncl and TipS disappear, and Cert1–4 become statements about the constant `S1`.

## 2. Far field (Lemma T)
**Coordinates.** μ=(σ/4)^{1/3}, **s=3μ⁴** (so ds/dσ=μ), y=(k, m/μ, p/(4μ²)), r=q−σ. (Sys) becomes *constant coefficient + D/(4s)*:

    y₀˙=y₁,  y₁˙=y₂−y₁/(4s),  y₂˙=−y₀−(r/σ)y₀−y₂/(2s),  r˙=4μ y₀y₂.        (T)

C=[[0,1,0],[0,0,1],[−1,0,0]] is orthogonal: eigenvalue −1 on u=(1,−1,1), and λ=½−i√3/2, λ̄ on u^⊥.
Put y=e^{−(s−s₀)}(s₀/s)^{1/4}η, η=a·u+2Re(z·w), w=(1,λ,λ²), g=r/σ. Then ([hand]; identities confirmed at 1000 random points to 4e-16, `tailcheck.py`)

    a˙ = −Re(c₁z)/(6s) − gη₀/3,                      c₁=2λ²−λ, |c₁|=√3
    z˙ = (1+λ)z − (c̄₁a+c₂z̄)/(12 s) − λ̄²gη₀/3,       c₂=λ̄²+2λ̄⁴, |c₂|=√3,  1+λ=3/2−i√3/2.

The diagonal part of D is exactly removed by (s₀/s)^{1/4}.

**Exact ansatz.** a₀=u; (C+1)a_{n+1}=(D/4−(n+¼))a_n, D=diag(0,1,2); the u-component of a_{n+1} is fixed by solvability at the next order. All a_n∈ℚ³.
Then η_N=εΣ_{n≤N}a_n s^{−n} satisfies the linear system with the *single* residual term ε b s^{−N−1}, b=(D/4−N−¼)a_N, and b⊥u. No transcendental number enters:
at S=4μ₀³ the state is ε times a rational vector (e^{−s₀} is absorbed in ε).

**Statement.** Take μ₀=15/8 (S=26.3671875, s₀=37.079…), N=22, 0<ε≤ε₊. Let zb=|b|/√6·s₀^{−N−1}, Y=max_jΣ|a_{n,j}|s₀^{−n}, H=εY+α+2ζ. If

    (√3/6)ζ + Hϱ/(6S) ≤ α,    ⅔[ (√3/(12s₀))(α+ζ) + ε zb + Hϱ/(3S) ] ≤ ζ,    2μ₀H² ≤ ϱ                       (T1–3)

and the Lipschitz constants L_a=√3/6+(3ϱ+Hκ)/(6S), L_z=⅔(√3/(6s₀)+(3ϱ+Hκ)/(3S)), L_r=12μ₀H/κ (κ=20μ₀H) are <1, there is a solution on [s₀,∞) with
a(s₀)=εΣ(...) exactly, |z−z_N|≤ζ s₀/s, |a−a_N|≤α, |r|≤ϱe^{−2(s−s₀)}; the state at S is Lipschitz in ε.

**Proof.** Unknown X=(da, Z=(s/s₀)dz, R=e^{2(s−s₀)}r/κ) in BCF([s₀,∞), ℝ×ℂ×ℝ), sup norm.
 da(s)=∫_{s₀}^s[−Re(c₁dz)/(6t)−gη₀/3]dt;  dz(s)=−∫_s^∞e^{−(1+λ)(t−s)}[−(c̄₁da+c₂d̄z)/(12t)−ε z_b t^{−N−1}−λ̄²gη₀/3]dt;  r(s)=−∫_s^∞4μe^{−2(t−s₀)}(s₀/t)^{1/2}η₀η₂dt.
 (i) ∫_{s₀}^∞ s₀/(6t²)dt=1/6 gives the first term of T1. (ii) for t≥s, s₀/t≤s₀/s and |e^{−(1+λ)(t−s)}|=e^{−3(t−s)/2}, so a source F̂s₀/t gives |dz|≤⅔F̂s₀/s.
 (iii) μ(s)(s₀/s)^{1/2}=μ₀²/μ≤μ₀ gives T3. (iv) (t/s₀)e^{−2(t−s₀)}≤1. (v) differences: |δη|≤3d, |δr|≤κd, same integrals. So the closed ball is invariant and the map is a contraction:
`ContractingWith.exists_fixedPoint'`; ε-dependence: `dist_fixedPoint_fixedPoint_of_dist_le'`. A fixed point is C¹ (FTC) and solves (T); u(σ)=y(s(σ)) solves (Sys);
s−s₀≥μ₀(σ−S) (convexity) gives the decay. ∎

**Margins [cert].** LHS/RHS of T1–3: 0.962, 0.984, 0.990 (α,ζ,ϱ are *chosen* 1–4 % above the fixed values, so this is not thinness); L=(0.289, 0.0052, 0.6).
ζ/ε=5.6e-22. Against a 34-term reference the true |z| error is 0.63 of ζ at s₀ (checked for μ₀=7/4, N=18) [float].
Why not the step-1 lemma (S=8, no ansatz): its error is 2e-4 relative in Z₁, which cannot give TipEncl (4e-10). Why not shoot forward from the tip: two unstable directions need degree theory
or a C¹ stable-manifold map; backward there is **one** parameter.

## 3. Finite part
Integrate **backward** from S. Pieces i<115, centre c_i=S−(2i+1)/8, σ=c_i−τ/8, τ∈[−1,1]; P_i=(K,M,P,Q), degree ≤22, integer coefficients /2^150, *exactly* continuous at the joints.

**Global clamped field.** v(ξ,y)=−F(P(ξ)+cl(y−P(ξ))), cl = coordinatewise clamp to [−R,R], R=2^−10. v is continuous, bounded and globally Lipschitz in y, so one call of
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` gives a solution on the whole interval, continuous in the initial state (`dist_le_of_trajectories_ODE`). No continuation argument.

**Step lemma (no exponentials, no Gronwall).** On a sub-step of σ-length h let e=u−P, |e_j|≤E_j at its start, δ_j ≥ sup|defect_j| (σ-units), k̄,p̄,q̄ = l1 norms of K,P,Q. If W_j>0 and

    E₀+h(W₁)+hδ₀<W₀,  E₁+h W₂/4+hδ₁<W₁,  E₂+h(q̄W₀+(k̄+R)W₃)+hδ₂<W₂,  E₃+h(p̄W₀+(k̄+R)W₂)+hδ₃<W₃,

then |e_j|≤W_j on it. *Proof.* Let M=max_j sup|e_j|/W_j (compact). With c=cl(e), |c_j|≤min(|e_j|,R), and u_ku_q−KQ=Qc_k+(K+c_k)c_q. If M>1, integrating gives
|e_j|≤E_j+hM(AW)_j+hδ_j≤M(E+hAW+hδ)_j, whose maximum over the sub-step is <M W_j for each j: contradiction with the definition of M. ∎ If all W_j≤R the clamp is inactive, so u solves (Sys).
Four sub-steps per piece. The comparison matrix is optimal in the far zone (all three variables grow like the true backward rate μ): total loss, relative to the solution, 3 for exact
comparison and 18 with these sub-steps (μ₀=7/4) [float]. So no Lohner frame, no variational equation.

**The zero, by one-dimensional IVT.** Two runs: P⁻ at ε₋ and P⁺ at ε₊=ε₋(1+≈2^−49).
 (a) A "wide" recursion on P⁻ with initial error enlarged by (ε₊−ε₋)|Y| covers all ε∈[ε₋,ε₊] at once.
 (b) On the last piece 1+kp≤−c<0 (c=2.776) and q changes sign, so q(·;ε) has exactly one zero s(ε), continuous in ε.
 (c) |m(s(ε∓))−m̃(s̃)|≤W₁+sup|m′|·(|q̃(s̃)|+W₃)/c; m(s(ε₋))>0>m(s(ε₊)). IVT: ε* with m=q=0 at s*=:σ_tip.
P⁺ is compared with the *same* solution (uniqueness on the tube, `ODE_solution_unique_of_mem_Icc`).

## 4. Accuracy needed / given
| premise | needs | gate μ₀=7/4 (95 pieces, 2^−110, deg 20) [cert] | gate μ₀=15/8 (115, 2^−150, deg 22) [cert] |
|---|---|---|---|
| TipEncl | width 9.4e-10; true value 5.46e-10 / 3.98e-10 from the ends | encl. width 8.4e-11, margins 5.04e-10 / 3.56e-10 | width 6.4e-13, margins 5.45e-10 / 3.98e-10 |
| k0 ≥ 1.5398 | 2e-5 | ±1.8e-11 | ±1.3e-13 |
| D ≤ 2.5009 | 9e-5 | ±1.5e-10 | ±1.1e-12 |
| turning(X₀) ≥ 3.4321 | 3.2e-4 | ≥ 3.43241994195 | ≥ 3.43241994209 |
| X₀ ≤ 10.2491 | 2.2e-5 | ok | ok |
| signs of m at ε∓ | >1 | ratio 63 | ratio 1800 |
So one stage suffices; no coarse-then-refine. The turning value agrees with an independent integration (3.4324199421) [float]; the ledger's 3.43211 is only a cruder lower bound.

## 5. Gate
`gen.py` (untrusted) writes `out/cert*.json`; `check.py` reads only that file and replays, in Python int/Fraction, T1–3 and Lipschitz constants, the initial errors, joints, defects,
all 3×4×n step inequalities, tube ≤R, signs, tip box, TipS. **ALL CHECKS PASS** for both parameter sets (`out/gate.txt`, `out/gate_mu15_8.txt`; √3 replaced by 17321/10000 upward).
Negative tests (`neg.py`): changed coefficient, P⁺:=P⁻, bound 2 % too low, ζ/3, ε swapped: all rejected. `xcheck.py`: polynomials vs scipy, 1.1e-12 on x∈[0,9] [float].
Rerun: `cd scripts; python3 -I gen.py ../out/cert_mu15_8.json 3 150 22 4 22 50 15/8; python3 -I check.py ../out/cert_mu15_8.json`.

**Kernel cost [kernel].** `mklean.py` writes the full certificate as `List Int` and a Bool checker with the step inequalities, defects and joints. `decide +kernel`, Lean 4.33.1, one compile, "does not depend on any axioms":
| set | run P⁻ (tight+wide) | run P⁺ | joints | whole file, wall |
|---|---|---|---|---|
| μ₀=7/4 | ≤ 39 s | ≤ 21 s | small | 55 s |
| μ₀=15/8 | ≤ 79 s | ≤ 45 s | small | 105 s |
(The profiler's times overlap; wall time is the reliable number.) One piece alone: 0.20 s. About 10³ big-integer products per piece. **Not** in this measurement: T1–3, the initial error, the tip/sign/turning evaluations;
they are a few hundred rational operations, seconds [est]. Data file 0.65 MB as JSON. Scratch Lean files and their oleans were deleted.
Practical: split data into ~8 files, no `Mathlib` import in them.

## 6. Work units
Common file **U0 `S1E/Sys.lean`** (60–100 lines): `E4 := Fin 4 → ℝ`, `F u = ![u 1, u 2/4, -(u 0*u 3), 1+u 0*u 2]`, constants S, r, ε∓, Y, ζ, ϱ.

**U1 `S1E/Tail*.lean`** (900–1500; risk medium; the largest analytic unit)
```lean
theorem tail_family : ∃ U : ℝ → ℝ → E4, (∀ ε ∈ Icc em ep, ∀ σ ∈ Ici Sx, HasDerivWithinAt (U ε) (F (U ε σ)) (Ici Sx) σ) ∧
  (∀ ε ∈ Icc em ep, (∀ j : Fin 3, |U ε Sx j.castSucc - ε * Yq j| ≤ 2*zeta*sc j) ∧ |U ε Sx 3 - Sx| ≤ rh) ∧
  ContinuousOn (fun ε => U ε Sx) (Icc em ep) ∧
  ∃ C, ∀ ε ∈ Icc em ep, ∀ σ ∈ Ici Sx, (∀ j : Fin 3, |U ε σ j.castSucc| ≤ C*exp (-(σ-Sx))) ∧ |U ε σ 3 - σ| ≤ C*exp (-(σ-Sx))
```
 split: U1a ansatz identity (recursion on `List (ℚ×ℚ×ℚ)` by `decide`, telescoping sum, 150–250); U1b three integral operators into BCF, continuity + FTC (350–550); U1c ball/contraction/ε-Lipschitz (250–400); U1d change of variable s(σ)=3(σ/4)^{4/3} and decay (150–300).

**U2 `S1E/Poly.lean`, `Check.lean`** (350–550; low): `evalR`, homomorphism lemmas, `HasDerivAt`, `|evalR L τ| ≤ l1 L` on [−1,1], and soundness of the Bool checker: `run … = true → ∀ i, PieceBounds i`.

**U3 `S1E/Step.lean`** (250–400; low-medium): clamp, clamped field, `IsPicardLindelof`, step lemma, induction over pieces:
```lean
theorem tube_of_cert (P : Cert) (hP : P.ok = true) (u₀ : E4) (h₀ : ∀ j, |u₀ j - P.start j| ≤ P.E0 j) :
  ∃ u : ℝ → E4, u Sx = u₀ ∧ (∀ σ ∈ Icc P.lo Sx, HasDerivWithinAt u (F (u σ)) (Icc P.lo Sx) σ) ∧ (∀ i τ j, … |u … j - evalR (P.pc i j) τ| ≤ P.W i j)
```
 plus continuity in u₀ (jointly with σ).

**U4 `S1E/Data*.lean`** (generated; `ok = true` by `decide +kernel`; port `mklean.py`, add the start/tip/turning checks). Low.

**U5 `S1E/Zero.lean`** (250–400; low-medium): root s(ε) continuous, signs, IVT:
`theorem exists_tip : ∃ ε ∈ Icc em ep, ∃ s, tlo ≤ -s ∧ -s ≤ thi ∧ ∃ u, (∀ σ ≥ s, HasDerivWithinAt u (F (u σ)) (Ici s) σ) ∧ u s 1 = 0 ∧ u s 3 = 0 ∧ tube ∧ decay`.

**U6 `S1E/Build.lean`** (350–550; low): from such u with u s 1=u s 3=0, a `Shrinker`; needs no certificate, so it can start at once.
 Reflection (k,m,p,q)(−x)=(k,−m,p,−q)(x), one-sided derivatives glue at 0; θ(x)=−π/2+∫₀ˣk; Γ=e^{iθ}(q+ip).
**U7 `S1E/Facts.lean`** (250–450; low): `S1Facts`, turning = Σ exact integrals ± tube·length, then `hairclip_blowupS1` with S:=S1.

**Fields from the ODE.** smooth: `Lift.contDiffOn_of_ode` (repo, C^∞ bootstrap) for u, then `contDiff_infty_iff_deriv` for ∫k and the product; unit, profile, curv=k: direct from Γ′=e^{iθ}
(check: e^{iθ}(ik(q+ip)+1+kp−ikq)=e^{iθ}); sym: evenness from the reflection, θ(−x)=−π−θ(x); tip_tangent: value of exp(−iπ/2); q_asymp: decay of q−σ with sigmaTip=s;
rayDir: k integrable on (0,∞) by the exponential bound, `intervalIntegral_tendsto_integral_Ioi`, continuity of exp.

Order: U0; then **U1, U2+U4, U3, U6 in parallel**; U5 after U3; U7 last; then an adversarial review of `S1Facts` against the external scripts.
Total 2.4–4.0k hand-written lines + about 0.65 MB data; 10–25 agent-hours [est, from the rates in the project log].

**Risks.** (1) U1: improper-integral operators on BCF (measurability, continuity) – plumbing, not mathematics; the numbers have room. (2) Grid accident: with μ₀=2 the tip falls 0.0009 from a joint (−2.25) and the last-piece test fails; keep μ₀=15/8.
(3) Kernel recursion depth/memory: not seen at this size. (4) If literals are regenerated, `S1Facts` numbers and the tube used by later tables change: freeze `cert_mu15_8.json` (sha256 23d8bc07…) before U4.
(5) What is *not* gained: Cert1–4 rows remain external; the link "programs' box contains S1" still uses the cone lemma [hand] unless the uniqueness unit is added.

## 7. f3 and the S₁ tables
f3: yes for existence and smoothness (linear equation, global solution, C^∞ bootstrap), and the same step lemma encloses it, linearly and without a clamp, once the profile tube is the coefficient. Two extras: the ledger (5.2) says its data are given at σ=32,
beyond S=26.4, so on [S,32] the coefficients come from Lemma T's explicit ansatz instead of a piece; and its coefficients contain the weight (1+x²)^{2/3}, which needs either extra ODE components or certified polynomial approximations. I did not derive the f3 system here.
Tables: after `tube`, every S₁-dependent integrand is a polynomial ±1e-12 on 115 pieces, so the one-variable rows could go to the kernel by the same list arithmetic plus enclosures of weights and powers; at 0.2 s per piece and polynomial identity the time looks
affordable for many of the 225 rows [est], but the expressions are large and the reductions (sup over amplitudes, Gram forms) are separate work. S1EX is the prerequisite, not the solution.
