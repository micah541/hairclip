# SCOPE2: formalizing much more of the hair-clip blow-up proof in Lean 4 / Mathlib

Date: 2026-11-24. Scoping only. Nothing was built or compiled; no file outside `writeup/lean_scope2/` was written.

Labels: **[read]** = read in the cited file today; **[hand]** = my own reasoning in this note, not machine-checked; **[GUESS]** = estimate or Lean/Mathlib claim not verified by compilation. All line and hour figures are [GUESS], calibrated in §0.3; uncertainty is about ×2 either way for anything above 10k lines.

Short path names: `v44/` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`; `Curve/` = `CWFlow/Curve/` at commit 3130aef.

---

## 0. Verdict and calibration

### 0.1 Verdict

- A Lean theorem of the form **"certified numerical hypotheses ⇒ the hair-clip flow blows up in finite time at one point, at the S1 rate"** is feasible. Its honest size is **80–160k new Lean lines for step 3's analysis alone**, 130–260k if the analytic theorems of steps 1 and 4 are included. CWFlow today is 53k lines [read: `wc`], so this is 1.5–5 CWFlow's.
- **The numerics cannot all go into the kernel.** Step 4 (6.2 CPU-hours of arb for P1 alone, 2,800 Fourier modes, `step4_proof_v3.tex:268-279`) and the S1 profile (51,246 CAPD boxes, `v44/main_v3_v44.tex:207`) stay certificates. Under the repo rules (no `native_decide`) only the closed rational inequalities and, after a redesign, the verifier's cell inequalities are realistic kernel checks (§1.4).
- So the result is, and should be presented as, **a Lean theorem with an explicit hypothesis structure, plus certificates (kits) that the hypotheses hold**. That is the standard form for computer-assisted analysis.
- The work decomposes cleanly: a **spine** (continuation and conclusion; small, uses the existing Lean blow-up criterion), **self-contained PDE lemmas with explicit rational constants** (Lemma O, (P3′); medium), and the **S1-chart energy analysis** (verifier inequalities, Lemma S(A), Lemma U, flux; very large, and the part where Lean adds the most assurance, because it is the part where audits already found errors).
- **Recommended first milestone: M1 "trapped ⇒ blows up at one point"** (§3), 1.5–3k lines, 30–60 agent-hours, low risk. It is the last step of the paper as a compiled theorem that *calls* `cdf_exists_maximal`.

### 0.2 What was read

`CLAUDE.md`; `lean_bridge/SCOPE.md`; `Curve/` file list, sizes and theorem names; `v44/step3_v44_main.tex` (theorem l.40–53, verifier §, open list l.100–109); `v44/bootstrap_v44.tex` (all); `v44/continuation_v44.tex` l.57–125; `v44/ei_lemma_v4c_v44.tex` l.86–135; `v44/main_v3_v44.tex` l.120–225; theorem lists of all `v44/*.tex`; `step3_proof_v32.tex` l.117–135; `step3_linear_certificate.tex` (headings); `lemmaO/lemmaO.tex` l.14–60, `lemmaO_v32.tex` l.18–40; `step4_proof_v3.tex` l.94–111, 245–281 and headings; `step2_proof.tex` l.40–60; `s1_cap/README`; `author_items/AUTHOR_ITEMS.md`; `step3nl_v4c/verifier/bb.py` l.1–40 and the production rate table. Not read: `lemmaU.tex` (original), `EI_SPEC.md`, `lemmaS.tex` body, step-4 P2 proof body, Lemma R body. Estimates for those rest on length and on their theorem lists.

### 0.3 Calibration [read + GUESS]

- The L² bridge: about 1.5 pages of [hand] 1D calculus (`lean_bridge/SCOPE.md` §2.2) became 3,042 Lean lines in 16 files (2,314 new plus the N1 port), scoped at 1,900–2,900 lines and 30–50 agent-hours. So **about 1,500 Lean lines per dense page of 1D energy calculus, and 60–100 lines per agent-hour** including debugging and build queueing.
- Mathematical volume of step 3: v44 is 4,232 tex lines [read: `wc`], assembled 56 pp, and it leans on closed texts (`step3_proof_v32.tex` 406 lines, `lemmaS.tex` 368, `lemmaO*.tex` about 560, `lemmaU.tex`, `EI_SPEC.md`, `TAIL_LEMMA.tex`, linear certificate 255). I take 70–110 pages of actual proof, much of it terse ("as in v3.2", "\tHd").
- That gives 100–165k lines; the range 80–160k below allows for shared tooling.

---

## 1. The target theorem and the numerical interface

### 1.1 Shape

Three theorems, not one. The split follows where the numerics enter.

```lean
namespace Hairclip
open CWFlow CWFlow.Curve

/-- Step-1 output, as data + properties. Fields are what steps 3 uses, nothing more. -/
structure Shrinker where
  Γ : ℝ → ℂ                       -- arclength parametrisation, tip at σ = 0
  k : ℝ → ℝ
  smooth  : ContDiff ℝ ∞ Γ
  unit    : ∀ σ, ‖deriv Γ σ‖ = 1
  curv_eq : ∀ σ, k σ = curv Γ σ
  profile : ∀ σ, deriv (deriv k) σ = (1/4) * ⟪Γ σ, Complex.I * deriv Γ σ⟫_ℝ   -- k'' = ¼⟨Γ,ν⟩
  sym     : ∀ σ, Γ (-σ) = conj (Γ σ)
  -- enclosures used downstream: k(0), D, cone angle, turning ≥ 3.4321 on the half branch, …

/-- (N-S) certified constants of step 3: sup / integral bounds of explicit coefficient
    functions of the profile, the coercivity statements, the cell inequalities. -/
structure Step3Numerics (S : Shrinker) : Prop where
  coercive : ∀ v, EvenSmoothDecay v → Orth S v →
      ⟪L S v, v⟫_ρ + (1/9) * ‖v''‖_ρ ^ 2 ≤ -(1/32) * ‖v‖_ρ ^ 2      -- step3_proof_v32.tex:123-133
  garding  : …                                                       -- μ₁, μ₂ of ei_lemma (i)
  cF0      : ∀ x ∈ Icc (10.25:ℝ) 34.25, |coef₀ S x| * Real.sqrt (W x / ρ x) ≤ (… : ℚ)
  …                                                                  -- ≈ 350–450 fields, §1.2
  cells    : ∀ c ∈ marchCells, ∀ z ∈ shapeBox c, tot c z ≤ rate c * Ly z   -- 10 cells + tail
  closing  : K1 ∧ … ∧ K6 ∧ C0 ∧ … ∧ C7                               -- closed rational inequalities

/-- (N-H) hand-off at t₁: (H1)–(H6), (H2f), (GS) of step3_v44_main.tex:40-53,
    stated about the Lean flow Φ at time t₁. -/
structure HandOff (S : Shrinker) (Φ : ℝ → Circle → ℂ) (t₁ : ℝ) : Prop where …

/-- THEOREM A (step 3 + conclusion). No reference to the clip. -/
theorem blowup_of_handoff (S : Shrinker) (hN : Step3Numerics S)
    {F₀ : Circle → ℂ} (hF₀ : IsLagImmersion E1 Jc F₀)
    {Tmax : ℝ≥0∞} {Φ : ℝ → Circle → ℂ} (hΦ : IsMaximalCDF F₀ Tmax Φ)   -- conclusion of cdf_exists_maximal
    {t₁ : ℝ} (ht₁ : ENNReal.ofReal t₁ < Tmax) (hH : HandOff S Φ t₁) :
    ∃ T : ℝ, Tmax = ENNReal.ofReal T ∧ t₁ < T ∧ T - t₁ ≤ lam₁ hH ^ 4 / (1 - 4 * abar) ∧
      (∃ c > 0, ∀ t ∈ Ico t₁ T, c * (T - t) ^ (-(1/4 : ℝ)) ≤ ⨆ θ, |curv (lift (Φ t)) θ|) ∧
      ∃ pstar : ℂ, pstar.im = 0 ∧ ∀ r > 0, ∃ C, ∀ t ∈ Ico t₁ T, ∀ θ,
        r ≤ ‖lift (Φ t) θ - pstar‖ → |curv (lift (Φ t)) θ| ≤ C

/-- THEOREM B (the clip). Γ0 as an explicit Lean definition (3762 rational sine coefficients
    + b₂ as the unique zero in a stated interval), or abstractly: any F₀ with the hand-off. -/
theorem hairclip_blowup (S : Shrinker) (hN : Step3Numerics S)
    (hH : ∃ t₁, HandOff S (cdfFlow Γ0) t₁) : BlowsUpAtOnePoint (cdfFlow Γ0)

/-- THEOREM C (optional, step 1). -/
theorem exists_shrinker (hODE : S1Enclosures) : ∃ S : Shrinker, Step1Enclosures S
```

Notes.

- `Step3Numerics S` is quantified over the certified set of shrinkers, as the paper is (`v44/main_v3_v44.tex:186-188`: "S₁ for any element of 𝒮").
- Smooth convergence away from p⋆ (Main Theorem (v)) is a separate conclusion; it needs (P3′) (§2, item 3.12).
- The paper's statement "singular set = one point" is exactly the last clause plus the curvature lower bound. `AUTHOR_ITEMS.md` §3 recommends this form and warns against the "single parameter value" claim [read].
- Theorem A alone is the scientifically reusable statement: a *stability/trapping theorem for S1 with explicit basin data*.

### 1.2 The interface: how many facts, of what form

Four kinds of hypothesis. Only the first is a "finite list of rational inequalities" as it stands.

| Kind | Form | Count | Certified today by | Kernel-checkable? |
|---|---|---|---|---|
| (a) closed arithmetic | inequalities between rational numbers and elementary functions of them: closure conditions (K1)–(K6), (C0)–(C7), box ratios, margins, Lemma O's `t*` | 80–150 | python-flint arb, kit `check.py` (78–80 checks step 3) [read: `kit3v5_run_win1/RUN_NOTES.md`] | **Yes**, `norm_num`, seconds to minutes |
| (b) cell inequalities | `∀ z ∈ box ⊂ ℝ⁵, tot(z) ≤ rate·Ly`: a polynomial with about 300 monomials, coefficients from (c) | 10 march cells, 1 tail certificate, 20 box assertions [read: rate table `steps` = 10, `box_hypotheses.n_checks`] | interval branch and bound, `bb.py`, 372 s numpy [read] | **Only after redesign** (§1.4) |
| (c) profile constants | `∀ x ∈ [a,b], \|F(S-jet(x), x)\| ≤ c`, or `∫ F ≤ c`, F explicit in the profile ODE state and the weights; also `∀ v, …` coercivity/Gårding statements (3–5) | 350–450: 133 rows of `ei_constants_v44.json`, 126 macros of `numbers_A_v44.json`, 352 ledger entries overall [read]; plus E0/E2, Lyapunov, Lemma U, zone III | arb on the CAPD/arb profile enclosures; Morse count + Gram matrix for coercivity (`step3_linear_certificate.tex:75-119`) | **No** in practice (needs the profile in the kernel) |
| (d) trajectory facts | statements about the solution from Γ0 at t₁: (H1)–(H6), (H2f), (GS); three of them are families over a continuous parameter (windows `y_w ∈ [50, 253.125]`, cone centres `[300,380]λ₁`, far centres `≥ 490λ₁`) | about 25 scalar bounds + 3 families + graph and symmetry | step-4 chain, 29-stage manifest, 992 pins, kit 159 checks [read: CLAUDE.md] | **Never** |

Two consequences.

1. Kinds (c) and (d) are not inequalities on rational data. They are inequalities about **solutions of differential equations** (the profile ODE; the PDE). They enter Lean as hypotheses about Lean-defined objects (`S.k`, `Φ t₁`). The paper must say, for each field, which script and which pinned file certifies it. That table (field ↔ file ↔ key) is a deliverable of milestone M0 and largely exists already in `v44/bootstrap_v44.tex:52-63` and the ledger.
2. The link "the arb computation is about the same object as the Lean hypothesis" is itself a proof. For (d) it is C-1 (`v44/C1_identification_v44.tex:159`) and the Galerkin-limit lemma (`step4_proof_v3.tex:263-266`), which stay [hand] unless step 4's analytic theorems are formalized (§2, step 4). This is the one place where a gap between certificate and kernel cannot be closed by hypotheses alone, and the write-up should say so in one sentence.

### 1.3 Stating hypotheses so that they are checkable and not vacuous

- Every field of `Step3Numerics` and `HandOff` should be a statement the Python side can be read against line by line: same variable, same interval, same direction of rounding. The history (B0 variable mismatch, G0 audit, E0/E2 audits; CLAUDE.md) shows this is where errors occur.
- Risk of an inconsistent hypothesis set (then Theorem A is vacuous): mitigated by Theorem C, or cheaply by a non-vacuity remark: the fields are satisfied up to the certified error by the numerical profile. A Lean proof of consistency is Theorem C plus kind (c) in the kernel, i.e. not planned.
- `HandOff` must use only objects defined from `Φ t₁` (the curve), not from step-4 internals (Fourier boxes, the base trajectory).

### 1.4 Kernel cost, concretely [GUESS unless marked]

Allowed tools: `norm_num`, `decide`, `decide +kernel` / `rfl` on a `Bool`-valued checker over `ℤ`-dyadics (kernel `Nat` arithmetic is GMP-backed; no new axiom). Not allowed: `native_decide`.

Assumed kernel throughput for a hand-written dyadic interval type: 10⁴–10⁵ interval operations per second. This number must be measured before any commitment (kill point K-N).

| Item | Work | Kernel time | Verdict |
|---|---|---|---|
| (a) closed arithmetic, ~150 facts | `norm_num` with rational bounds for `exp`, `log`, roots | minutes | do it |
| Lemma O constants and `t*` (`lemmaO.tex:29-35`, `lemmaO_v32.tex:18-37`) | rational formulas in M, K, X, w | seconds | do it |
| (b) cells, as branch and bound | unknown leaf count; 372 s of vectorised float intervals suggests 10⁹–10¹¹ interval operations | 3 h – months | not as is |
| (b) cells, redesigned | `tot` is a quadratic form in (A, B, V0, V2, D4, V4) plus small cubic terms; certify each cell by a rational LDLᵀ / SOS certificate and bound the cubic part by the box | seconds per cell | plausible; needs a float experiment and changes the verifier (new tag) |
| (c) profile enclosure | Taylor-model integration of the 5-dim polynomial ODE, 8k (supplement) to 51k (tight) steps, about 10⁵ dyadic operations per step | 3 h – 6 days | showcase only (Theorem C) |
| (c) 400 constants on the profile | weights `exp(−¼(1+x²)^{2/3})`, cutoffs, eigenfunctions ψ̂₃, ĥ₂ (further ODE solutions), 10³–10⁴ cells each | days – weeks | no |
| (c) coercivity (Morse count, Gram matrix) | needs oscillation / Morse index theory in Lean and validated ODE | – | no |
| (d) step 4 | 2,800 modes × degree-24 Chebyshev × 96 + 181 slabs | years | never |

For comparison: Immler's verified ODE solver for the Lorenz attractor (Isabelle/HOL) ran its computation as generated code outside the kernel, the analogue of `native_decide` [from memory]. Doing less than that inside the kernel is normal, not a weakness.

---

## 2. Per step: what must be formalized

Columns: content; Mathlib (have / missing); CWFlow; Lean lines; agent-hours; risk.

General Mathlib position [read: directory listing of the pinned Mathlib v4.33.1 under `MM/.lake/packages`]:
- **Have:** interval integrals, integration by parts, differentiation under the integral, mean value theorems, Taylor, Grönwall (`Analysis/ODE/Gronwall.lean`, `DiscreteGronwall.lean`), Picard–Lindelöf, implicit and inverse function theorems including a `ContDiff` version, Fourier series on `AddCircle`, Rayleigh quotients, Cauchy integral, the Gagliardo–Nirenberg–Sobolev inequality on ℝⁿ for compactly supported functions, a Bessel-type Sobolev file on ℝⁿ.
- **Missing:** Sobolev spaces on an interval with traces; weighted L² spaces on a half-line with decay classes; unbounded self-adjoint operators with compact resolvent; Sturm oscillation / Morse index; argument principle and winding numbers (Evans function); Galerkin schemes and compactness for parabolic PDE; validated numerics (interval or Taylor-model arithmetic, ODE enclosures).
- **Design consequence:** as in `Curve/`, work with smooth functions and explicit interval integrals only; no function spaces. The flow is C^∞, so every energy is an integral of a smooth function. Coercivity enters as a hypothesis over smooth functions.

### Step 1: S1 exists (Theorem C; optional)

| Item | Content | Missing | Lines | Hours | Risk |
|---|---|---|---|---|---|
| 1.1 | Profile ODE, reversing symmetry, shrinker ⇔ `k'' = ¼⟨Γ,ν⟩` ⇒ self-similar CDF solution (`v44/main_v3_v44.tex:170-175`) | nothing | 1–2k | 20–40 | low |
| 1.2 | Conical end: Lyapunov–Perron contraction on [8,∞) (`s1_cap/tail.py`, Prop. 2) | weighted sup-norm contraction on a half-line: build | 3–6k | 60–120 | medium: hand estimates were only reviewed once |
| 1.3 | Shooting: sign change of M(ε) ⇒ zero; geometry (one double point, angles) | IVT is there | 1.5–3k | 30–60 | low |
| 1.4 | Validated integration σ: 8 → tip (CAPD, 7,961 boxes; tight 51,246) | everything | 8–15k library + days of kernel time | 150–300 | **high**: kernel throughput, wrapping control with rational arithmetic |

Without 1.4, Theorem C reads "if the flow map of the profile ODE satisfies these enclosures, S1 exists", which is thin. Recommendation: **leave step 1 as certified numerics**; take `Shrinker` as a structure. Revisit 1.4 only as a separate showcase.

### Step 2: linear stability

Not needed for the main theorem: `paper_v1/U2_TRACE.md` found that step 3 does not use step 2 [read: CLAUDE.md]. Its proof is Evans functions and winding numbers (`step2_proof.tex:124-131`), which need the argument principle (missing in Mathlib). **Leave out entirely.** 0 lines.

### Step 3: nonlinear trapping (Theorem A)

Foundations first, then lemma by lemma, in dependency order (`v44/bootstrap_v44.tex:66-83` is the order table).

| # | Item (source) | What must be formalized | Lines | Hours | Risk |
|---|---|---|---|---|---|
| 3.0 | **Statement layer** (`v44/step3_v44_main.tex:29-53`, `bootstrap_v44.tex:33-45`) | frame `γ = p + λΓ`, `dτ = λ⁻⁴dt`; normal-graph chart over S1 and over the ray; `w`, `f`, `v = f − U₁`; weights, cutoffs, energies `E, E_I, Λ, E^A_j, 𝔈^ρ_j`; `HandOff`; `BS`; the three theorem statements | 2–4k | 50–100 | medium: fidelity. Wrong definitions make everything after worthless |
| 3.1 | **1D toolkit** | weighted IBP with cutoffs on an interval, Cauchy–Schwarz, window Sobolev / Agmon (`lemmaU_v44.tex:374`), sup-free cubic bounds (`lemmaU_v44.tex:235`), d/dτ of an energy with τ-dependent piecewise-smooth weight (`U1_regularity_v44.tex:176-181`), first-touch and barrier lemmas, layer cake (`lemmaU_v44.tex:195`) | 4–8k | 70–130 | low. Mathlib-only, compiles fast |
| 3.2 | **Chart, modulation, regularity**: Lemma graph, (P2′), Theorem U-1 (`U1_regularity_v44.tex:122-164`), chart lemma (`chart_lemma_body_v44.tex:25-44`), GS lemmas (`GS_lemma_v44.tex:46-113`) | graph function by IFT, its smooth dependence; modulation path as a C¹ solution of an ODE with a maximal interval; the evolution equation of `u` and `w` in the moving chart, derived from `IsCDF` after a tangential reparametrisation; energies are C¹ in τ | 10–18k | 180–350 | **high**: the rescaled graph equation over a curved base is a long quasilinear computation (sympy-checked today); moving charts plus `IsFlow`'s fixed gauge |
| 3.3 | **Inner energies and modulation** (`step3_proof_v32.tex:120-165`, E0 lemma `E0_LEMMA_v4c_v44.tex:41`, E2 audit) | Lyapunov functional from the coercivity hypothesis; forcing; modulation by integration by parts; the E, E0, E2 blocks | 8–15k | 150–300 | high: audits found missing terms here twice (CLAUDE.md, Nov 19–20) |
| 3.4 | **E_I lemma** (`ei_lemma_v4c_v44.tex:92-125`) | two differential inequalities with about 150 terms; each term is one IBP/Cauchy–Schwarz lemma against a constant field of `Step3Numerics`; the density remark (D-4) must be avoided by working with smooth `v` | 10–20k | 200–400 | high: volume, and the previous derivation failed audit (G0 KILL) |
| 3.5 | **Cells ⇒ B1, tail** (`closure.py`, `TAIL_LEMMA.tex`, `flux2_lemma_v44.tex:167`) | from `½Y′ ≤ tot` and the cell hypotheses: march barrier, α-barrier fixed point, tail contraction by first touch, reflected integral | 3–6k | 60–120 | medium |
| 3.6 | **Lemma S(A), Lemma D, G1** (`lemmaS_A_v44.tex:114-317`, `G1_export_k2_v44.tex:45-98`) | shell energies on ramp, core, segments, outer annulus; divergence-form identity; H-J-W; exports | 8–15k | 150–300 | high: known history of defects (CLAUDE.md, Nov 13) |
| 3.7 | **Flux lemma v2** (`flux2_lemma_v44.tex:57-167`) | outer-ramp functionals, level-4 chart identity, time-integrated absorption | 4–8k | 80–160 | medium |
| 3.8 | **Lemma U** (`lemmaU_v44.tex:65-474`, plus `lemmaU.tex`) | frozen profile, moving weights, sweeps, data term, Proposition U, Lemma N, closure (K1)–(K6), U-fine | 12–25k | 250–500 | high: a two-parameter family of energies (centre ρ, time), supersolution argument, joint continuity in (τ, ρ) |
| 3.9 | **Lemma O** (`lemmaO/lemmaO.tex:14-207`, `lemmaO_v32.tex:74`) | graph CDF `h_t = −∂ₓG(h)`; cutoff energy estimates at levels 0–3 with explicit constants; the H6 closure theorem | 4–8k | 70–140 | **low–medium**: self-contained, 1D, explicit rational constants |
| 3.10 | **Graph gauge** (`AUTHOR_ITEMS.md` §2: graph arc, Lemmas 4, 5, 7) | a sub-arc of an `IsCDF` curve that is a graph over a line solves the graph equation; persistence; arc-by-arc reading | 1.5–3k | 30–60 | medium |
| 3.11 | **Lemma R, zone III, cone family** (`lemmaR.tex:27`, D5a/D5b) | frame identities; families of cylinders with real centres; covering | 6–12k | 120–240 | medium–high: geometric bookkeeping in moving frames |
| 3.12 | **(P3′)** (`AUTHOR_ITEMS.md` §1) | interior regularity for graph CDF by cutoff energies, induction on the order, Grönwall | 3–6k | 60–120 | medium. Only for Main Theorem (v) |
| 3.13 | **Closure of BS** (`bootstrap_v44.tex:87-103`) | continuity method: nonempty, implication, closed, open; members with a uniform gap and two first-touch members | 3–6k | 60–120 | medium: the abstract argument is easy; instantiation needs continuity of every member (U-1) |
| 3.14 | **Continuation and conclusion** (`continuation_v44.tex:87-112`, `AUTHOR_ITEMS.md` Theorem 9) | τ_max = ∞ via the Lean criterion; λ → 0, T < ∞, rate; turning-angle lower bound for the curvature; p(t) → p⋆; bounded curvature away from p⋆ | 1.5–3k | 30–60 | **low**. This is M1 |

Step 3 total: **80–160k lines, 1,500–3,000 agent-hours**, plus reviews (10%).

CWFlow gives [read: `Curve/Criterion.lean:28,84`, `MaxShift.lean:41,129`, `Energy.lean:349`, `Arclength.lean:428`]: the maximal flow and uniqueness, `IsCDF` at interior times, the energy criterion (T1), extension (T2), `curv_sq_le`, shift, endpoint gluing, symmetry, periodic curve → `Circle`. Used by 3.2 (the flow is an `IsCDF`), 3.14 (criterion), 3.10. Nothing in CWFlow helps with 3.3–3.8: its `Interp/` and `Extension/` estimates are on ℝⁿ balls and graph charts under an assumed bound on |A| (`lean_bridge/SCOPE.md` §3.2).

Two structural remarks.

- **Formalization will change the numbers.** Each time a term or a rounding is found wrong, the verifier chain, the manifest and the kits are re-pinned (this happened at v4, v4b, v4c). Budget 20–40 agent-hours of reruns per finding, and expect several. This is the main value of 3.3–3.8, and the main schedule risk.
- **The texts are not frozen.** v44 wording is not independently checked and a final review is still owed (`v44/step3_v44_main.tex:106`). Formalizing 3.3–3.8 before that review means formalizing a moving target; 3.9, 3.12 and 3.14 do not have this problem.

### Step 4: validated integration Γ0 → t₁ (Theorem B's hypothesis)

| Item | Content | Lines | Hours | Risk |
|---|---|---|---|---|
| 4.1 | Γ0 as a Lean term; closed, smooth, symmetric (`v44/main_v3_v44.tex:210-221`) | 0.5–1.5k + a data file | 15–40 | low–medium (3762 literals; `b₂` implicit). Embeddedness needs 701 arc checks: leave as certificate |
| 4.2 | Galerkin-limit lemma (`step4_proof_v3.tex:263-266`, App. `:859`) | 6–12k | 120–250 | medium–high: sine-series PDE, existence by Galerkin limit, compactness |
| 4.3 | P2 energy shadowing theorem (`step4_proof_v3.tex:335-390`, Lemmas 4a–4c, F, B, J, N3′) | 15–30k | 300–600 | high: same kind of analysis as 3.3–3.6 around a numerical base trajectory |
| 4.4 | C-1 identification (`C1_identification_v44.tex:40-159`) | 5–10k | 100–200 | medium |
| 4.5 | Hand-off extraction (H1 by IFT, shells, windows, Lemma O data; `step4_proof_v3.tex:633-742`) | 5–10k | 100–200 | medium |
| 4.6 | The data: 96 + 181 slabs, 26 coercivity certificates | – | – | never in the kernel |

Formalizing 4.2–4.5 would turn the hypothesis "`HandOff` holds for the flow from Γ0" into "these 10⁵–10⁶ enclosure facts about Fourier boxes hold", which no one can read. **Leave step 4 entirely as certified numerics**, with `HandOff` as the interface; keep C-1 and the Galerkin lemma as [hand] proofs, and say so.

---

## 3. Staged plan

Each milestone is a compiled theorem with clean axioms. Hypothesis lists shrink monotonically. New files only; Mathlib-only files wherever possible (fast compiles, immune to edits of CWFlow).

| M | Theorem obtained | Items | Lines | Agent-h | Kill point |
|---|---|---|---|---|---|
| **M1** | **Endgame.** A maximal CDF flow with a frame `(λ, p)` on `[t₁, Tmax)` satisfying (i) `d(λ⁴)/dt ∈ [−(1+4ā), −(1−4ā)]`, (ii) `bendingEnergy ≤ G(λ)` with `G` bounded on compact subsets of `(0, λ₁]`, (iii) a tip arc of length `≤ ℓλ` turning by `≥ Θ`, (iv) `\|p′\| ≤ C b̄ λ⁻³`, (v) curvature `≤ C/r` at distance `r ≥ Rλ` from `p`: then `Tmax < ∞`, `Tmax − t₁ ≤ λ₁⁴/(1−4ā)`, `sup\|κ\| ≥ c (T−t)^{−1/4}`, `p → p⋆`, curvature bounded off every disc about `p⋆` | 3.14 | 1.5–3k | 30–60 | K1: after 15 h, the statement of (ii)–(v) about `lift (Φ t)` does not typecheck cleanly ⇒ stop, rethink the statement layer |
| M2 | **Lemma O in Lean, with its numbers.** Graph CDF stability with explicit constants; `t* ≥ 3.683·10⁻⁷` and margin by `norm_num`; graph-gauge lemma from `IsCDF` | 3.9, 3.10 | 5.5–11k | 100–200 | K2: level-3 estimate not closed at 60 h ⇒ reassess the 1,500 lines/page calibration and all later estimates |
| M3 | **Statement layer + conditional main theorem.** All definitions; `blowup_of_handoff` proved from *lemma-level* hypotheses: each row of the order table (`bootstrap_v44.tex:66-83`) as one `Prop` field, plus U-1 continuity. Deliverable: the field ↔ certificate table | 3.0, 3.13, with M1 | 6–11k | 130–250 | K3: a member of BS cannot be stated without 3.2's machinery ⇒ do the part of 3.2 that defines the charts first |
| M4 | (P3′): smooth convergence away from p⋆ | 3.12 | 3–6k | 60–120 | – |
| M5 | Toolkit, chart, modulation, U-1 | 3.1, 3.2 | 14–26k | 250–480 | **K5 (main go/no-go):** the rescaled graph equation for `w` and one C¹ energy identity not compiled at 150 h ⇒ stop here; M1–M4 stand on their own |
| M6 | Inner analysis: B1 from the constants and the cells | 3.3, 3.4, 3.5 | 21–41k | 400–800 | K6: every discovered defect goes to Micah before the verifier is touched |
| M7 | Shells and flux | 3.6, 3.7 | 12–23k | 230–460 | – |
| M8 | Far field | 3.8, 3.11 | 18–37k | 370–740 | – |
| M9 | Theorem A with hypotheses `Step3Numerics`, `HandOff` only | assembly | 2–4k | 40–80 | – |
| N1 (parallel, optional) | kind (a) by `norm_num`; measure kernel throughput; float experiment for SOS cell certificates | §1.4 | 2–5k | 40–100 | K-N: throughput < 10⁴ interval ops/s ⇒ no kernel numerics beyond (a) |
| C (optional, last) | Theorem C, step 1 in the kernel | 1.1–1.4 | 14–26k | 260–520 | only if N1 is encouraging |

Order: M1 → M2 → M3 → (M4) → K5 decision → M5 → M6 → M7 → M8 → M9. N1 any time after M3.

**Do first:** M1, then M2. Together 7–14k lines, 130–260 agent-hours, low to medium risk, no dependence on the unfrozen parts of step 3, and all numbers in them are kernel-checked.

**Leave as certified numerics, permanently:** all of step 4; the S1 profile and every constant computed on it; the coercivity certificates; step 2 (not used). Probably also the cell inequalities unless N1 succeeds.

Practical constraints.

- Compiles: files importing `IsFlow` need 3.5–11.5 GB [read: CLAUDE.md, Nov 23]; Mathlib-only files about 1–2 GB [GUESS]. Both exceed the 800 MB rule, so every build needs Micah's explicit OK and queues behind his own Lean jobs. Design so that only M1, 3.2 and 3.10 import CWFlow.
- Each milestone ends with an independent review of statements against the texts (Fable), as W7 did; add 10%.
- Model tiering: Sonnet for ports and `norm_num` layers, Opus for proofs, Fable for statement design (3.0), K5 and reviews.

---

## 4. Bottom line

### 4.1 Totals [GUESS, ×2 either way]

| Scope | Lines | Agent-hours |
|---|---|---|
| M1 + M2 (recommended start) | 7–14k | 130–260 |
| through M4 (spine, Lemma O, (P3′), conditional main theorem) | 16–31k | 320–630 |
| Theorem A complete (M1–M9) | 80–160k | 1,500–3,000 |
| + step-1 analysis and kernel numerics (N1, C) | +16–31k | +300–620 |
| + step-4 analytic theorems (not recommended) | +30–60k | +600–1,300 |

At the pace of the bridge work (about one agent-day per 2–3k lines with build queueing), Theorem A is several months of continuous agent time, with Micah needed at each kill point and each defect.

### 4.2 Fraction of the logical content machine-checked

Weights are my rough judgment of proof volume and of where an error could hide; they are not measured. Step 2 is excluded (not used).

| Part | Weight | Now | after M1–M2 | after M4 | after M9 | ceiling |
|---|---|---|---|---|---|---|
| Standard PDE facts (LWP, uniqueness, criterion) | 5% | 5 | 5 | 5 | 5 | 5 |
| Step 3 conclusion, continuation, bootstrap logic | 5% | 0 | 3 | 5 | 5 | 5 |
| Step 3 Lemma O, (P3′) | 5% | 0 | 3 | 5 | 5 | 5 |
| Step 3 chart, modulation, energy inequalities, S(A), U, flux | 35% | 0 | 0 | 0 | 35 | 35 |
| Step 3 numerics (constants, coercivity, cells) | 10% | 0 | 0 | 0 | 1 | 2–3 |
| Step 1 | 5% | 0 | 0 | 0 | 0 | 2 (5 with C) |
| Step 4 analysis (Galerkin lemma, P2, C-1, hand-off) | 15% | 0 | 0 | 0 | 0 | 0 (by choice) |
| Step 4 numerics | 20% | 0 | 0 | 0 | 0 | 0 |
| **Total in the kernel** | 100% | **≈5%** | **≈11%** | **≈15%** | **≈51%** | **≈55–60%** |

So even the full programme leaves about 40–45% as certified computation plus the [hand] bridge C-1. What changes is *which* part: after M9 every hand-derived inequality of step 3, the part that has needed six repair rounds, is checked, and what remains outside is computation with pinned inputs and independent reruns.

### 4.3 What can never reasonably be in the kernel, and how to present it

- Step 4's integration; the S1 profile at the accuracy used; the 400 profile constants; the coercivity certificates.
- Presentation: (1) the Lean theorem with hypothesis structures `Shrinker`, `Step3Numerics`, `HandOff`; (2) a table mapping every field to a pinned file and key, the script that produced it, and the kit check that reproduces it; (3) a plain statement that the identification of the computed solution with the Lean flow (C-1, Galerkin-limit lemma) is a hand proof; (4) `#print axioms` output for the main theorems; (5) the paper's main theorem stated as "Theorem (Lean) + Proposition (certified computation) ⇒ Corollary".

### 4.4 Risks that could sink the programme

1. **Statement fidelity (3.0).** A definition that differs from what the scripts compute makes the Lean theorem true but irrelevant. Mitigation: M3's field ↔ certificate table, reviewed by a second model and by Micah.
2. **The moving-chart PDE (3.2, K5).** If the rescaled equation for `w` cannot be derived in Lean at acceptable cost, M6–M9 are out of reach; M1–M4 remain valid results.
3. **Defects found in step 3.** Likely, given the history. Each one costs a verifier and step-4 re-pin. In the worst case a margin fails (thinnest quoted: zone III ×1.239, ramp M1 ×1.184, CLAUDE.md Nov 20) and the proof needs a redesign.
4. **Build resources.** Memory per Lean process conflicts with the standing 800 MB rule and with Micah's own Lean work.
5. **Estimates.** One calibration point (the bridge). K2 is placed to test it early.
