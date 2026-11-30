# K5 verdict (PLAN.md kill test)

24 Nov 2026. Reviewer: Fable, independent of the WP-14..17 and K5-join writers. Read-only; no Lean compiled; nothing
written outside this directory. Micah decides; this is the recommendation.

**Verdict: GO WITH CONDITIONS.**

The kill rule is met: WP-14 to 17 are compiled and joined, `k5_join` states the target identity for a chart function
of a curve diffusion flow, in about 7 agent-hours against the 80 h budget. The conditions (section 5) are about what
K5 left as hypotheses and about how little K5 says on the difficulty of the core. Nothing here shows step 3 is closed
in Lean or on paper.

Labels: [read] read in the file; [meas] recomputed by me today (hashes, greps); [rep] taken from a writer's report,
not re-measured; [hand] my own argument, not machine-checked; [est] estimate.

Short names: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `v44/` =
`writeup/lemmaU/bulk/fix27_texts_v44/`; `W/` = `writeup/lean_wp/`.

## 1. Does `k5_join` state the K5 target?

**Yes, and not a vacuous variant** [read: `H/K5JoinStatement.lean`, `K5Join.lean`, `NormalChartStatement.lean`,
`GraphOpStatement.lean`, `GraphOpDefs.lean:120-224`, `RescaledFrameStatement.lean`, `EnergyV0Statement.lean`,
`DefsEnergy.lean`, `DefsCutoff.lean`, `Shrinker.lean`, `Chart/IFT1D.lean:33-44`].

- Flow: any `γ` with `IsCDF I γ` (the light form of the Lean flow; `Curve/` T4 lifts an `IsFlow` to it).
- Chart function: `u = chartU X N um up`, i.e. `N(τ, ϑ(τ,y))` with `ϑ` the inverse of `X(τ,·)` on the arc, where
  `Γ = Ψ(X, N)` for `Γ = frameCurve γ t λ ξ`. WP-15 proves `Γ(τ, ϑ(τ,y)) = Ψ(y, u(τ,y))`, so `u` is the normal-graph
  function of the rescaled flow curve over the profile, as in `v44/U1_regularity_v44.tex:133`.
- Conclusion: `τ ↦ VSq w 0 = ∫_{10.25}^{60} W (ζ w′)²` has derivative `2 ∫ W v ζ ∂ₓ(Lw + Φ_F + N(w) + M)` at every
  `τ ∈ [τa, τb]` (one-sided at the ends), and that derivative is continuous. This is
  `½ d/dτ V₀² = ⟨v, ζ(Lw + …)′⟩_W` with `V₀² ∈ C¹` (`v44/ei_lemma_v4c_v44.tex:64, 74`; U-1 (a), (b)).
- `W`, `ζ`, the interval, `w = u − αψ̂₃ − α²ĥ₂` are the WP-8 definitions (reviewed in `W/R3`), not local copies.
- The theorem holds for every path satisfying the frame ODE pointwise, which is stronger than the text's "C¹ solution".

**Non-vacuity.** No Lean instance of the hypotheses exists. A hand witness does [hand]: the stationary circle
`γ(t,θ) = e^{iθ}` is `IsCDF univ`; with `a ≡ ¼`, `b = α = β ≡ 0`, `λ ≡ 1/200`, `t = λ⁴τ`, `ξ ≡ ` const, the rescaled
circle of radius 200 is a normal graph over `lineShrinker` (`H/ShrinkerSanity.lean`) on an interval of length > 50
with `k = 0`. So H1–H9 are jointly consistent and the conclusion is a non-trivial identity there.

**Three limits of what the statement tests** (none makes it wrong):

1. **`L` is not tested.** `N` is *defined* as `F(u₀+w) − F(u₀) − Lw`, so `Lw + Φ_F + N + M = F(u) − λ̃(…) + M`
   whatever `Lop` is. K5 would compile with a wrong `L`. `Lop`'s fidelity matters from WP-20 on (coercivity). Checked
   so far only by reading and by `W/WP16/tools/check_d.py` [rep].
2. **Level 0 only.** No integration by parts, no boundary term, no `V₂`, no T1–T12 split, no evenness, no piecewise
   regularity (the set `B`). `deriv (wRHS)` exists only because `wRHS` equals `∂_τ w` as a function; the term-by-term
   split needs fifth derivatives of `ψ̂₃, ĥ₂` off `B`, which `SlowData` (C⁴ only) does not carry yet.
3. **The geometric input is a hypothesis** (H1–H5 below), not derived from (GS) for the Lean flow.

### Hypotheses H1–H9 (numbering of `W/K5/K5_REPORT.md`)

| # | Hypothesis | Satisfiable in the application? | Proved in the paper? |
|---|---|---|---|
| H1 | `NormalCoords S Γ X N V`: `X, N` C^∞ on an open `V ⊂ (τ,θ)`-space, `Γ = Ψ(X,N)` | Yes [hand], see note A | Sketch only: `U1_regularity_v44.tex:133` ("write Ψ⁻¹∘G = (X,N) near the arc … locally"). The patching along the arc and in τ is not written. Lean has the local piece (`normalCoords_local`) |
| H1′ (not in the report) | C^∞ in τ of `Γ`, hence of the path `(t, λ, ξ)` on `(ta, tb)`, is forced by H1 | Yes [hand], see note B | **No.** The paper states `P ∈ C¹` only (U-1 (a), (P2′)(b): "the right side is C¹") |
| H2 | `MonoArc`: continuous `um, up`, `∂_θX > 0` on the arc, `X(τ,um)=A`, `X(τ,up)=B`, arc in `V` | Yes | (GS) + `GS_lemma_v44.tex` Lemma GS:lem:open [hand in the paper]; continuity of the end parameters is not written (follows from the IFT at the ends; WP-6 `Chart/ArcPersist`, `ArcStep` are the Lean tools) |
| H3 | `A < 10.25`, `60 < B` | Yes: `A` may be any point of `(−60, 10.25)`, e.g. `A = 5`; `B = 60 + ε` | GS:lem:open gives `[−60−ε′, 60+ε′]` near one `P₀`; uniform `ε` over a compact τ-interval by compactness, not written. Avoidable altogether: the integral does not see `x = 60`, so a variant with the `x`-derivative on `Ioo` needs no chart past 60 |
| H4 | `ta < τa`, `τb < tb` | Right end: yes (`τ′ < τ_mod`). Left end `τa = τ₁`: yes after extending the path smoothly to `τ < τ₁` (the flow exists before `t₁`, (GS°) is open); the ODE is only required on `[τa, τb]` | **Not discussed.** U-1 is stated on `[τ₁, τ′]`. One sentence is owed. Minor |
| H5 | `1 − ku ≠ 0` on `[τa,τb] × (A,B)` | Yes | (GS): `|ku| ≤ ½` on `[−60,60]`, [cert] `≤ 5.40e-4` (GS_boot); on `(60, B)` by continuity |
| H6 | frame and α ODE pointwise; β continuous | Yes | (P2′)(b), U-1 (a) [hand]. Lean: WP-19, not done |
| H7 | `IsCDF I γ`, `t(τ) ∈ I` | Yes | Lean `Curve/` T4 + C-1; the glue `OfFlow.lean` is written, **not compiled** (`W/R1` 1.1) |
| H8 | `SlowData` (ψ̂₃, ĥ₂ ∈ C⁴, even) | Yes | `U1:188`, `c4fun.py`; numerical data |
| H9 | `Shrinker` fields | Yes | step 1 (`s1_tight`); data |

**Note A (H1; corrects the K5 report).** The report says the global form "needs Ψ injective on a tube". It does not,
and for the full tip chart it must not be used: S₁ self-crosses, so Ψ is not injective on any tube over `[−60, 60]`.
`NormalCoords` is posed on `(τ, θ)`-space, i.e. it is a *lift* of the arc through the local diffeomorphism Ψ, which
is the right form. Construction [hand]: at one time (GS) gives `(X₀, N₀)` on the compact arc; the equation
`Γ(τ,θ) − Ψ(X,N) = 0` has invertible `D_{(X,N)}` there (`dPsiEquiv`, `1 − kN ≠ 0`); the implicit function theorem at
each arc point plus local uniqueness near `(X₀, N₀)(θ)` and connectedness of the arc glue the local solutions; a
second compactness step covers `[ta, tb]`. Uses only tools already in the tree (`normalCoords_local`, `GSUnique`).
Estimate 300–800 Lean lines [est]. For K5 itself only one arm (`x ∈ [A, B]`, `A > 0`) is needed, where a thin tube
is embedded, but the lift argument is the one to formalise because WP-19/20 need the whole `[−60, 60]`.

**Note B (H1′).** `𝒜 = (a, b, β)(P)` is C^∞ on `𝒪` ((P2′)(a)), so the modulation ODE has a C^∞ right side and its
C¹ solution is C^∞ (bootstrap `P ∈ C^k ⇒ 𝒜∘P ∈ C^k ⇒ P ∈ C^{k+1}`) [hand]. So H1 is satisfiable, but (i) the
text should say so, and (ii) Lean needs either this bootstrap (it needs the chart smooth jointly in `(t, λ, ξ, x)`,
which WP-15 explicitly does not formalise: "smoothness in τ, not in (t, λ, ξ)") or a finite-regularity version of
`NormalCoords` (C² jointly and C⁴ in `x` is all the join uses).

## 2. Soundness signals

| Check | Result |
|---|---|
| K5 files = snapshot | [meas] `K5Join.lean` fcb8f6fa…, `K5JoinCalc.lean` d0503603…, `K5JoinStatement.lean` e8e467ac…: repo = `W/K5/snap` = report, byte-identical |
| Upstream files = snapshots | [meas] all 39 `.lean` files of `W/WP{6,8,14,15,16,17}/snap` are byte-identical to the repo now |
| Compile logs | [read] final logs `raw_K5JoinStatement_1`, `raw_K5JoinCalc_4`, `raw_K5Join_3`: rc=0, source sha256 at start = at end = current hash, lint `heavy=[]`, ≤ 2,888 MB closure |
| Guards | [read] `#guard_msgs in #print axioms` for `k5_join`, `k5_join_graphSign` = [propext, Classical.choice, Quot.sound]. The guard is live: `raw_K5Join_2.log` shows it failing with `sorryAx` on a broken draft. Upstream guards present: NormalChart (4), GraphOpMain (5), GraphOpKss, GraphOpReparam, RescaledFrame, EnergyV0 (2) |
| Token scan | [meas] no `sorry`, `axiom`, `native_decide`, `admit`, `implemented_by`, `unsafe` in K5Join*, NormalChart*, GraphOp*, RescaledFrame*, EnergyV0*, Defs*, Shrinker*, Prelude, Chart/* |
| **Exception** | [meas] `GraphOpKssStages.lean:42, 60`: `set_option maxHeartbeats 1000000 in` (generated `k2fun`, `stage1`). The plan's acceptance test forbids `maxHeartbeats`; WP-16's report discloses it, the K5 log's grep line does not cover upstream files. Not a soundness problem; a records one, and an early sign of polynomial-size pressure |
| Not done | Raw per-file compiles only: no `lake build CWFlow.Hairclip.All`, no commit (`H/` is untracked). The proofs of WP-15, WP-16 and the join have had no independent review; R1 glanced at WP-14/17 statements only. I read statements and the join proof, not the upstream proofs (the kernel checked those) |

## 3. Calibration

**K5 actual vs plan.**

| | Plan | Actual |
|---|---|---|
| Lines | 3.3–6.6k | 2,635 [rep; file counts re-measured for K5/WP-15/16/17] = 0.53 × midpoint |
| Hours | 33–66 (kill at 80) | ≈ 7 [rep, WP-14 is itself an estimate] = 0.14 × midpoint |
| Rate | 100 lines/h planned | ≈ 370 lines/h |

Same day, other packages [rep]: WP-3 (the plan's calibration point) 0.63 h against 5–9; WP-6 about 1 h and 1,889
lines against 5–10 h and 0.7–1.5k; **WP-4 about 2.5 h and 938 lines against 2–4 h and 400–800**, with a heartbeat
timeout on a monolithic proof.

**How to read this.**

- The hours are agent wall-clock, self-reported, without planning, design (WP-8), reviews, or lock waiting. They are
  still far inside the budget under any correction.
- K5 was cheap partly because the hard geometric steps stayed hypotheses (H1, H1′, H2–H4, the joint chart). I put
  the deferred work at 0.8–2k lines, 5–15 h [est]. K5 including it is still ≤ ~25 h.
- Everything fast so far is an *exact identity* or 1D calculus: chain rule, Schwarz, differentiation under the
  integral, one polynomial identity. The only inequality-chain package (WP-4, interpolation) ran at the *planned*
  hours and 1.5 × the planned lines. That single point, not the K5 rate, is the relevant one for the core.

**The core is a different regime.** WP-20, 21, 23, 24, 25, 26 (about three quarters of the core's lines) are
multi-term energy inequalities: 12 terms in the v-equation, each split over zones, each closed against a certified
constant; commutators of cutoffs; piecewise regularity; window Sobolev and absorption arguments in time (flux lemma,
Lemma U); a branch-and-bound closure that Lean will only see as hypotheses. The paper side of exactly these lemmas
needed many correction rounds (G0 KILL, E0/E2 audits, flux v2, D-3). Formalising them is statement design and
bookkeeping far more than typing, and each discrepancy found costs outside Lean.

**Revised estimate for WP-18..28** [est]:

| Component | Range | Reasoning |
|---|---|---|
| Lines | 40–100k (plan 49–97k) | K5 came in at 0.5 ×, WP-4/WP-6 at 1.5–1.7 ×; no reason to move the plan's range |
| Identity / structural part (WP-19 chart and ODE parts, 22, 27, 28, toolkit identities; ~25% of lines) | 30–80 h | observed 370–1,400 lines/h; planned at 300 |
| Inequality part (WP-20, 21, 23–26, toolkit inequalities; ~75%) | 150–400 h | WP-4 rate (≈ 375 lines/h) as the optimistic end; half to a quarter of it for long multi-term proofs with heartbeat splitting and numerics fields |
| Statement reviews (Fable), about one per package | 30–60 h | as R1, R3 |
| **Lean subtotal** | **210–540 h, central ≈ 330** | plan: 330–645 |
| Defects surfaced in texts/verifier | + 20–40 h each, expect 2–5 | history of this proof; each also needs a re-pin and Micah's decision |
| **Total** | **≈ 250–700 h, central ≈ 400** | |

So K5 lowers the low end and leaves the upper end where the plan had it. It does not support extrapolating the K5
rate (that would give ~150 h), and I advise against planning on it. Wall-clock with 3–4 light agents: 3–6 weeks
[est], limited by reviews, usage limits and Micah's decisions rather than by compile time.

## 4. Top three risks for the core

1. **Inequality packages may not scale like identities.** Long estimates with dozens of terms, piecewise-C⁵ data,
   large polynomial identities behind `ring`/`field_simp` (the sympy identities I1–I11, the T1–T12 sum, the pickle
   polynomial). Evidence so far: one package at plan rate, one heartbeat timeout, one `maxHeartbeats` waiver.
2. **Fidelity and hypothesis creep.** The final theorem will rest on `Num.All` (hundreds of certified bounds, each
   needing the same variable, interval and rounding direction as its script) and on `Num.Spectral` (coercivity,
   Gårding: statements over functions, not numbers). A Lean proof of the wrong inequality, or with a mis-keyed
   constant, is worth nothing; and every real mismatch means a verifier rerun, re-pin and kits. `L` is the first
   example: not exercised by K5.
3. **The deferred geometry and the modulation package (WP-19).** K5 parked the lift through Ψ, the chart jointly
   smooth in `(t, λ, ξ, x)`, C^∞ of the path, the endpoints `x = ±60` and `τ = τ₁`. WP-19 needs all of them plus the
   3×3 modulation system, Picard–Lindelöf and the compactness argument of (P2′)(c). If these stay hypotheses, K5's
   "for the Lean flow's chart function" is true only conditionally. Also still open: the heavy glue compile
   (`OfFlow.lean`, memory).

## 5. Conditions and recommended next packages

Conditions (in this order; none needs heavy compute):

- **C1. Close K5's own hypotheses ("WP-15b", 5–15 h [est]).** (a) `NormalCoords` from (GS°) by the lift argument of
  note A; (b) `MonoArc` from (GS°) with continuous end parameters; (c) either the finite-regularity form of
  `NormalCoords` or the C^∞ bootstrap of the path; (d) a `k5_join` corollary on `[τ₁, τ′]` (backward extension or
  one-sided), and the `Ioo` variant that needs no chart past 60; (e) the chart jointly smooth in `(t, λ, ξ, x)`
  (IFT1D with a 3-dimensional parameter), which WP-19 needs anyway. Optional: the circle-over-line instance as a
  Lean smoke test.
- **C2. Records and review.** One `lake build CWFlow.Hairclip.All` (light closure) and a commit by Micah; statement
  review of `GraphOpDefs`/`GraphOpStatement`/`NormalChartStatement` by someone who did not write them; a lemma
  `Lop = dF(0)` (linearisation of `Fgr` at 0) before WP-20; split or formally waive the two `maxHeartbeats` uses.
- **C3. A second kill gate inside the core (K6), before bulk.** One real inequality end to end, with its `Numerics`
  fields and cert tags: suggested **the level-0 `E_I` estimate for T₁ + T₃ on Z₁ plus one cutoff term (T₂)** from
  WP-21, and in parallel **Lemma D level 0** from WP-23. Budget 40 agent-hours for the pair; if either exceeds 2 ×
  its share, or surfaces a text defect, stop and re-estimate (Fable verdict, Micah decides).
- **C4. Text items owed** (new files only, with the next text round): `U:lem:graph` proof to state the lift (no tube
  injectivity; S₁ self-crosses); `P ∈ C^∞`; the `τ₁` endpoint sentence; uniform `ε′` past ±60; the sign of `b`
  (WP-16's finding, `b_graph = −b_frame`).

Recommended next packages: **WP-15b (C1)** → **WP-18** toolkit (filler, parallel) → **K6 pilots (C3)** → **WP-19**
→ re-estimate, then WP-20/21/23 in parallel. Heavy batch H1 (`OfFlow.lean`) whenever memory allows; it blocks
nothing.

## 6. What was and was not checked

- Checked: the statements listed in section 1 in full; the join proof by reading; hashes, snapshots, logs, guards
  and token scan (section 2); the texts `ei_lemma_v4c_v44.tex:50-80`, `U1_regularity_v44.tex:118-196`.
- Not checked: the proofs inside WP-14/15/16/17 (kernel-checked, not read); the coefficient polynomials `c000…c300`
  against `graph_struct.pkl` (taken from WP-16's script check); hours and upstream line counts (from reports);
  `GS_lemma_v44.tex` beyond the lines the K5 report cites. The witness and notes A, B are hand arguments.
