# Statement review of WP-15 (normal-graph chart) and WP-16 (graph operator, w-equation)

25 Nov 2026. Reviewer: Fable, not a writer of WP-14..17 or of the K5 join. Condition C2 of
`../K5_VERDICT/K5_VERDICT.md`. Read-only; no Lean compiled; nothing written outside this directory.
Peak memory of the one script run: 76 MB.

**Verdict: OK WITH FIXES.** No blocking finding. The statements say what the texts need at the K5 level, every
explicit coefficient in `GraphOpDefs.lean` equals the verifier's, `Lop` is the linearisation of `Fgr` at 0 (checked
in sympy, not yet in Lean), and the `b` sign is handled consistently. Fixes: one Lean lemma (F1), two small
guard/documentation items (F2, F3), records items (F4, F5), one text sentence (F6).

Labels: [read] read in the file; [sym] exact sympy identity recomputed by me today (`recheck.py`, log
`recheck.log`); [meas] hashes/greps measured today; [hand] my argument, not machine-checked; [rep] from a writer's
report.

Short names: `H/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `v44/` =
`/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`; `V/` = `/home/claude/s1spec/step3nl_v4c/`.

## 0. What was reviewed

| File | sha256 (first 16) | = WP snapshot |
|---|---|---|
| `H/NormalChartStatement.lean` | 0bc16945a9e4de49 | yes |
| `H/NormalChart.lean`, `NormalChartLocal.lean`, `NormalChartMain.lean`, `NormalChartGeom.lean` | f311febc…, 6e39c5ff…, 350a2c60…, 09413984… | yes |
| `H/GraphOpDefs.lean` | d42375187dd9d0de | yes |
| `H/GraphOpStatement.lean` | 2668eabe15ce3e23 | yes |
| `H/GraphOpAlgebra.lean`, `GraphOpAssemble.lean`, `GraphOpMain.lean` | fb3be9c6…, 351c1926…, 0bb642c9… | yes |
| `H/GraphOpKss.lean`, `GraphOpReparam.lean`, `GraphOpFrenet.lean` | 46765be3…, 75859369…, e6b4a5ba… | yes (statements read only) |
| `H/GraphOpKssStages.lean` | f8511cda3b6b2384 | **no**, see F5 |

Read in full: the two `*Statement.lean` files, `GraphOpDefs`, `GraphOpAlgebra`, `GraphOpAssemble`, `GraphOpMain`,
`NormalChart`, `NormalChartLocal`, the second half of `NormalChartMain`; supporting definitions
`RescaledFrameStatement.lean` (`frameCurve`, `kss`, `unitNormal`), `Curve/Defs.lean:30-33` (`curv`, `dS`),
`Curve/Arclength.lean:428-435` (`IsCDF`), `Shrinker.lean:59-98`, `DefsEnergy.lean:71-88, 168`,
`Chart/IFT1D.lean:33-44`. Texts: `v44/U1_regularity_v44.tex:120-186`, `v44/ei_lemma_v4c_v44.tex:57-80`,
`fix5/ei_spec/EI_SPEC.md` §2. Verifier: `V/graph_eq.py`, `V/graph_struct.py`, `V/graph_struct.pkl` (646b4444…,
identical to `step3nl/graph_struct.pkl`, which is the copy `pb_nlin.py` loads [meas]),
`V/agent_int/planB/pb_nlin.py:1-27`, `V/n3_forcing.py:30-41`, `V/agent_int/v3/int_n3d.py:45-55`, and a grep of every
hand-coded `L` under `V/`.

Token scan [meas]: no `sorry`, `axiom`, `native_decide`, `admit`, `implemented_by`, `unsafe`, `maxHeartbeats` in
`H/NormalChart*.lean`, `H/GraphOp*.lean` as they stand now.

## 1. `NormalGraphChartAt` and `normalGraphChart` against the text

`NormalGraphChartAt S Γ u ϑ τ x` (`H/GraphOpStatement.lean:68-74`): an open `O ∋ x` on which `u(τ,·)`, `ϑ(τ,·)` are
C⁴, `∂ₓϑ(τ,x) ≠ 0`, `Γ(τ, ϑ(τ,y)) = Ψ(y, u(τ,y))`, and
`∂_τ u(τ,x) = (J/al_g) ⟨∂_σ Γ(σ, ϑ(τ,x))|_{σ=τ}, N_g(x)⟩`, `N_g` the unit normal of `y ↦ Ψ(y, u(τ,y))`.

- **The identity is the right one** [hand]. Differentiating `Γ(σ, ϑ(σ,x)) = Ψ(x, u(σ,x))` in `σ` gives
  `Γ_τ + ϑ_τ Γ_θ = u_τ ν(x)`; `Γ_θ ⟂ N_g` (same curve) and `⟨ν, N_g⟩ = al_g/J` for `N_g = (al_g ν − u′T)/J`. The
  time derivative of `Γ` is taken at fixed parameter `θ = ϑ(τ,x)`, which is what WP-14's `rescaledFrame` supplies.
  `N_g` is oriented by increasing `y`, not by `θ`; the mismatch is absorbed by `kssNu_reparam` (`κ_ss ν` invariant,
  either sign of `ϑ_y`). The Lean proof (`H/NormalChartMain.lean`, `chartAt_of_local`) follows this computation
  [read].
- **It is what the text uses.** `v44/U1_regularity_v44.tex:133` gives `𝒰 = N(P, Θ(P,x))` smooth by the implicit
  function theorem; `:186` then uses "the graph equation [R]" pointwise. The identity above is the link between the
  two that the text leaves implicit (`graph_eq.py` docstring: `u_τ = (J/α)[…]`). C⁴ in `y` at fixed `τ` is what the
  `w`-equation needs (it contains `u⁗`).
- `normalGraphChart_statement` (`H/NormalChartStatement.lean:69-78`) concludes exactly the imported predicate, with
  `u = chartU`, `ϑ = chartTheta`, plus C^∞ of both on the closed rectangle `[ta,tb] × [A,B]` and the graph relation
  there. The predicate is imported, not restated, so producer and consumer cannot drift.
- **Differences from the text** (all already in `WP15_REPORT.md` and K5 verdict C1; none is a statement error):
  smoothness along a path in `τ`, not jointly in `(t, λ, ξ, x)` as Lemma `U:lem:graph` states; global normal
  coordinates `NormalCoords` and the arc `MonoArc` are hypotheses; `NormalGraphChartAt` only at interior points
  `(ta,tb) × (A,B)`; evenness and the ray chart are not formalised. These bound what K5 proves, not its
  correctness. (P2′)(a) needs the joint `(t, λ, ξ, x)` form, so WP-19 cannot rest on this statement as is.
- Orientation: `MonoArc` asks `∂_θ X > 0`. Fine, and stated in the file header.

Finding F3 below (a guard missing inside the predicate) is the only statement-level remark.

## 2. Coefficients against the verifier

Method: `recheck.py` parses `c000 … c300` **from the Lean source text** (`H/GraphOpDefs.lean:59-84`), derives
`(J/al)(−κ_ss)` for a normal graph again from frame components (`g′ = al T + u′ν`, `κ = ⟨g″, i g′⟩/J³`,
`∂_s = J⁻¹∂`, profile ODE `k′ = m, m′ = p/4, p′ = −kq, q′ = 1 + kp`), without using `graph_struct.py` or the
pickle, and compares exactly, reducing with `Ji² ((1 − k u0)² + u1²) = 1` (even and odd parts in `J` separately; a
perturbed `c300` is rejected). The `d`-formulas were transcribed by hand from `GraphOpDefs.lean:134-153` into the
script (20 lines; the only hand transcription).

| Object | Lean | Verifier / text | Result |
|---|---|---|---|
| `F_curv` coefficients `c000, c001, c010, c100, c110, c200, c300` | `GraphOpDefs.lean:59-84` | `graph_struct.pkl` (7 monomials) | equal, structurally [sym B]; and equal to my independent `(J/al)(−κ_ss)` [sym A] |
| `F = F_curv + ¼(p + u − u′q/al)` | `Fgr`, `Fquar` `:103-106` | `pb_nlin.py:15-16`, `n3_forcing.py:31-38` | same [read]; `F(0) = 0` [sym] |
| `L = −∂⁴ − k²∂² − (5km + q/4)∂ + c₀` | `Lop :115`, `l1 :112` | `graph_eq.py:27`; 30+ hand-coded copies under `V/` (`n3_forcing.py:39`, `int_n3d.py:55`, `garding_cert.py:23`, `ibp_sym.py:51`, `psi3res_C.py:38`, `h2res.py:53`, …) | same [read, grep]; see §3 |
| `c₀ = ¼ − 3m² − kp` | `c0 :109` | same places; `ei_lemma:64` | same [read] |
| `c = 1 − J⁻⁴` at `U = u₀ + w` | `cq :131`, `cAt :207` | `Pw` coefficient of `w4`, `pb_nlin.py:17-18` | equal [sym C2] |
| `d₁₀₀, d₀₁₀, d₂₀₀, d₁₁₀, d₃₀₀` | `:134-148` | `Pw` coefficients, `pb_nlin.py:18-19` | equal monomial by monomial [sym C2]; closed forms `10J⁻⁶U₁`, `3J⁻⁶(1 − 6J⁻²U₁²)` [sym C3] |
| `d₀₀₀ = G(U₀,U₁) − G(u₀,a₁) − c₀w + (5km + q/4)w′` | `d000 :152-153` | `dU0 = ∂Flow/∂U0 − c₀`, `dU1 = ∂Flow/∂U1 + (5km + q/4)`, `pb_nlin.py:21-23` (mean-value form of the same difference) | same function [read]; enters [sym C] |
| `N = F(u₀+w) − F(u₀) − Lw = c w⁗ + N_low` | `Nop :162`, `Nlow :156`, theorem `Nop_eq` | `EI_SPEC.md` §2.1-2.2 | identity holds with the **full** `Lop` (all four terms) [sym C]; proved in Lean (`GraphOpAlgebra.lean:24`) |
| `Φ_F = F(u₀) − λ̃(αψ̂₃ + 2α²ĥ₂)` | `PhiF :197-198` | `ei_lemma:64`; verifier: `N0(u₀) = F(u₀) − Lu₀` plus the residuals of `ψ̂₃`, `ĥ₂` | text form exact [read]; verifier split is the same function when `ψ̂₃, ĥ₂, λ̃` are the verifier's (data of `SlowData`, not checked here) |
| `M = −βψ̂₃ − 2αβĥ₂ − aψ₁ − bψ₂ + aA₁(u) + bB₁(u)` | `MAt :218-220`, `A1 :118`, `B1 :121`, `psi2 = ⟨1,ν⟩` (`DefsEnergy.lean:168`) | `ei_lemma:64`, `EI_SPEC.md` §2.1, `V/BOOTSTRAP.md:8-11`; `ψ₂ = −sin θ` in `agent_mod/mod_gram.py:5` | same; the `(a, b)` part equals `Gmod(a, b_graph)` [sym E] |
| `(Lw)′ = L₁g + c₀′w`, `L₁` with `7km + q/4`, `e₀ = −8m² − (5/2)kp` (I9; not in Lean yet) | — | `lint_cert.py:18` | holds [sym F]; consistent with `Lop` |

Two structural remarks.

- `graphGeom` (`H/GraphOpKss.lean`) proves in Lean that `κ_ss` of the actual curve `y ↦ S(y) + u(y)ν(y)` equals
  `−(al/J)·Fcurv`, with `kss`, `curv`, `dS` the same definitions `IsCDF.vel` uses. So the seven coefficients are
  kernel-checked against geometry; [sym A] and [sym B] confirm the same thing by two other routes. Given this and
  `Nop_eq`, the `d`'s are forced (a polynomial in `w″, w‴, w⁗` has unique coefficients), which [sym C2] confirms.
- No discrepancy found between Lean, text and verifier for any coefficient.

## 3. `L` and the proposed `Lop = dF(0)` lemma

The K5 verdict is right that no Lean theorem constrains `Lop`: `Nop` subtracts it and `wEq_of_graphEq` adds it back.

**`Lop` is correct** [sym D]: with `Ji = ((1 − k u0)² + u1²)^{−1/2}` explicit and `k, m, p, q` free reals,
`d/dε Fgr(k,m,p,q; εW₀,…,εW₄)|_{ε=0} = Lop(k,m,p,q; W₀,…,W₄)` exactly, from the Lean-parsed coefficients. (No
profile ODE is needed at this point: the pickle coefficients already contain `k‴ = −kq/4` etc.) It is the same `L`
as `graph_eq.py` check (ii) and every verifier copy found by grep. Also `c = 1 − J⁻⁴ = −4k W₀·ε + O(ε²)`,
consistent with the quadratic part.

Proposed Lean statements (new file, e.g. `H/GraphOpLin.lean`, importing `GraphOpDefs`; nothing existing changes):

```lean
/-- `L` is the linearisation of the graph operator `F` at the zero jet (`graph_eq.py`, check (ii)). -/
theorem Lop_eq_deriv_Fgr_zero (k m p q w0 w1 w2 w3 w4 : ℝ) :
    HasDerivAt (fun ε : ℝ => Fgr k m p q (ε * w0) (ε * w1) (ε * w2) (ε * w3) (ε * w4))
      (Lop k m p q w0 w1 w2 w3 w4) 0

/-- Function level: `LAt` is the derivative of `ε ↦ F(ε w)` at `ε = 0`. -/
theorem LAt_eq_deriv_FAt_zero (S : Shrinker) (w : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (fun ε : ℝ => FAt S (fun y => ε * w y) x) (LAt S w x) 0

/-- Equivalent form: `N` at base point 0 vanishes to second order. -/
theorem Nop_zero_hasDerivAt (k m p q w0 w1 w2 w3 w4 : ℝ) :
    HasDerivAt (fun ε : ℝ => Nop k m p q 0 0 0 0 0 (ε * w0) (ε * w1) (ε * w2) (ε * w3) (ε * w4)) 0 0
```

All three are true with no side condition [hand]: at `ε = 0`, `al = 1` and `J = 1`, so `Real.sqrt`, `J⁻¹` and
`1/al` are differentiable there, and `Fgr_zero` gives the value. The second needs only
`iteratedDeriv j (fun y => ε * w y) x = ε * iteratedDeriv j w x`, which holds without regularity. Proof route: the
derivative rules for `al` and `J⁻¹` already in `GraphOpFrenet.lean`, then `ring`; estimate under 100 lines [est].
A `#guard_msgs in #print axioms` line should follow, as in `GraphOpMain.lean`.

## 4. The sign of `b`

- Frame: `ξ′ = −λ b`, velocity `… + b e₁` (`v44/U1_regularity_v44.tex:137-139`, which says "the sign of `b` is
  fixed by this formula"; `H/RescaledFrameStatement.lean:53, 58`). Call this `b_frame`.
- Graph equation: `+b(sin θ + u′cos θ/al_g)` (`EI_SPEC.md` §2.1, `ei_lemma:64` through `M`, `V/BOOTSTRAP.md:8`).
  Call this `b_graph`.
- [sym E] `(J/al)⟨−κ_ss N + (¼ − a)Γ + b_frame e₁, N⟩ = F(u) + Gmod(a, −b_frame)`, and it is **not** equal with
  `+b_frame`. So `b_graph = −b_frame`, as WP-16 found. The `a` part needs no sign change.
- Lean is consistent everywhere I looked [read]: `graphRHS S (a τ) (-b τ)` (`GraphOpStatement.lean:87`),
  `MAt … (a τ) (-b τ)` (`:105`), both under the frame hypothesis `HasDerivAt xi (-(lam τ * b τ))` (`:84, :98`);
  `K5JoinStatement.lean:76` (frame form) and `:97` (`ξ′ = λ b_graph`, the literal text form); `BSMembers.lean:30-33`
  declares `b` a frame function and uses only `|b|`. `MAt` itself is written in `b_graph`, matching the text
  formula for `M` term by term.
- The verifier uses only `|a|, |b|, |β|` (`EI_SPEC.md` §2.1; `U1:139`), so nothing numerical depends on the sign.
- Text (F6): `U1:139` and `ei_lemma:64` together use one letter for two opposite quantities. In the proof of
  (P2′)(a) (`U1:150`), `m_{2j} = −λ∂_ξ c_j` is in the frame convention while the system of `MOD_IBP.md` is in the
  graph convention: the `b` row differs by a sign, which changes neither invertibility nor `|b|` [hand].

## 5. Vacuity and junk values

- **Non-vacuity.** `wEquation_statement` and `normalGraphChart_statement` have satisfiable hypotheses (the K5
  verdict's circle over `lineShrinker`, [hand]); nothing I read contradicts it. `MonoArc` with `ta > tb` or `A = B`
  makes conclusions empty, as it should.
- **Guarded divisions.** `Fgr`, `Gmod`, `A1`, `B1`, the `c`'s and the `d`'s divide by `al = 1 − k·U₀` and use
  `J⁻¹`. At `U = u` these are guarded by `alG (S.k x) (u (τ, x)) ≠ 0` in `graphGeom_statement`,
  `graphEquation_statement`, `wEquation_statement` and in the last conjunct of `normalGraphChart_statement`.
  `J = 0` forces `al = 0`.
- **Unguarded: `al_g(u₀)`** (F2). `PhiF` (`GraphOpDefs.lean:197`), `NAt` (`:201`) and `d000` (`:152`) evaluate `F`
  at the jet of `u₀ = αψ̂₃ + α²ĥ₂`, dividing by `1 − k u₀(x)`, with no hypothesis. `wEquation` stays true (the two
  `F(u₀)` cancel, and `Nop_eq` is a field identity), but where `1 − k u₀ = 0` the *individual* terms `Φ_F` and `N`
  are Lean junk, not the text's objects. Harmless for K5; any later statement that bounds `Φ_F`, `N`, `N_low` or
  `d₀₀₀` separately (WP-21) must carry `alG (S.k x) (Step3.u0 D α x) ≠ 0` (true in the application: `|α| ≤ 5e-4`).
- **`NormalGraphChartAt` without `al ≠ 0`** (F3). If `al = 0`, `J/al` is `J/0 = 0` in Lean and the last conjunct
  asserts `u_τ = 0`. Producer and consumer both assume `al ≠ 0`, so no theorem is affected.
- **Derivatives.** `iteratedDeriv j u x` and `deriv` are junk (0) without regularity; the statements supply C⁴ on
  an open `O ∋ x` for `u(τ,·)`, and `SlowData` supplies C⁴ for `ψ̂₃, ĥ₂`. `deriv (fun σ => Γ (σ, ϑ (τ, x))) τ` in
  the predicate is a genuine derivative in both uses (WP-15: `Γ = Ψ(X,N)` is C^∞ on the open `V`; WP-16:
  `rescaledFrame` gives `HasDerivAt`).
- **`invCoord`** returns `um t` when there is no root; only used on `[ta,tb] × [A,B]`, where a root exists.
- **Data structures.** `Shrinker.k = curv Γ` with `Γ` unit speed, `m = k′`, `p, q` inner products, and the profile
  field `k″ = p/4`: no free coefficient functions that could be instantiated inconsistently. `SlowData.psi3`, `h2`,
  `lamt` are free data (C⁴, even): `PhiF` means the text's `Φ_F` only for the verifier's `ψ̂₃, ĥ₂, λ̃`.

## 6. Findings

| # | Sev. | Where | Finding | Fix |
|---|---|---|---|---|
| F1 | medium (before WP-20) | `H/GraphOpDefs.lean:115`; `GraphOpAlgebra.lean:24, 85` | `Lop` is constrained by no Lean theorem (K5 verdict limit 1). It is correct [sym D] | add `Lop_eq_deriv_Fgr_zero` (+ function-level form) of §3 in a new file |
| F2 | low | `H/GraphOpDefs.lean:152, 197, 201`; `GraphOpStatement.lean:93-105` | `Φ_F`, `N`, `d₀₀₀` are junk where `1 − k u₀ = 0`; no hypothesis excludes it | doc-comment now; hypothesis `alG (S.k x) (u0 D α x) ≠ 0` in every WP-21 statement that bounds these terms |
| F3 | low | `H/GraphOpStatement.lean:68-74` | `NormalGraphChartAt` does not contain `al ≠ 0`; with `al = 0` its last conjunct is a junk equation | doc-comment, or add the conjunct in the WP-15b restatement |
| F4 | low (records) | `../WP16/tools/check_d.py:14`; `../WP16/WP16_REPORT.md` "Verifier cross-check" | the script checks less than the report's sentence "no discrepancy … for L, c₀, c, the d's, Φ_F or M" suggests: `Lw` is `−w4 − k²w2` only, `c₀`, `5km + q/4`, `d₀₀₀`, `Φ_F`, `M` are not tested, `J` is an opaque symbol, and it reads the pickle, not the Lean text. What it does check is right | cite `R_WP15_16/recheck.py` (A-F) for the full check; no rerun needed |
| F5 | records | `H/GraphOpKssStages.lean` | changed today 06:03 (sha f8511cda…, 40 kB; snapshot 4b9501df…, 14 kB): `stage1` split into `stage1_t01..t16`, `maxHeartbeats` removed; `../HOUSEKEEPING/HK_LOG.md` shows that work started 06:02 and gives no result yet. Definitions `gA … k2fun` (lines 25-43) unchanged apart from the removed option. Statement of `graphGeom` unaffected. I did not review or compile the new proof | when housekeeping ends: compile log, new snapshot, recheck the `graphGeom`/`wEquation` axiom guards |
| F6 | low (text) | `v44/U1_regularity_v44.tex:139, 150`; `v44/ei_lemma_v4c_v44.tex:64`; `EI_SPEC.md` §2.1 | `b` denotes `b_frame` in U-1 and `b_graph = −b_frame` in the `w`-equation; U-1 says the sign "is fixed by this formula" | one sentence in the next text round (already K5 condition C4) |
| I1 | info | `H/NormalChartStatement.lean:69-78` | interior points only; smooth in `τ` along a path, not in `(t, λ, ξ, x)`; `NormalCoords`, `MonoArc` are hypotheses; no evenness | K5 condition C1 (WP-15b); nothing new |
| I2 | info | `H/DefsEnergy.lean:71-79` | `PhiF`'s meaning depends on the `SlowData` instance (`ψ̂₃, ĥ₂, λ̃`) | fidelity belongs to the numerics fields, not to WP-16 |

## 7. Not checked

- Lean proofs other than those listed as read (the kernel checked the snapshot versions; I compiled nothing).
  In particular the proof of `graphGeom` and the generated stages were not read; the new `GraphOpKssStages.lean`
  was neither read in full nor compiled.
- `Chart/IFT1D.lean` beyond `MonoArc` and `invCoord`; `NormalChartGeom.lean` beyond lemma names.
- The verifier's numerical code (boxes, bounds on the `d`'s, forcing constants, `LAMT`); only the symbolic
  definitions were compared.
- `recheck.py` transcribes the `d`-formulas by hand and trusts sympy's `expand`/`simplify` returning exact zero;
  the profile ODE and the frame relations (`T′ = kν`, `ν′ = −kT`, `⟨e₁,ν⟩ = −sin θ`) are inputs of the script.
- The T1-T12 split of the `v`-equation and identities I1-I11 other than I9 (not in Lean yet).

## Files here

- `REVIEW.md` (this file)
- `recheck.py` (sha256 47f26787bcad3703…), `recheck.log` (294c5fe7ec45b365…): checks A-F, all True, negative control False, 76 MB.
  Rerun: `nice -n 19 python3 recheck.py` (about 1 min).
