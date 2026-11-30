# WP-19-S design: statements of (P2′) and Theorem U-1, the regularity class, `SlowData5`

25 Nov 2026. Writer: Opus (WP-19-S of `lean_plan/PLAN_CORE_v2.md`). Statements only, no proofs; proofs (WP-19) start
after review RC3. New files only, in `CWFlow/Hairclip/U1/` of `/mnt/c/Users/micahw/agents/lean/CWFlow`.
Labels: [read] read in a file; [hand] my argument; [est] estimate.

Short names: `U1` = `writeup/lemmaU/bulk/fix27_texts_v44/U1_regularity_v44.tex`; `GS` = `…/GS_lemma_v44.tex`;
`BSt` = `…/bootstrap_v44.tex`; `ei` = `…/ei_lemma_v4c_v44.tex`; `H/` = `CWFlow/Hairclip/`;
`c4fun` = `s1spec/step3nl_v4c/agent_int/v3/c4fun.py`.

## 0. Scope

PLAN_CORE_v2 WP-19-S: "Statement of (P2′) and U-1 in the form the energies need: `v = ζw′ ∈ Jet4` on `[10.25, 60]`
for the chart of WP-15b; `SlowData` extended to piecewise C⁵ with the breakpoint set `B`." Consumers: WP-21c (level-2
identity `½ d/dτ V₂² = ⟨D₂v, v_τ⟩_W`), the `Jet4` hypotheses of every K6 theorem (`K6/EIStatement.lean:39`), WP-19
(proofs), WP-20 (the modulation inputs). Also carries the K5 condition C4 wording items (PLAN_CORE_v2.md:120).

Coordination with WP-15b (in progress, report has placeholders): I import only its **compiled** files
(`Lift/PathSmooth` rc=0 06:37, `Lift/TipLift` rc=0 06:40, `K5JoinV2Statement` rc=0 06:43; logs in
`lean_wp/WP15b/logs/`). `Lift/JointChart` and `K5JoinV2` did not compile at 06:43 and are not imported. Nothing of
WP-15b is restated or duplicated: WP-15b proves the chart *along a given path*; WP-19-S states the chart *as a
function of the frame point* (U:lem:graph, the openness of 𝒪_GS), which WP-15b explicitly leaves out
("Not proved, and not claimed", WP15b_REPORT), and U-1, whose proof will use `chart_family` and `frame_path_extend`.

## 1. Files and objects

| File | Content |
|---|---|
| `U1/Defs.lean` | `slowBreaksPos` (21 breakpoints of `c4fun`), `slowPieces`, `SlowData5` (extends `Step3.SlowData` by piecewise `C^∞`), the set `BU1 S` of U1:162, `SymAbout`, `P4`/`toFP`, `OGS`, `gsU` (the (GS°) graph function by choice), partial-jet notation `dxk` |
| `U1/GraphStatement.lean` | `graphLemma_statement` (U:lem:graph, (GS°) part, with GS:lem:open), `gsGap_open_statement` (GS:lem:open, second sentence) |
| `U1/ModStatement.lean` | `cMod, dcMod, mMod, rMod, AMod, OMod, modField`; `modulation_a/b/c_statement`; `BmodSet`, `Bmod_closed_statement` |
| `U1/U1Statement.lean` | `U1_statement` (Theorem U-1 (a), (b)) and `U1_jet4_statement` (the K6 link) |
| `U1/Check.lean` | sanity facts about `slowBreaksPos`, `BU1` (by `norm_num`/`decide`-free `simp`), the `#print`s |

## 2. Statement ↔ text table

Text line numbers are of `U1` unless marked.

| Lean | Text | Content / reading |
|---|---|---|
| `SlowData5.psi3_piece`, `h2_piece` | U1:162, U1:188 ("`ψ̂₃, ĥ₂ ∈ C⁴`, piecewise `C^∞` with bounded fifth derivative off `B₀`"), U1:203 (`c4fun` read, not re-derived); `c4fun:1–6` | on each closed piece `J` (consecutive breakpoints, and `[28, ∞)`) `ψ̂₃ = g` for some `g` `C^∞` on an open `O ⊇ J`. Gives one-sided jets of all orders at each breakpoint, `ψ̂₃⁽⁵⁾` bounded on compact pieces. `C⁴` and evenness are the `SlowData` fields |
| `slowBreaksPos` | `c4fun` `PIECES` of `psi3fun`, `h2fun` + `XC = 28` | `[0, ½, 1, …, 4, 5, 6, 7, 8, 10, 12, 14, 17, 20, 23, 26, 28]`; checked by `tools/check_breaks.py` (§4) |
| `BU1 S` | U1:162 ("`B` the finite set of `x` where one of `ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾, χ⁗, ζ⁗` jumps; `B ⊂ [−34.25, 34.25] ∪ {±57, ±60}`, even") | `±slowBreaksPos ∪ ±{10.25, 16.25, 57, 60} ∪ ±{29 − σ_tip, 32 − σ_tip}` (ζ: `smooth7` clamps at `10.25, 16.25, 57, 60`, `H/DefsCutoff.lean:185`; χ: `σ ∈ {29, 32}`, `:135, 152`) |
| `SymAbout γ θtip` | U1:133 proof ("Evenness: Lemma U:lem:sym, `ξe₁` on the axis"), GS:76 ("`X(0) = 0`: the true curve and `S₁` are symmetric"); Lean `Curve/N1` `cdf_symmetric` (PLAN R1) | `γ(s, θtip − θ) = conj γ(s, θtip + θ)`. **Needed** for the openness of 𝒪_GS (finding N-1) |
| `OGS S I γ θtip` | U1:131 ("the set `𝒪_GS` of `P` at which (GS°) holds"), U1:125, GS:40 | `{(t, λ, ξ) : t ∈ I, λ > 0, GSoAt …}`; `α` does not enter `Γ_P` |
| `graphLemma_statement` | U1:130–134; GS:107–111 (first sentence) | `𝒪_GS` open; `∃ V` open `⊇ 𝒪_GS × [−60, 60]` and `𝒰` `C^∞` on `V` such that every (GS°)-type tip chart (`θ(0) = θtip`, `|ku| < 1`) of `Γ_P`, `P ∈ 𝒪_GS`, has graph function `𝒰(P, ·)` on `[−60, 60]`; `𝒰(P, −x) = 𝒰(P, x)`. The **lift** (C4): the chart is `θ ↦` curve parameter with `Γ_P(θ(x)) = Ψ(x, u(x))` (`IsTipChart`), no injectivity of `Ψ`. **Uniform `ε′` past ±60** (C4): `V` open contains `𝒪_GS × [−60, 60]` |
| `gsGap_open_statement` | U1:131 ("the same holds for (GS) with a gap"); GS:108 second sentence | GS with `c₁ < ½`, `c₂ < 1` at `P₀` ⇒ GS at all `P` near `P₀` |
| `cMod j P` | U1:140 (`c_j(P) = ⟨χ(𝒰(P;·) − αψ̂₃ − α²ĥ₂), f_j⟩_ρ`); `H/DefsEnergy` `Constraints`, `f1, f2, D.f3`, `ipRho` (half line, WP-8) | via `gsU` (unique on `[−60, 60]`; the integrand lives on `[0, 32 − σ_tip] ⊂ [0, 34.25]`) |
| `mMod`, `rMod` | U1:155 | `m_{1j} = λ∂_λc_j`, `m_{2j} = −λ∂_ξc_j`, `m_{3j} = ∂_αc_j`; `r_j = λ⁴∂_tc_j − (λ/4)∂_λc_j + λ̃α∂_αc_j`; partials by `fderiv` |
| `AMod` | U1:155 ("Put `𝒜 = −(mᵀ)⁻¹ r`") | `−((mMod P)ᵀ)⁻¹ *ᵥ rMod P`; entries `(a, b, β)` with `b = b_frame` |
| `OMod` | U1:145 (`𝒪 := {P ∈ 𝒪_GS : (m_ij(P)) invertible}`) | `det ≠ 0` |
| `modField` | U1:138 (eq. `U:eq:ode`) | `= Lift.frameField λ̃ (AMod·0) (AMod·1) (AMod·2)` (WP-15b, compiled) |
| `modulation_a_statement` | (P2′)(a), U1:145; proof U1:151–155 | (hyp. `Continuous D.f3`, N-6) `OMod` open; `c_j` `C^∞` on `{(t,λ,ξ) ∈ 𝒪_GS}`; `AMod` `C^∞` on `OMod`; along *any* path with `P′ = modField(P)` (within any set `s`) in `OMod`, `(c_j ∘ P)′ = 0`. Pointwise, so stronger than "every C¹ solution keeps `c_j` constant" |
| `modulation_b_statement` | (P2′)(b), U1:146; proof U1:156 | from `P₁ ∈ OMod` with `c_j(P₁) = 0`: `∃ τ_mod ∈ (τ₁, ∞]` (EReal) and a solution on `[τ₁, τ_mod)` (one-sided at `τ₁`) in `OMod` with `c_j ≡ 0`; every solution on `[τ₁, T)` from `P₁` has `T ≤ τ_mod` and equals it (uniqueness + maximality) |
| `modulation_c_statement` | (P2′)(c), U1:147; proof U1:157 | generic in the set: the flow lives on `I = (t₀, T_end)`, `T_end : EReal` (covers `T_max = ∞`); for `𝔅` with `ContSet` (`𝔅 ⊆ OMod`; `|𝒜| ≤ c̄` on `𝔅`, the modulation lemma; `|α| ≤ α_max` on `𝔅`; `𝔅 ∩ {s₀ ≤ t ≤ s, λ ≥ ℓ₀}` closed for `t₀ < s₀`, `s < T_end`, `ℓ₀ > 0`), a solution on `[τ₁, τ_m)`, `τ_m < ∞`, staying in `𝔅` and not continuable in `𝒪` past `τ_m` has `T_end ≠ ∞` and `t(τ) → T_end`. `T_max = T_end − t₁`; `T_max = ∫λ⁴` is `t′ = λ⁴` (not restated) |
| `BmodSet`, `Bmod_closed_statement` | BSt:44 (`𝔅_mod = {P : GS(P), validity box, B1(b)}`); `H/BSMembers.lean:165` `ValidityBox` | with B1(b) replaced by `Λ ≤ Λ̄` for a constant `Λ̄` (finding N-2); closedness on the slabs, as (c) needs; in (c) use `BmodSet ∩ {t ∈ I, λ > 0}` (same slabs) |
| `U1_statement` hyps | U1:164–166: (S4.1)–(S4.3), `τ′ < τ_mod`, (GS) and (G) at `P(τ)` | `IsCDF I γ` (S4.1 via C-1 and Lean T4), `SymAbout`, `SlowData5`, abstract `Aa, Ab, Aβ` `C^∞` on an open `𝒪` (instantiated by `AMod` on `OMod`, (P2′)(a)), the path solving `U:eq:ode` on the **closed** `[τ₁, τ′]` (one-sided; the `τ₁` endpoint, C4), (GS°) at every `P(τ)` (weaker than (GS): stronger theorem). (G) is not needed for (a), (b) (it is for (d), deferred, §7) |
| U-1 (a) path | U1:167 "`t, λ, ξ, α ∈ C¹`, `a, b, β ∈ C¹`" | stated as `C^∞` on `[τ₁, τ′]` (C4 "`P ∈ C^∞`"; WP-15b `contDiffOn_of_ode`) |
| U-1 (a) chart | U1:167 "`u(τ,x) = 𝒰(P(τ); x)`: every `∂ₓᵏu`, `∂_τ∂ₓᵏu = ∂ₓᵏ∂_τu` continuous on `[τ₁,τ′] × [−X_S, X_S]`; `u` even" | `∃ W` open `⊇ [τ₁,τ′] × [−60,60]`, `uC` `C^∞` on `W` (implies all mixed partials continuous and commuting), equal on `[−60, 60]` to every (GS°) chart at `P(τ)`, even |
| U-1 (a) `w` | U1:167 "`∂ₓᵏw`, `∂_τ∂ₓᵏw` (`k ≤ 4`) continuous; `∂ₓ⁵w` continuous on `[τ₁,τ′] × ([−X_S,X_S]∖B)` and bounded; `g‴`, `v‴` Lipschitz in `x` uniformly in `τ`; on `OR ∪ [28,60]` `g` is `C^∞`" | `k ≤ 4`: `dxk k w`, `dxk k wτ` continuous on the rectangle, `HasDerivWithinAt (σ ↦ ∂ₓᵏw(σ,x)) (∂ₓᵏw_τ)` in `[τ₁,τ′]` (this is `∂_τ∂ₓᵏ = ∂ₓᵏ∂_τ`); `k = 5`: `HasDerivAt` of `∂ₓ⁴w` off `B`, continuity off `B`, bound; Lipschitz of `∂ₓ⁴w` uniformly; on `[τ₁,τ′] × (28, 60]` every `∂ₓˡw` jointly continuous. `wτ := derivWithin` in `τ` within `[τ₁, τ′]` |
| U-1 (a) equations | U1:167 "the `w`-equation and the `v`-equation (T1)–(T12) hold pointwise on `[τ₁,τ′] × ([−X_S,X_S]∖B)`" | `∂_τw = Lw + Φ_F + N(w) + M` (WP-16 `wRHS`, `M` at `b_graph = −b_frame`) at every `x ∈ [−60, 60]`, and `∂ₓ(wRHS) = ∂ₓw_τ` on `(−60, 60)`. The T1–T12 split is algebra of WP-21 |
| `U1_jet4_statement` | U1:167 ("`g, v ∈ C³` …, `g⁗, v⁗` bounded and continuous off `B`"); ei:129; K6 `Jet4` | for every `τ`: `Jet4 10.25 60 (BU1 S) v₀…v₄` with `v_j = ∂ₓʲ(ζ w′)`; `v_j(10.25) = v_j(60) = 0`, `j ≤ 3`; `v₄` bounded off `B`. The K6 theorems take exactly these hypotheses (`K6/T1.lean:21`, `HairT13.lean:51`) |
| U-1 (b) | U1:168–169 | `A² = shapeRhoSq w 0`, `B² = shapeRhoSq w 2`, `V₀² = VSq w 0`, `V₂² = VSq w 2` (WP-8): each `C¹` on `[τ₁,τ′]` with derivative `2⟨χw_τ, w̃⟩_ρ`, `2⟨(ρw̃″)″/ρ, χw_τ⟩_ρ`, `2⟨v, v_τ⟩_W`, `2⟨D₂v, v_τ⟩_W`, `D₂v = v⁗ − 2ψ′v‴ + (ψ′² − ψ″)v″` (U1:169, `ψ′ = dpsi`); `Λ` `C¹`; the level-0 integration by parts `⟨v, ζf′⟩_W = −∫(Wζv)′f` for `f ∈ C¹` |

## 3. Hypotheses and where the paper proves them

| Hypothesis (Lean) | Paper | Status |
|---|---|---|
| `IsCDF I γ` | (S4.1): C-1 identification `C1_identification_v44.tex`; Lean T4 (`Curve/Lift`) + glue `OfFlow` | Lean (glue not compiled, K5_VERDICT H7) |
| `SymAbout γ θtip` | U:lem:sym [Lean (Sy), `Curve/N1` `cdf_symmetric`] | Lean, via glue |
| `SlowData5` | U1:188, U1:203 "read, not re-derived" (`c4fun.py`); certificates of `c4fun` (`jumps` removed to order 4) | data: field of the numerical record (`Num`), RC3 checks `B` |
| `Aa, Ab, Aβ` `C^∞` on open `𝒪`, path in `𝒪` | (P2′)(a), (b) [hand]; Lean: this package's `modulation_a/b_statement` (WP-19) | statement here |
| ODE on closed `[τ₁, τ′]` | (P2′)(b) | statement here |
| (GS°) at `P(τ)` | (GS) member of BS, GS:113–117 [hand]; GS-1 at `τ₁` [cert] | WP-22/28 |
| `𝔅 ⊆ OMod` (Neumann `ν ≤ 0.0466`) | U1:155 [R] (`MOD_IBP.md`) | WP-20 (modulation lemma), hypothesis of (c) |
| `|𝒜| ≤ c̄` on `𝔅` | U1:157 "the modulation lemma bounds `|a|,|b|,|β|`" (`MOD_IBP.md` final inequalities) [R] | WP-20, hypothesis of (c) |
| closedness of `𝔅` | U1:157 + GS-4 limit argument (GS:116) [hand] | `Bmod_closed_statement` (WP-19) |

## 4. Fidelity of `B` (RC3 target "`B` = breakpoints of `c4fun.py`")

`tools/check_breaks.py` imports `psi3fun`, `h2fun` read-only (the modules `c4fun` wraps, `c4fun:9–12`), lists
`PIECES[i].a, .b` and `XC`, and compares with the Lean literal list parsed from `U1/Defs.lean`. Output in
`logs/check_breaks.log`. Both modules have the same 20 pieces (`[0,½],…,[3½,4],[4,5],…,[7,8],[8,10],[10,12],[12,14],
[14,17],…,[26,28]`) and `XC = 28` [read, run 07:4x]; the extension `x ≥ 28` is `c1·Σ a_j s^{A−4j} + c2·E(s)`,
`s = x + STIP = x − 2.249…`, smooth for `x > 2.25`, so `O = (27, ∞)` for the last piece.

`0 ∈ B`: the even extension of the first piece has `u′(0) = u‴(0) = 0` (`c4fun:4`, `Hl[0]`) but `u⁽⁵⁾(0) ≠ 0` in
general, so `ψ̂₃⁽⁵⁾` jumps (odd) at `0`. The text's `B` is consistent with this (`B ⊂ [−34.25, 34.25]`).

## 5. K5 C4 wording items: how the Lean statement carries each, and the text sentence owed

| C4 item | Lean | Text sentence for the next text round (not applied; new files only) |
|---|---|---|
| U:lem:graph must state the lift (S₁ self-crosses) | `graphLemma_statement` is about tip charts `(u, θ)`, `Γ_P(θ(x)) = Ψ(x, u(x))`, unique among charts with `θ(0) = θ_tip`, `|ku| < 1`; no inverse of `Ψ` | U1:133: replace "Write `Ψ⁻¹∘G = (X,N)` near the arc (well defined …, locally)" by "Let `θ(x)` be the parameter of `Ψ(x,u(x))` on `Γ_{P₀}`. The foot-point equation `⟨G(P,θ) − S₁(x), T(x)⟩ = 0` has `∂_θ = (1 − ku)/θ′ ≠ 0` at `(P₀, θ(x), x)`; the implicit function theorem gives a smooth root `Θ(P, x)` near each point, roots in a window of fixed width around the continuous reference `θ(x)` are unique, and compactness of `[−60,60]` glues them. `Ψ` is never inverted globally (it is not injective on any tube over `[−60,60]`, since `S₁` self-crosses)." Same in GS:110 |
| `P ∈ C^∞` | U-1 (a): path and `𝒜∘P` `C^∞` on `[τ₁,τ′]` | U1:167 (a): "`t,λ,ξ,α ∈ C^∞` and `a,b,β ∈ C^∞` on `[τ₁,τ′]` (bootstrap: `P ∈ C^k ⇒ 𝒜∘P ∈ C^k ⇒ P ∈ C^{k+1}`)"; U1:156 "(b) … the solution is `C^∞`" |
| the `τ₁` endpoint | ODE and all conclusions within the closed `[τ₁,τ′]`, one-sided at `τ₁` | U1:146 (b) and U1:166: "derivatives at `τ₁` are one-sided; the path extends past `τ₁` as a solution of the same smooth ODE, and the chart, being defined on an open set of `(t,λ,ξ,x)`, extends with it, so the identities of (b) hold at `τ₁` as one-sided derivatives" |
| uniform `ε′` past ±60 | `V` open `⊇ 𝒪_GS × [−60,60]`; in U-1 `W` open `⊇ [τ₁,τ′] × [−60,60]` | GS:110: "…for `P` near `P₀`, with an interval containing `[−60−ε′, 60+ε′]`; over a compact set of `P` (e.g. `P([τ₁,τ′])`) `ε′` can be taken uniform (tube lemma)" |
| `b_graph = −b_frame` | `U1_statement` uses `wRHS … (−Ab ∘ P) …`, i.e. `M` with `b_graph = −b`; WP-16 convention | U1:140 after "The sign of `b` is fixed by this formula": "With `T_S = e^{iθ}`, `⟨e₁, ν⟩ = −sin θ`, so the `b` of the graph equation (`EI_SPEC.md` §2.1, `ei:64`, `+b(sin θ + u′cos θ/al)`) is `−b`; the verifier uses only `|b|`." |

## 6. Findings (new, from writing the statements)

- **N-1 (wording, needed for a correct proof).** The openness of `𝒪_GS` (U1:131, GS:108 "GS° holds for `P` near
  `P₀`") needs the tip condition `θ(0) = θ_tip` at nearby `P`, i.e. `Γ_P(θ_tip)` on the normal line of `S₁` at its tip
  (the real axis). This holds because the flow is symmetric and `ξ` is real; without symmetry it is false (a generic
  perturbation moves the point off the axis). WP-15b reached the same point ("not proved, and not claimed"). Lean:
  hypothesis `SymAbout γ θtip`. Text: add "(by symmetry, Lemma U:lem:sym, `Γ_P(θ_tip)` is on the axis for every `P`)"
  to U1:133 and GS:110.
- **N-2 (wording).** BSt:44 defines `𝔅_mod` with member B1(b), `Λ ≤ L(τ) + 2C′`, which depends on `τ`, not only on
  `P`; (P2′)(c) treats `𝔅_mod` as a closed set of `P`. Its proof (U1:157) uses B1(b) only to bound `B = ‖w̃″‖_ρ`, so
  any constant `Λ ≤ Λ̄` (e.g. `Λ̄ = max L + 2C′`) serves. Lean: `BmodSet … Λbar`, constant. Text: "B1(b) in the
  τ-free form `Λ ≤ Λ̄ := sup_τ L(τ) + 2C′`".
- **N-3 (hypothesis made explicit).** (P2′)(c)'s compactness uses `|α| ≤ 5·10⁻⁴` (box) and `λ` bounded below via
  `|a| ≤ c̄`; both are in the generic hypotheses. `𝔅 ⊆ 𝒪` (Neumann) and `|𝒜| ≤ c̄` are WP-20 inputs, not proved here.
- **N-4 (text precision).** U1:167 says `u ∈ C^∞`-type regularity "on `[τ₁,τ′] × [−X_S, X_S]`"; the proof (U1:188)
  needs `𝒰` smooth on a neighbourhood (for `∂ₓ` at `±60` and for `∂_τ` at `τ₁`); the Lean statement gives the open
  `W`. Covered by C4 items "endpoint" and "ε′".
- **N-6 (Lean data gap).** WP-8's `SlowData` has no regularity field for `f₃ = χF − aη₁ − bη₃`
  (`step3_proof_v32.tex:124`); `c₃` integrates against it. The (P2′) statements assume `Continuous D.f3`. RC3/WP-20:
  add it as a `SlowData5` field once `f₃`'s construction is read (it is continuous: `χ ∈ C³`, `F`, `η_j` smooth).
- **N-5 (B, regularity of `χ`).** The Lean `chi` (`H/DefsCutoff.lean:152`) is not even (`χ = 1` for `x ≤ 29 − σ_tip`,
  including `x < 0`); the text's `χ` is. Harmless: every use is on the half line `[0, 32 − σ_tip]` (`ipRho`), where
  near `x = 0` `χ = 1`. `BU1` includes the mirrored `χ` points to match U1:162 literally.

## 7. Not in WP-19-S (deferred, with owner)

- U-1 (b), last item: "the integrations by parts of `MOD_IBP.md`" (test functions `χ f_j ρ ∈ C³`) — WP-20.
- U-1 (c) beyond regularity (Agmon, `(F:eq:star)` at every τ) — WP-24-S; its regularity input (`∂ₓˡw` jointly
  continuous on `(28, 60]` for every `l`) **is** in `U1_statement`.
- U-1 (d) and the (G) half of U:lem:graph (ray-chart height `𝓗`, slope `f`, `z^A_k`) — WP-23-S (Lemma S(A)).
- The T1–T12 split of the `v`-equation — WP-21 (algebra).
- `Lop = dF(0)` (R_WP15_16 F1), `1 − ku₀ ≠ 0` guards (F2): not needed by these statements (the `w`-equation is an
  identity in which `F(u₀)` cancels); WP-21b.

## 8. RC3 checklist (for the reviewer)

1. `SlowData5` vs `c4fun` (pieces, `XC`, evenness, `C⁴`); `check_breaks.log`.
2. `BU1` vs U1:162; the `Jet4` instance uses `BU1` (text's `B`; a smaller `B` would also do).
3. Each row of §2 against the text line; especially the reading of "`∂_τ∂ₓᵏu = ∂ₓᵏ∂_τu`" as `HasDerivWithinAt` of
   `∂ₓᵏw` with value `∂ₓᵏ(w_τ)`, and `wτ` as `derivWithin` on `[τ₁, τ′]`.
4. Sign: `M` at `−Ab`.
5. No vacuity: hypotheses of `U1_statement` are satisfiable (K5_VERDICT §1 witness: stationary circle over
   `lineShrinker`, needs a `SlowData5` instance, e.g. `ψ̂₃ = ĥ₂ = 0`, `f₃ = 0`; for `modulation_*` the set `OMod`
   may be empty for such data: the statements are then trivially true, which is acceptable for (b), (c) only because
   (a) and the Neumann input (WP-20) make `OMod ∋ P₁` a real condition).
6. D-4 route (ei:129) for 21c: `Jet4` gives `v⁗` off `B` only; the level-2 Gårding step needs `D₂v ∈ L²`, which the
   statement provides (bounded off `B`).
