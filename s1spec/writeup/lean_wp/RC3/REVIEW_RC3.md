# RC3: review of WP-19-S (statements of (P2′) and Theorem U-1, `SlowData5`, the `Jet4` link) and the D-4 route

26 Nov 2026. Reviewer: Fable, not a writer of WP-19-S. Read-only on Lean sources; no Lean compiled (no `lean`, no
`lake`); nothing written outside `lean_wp/RC3/`. Two python runs under an 800 MB limit, nice 19
(`tools/rc3_breaks.py`, `tools/rc3_d4_form.py`; logs in `logs/`).

**Verdict for WP-21c: GO WITH FIXES.** The regularity class is the right one: `v = ζw′ ∈ K6.Jet4 10.25 60 B` with
`v, v′, v″, v‴ = 0` at both ends and `v⁗` bounded off `B`, which is exactly what `EIS.EIReg` already yields
(`EI/SupsReg.lean:89, 121, 129, 68, 107`), is enough for every level-2 term. **D-4 is decided: neither route.** The
level-2 Gårding step needs neither six derivatives nor a density argument; in the form the lemma uses,
`⟨D₂v, L₁v⟩_W`, it is one flux identity whose flux contains `v, …, v‴` only (§4, [sym] residual 0). No fix is needed
before 21c starts. The fixes are on the WP-19-S side and must be made before the WP-19 proofs: one hypothesis that
cannot be discharged as written (F-1, `SymAbout` for all times), the `EIReg (−1, 61)` bridge (F-2 = RC2 E-2, still
open), and small items. Nothing here says step 3 is closed, in Lean or on paper.

Labels: [read] read in the file today; [meas] recomputed today; [sym] sympy run today; [hand] my argument, not
machine-checked; [rep] from a report; [est] estimate.

Short names: `U/` = `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/U1/`; `H/` = `…/CWFlow/Hairclip/`;
`v44/` = `/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`; `U1` = `v44/U1_regularity_v44.tex`;
`ei` = `v44/ei_lemma_v4c_v44.tex`; `V/` = `/home/claude/s1spec/step3nl_v4c/`; `c4fun` = `V/agent_int/v3/c4fun.py`.

## 0. What was reviewed

- Lean, read in full: `U/Defs.lean`, `GraphStatement.lean`, `ModStatement.lean`, `U1Statement.lean`, `Check.lean`
  (615 lines). [meas] All five are byte-identical to `lean_wp/WP19S/snap/` and to commit 40142fe (`git diff` empty);
  token scan clean (`sorry`, `axiom`, `native_decide`, `maxHeartbeats`, `admit`, `unsafe`, `implemented_by`: none);
  `int_lint.py`: 0 hits in 5 files. They are imported by `H/All2.lean:85–89`.
- Lean, read for the consumers: `H/K6/EIStatement.lean:36–125` (`Jet4`, `T1/T3_level0_statement`), `K6/IBP.lean:50–55`
  (`integral_eq_of_flux`), `H/EIS/Hyp.lean:33–41` (`EIReg`), `EIS/Defs.lean:240–262`, `EIS/EIStatement.lean:45–66`,
  `H/EI/SupsReg.lean` (all), uses of `EIReg` / `O61` in `H/EI/*` (grep), `H/EnergyV0Statement.lean`,
  `H/K5JoinStatement.lean:47–61`, `K5JoinV2Statement.lean:45–70`, `H/Lift/PathSmooth.lean:154–157`,
  `H/DefsChart.lean:59–99`, `DefsEnergy.lean:38–153`, `DefsCutoff.lean:60–64, 135–158`, `Shrinker.lean:59–72`,
  `GraphOpDefs.lean:197–204`, `Curve/Arclength.lean:428–435`, `Curve/N1.lean:260–265`.
- Texts: `U1:120–205`; `ei:33–41, 60–80, 125–135, 151`; `v44/bootstrap_v44.tex:40–46`; `v44/continuation_v44.tex`
  (lines 28, 52–58, 88–95); `writeup/step3_linear_certificate.tex:46–53`.
- Verifier: `c4fun` (all 137 lines; sha 2b9ded5d…, pinned 6 times in `FINAL_manifest_v38.json` [meas]);
  `V/agent_int/v2/int_garding.py:1–55`.
- Records: `lean_wp/WP19S/WP19S_REPORT.md`, `WP19S_DESIGN.md`, `tools/check_breaks.py`, `logs/check_breaks.log`;
  `lean_wp/RC2/REVIEW_RC2.md` (E-1, E-2, X-2); `lean_plan/PLAN_CORE_v2.md`.
- Not checked: the compile logs' `#print` output against the sources (not re-read line by line); the K5 verdict's
  non-vacuity witness for the U-1 hypotheses [rep]; `MOD_IBP.md`; the Neumann bound; `GS_lemma_v44.tex` beyond the
  lines quoted in the design; that `sup_τ L(τ)` is finite (N-2) numerically.

## 1. Breakpoints: `B` against `c4fun` [meas]

`tools/rc3_breaks.py` imports `c4fun` itself (the writer's `check_breaks.py` imports only `psi3fun`, `h2fun`).

| Check | Result |
|---|---|
| `C4.pieces` of `PSI` and of `H2`: 20 pieces, exact endpoints, contiguous from 0 | yes, both |
| endpoints and `XC` equal to Lean `slowBreaksPos` (`U/Defs.lean:31–32`) | yes: `0, ½, 1, 3/2, 2, 5/2, 3, 7/2, 4, 5, 6, 7, 8, 10, 12, 14, 17, 20, 23, 26, 28` |
| the Hermite correction on a piece is one polynomial on the whole piece (no interior breakpoint) | yes: `corr` evaluates `HB[(side,d)]` in `h = (x − a)/L` over the piece (`c4fun:84–92`); all 10 basis lists have length 10 (degree 9) |
| even reflection at `0`: `Hl[0]` corrects orders 1 and 3 only (`c4fun:71`) | yes; so `u′(0) = u‴(0) = 0` and `u⁽⁵⁾` jumps at 0 in general: `0 ∈ B` is right |
| extension on `x ≥ 28`: `c₁Σa_j s^{A−4j} + c₂E(s)`, `s = x + STIP`, `STIP = −2.2490776511…` (`c4fun:52–65`) | smooth for `x > 2.2491`; the Lean piece `[28, ∞)` with `O ⊇ [28, ∞)` is satisfiable (`O = (27, ∞)`) |

So `SlowData5.psi3_piece`, `h2_piece` (`U/Defs.lean:44–46`) hold for the functions of `c4fun` [hand, from the code
structure], with the exact jet mismatches (the arb balls of `c4fun` enclose them). The verifier evaluates the pieces
through `u_box`/`jets_any` only, with no further breakpoints.

`BU1 S` (`U/Defs.lean:53, 57–58`) = `±slowBreaksPos ∪ ±{10.25, 16.25, 57, 60} ∪ ±{29 − σ_tip, 32 − σ_tip}`. Against
`U1:162`: `ζ⁗` jumps at `10.25, 16.25, 57, 60` (`smooth7` is the degree-7 polynomial clamped, `DefsCutoff.lean:60–64`,
`C³`); `χ⁗` at `σ ∈ {29, 32}`; `ψ̂₃⁽⁵⁾, ĥ₂⁽⁵⁾` at `slowBreaksPos`. Under `SigmaTipBox` the set lies in
`[−34.25, 34.25] ∪ {±57, ±60}` as the text says. It is a superset of what `v = ζw′` needs on `[10.25, 60]`
(`{10.25, 12, 14, 16.25, 17, 20, 23, 26, 28, 57, 60}`); a superset is harmless (`Jet4`, `EIReg` take any finite `B`;
`EIReg.zB` holds by `Check.lean:36`). **Fidelity target "`B` = breakpoints of `c4fun.py`": met.**

Side remark [read]: `f₃ = χF − aη₁ − bη₃` has its own breakpoint at `x = 4c ≈ 4.0000018`
(`step3_linear_certificate.tex:53`, `η_j ∝ (1 − s²)⁴`, `s = x/(4c)`), not in `B`. This is correct: `f₃` is a test
function of the constraints, it does not enter `w`. It matters only for F-3.

## 2. Statement ↔ text, row by row

| Lean | Text | Result |
|---|---|---|
| `SlowData5` (`Defs:44`) | `U1:188`, `c4fun:1–6` | faithful (§1) |
| `OGS`, `gsU` (`Defs:82, 87`) | `U1:125, 131` | faithful. `gsU` is a choice, unique on `[−60, 60]` (WP-8 `tipChart_unique`), arbitrary outside; every use reads it on `[0, 60]` only (§5) |
| `graphLemma_statement` (`Graph:37`) | `U1:130–134`, GS:107–111 | faithful, stronger where the text is loose (lift, open `V`). Needs F-1 |
| `gsGap_open_statement` (`Graph:49`) | `U1:131` | faithful. Needs F-1 |
| `cMod, mMod, rMod, AMod, OMod, modField` (`Mod:46–85`) | `U1:138–140, 145, 155` | [hand] re-derived: `dc_j·modField = r_j + a m_{1j} + b m_{2j} + β m_{3j}` with `modField = (λ⁴, −(¼−a)λ, −λb, λ̃α+β)` (`PathSmooth:157`), and `Σ_i x_i m_{ij} = −r_j ⇔ x = −(mᵀ)⁻¹r`. Indices and signs agree |
| `modulation_a_statement` (`Mod:92`) | (P2′)(a) | faithful; the last clause holds for any `s` (chain rule with `c_j` differentiable at `P τ`). Needs F-1, F-3 |
| `modulation_b_statement` (`Mod:106`) | (P2′)(b) | faithful (existence, `c_j ≡ 0`, maximality + uniqueness in one clause) |
| `ContSet`, `modulation_c_statement` (`Mod:122, 139`) | (P2′)(c), `U1:157` | [hand] true as stated without maximality of `T_end`: if `t(τ) → t* < T_end`, the slab `{t(τ₁) ≤ t ≤ t*, λ ≥ ℓ₀}` is closed, `λ, ξ, α` are bounded by `modBound`, `alphaBound`, so the path stays in a compact subset of `OMod` and continues, against the hypothesis; `T_end = ⊤` falls under this case. Faithful |
| `BmodSet`, `Bmod_closed_statement` (`Mod:157, 164`) | `bootstrap_v44.tex:44`, `U1:157` | faithful with N-2 (§3) |
| `U1_statement` hypotheses (`U1S:188–199`) | `U1:164–166` | same hypothesis block as the reviewed `k5_join_v2_statement` (`K5JoinV2Statement.lean:56–65`), with (GS°) in place of an explicit chart. Weaker than the text ((GS°) not (GS), no (G)): a stronger theorem. Needs F-1 |
| `U1Concl.path_smooth … u_even` (`U1S:89–105`) | `U1:167` first half | faithful; `C^∞` and the open `W` are the K5 C4 strengthenings |
| `w_cont, w_tau, w_d5, w_d5_cont, w_d5_bdd, w_lip, w_far` (`U1S:107–124`) | `U1:167` | faithful. `w_tau` is the right reading of "`∂_τ∂ₓᵏ = ∂ₓᵏ∂_τ`" |
| `w_eq`, `w_eq_x` (`U1S:126–137`) | `U1:167` last sentence | `w_eq_x` is stated at every `x ∈ (−60, 60)`, including `B`. [hand] This is true: `wRHS(τ, ·) = w_τ(τ, ·)` on `[−60, 60]` by `w_eq`, and `w_τ = u_τ − α′ψ̂₃ − (α²)′ĥ₂` is `C⁴` in `x`; the jumps of the single terms cancel. No guard on `1 − ku₀` is needed: `NAt = F(u₀+w) − F(u₀) − Lw` and `PhiF = F(u₀) − …` (`GraphOpDefs.lean:197–204`) cancel `F(u₀)` as written, junk or not. Sign: `−Ab` for `b_graph`, as R_WP15_16 confirmed |
| `v_jet4, v_ends, v4_bdd` (`U1S:139–150`) | `U1:167`, `ei:129` | faithful; the same functions `iteratedDeriv j (vOf w)` as `EI.reg_jet4_v` (`dxk j (vFun f) (τ, x)` unfolds to `iteratedDeriv j (vOf (f(τ, ·))) x`) |
| `A_deriv … Lam_deriv` (`U1S:152–177`) | `U1:169` | [hand] factors: derivatives of the squares, so `2⟨·,·⟩`; `Lam = A² + εB² + μ(V₀² + ε_I V₂²)` (`DefsEnergy.lean:135, 146, 150`) gives the sum in `Lam_deriv`. `D2v` (`U1S:58`) equals `EIS.D2v` (`EIS/Defs.lean:252`): `psiP2 = deriv dpsi` (`K6/HairWeight.lean:102`). `rhsB`: `ipRho` is the half-line integral cut at `32 − σ_tip`; the boundary terms at `0` vanish by evenness, at `32 − σ_tip` by `χ`. Faithful |
| `ibp0` (`U1S:179`) | `U1:169`, `ei:74` (I10) | faithful |

Design record: `WP19S_DESIGN.md` §1 and §2 name a statement `U1_jet4_statement`. It does not exist; the link is the
three fields `U1Concl.v_jet4`, `v_ends`, `v4_bdd` (F-5).

## 3. The report's findings N-1, N-2, N-6 and RC2's E-1, E-2

- **N-1 (`SymAbout`): confirmed, and needed.** (GS°) contains `θ(0) = θ_tip` (`DefsChart.lean:91`). At a nearby
  `(t, λ, ξ)` the chart through the foot-point root still has `θ(0) = θ_tip` only if `Γ_P(θ_tip)` stays on the normal
  line of `S₁` at the tip, the real axis (`Shrinker.tip_tangent`, `sym`). With `γ(t, θ_tip − θ) = conj γ(t, θ_tip + θ)`
  and `ξ, λ` real it does; without symmetry `𝒪_GS` is not open. The text sentence is owed (`U1:133`, GS:110). The
  hypothesis as written is too strong, see **F-1**.
- **N-2 (`Λ ≤ Λ̄`): confirmed.** `bootstrap_v44.tex:44` puts the `τ`-dependent B1(b) into a set of `P`; the proof of
  (c) (`U1:157`) uses B1(b) only to bound `B = ‖w̃″‖_ρ` and needs a closed condition in `P`. The Lean form is the
  correct reading. Obligation that moves to WP-22/28: `BS(τ′) ⇒ P(τ) ∈ BmodSet … Λ̄` needs `Λ̄ ≥ sup_τ L(τ) + 2C′`
  (finite: `L` is the march majorant, `ℓ` the tail one; not checked numerically today). Text sentence owed.
- **N-6 (`f₃`): confirmed.** `SlowData.f3` (`DefsEnergy.lean:75`) has no regularity field. [read]
  `step3_linear_certificate.tex:46–53`: `f₃ = χF − aη₁ − bη₃` with `η₁ = 4s(1−s²)⁴`, `η₃ = (32/3)s³(1−s²)⁴` on
  `s = x/(4c) ≤ 1`, `0` beyond: `f₃ ∈ C³` on the half line, `f₃⁗` jumps at `x = 4c` and at the corners of `χ`. So
  `Continuous D.f3` is true for the real data and is all (P2′) needs; `U1:169` ("test functions `χf_jρ ∈ C³`") needs
  `C³`. See **F-3**.
- **E-1 (open `I`, open `𝒪` at `t₁`): resolved in Lean, text item stands.** `IsCDF` carries `isOpen`
  (`Arclength.lean:429`); `OGS ⊆ {t ∈ I}`; `modulation_c_statement` takes `I = (t₀, T_end)`; `U1_statement` takes the
  ODE one-sided on the closed `[τ₁, τ′]` and returns an open `W`. The discharge needs the flow on a two-sided
  neighbourhood of `t₁`, which the Lean flow from `Γ₀` gives because `t₁ > 0` (C-1). `U:lem:graph` and (P2′)(a) in the
  text are still one-sided in `t` (`U1:133, 145`); sentence owed, as RC2 said.
- **E-2 (chart past 60 against `EIReg` on `(−1, 61)`): half resolved, half open.** Resolved: `U1Concl` exports the
  chart function (`uC`, `u_smooth`, `u_gsU`, `U1S:96–103`), which `k5_join_v2` did not. Open: `EIReg.w4` asks for
  `w ∈ C⁴` on `(−1, 61)` (`EIS/Hyp.lean:34`) and every level-0 file uses that interval by name (`EI/L0Reg.lean:27`
  `O61`; 80 occurrences in 20 files [meas]). `U1Concl` gives `uC(τ, ·)` smooth only on some `(−60 − δ, 60 + δ)`, `δ > 0` from the open
  `W` (uniform in `τ` by compactness, but not `≥ 1`). So `EIReg D (BU1 S) (w(τ, ·))` does **not** follow from
  `U1Concl`. See **F-2**.

## 4. D-4: the level-2 Gårding step without six derivatives [sym]

`ei:129` writes the step as `⟨v″, (L₁v)″⟩_W` and then uses the Gårding form of `M₁` on `z = v″`; written that way it
needs `v⁽⁶⁾`, and the text repairs it by density in `𝓗 ⊂ H⁴`. The lemma only uses the inequality in the form

`⟨D₂v, L₁v⟩_W ≤ −½V₄² − μ₂V₂² + E₁V₁V₂ + E₀V₀V₂`, `D₂v = (Wv″)″/W`,

and in this form no derivative above `v⁗` occurs. With `L₁ = −∂⁴ + a₂∂² + a₁∂ + a₀`, `c₂ = a₂`, `c₁ = 2a₂′ + a₁`,
`c₀ = a₂″ + 2a₁′ + a₀`, `e₁ = a₁″ + 2a₀′`, `e₀ = a₀″`, `h = ψ′² − ψ″`, `A = 2h − c₂`, and `μ₂ = forms(c₂, c₁, c₀)` as
in `int_garding.py:18–25`, the following holds pointwise wherever `v⁗` exists:

`W·D₂v·L₁v = −½W v⁗² − Wμ₂ v″² + W v″(e₁v′ + e₀v) − ½W(v⁗ + A v″)² + R′`,

`R = R_A + R_B`, `R_A = (Wv″)′f − Wv″f′` with `f = a₂v″ + a₁v′ + a₀v`,
`R_B = −W′v‴² − W″v″v‴ + ½W‴v″² + Wc₂v″v‴ − ½(Wc₂)′v″² + ½Wc₁v″² + WAv″v‴ − ½(WA)′v″²`.

`tools/rc3_d4_form.py` (generic jets for `W = e^{−ψ}`, `a₂, a₁, a₀`, `v`; the `forms()` formula copied from
`int_garding.py`): residuals of both partial identities and of the total are 0; `R` contains `v, v′, v″, v‴` only;
`R′` contains `v⁗` and no `v⁽⁵⁾`; `R = 0` where `v″ = v‴ = 0`; the coefficients use `ψ′…ψ⁗`, `a₂, a₂′`, `a₁…a₁″`,
`a₀…a₀″` (log `logs/rc3_d4_form.log`, RESULT OK).

So for `v ∈ Jet4 a b B` with `v″ = v‴ = 0` at `a` and `b` and `W v⁗²` integrable, `K6.integral_eq_of_flux`
(`K6/IBP.lean:50`, exceptional finite set `B`, `R` continuous on `[a, b]`) gives the inequality after dropping the
square, then `∫Wμ₂v″² ≥ MU2·V₂²` (`NumEIW.MU2`, `EIS/NumW.lean:33`) and Cauchy–Schwarz on the `e₁, e₀` terms. This is
the level-0 proof pattern of K6. All coefficients are smooth (`Shrinker.smooth`).

**Decision.** WP-21c takes the *form route*: no density on `𝓗`, no six-derivative hypothesis (which would be false:
`v⁗` jumps on `B`). The regularity class `Jet4` + end values + bounded `v⁗` is sufficient. `K6.T1_level0_statement`
must not be applied to `z = v″` (it would need `Jet4` of `v″`); a new generic statement is needed (§6). Text
consequence for the next text round, not blocking: the density paragraph of `ei:129` and item (c) of `ei:151` can be
replaced by this identity (it removes one [hand] step); `ei` then needs the identity among its sympy checks.

## 5. Vacuity and junk values

- `SlowData5`: instance `zeroSlow5` (`Check.lean:43`); the real data satisfy it (§1).
- `U1_statement` hypotheses: the same block as `k5_join_v2_statement`, for which the K5 verdict has a hand witness
  [rep]; `SigmaTipBox` holds for `S₁` (`σ_tip ≈ −2.24908`). Not vacuous, **except through F-1** if `γ` is not
  symmetric outside `I`.
- `modulation_*`: vacuously true when `OMod = ∅`; acceptable, since `P₁ ∈ OMod` is a hypothesis of (b) and
  `𝔅 ⊆ OMod` is a field of `ContSet` (WP-20 must supply it; the statement does not hide it).
- `gsU … else 0` (`Defs:88`): every use is under (GS°)/(GS) (`OMod ⊆ OGS`, `BmodSet` has `GSat` first, `U1Concl.u_gsU`
  under the hypothesis). Outside `[−60, 60]` the chosen `u` is arbitrary; `cMod`, `ValidityBox`, `LamOf` read it on
  `[0, 60]` through integrals and interior derivatives only, so no statement depends on the arbitrary part. Two-sided
  derivatives of `gsU` *at* `x = 60` are junk; none is used (the `rect` fields are about `uC`, smooth on `W`).
- Inverses: `(mMod)ᵀ⁻¹` in `AMod` is used only on `OMod` (`det ≠ 0`); `/ρ` in `rhsB` (`ρ > 0`); the denominators
  `1 − ku` inside `K5.wRHS` are covered by (GS°) (`|ku| < 1`), and `1 − ku₀` cancels (§2). `U1Concl` does not export
  `|k·uC| < 1`; it follows from the hypothesis and `u_gsU`, see F-4.
- `dxk 4 (vFun …)`, `dxk 5 w` at points of `B` are `deriv` junk; they occur only under `x ∉ B` or inside integrals.

## 6. What WP-21c assumes

**21c assumes `EIS.EIReg D B w` exactly as the level-0 theorem does, at one time, in the pairing form of
`EIS.EI_level2_statement` (`EIS/EIStatement.lean:57`, unchanged), and nothing more.** From it 21c uses the proved
`EI.reg_jet4_v` (`v ∈ Jet4 10.25 60 B`), `v_jet_zero_left/right` (`v^{(k)} = 0` at `10.25` and `60`, `k ≤ 3`),
`reg_v4_bound`, `reg_W_v4_sq` (`V₄ < ∞`), and the `JoinReg`/`JoinSplit` facts on `u₀⁽⁵⁾` and `v‴, v⁗`. It does not
assume six derivatives, `v ∈ H⁶`, or density; it does not use `U1Concl` and does not wait for the F-2 bridge. Two new
generic statements, K6 style, reviewed before their proofs as usual:

1. `T1_level2_statement`: for `a ≤ b`, `WJet4 a b W P₁ P₂ P₃ P₄`, `a₂ ∈ C²`, `a₁ ∈ C²`, `a₀ ∈ C²` on `[a, b]` (as `C1J`
   chains), `Jet4 a b B v₀…v₄`, `v₂ = v₃ = 0` at `a` and `b`, `W v₄²` interval integrable:
   `∫W·(v₄ − 2P₁v₃ + (P₁² − P₂)v₂)·(−v₄ + a₂v₂ + a₁v₁ + a₀v₀) ≤ −½∫Wv₄² − ∫W μ₂ v₂² + ∫W v₂(e₁v₁ + e₀v₀)`,
   `μ₂ = mu1Form(P₁..P₄, a₂, a₂′, a₂″, 2a₂′ + a₁, 2a₂″ + a₁′, a₂″ + 2a₁′ + a₀)`, `e₁ = a₁″ + 2a₀′`, `e₀ = a₀″`.
   Flux: §4. (`v₀ = v₁ = 0` at the ends is not needed for this step.)
2. `energyV2_identity_statement` (extends WP-17, no PDE): for `W` a `WJet2`, functions `v_j(τ, x)` (`j ≤ 4`) with
   `Jet4 a b B` at each `τ`, `q, q₁, q₂` with `q(τ, ·) ∈ C²([a, b])`, `v₂` and `q₂` continuous on
   `[τa, τb] × [a, b]`, `∂_τ v₂ = q₂` on the open `τ`-interval, and `q = q₁ = 0` at `a` and `b` (or `v₂ = v₃ = 0`
   there): `∫W v₂²` has derivative `2∫W·D₂v·q` within `[τa, τb]`, continuous. Proof: WP-17's argument for
   `2∫W v₂ q₂`, then one flux identity at fixed `τ` with `R = W v₂ q₁ − (W v₂)′q` (`U:lem:ibp`). WP-19 then proves
   `U1Concl.V2_deriv`, `V2_cont` (`U1S:167–170`) by instantiation; 21c should not prove them twice.

Everything else at level 2 (T₂…T₆, `Σ_Z`, `R₅`, the modulation terms) is pointwise off `B` plus Cauchy–Schwarz with
`‖D₂v‖_W ≤ V₄ + 2Ψ₁V₃ + Ψ₂V₂`; the highest derivative of `w` is `w⁽⁵⁾` off `B`, inside `v⁗` and `ζ·(wRHS)′`
(`ei:133–134`), which `EIReg.w5`, `w5b`, `s5`, `s5b` cover. (I8) needs `v‴` only.

## 7. Findings

| # | Severity | Where | Finding | Fix |
|---|---|---|---|---|
| **F-1** | medium; before WP-19 proofs | `U/Defs.lean:66`; used at `GraphStatement.lean:38, 50`, `ModStatement.lean:94, 108, 141, 166`, `U1Statement.lean:190` | `SymAbout γ θtip` quantifies over **all** `s : ℝ`. Lean symmetry is `cdf_symmetric`, for `t ∈ [0, T]` only (`Curve/N1.lean:260–262`); outside the flow interval the lifted `γ` is arbitrary. As written the hypothesis cannot be discharged in general, and every WP-19-S statement would be unusable. Only `t ∈ I` is used by the proofs | `SymAbout I γ θtip := ∀ s ∈ I, ∀ θ, …`; pass the statement's `I`. Statement files change, so recompile and re-snapshot the five files |
| **F-2** | medium; before WP-28, not before 21c | `EIS/Hyp.lean:34–36`; `U1Statement.lean:96–98`; RC2 E-2 | `U1Concl` does not give `EIReg` on `(−1, 61)` (§3). No lemma links the two | Preferred: in WP-19, a cutoff-extension lemma: from `w` `C⁴` on `(−1, 60 + δ)` (and `C⁵` off `B`) build `w♯ = φw` with `EIReg D B w♯` and `w♯ = w` near `[0, 60]`, plus congruence lemmas "`pair0`, `pair2`, `normsOf`, `K0OR`, `K2OR`, `SupHyp`, `EIBox`, `BeBox` depend on `w` only near `[0, 60]`" (150–300 lines [est]); the reviewed `EIS` statements and the proved level-0 files stay untouched. Alternative: parametrise `O61` by `ε`, which edits 80 occurrences in 20 proved files. Also state the corollary "for every `τ`, `EIReg D.toSlowData (BU1 S) (w♯(τ, ·))`" in `U/` so that WP-28 has one entry point |
| **F-3** | low | `ModStatement.lean:94, 108, 141`; `DefsEnergy.lean:75` | N-6: `Continuous D.f3` is a loose hypothesis on three statements | add `f3_cont : Continuous f3` to `SlowData5` and drop the hypotheses; decide `ContDiff ℝ 3` (needed by the `MOD_IBP` integrations by parts, `U1:169`) in WP-20-S. Note `f₃⁗` jumps at `x = 4c ≈ 4.0000018`, outside `B` (harmless, §1) |
| **F-4** | low | `U1Statement.lean:86–181` | `U1Concl` does not export `|S.k x · uC(τ, x)| < 1` on the rectangle, which every consumer of `wRHS` needs (WP-21's `KUBox` is derived from tables, so this is for WP-19/28 only) | add the field, or a one-line lemma from the hypothesis and `u_gsU` |
| **F-5** | records | `WP19S_DESIGN.md` §1, §2 | `U1_jet4_statement` is named but does not exist; the link is `U1Concl.v_jet4`, `v_ends`, `v4_bdd` | correct the design at the next edit |
| **F-6** | records | `WP19S/tools/check_breaks.py` | imports `psi3fun`, `h2fun`, not `c4fun`; it cannot see a breakpoint added by the correction | keep `RC3/tools/rc3_breaks.py` (imports `c4fun`, checks `C4.pieces`, basis degree, `Hl[0]`) as the fidelity check of record |
| **F-7** | coordination | `U1Statement.lean:167–170`; PLAN_CORE_v2 row 21c | the level-2 energy identity is both a field of `U1Concl` and the first item of 21c | 21c proves the generic statement of §6 item 2; WP-19 instantiates |
| **T-1** | text, next round | `ei:129`, `ei:151`(c) | the density argument is unnecessary (§4) | replace by the flux identity; add it to the sympy identity set |
| **T-2** | text, next round | `U1:133, 145`; GS:110; `bootstrap_v44.tex:44` | N-1 (symmetry sentence), E-1 (open time interval containing `t₁`), N-2 (`Λ ≤ Λ̄`) | sentences as drafted in `WP19S_DESIGN.md` §5, §6 |

No finding touches a certificate or a number. No blocking finding for WP-21c.

## 8. Gate

| Question | Answer |
|---|---|
| Regularity class right for WP-21c (level 2)? | Yes: `Jet4` on `[10.25, 60]` with `B`, `v^{(k)} = 0` (`k ≤ 3`) at the ends, `v⁗` bounded off `B`; `w⁽⁵⁾` bounded off `B`. All of it is already derived from `EIReg` |
| Right for the K6 / level-0 `EIReg` hypothesis? | The class is the same (`EIReg ⇒ Jet4`, proved). The interval is not: `EIReg` wants `(−1, 61)`, U-1 gives `60 + δ` (F-2). Open, not blocking 21c |
| `B` = breakpoints of `c4fun.py`? | Yes [meas] |
| N-1, N-2, N-6 | confirmed; N-1 leads to F-1 |
| E-1, E-2 | E-1 resolved in Lean (text owed); E-2 half open (F-2) |
| Vacuity, junk | none found, apart from F-1 making the hypotheses undischargeable as written |
| D-4 | form route: no density, no six derivatives (§4) |
| **WP-21c** | **GO WITH FIXES**: start now on §6; F-1 before the WP-19 proofs; F-2 before WP-28 |

Time: about 1.5 h of review. Step 3 is not closed; these are statements, and WP-19 (their proofs) has not started.
