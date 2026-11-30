# WP-8 (Definitions I): design record

24 Nov 2026. Lean files: `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`
`Shrinker.lean`, `DefsCutoff.lean`, `DefsChart.lean`, `DefsChartLemmas.lean`, `DefsEnergy.lean`, `GSUniqueStatement.lean`, `GSUnique.lean`,
`DefsWellDefined.lean`, `ShrinkerSanity.lean`. All light (`heavy=[]`, 2,876 MB proxy), all compiled through `lq.sh … 4000`; hashes in
`SHA256SUMS`, logs in `logs/`.

This is the statement-fidelity layer: every later statement about step 3 is written with these definitions.
**It has not been reviewed by anyone but its author.** Section 3 lists what a reviewer should check first.

Paths: texts are relative to `/home/claude/s1spec/writeup/`; `v44/` = `lemmaU/bulk/fix27_texts_v44/`;
`v32` = `step3_proof_v32/step3_proof_v32.tex`; code is relative to `/home/claude/s1spec/`.
Source hashes (sha256, first 16 hex) at the time of reading:
`v44/step3_v44_main.tex` acf59ffb1ce196bb, `v44/bootstrap_v44.tex` baefe7bd8b9ddc5c, `v44/ei_lemma_v4c_v44.tex`
7093faed63ae8466, `v44/GS_lemma_v44.tex` 655fbf1ad7cf4b61, `v44/U1_regularity_v44.tex` 0b646ca407e7b94a,
`v44/continuation_v44.tex` fd05adcc42342595, `v44/chart_lemma_body_v44.tex` 03882c0d53b14cc9,
`v44/lemmaS_A_v44.tex` 9fd4f000897b077b, `v32` c35f79c6610df0ba, `step3_linear_certificate.tex` 7f45c00f52ad7e95,
`author_items/author_items.tex` 0f043c2cc3971857, `step4/p2/t9h/h1.py` c744f6d5000d18ac.

Namespaces: `CWFlow.Hairclip.Shrinker` (the structure and its functions); `CWFlow.Hairclip.Step3` (everything else).
`Step3` is a sub-namespace because `CWFlow.Hairclip` already holds `V0sq`, `frameCurve`, `kss`, `unitNormal`
from parallel packages, and short names such as `zeta`, `rho`, `phi` would collide sooner or later.

## 1. Conventions

| Item | Convention | Where it is fixed |
|---|---|---|
| Parameter of `S₁` | `x`, the arclength from the tip; tip at `x = 0`. The CAPD arclength is `σ = x + σ_tip` (`Shrinker.sigma`). | `v32:48`; `v44/GS_lemma_v44.tex:37` |
| Tangent, normal | `T = Γ′`, `ν = iT`. So `T′ = kν`, `ν′ = −kT`. | `v44/GS_lemma_v44.tex:47`; `v44/chart_lemma_body_v44.tex:23` |
| Curvature | `k = CWFlow.Curve.curv Γ = ⟪Γ″, iΓ′⟫/‖Γ′‖³`, the sign used by `IsCDF`. | `CWFlow/Curve/Defs.lean:30` |
| `p`, `q` | `p = ⟪Γ, ν⟫`, `q = ⟪Γ, T⟫`, real inner product of `ℂ`. Then `p′ = −kq`, `q′ = 1 + kp`. | `v32:44–46` |
| Profile equation | `k″ = p/4` (`κ_ss = ¼⟨Γ, ν⟩`); derivatives in `x`. | `v32:44–46` |
| Symmetry | `Γ(−x) = conj Γ(x)`: symmetric about the real axis, tip on the axis. | `v32:44`; `author_items.tex:205` |
| Orientation | `T(0) = −i` (tangent angle `−π/2` at the tip), so `ν(0) = e₁ = 1`. | `v44/GS_lemma_v44.tex:76`; `step4/p2/t9h/s1chart2.py:4` |
| `σ_tip` | defined by `q(x) − x → σ_tip` as `x → +∞`, i.e. the text's `q − σ → 0`. | `v32:46`; `step3_linear_certificate.tex:34` |
| Ray | direction `e^{iθ_∞} = lim T(x)`, `x → +∞`; ray coordinates `y = Re(e^{−iθ_∞}z)`, `h = Im(e^{−iθ_∞}z)`. | `v44/chart_lemma_body_v44.tex:23` |
| Frame | `Γ_P = (γ(t) − ξ)/λ`, `e₁ = 1 ∈ ℂ`; no rotation. | `v44/U1_regularity_v44.tex:123` |
| Norms | `ρ`-norms and `W`-norms are integrals over the **half line** `x ≥ 0`; no factor 2. | `step4/p2/t9h/h1.py:145–177`; `step3_linear_certificate.tex:120` |
| `χ₃₂` | a function of `σ`, not of `x`: `χ(x) = χ₃₂(x + σ_tip)`. | `step4/p2/t9h/h1.py:160`; `step3nl_v4c/BOOTSTRAP.md:4` |
| `ζ`, `W` | functions of `x` with exact breakpoints `10.25, 16.25, 57, 60` and `30.25, 38.25`. | `v44/ei_lemma_v4c_v44.tex:38–40` |
| `W` normalisation | `ψ(0) = 0`, so `W = (1 + x²)⁻²` on `[0, 30.25]` (proved: `wW_eq`). | `v32:68`; `agent_sob/sob_constants_P2.py:259` |
| Smoothstep | the polynomial clipped to `[0, 1]`. | `step4/p2/t9h/h1.py:98–109` |
| Decimals | region constants are rationals (`41/4`); each has a lemma giving the decimal (`xIR0_eq : xIR0 = 10.25`). | – |
| Derivatives | `deriv`, `iteratedDeriv` on `ℝ` (two-sided); on closed chart intervals `derivWithin` (one-sided at the ends). | – |

## 2. Lean definition ↔ text

### `Shrinker.lean`

| Lean | Text | Note |
|---|---|---|
| `structure Shrinker` | `v32:44–48`; PLAN R4; SCOPE2 §1.1 | fields below |
| `.Γ`, `.smooth`, `.unit` | `v32:44` "in arclength `σ`" | smooth unit-speed curve |
| `.sym` | `v32:44` "even stationary solution", `:48` "symmetry point" | |
| `.tip_tangent` | `v44/GS_lemma_v44.tex:76`; `s1chart2.py:4` | orientation, see A10 |
| `.profile` | `v32:44–46` (`k′ = m`, `m′ = p/4`) | stated as `deriv (deriv (curv Γ)) x = ¼⟪Γ x, iΓ′ x⟫` |
| `.sigmaTip`, `.q_asymp` | `v32:46`; `step3_linear_certificate.tex:34` | limit is unique, so `sigmaTip` is determined by `Γ` |
| `.rayDir`, `.rayDir_tendsto` | `v44/chart_lemma_body_v44.tex:23` (`θ_∞`) | determined by `Γ`; `norm_rayDir` proves `‖rayDir‖ = 1` |
| `Shrinker.T`, `.nu`, `.k`, `.m`, `.p`, `.q` | `v32:44`; `v44/GS_lemma_v44.tex:47` | definitions, not fields |
| `Shrinker.Psi` | `v44/GS_lemma_v44.tex:37`; `v44/U1_regularity_v44.tex:123` | `Ψ(x, n) = S(x) + n ν(x)` |
| `Shrinker.sigma` | `v32:48` | `σ = x + σ_tip` |
| `Shrinker.X0` | `author_items.tex:205` | `8 − σ_tip` |
| `Shrinker.D` | `author_items.tex:205`; `s1_tight/README.md` | `‖Γ 0‖` |
| `Shrinker.turning` | `author_items.tex:205, 214`; `chart_lemma_body_v44.tex:21` | `∫₀^X k` |
| `Shrinker.rayY`, `.rayH`, `.rayPt` | `v44/chart_lemma_body_v44.tex:23` | |

Sanity lemmas (proved): `Psi_zero`, `nu_zero : ν 0 = 1`, `T_neg : T(−x) = −conj T(x)`, `nu_neg`, `Psi_neg : Ψ(−x, n) = conj Ψ(x, n)`,
`Γ_zero_im`, `q_zero : q 0 = 0`, `p_zero : p 0 = Re Γ(0)`, `abs_p_zero : |p 0| = D`, `sigma_X0 : σ(X₀) = 8`,
`rayY_rayPt`, `rayH_rayPt`, `norm_rayDir`, `norm_T`, `norm_nu`.

### `DefsCutoff.lean`

| Lean | Text | Note |
|---|---|---|
| `Step3.xIR0, xIR1, xOR0, xOR1, xW0, xW1` | `v44/ei_lemma_v4c_v44.tex:38–40` | `10.25, 16.25, 57, 60, 30.25, 38.25` |
| `Step3.smooth7Poly` | `v32:59`; `v44/ei_lemma_v4c_v44.tex:40` | `u⁴(35 − 84u + 70u² − 20u³)` |
| `Step3.smooth7` | same; clipping `h1.py:98–109` | `smooth7Poly (max 0 (min t 1))` |
| `Step3.chi32` | `v32:59` | `S((32 − σ)/3)` |
| `Shrinker.chi`, `.xChi0`, `.xChi1` | `v32:59`; `h1.py:160` | `χ(x) = χ₃₂(x + σ_tip)`; ends `29 − σ_tip`, `32 − σ_tip` |
| `Step3.zeta` | `v44/ei_lemma_v4c_v44.tex:36–40`; `v32:68`; `h1.py:167` | product form of the code; the text's piecewise form is proved |
| `Step3.phi`, `dphi`, `rho` | `v32:52`; `v44/ei_lemma_v4c_v44.tex:40` | `ρ = exp(−¼(1+x²)^{2/3})`; `hasDerivAt_phi` |
| `Step3.blendW`, `dpsi`, `psi`, `wW` | `v44/ei_lemma_v4c_v44.tex:40`; `v32:68` | `ψ = ∫₀^x ψ′`, `W = e^{−ψ}` |

Sanity lemmas (proved): `smooth7Poly_zero/_one/_half`, `smooth7Poly_symm : S(1 − t) = 1 − S(t)`,
`hasDerivAt_smooth7Poly : S′ = 140t³(1 − t)³`, `smooth7_of_nonpos/_of_one_le/_of_mem`, `smooth7_symm`,
`smooth7_nonneg/_le_one`, `continuous_smooth7`, `chi32_of_le/_of_ge`, `Shrinker.chi_of_le/_of_ge`,
`chi_of_ge_34`, `chi_of_le_31`, `zeta_of_le`, `zeta_IR`, `zeta_Z1`, `zeta_OR`, `zeta_of_ge`, `zeta_mid_IR : ζ(13.25) = ½`,
`zeta_nonneg/_le_one`, `phi_zero`, `rho_zero`, `psi_zero`, `wW_zero`, `blendW_of_le/_of_ge`, `dpsi_of_le/_of_ge`,
`psi_eq_log`, `wW_eq : W = ((1+x²)²)⁻¹ on [0, 30.25]`.

`zeta_IR` is the check that the text's `1 − S₇((16.25 − x)/6)` and the code's `S((x − 10.25)/6)` are the same function.

### `DefsChart.lean`

| Lean | Text | Note |
|---|---|---|
| `Step3.FramePt` (`t, lam, xi, alpha`) | `v44/U1_regularity_v44.tex:123` | `P = (t, λ, ξ, α)` |
| `FramePt.curve` | `v44/U1_regularity_v44.tex:123` | `Γ_P`; equals WP-14's `frameCurve` along a path, by `rfl` (not stated in Lean: the two files do not import each other) |
| `Step3.XS` | `v44/U1_regularity_v44.tex:125`; `v44/GS_lemma_v44.tex:34` | `60` |
| `Step3.IsTipChart S c X u θ` | `v44/GS_lemma_v44.tex:39` | witness-level: `u, θ ∈ C¹`, `θ` injective with `θ′ ≠ 0`, `c(θ x) = Ψ(x, u x)` |
| `Step3.GSWith S c θ₀ X c₁ c₂` | `v44/GS_lemma_v44.tex:39, 63–67, 81–85` | family with general range and bounds; includes `θ 0 = θ₀` (A2) |
| `Step3.GS S c θ₀` | `v44/GS_lemma_v44.tex:39`; `v44/U1_regularity_v44.tex:125`; `v44/bootstrap_v44.tex:36`; `v44/continuation_v44.tex:49`; `v44/step3_v44_main.tex:51` | `GSWith … 60 (1/2) 1` |
| `Step3.GSo S c θ₀` | `v44/GS_lemma_v44.tex:40`; `v44/U1_regularity_v44.tex:125` | strict `< 1`, `< 2` |
| `Step3.GSat`, `GSoAt` | `v44/U1_regularity_v44.tex:125` "(GS) at `P`" | `GS S (P.curve γ) θ₀` |
| `Step3.IsRayChart S c Y₀ Y₁ h ϑ` | `v44/chart_lemma_body_v44.tex:23`; `v44/continuation_v44.tex:38` | `c(ϑ y) = e^{iθ_∞}(y + i h(y))`, `f = h′` |
| `Step3.GRayWith S c θ₀ Y₀ Y₁ M` | `v44/continuation_v44.tex:35–38` | ray part of (G) (A3, A4) |
| `Step3.yG0` | `v44/continuation_v44.tex:38` | `14` |
| `Step3.G S c θ₀ Ymax OMembers` | `v44/continuation_v44.tex:38`; `v44/bootstrap_v44.tex:42`; `v44/U1_regularity_v44.tex:126` | `GRayWith … 14 Ymax (1/2) ∧ OMembers` (A5) |
| `Step3.Gat S γ θ₀ lam1 P OMembers` | `v44/continuation_v44.tex:38, 44` | `Ymax = 700 λ₁/λ` |

Lemmas (proved): `GSWith.mono`, `GS.gso` (GS ⇒ GS°), `GS.of_improved` (the GS-2 values imply GS),
`GRayWith.mono`, `FramePt.curve_unit`, `Gat_handoff_range`.

`DefsChartLemmas.lean` (proved): `IsTipChart.restrict`, `GSWith.restrict` (range `X′ ≤ X`, same bounds;
`v44/GS_lemma_v44.tex:34`), `GS.of_handoff` (the GS-1 certificate on `|x| ≤ 60¼` with `6.52·10⁻³`, `0.0542` implies GS).

### `DefsEnergy.lean`

| Lean | Text | Note |
|---|---|---|
| `Step3.epsE`, `epsI`, `muL` | `v32:67–69`; `v44/ei_lemma_v4c_v44.tex:40` | `10⁻⁵`, `3·10⁻⁵`, `0.08` |
| `Step3.yShift`, `yOf` | `v32:48`; `v44/lemmaS_A_v44.tex:53` | `y = x − 2.2490776515` (a fixed decimal) |
| `structure Step3.SlowData` (`psi3, h2, lamt, f3` + `C⁴`, even) | `v32:59, 52, 61, 124`; `v44/U1_regularity_v44.tex:188` | numerically built functions as data (A8) |
| `Step3.u0` | `v44/ei_lemma_v4c_v44.tex:36` | `α ψ̂₃ + α² ĥ₂` |
| `Step3.wOf D α u` | `v32:57`; `v44/bootstrap_v44.tex:36`; `v44/U1_regularity_v44.tex:140` | `w = u − α ψ̂₃ − α² ĥ₂` |
| `Step3.wTilde S w` | `v32:59` | `χ w` |
| `Step3.vOf w` | `v32:68`; `v44/ei_lemma_v4c_v44.tex:40` | `ζ w′` |
| `Step3.ipRho S f g`, `normRhoSq S f` | `step3_linear_certificate.tex:34, 120`; `h1.py:160–165` | `∫₀^{32−σ_tip} ρ f g` (A6) |
| `Step3.shapeRhoSq S w j` | `v32:67` | `A², W₁², B², W₃², D₄²` for `j = 0..4` |
| `Step3.energyE S w` | `v32:67` | `A² + ε B²` |
| `Step3.VSq w j` | `v32:68`; `v44/ei_lemma_v4c_v44.tex:40` | `∫_{10.25}^{60} W (v^{(j)})²` |
| `Step3.energyEI w` | `v32:68` | `V₀² + ε_I V₂²` |
| `Step3.Lam S w`, `LamOf`, `LamAt` | `v32:69`; `h1.py:177` | `E + μ E_I` |
| `Step3.JInt D α u j τ₁ τ` | `v32:70` | `J_j = ∫_{τ₁}^{τ} V_j² dτ′` |
| `Step3.psi2 S`, `f1 S`, `f2 S` | `v32:52, 124`; `step3nl_v4c/BOOTSTRAP.md:12` | `ψ₂ = ⟨e₁, ν⟩`; `f₁ = χ p`, `f₂ = χ ψ₂` |
| `Step3.Constraints S D w` | `v32:61`; `v44/U1_regularity_v44.tex:140` | `⟨w̃, f_j⟩_ρ = 0` |

Lemmas (proved): `epsE_eq`, `epsI_eq`, `muL_eq`, `yShift_eq`, `yOf_xIR1`, `wOf_add_u0`, `wOf_alpha_zero`,
`wTilde_of_le/_of_ge`, `vOf_Z1/_of_le/_of_ge`, `psi2_eq : ⟨e₁, ν(x)⟩ = ⟨T(x), T(0)⟩`, `normRhoSq_eq_ipRho`,
`normRhoSq_nonneg`, `VSq_nonneg`, `energyE_nonneg`, `energyEI_nonneg`, `Lam_nonneg`, `energyE_le_Lam`,
`shapeRhoSq_zero_le_Lam` (`A² ≤ Λ`), `epsE_mul_shapeRhoSq_two_le_Lam` (`εB² ≤ Λ`), `Lam_zero`.

### `GSUniqueStatement.lean`, `GSUnique.lean`

| Lean | Text | Note |
|---|---|---|
| `Step3.tipChart_unique_statement` | `v44/bootstrap_v44.tex:36` ("defined through it"); `v44/U1_regularity_v44.tex:133` | two tip charts with `θ₁ 0 = θ₂ 0` and `|k u₁| < 1` coincide on `[−X, X]` |
| `Step3.tipChart_unique` | – | proof; axioms `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`) |
| `Step3.GSo_unique` | – | corollary on `|x| ≤ 60` |
| `Shrinker.hasDerivAt_T` | Frenet | `T′ = k ν` |
| `Shrinker.hasDerivAt_foot` | `v44/GS_lemma_v44.tex:59` (identity Y9c) | `d/ds ⟨z − S, T⟩ = −1 + k⟨z − S, ν⟩` |
| `Shrinker.Psi_locInj` | `v44/GS_lemma_v44.tex:110` ("local diffeomorphism") | proved by Rolle, without the 2-D inverse function theorem |

### `DefsWellDefined.lean`

| Lean | Text | Note |
|---|---|---|
| `Step3.Lam_congr` | – | `Λ(w₁) = Λ(w₂)` if `w₁ = w₂` on `(−60, 60)` (needs `−28 < σ_tip ≤ 32`) |
| `Step3.VSq_congr`, `shapeRhoSq_congr` | – | the same for each `V_j²` and each `‖w̃^{(j)}‖²_ρ` |
| `Step3.LamOf_unique` | `v44/bootstrap_v44.tex:36` | two (GS°) witnesses give the same `Λ`; axioms clean (`#guard_msgs`) |

So `Λ` (and `E`, `E_I`, every shape variable) is a function of the curve, the tip parameter and `α`, as the texts
assume.

### `ShrinkerSanity.lean` (non-vacuity)

`lineShrinker` (the line `x ↦ −ix`) satisfies every field of `Shrinker`; `zeroSlowData`; `lineShrinker_GS`.
So the structure is inhabited and (GS) is satisfiable. The line is not `S₁`: what distinguishes `S₁` is numerical
(`k(0) ≥ 1.5398`, the enclosure of `σ_tip`), and belongs in `Numerics`.

## 3. Ambiguities and findings in the texts

Ordered by how much a wrong choice would change a statement. "Chosen" is what the Lean files do.

**A1. `x`-values of `σ`-defined objects are rounded in the texts (a real discrepancy, small).**
`χ₃₂` is defined in `σ` (`v32:59`, `BOOTSTRAP.md:4`, `h1.py:160`), and `x = σ − σ_tip` with
`σ_tip ∈ [−2.2490776515195, −2.2490776505754]` (`s1_tight/README.md`). The texts translate `σ = 29, 32` to
`x = 31.25, 34.25` (`v32:59, 78`); the true values are `31.24908, 34.24908`.
- "`χ = 0` for `x ≥ 34.25`" is true (`chi_of_ge_34`).
- "`χ = 1` for `x ≤ 31.25`" is **false** on `(31.24908, 31.25]`, by at most about `3·10⁻¹³` [est: `35 t⁴`, `t = 3.07·10⁻⁴`].
  Lean proves the correct form (`chi_of_le_31`: `x ≤ 31.249`).
- So the regions "`[16.25, 31.25]`" (box (H8), `CF_*`) and "strip `[31.25, 34.25]`" of `v44/bootstrap_v44.tex:37` and
  `v44/ei_lemma_v4c_v44.tex:57` are not exactly the regions where `w̃ = w` and where `χ` varies.
  The certified code I looked at uses the correct strip (`v4bcert/e2_consts.py:108`: "strip enclosure [31.249, 34.249]");
  I did not audit every consumer. This is the kind of item the v3.2 "sliver `x ∈ [16.2491, 16.25]`" was.
- Same rounding for the shell: `y = x − 2.2490776515`, so "`y ∈ [14, 28]` (`x ∈ [16.25, 30.25]`)" (`v32:80`) is off by
  `9.2·10⁻⁴` (`yOf_xIR1`).
- Chosen: `χ` in `σ` exactly; `ζ`, `W` in `x` exactly; `y` by the fixed decimal. Box regions are WP-9's to state.

**A2. "A sub-arc containing the tip" (`v44/GS_lemma_v44.tex:39`).** "The tip" of `Γ_P` is never defined.
`author_items.tex:187` says "the point of the tip arc on the axis", but `S₁` self-crosses on the axis, so the tip arc
meets the axis at more than one point. The use in the texts is `X(0) = 0` (`v44/GS_lemma_v44.tex:76`).
- Chosen: the tip is a parameter value `θ₀` of the curve (an argument), and (GS) requires `θ(0) = θ₀`.
- The literal reading "`θ₀ ∈ θ([−60, 60])`" is weaker and not equivalent in general. Under symmetry the text derives
  `X(0) = 0` from uniqueness of the foot inside a small window, which is extra information not in the definition.
- With the chosen reading `u` is unique (`tipChart_unique`). Without a base point it need not be: `Ψ` is not globally
  injective because `S₁` is not embedded.
- For the Lean flow, `θ₀` is `0` or `π` (the fixed points of `θ ↦ −θ`), whichever is the clip's tip; WP-9/WP-12 choose.

**A3. Three meanings of `y`.** (i) `y = x − 2.2490776515` (`v32:48`, `v44/lemmaS_A_v44.tex:53`); (ii) the ray
coordinate `Re(e^{−iθ_∞}Γ)` (`v44/chart_lemma_body_v44.tex:23`); (iii) `r/λ(τ)`, "the rescaled radius"
(`v44/lemmaU_v44.tex:59`). They differ by the chart quantities `e`, `δ` of the chart lemma.
- Chosen for (G): (ii) throughout. `r ≤ 700 λ₁` is read as ray coordinate `≤ 700 λ₁/λ`.
- If `r` is meant as `|γ − p|`, the upper end moves by a factor `√(1 + (h/y)²)`; with `|f| ≤ ½` that is at most 12%.
  The hand-off range (H4) `y ∈ [14, 700]` is certified in which variable? `win_arb.py` item (e) should be checked (WP-9).

- A second, separate point: `v44/U1_regularity_v44.tex:126` states (G) "on `y ∈ [14, 700]`", while
  `v44/continuation_v44.tex:38` and `v44/bootstrap_v44.tex:42` state it on `Ω(τ) = {14 ≤ y, r ≤ 700 λ₁}`, i.e.
  `y ≤ 700 λ₁/λ(τ)`, which grows as `λ → 0`. The two agree only at `τ₁`. Chosen: `Ω(τ)` (`Gat`), the bootstrap's form.

**A4. "The arc `Γ_tip`" (`v44/continuation_v44.tex:35`)** is described in words. Chosen: (G) carries a tip chart
`(u, θ)` on `|x| ≤ 60` with `θ(0) = θ₀` (no bounds), and the ray-graph arc starts at a point `θ(x₀)`, `x₀ ∈ [0, 60]`,
of that chart and runs in the same direction. So Lean's `G` implies the existence of a tip chart; the text's (G) does
not say so, but the text never uses (G) without (GS). Only the arm `x > 0` is stated; the other arm is the mirror
image when the curve is symmetric.

**A5. The Lemma O clause of (G)** ("a graph over the member's cylinder as in Lemma O (H1)") needs the cylinder
families. It is the `Prop` parameter `OMembers` of `G`, to be supplied by WP-9.

**A6. Half line or full line.** `v32:52` says "`L²_even(ρ)`" without the domain. The certified evaluation of `Λ(τ₁)`
integrates over `x ∈ [0, 60]` only (`h1.py:145–177`), and `step3_linear_certificate.tex:120` says "computed on the half
line (the full-line matrix is twice this)". Chosen: half line. A full-line reading would change `Λ` by a factor 2
in `E` only (`E_I` is one-sided by definition), i.e. it would change `Λ`'s meaning, not just a constant.
The `ρ`-integrals are cut at `32 − σ_tip`, the end of the support of `χ`; for the uses here (`w̃`, `f₁`, `f₂` contain
`χ`) that is the half-line integral. `f₃ = χF − aη₁ − bη₃` is supported in the same set if `η₁, η₃` are (they are "tip
bumps", `v32:124`); for a general `g` the cut integral is not `∫₀^∞`.

**A7. `W` normalisation.** The texts give `ψ′` only (`v44/ei_lemma_v4c_v44.tex:40`) and `W = (1 + x²)⁻²` for
`x ≤ 30.25` (`v32:68`). Chosen `ψ(x) = ∫₀^x ψ′`; `wW_eq` proves the stated form on `[0, 30.25]`.
`agent_sob/sob_constants.py:187` is an older variant with exponent 3; the `P2` script is the one in use.

**A8. `ψ̂₃`, `ĥ₂`, `f₃`, `λ̃` are data.** They are built numerically (`agent_int/v3/c4fun.py`: Chebyshev pieces,
degree-9 Hermite corrections with arb coefficients, an explicit far-field extension). Lean has `structure SlowData`
with only `C⁴` and evenness as fields. Every quantitative property is a `Numerics` field about these functions.
- The functions are single functions (the arb coefficients enclose definite numbers), but they are not given by a
  closed formula, so "the same `ψ̂₃` as the certificate's" cannot be checked inside Lean.
- `λ̃` has one value in Lean (`SlowData.lamt`). CLAUDE.md (Nov 16, R3 audit) records that a forcing constant once
  used `−p/4` instead, off by `3.2·10⁻⁶`; any `Numerics` field that mentions `λ̃` should say which.
- `ψ̂₃`, `ĥ₂` are "piecewise `C^∞` with bounded fifth derivative off `B₀`" (`v44/U1_regularity_v44.tex:188`); only
  `C⁴` is a field. The fifth-derivative statement is left to the package that needs it (WP-19/21).

**A9. Domain of `u`.** (GS) gives `u` on `[−60, 60]`. The energies take `w : ℝ → ℝ` and use `deriv`,
`iteratedDeriv`. They depend only on `w` on `(−60, 60)`: proved (`Lam_congr`), and with `tipChart_unique` this gives
`LamOf_unique`. Where `w` is not differentiable, Lean's `deriv` is `0`; the definitions mean what the text means only
for the regularity class of Theorem U-1(a). (`ρ`-derivatives at `x = 0` are two-sided, which is why `u` is needed on
both sides of the tip.)

**A10. Orientation.** The texts never state which of the four symmetric copies of the curve `S₁` is (reflection
`z ↦ −conj z`, reversal of the parameter). Chosen: `T(0) = −i` as a field (from `s1chart2.py:4`, the chart in which
step 4 computed `w` and `Λ(τ₁)`); with `k(0) > 0` (numerical) this fixes the copy. The sign of `p(0) = ±D` then
follows from the ODE, and is not asserted. `ψ₂ = +⟨e₁, ν⟩` is consistent with `f₂ = χ⟨τ, τ(σ_tip)⟩` (`psi2_eq`).

**A11. "`C¹` reparametrisation"** is formalised as `θ ∈ C¹`, injective, `θ′ ≠ 0`. The direction of `θ` is not fixed
(`author_items.tex:214`: "sign according to the orientation convention"). `sup` over a compact interval is stated
pointwise.

**A12. `Shrinker` does not characterise `S₁`.** It lists properties; a straight line has them too (`lineShrinker`).
This is intended (PLAN R4: "fields only"), and matches the paper's "for any element of the certified set".
It means every theorem with `(S : Shrinker)` needs the `Numerics` hypotheses to be about `S₁` at all.

**Smaller points.**
- `v44/ei_lemma_v4c_v44.tex:38` writes `ζ` on IR as `1 − S₇((16.25 − x)/6)`; `h1.py:167` uses `S((x − 10.25)/6)`. Equal (`zeta_IR`).
- `v32:59` calls `χ₃₂` and `S` "`C³`"; `v44/lemmaS_A_v44.tex:57` uses a different smoothstep `t³(10 − 15t + 6t²)` for
  the shell cutoffs `η`. That one is WP-1's (`LemmaO/Smoothstep.lean`) and WP-9's, not defined here.
- `Shrinker.turning X₀` is signed; `author_items.tex:205` says "turns by at least 3.4321". Its sign under the chosen
  orientation is positive if `k > 0` on `[0, X₀]`, which I did not check. `Numerics` should state `3.4321 ≤ |turning|`.

## 4. What a reviewer should check first

1. A2 (`θ 0 = θ₀` inside `GSWith`), because `HandOff` and `BS` are built on it.
2. A6 (half line), against `h1.py` and the meaning of the threshold `√Λ(τ₁) ≤ 5·10⁻⁸`.
3. A1, and whether WP-9 should state the boxes on `σ`-regions or on the texts' `x`-regions.
4. A3/A4 (the variable of (G) and the link to the tip chart).
5. The orientation field (A10) against `step4/p2/t9h/s1chart2.py`.

## 5. Numerics.lean (WP-13): renames and changes it should adopt

`Numerics.lean` was not edited. It currently imports three Mathlib files, lives in `namespace Hairclip.Num`, and its
quantities are bare reals.

| Now | Should become | Why |
|---|---|---|
| imports `Mathlib.Data.Real.Basic`, … | `import CWFlow.Hairclip.DefsEnergy` | PLAN §4 says "imports only `Shrinker.lean`"; (H1) needs `Lam`, which is in `DefsEnergy.lean` (still light, 2,876 MB) |
| `namespace Hairclip.Num` | `namespace CWFlow.Hairclip.Num` | every other file is under `CWFlow.Hairclip` |
| `structure Tip` with fields `turnHalf X0 k0 D : ℝ` | `structure Tip (S : Shrinker) : Prop` | the numbers are about `S` |
| `Tip.turnHalf_ge : 3.4321 ≤ turnHalf` | `3.4321 ≤ |S.turning S.X0|` | `Shrinker.turning`, `Shrinker.X0` |
| `Tip.X0_le : X0 ≤ 10.2491` | `S.X0 ≤ 10.2491` | |
| `Tip.k0_ge : 1.5398 ≤ k0` | `1.5398 ≤ S.k 0` | also fixes the orientation (A10) |
| `Tip.D_le : D ≤ 2.5009` | `S.D ≤ 2.5009` | |
| (new) | `sigmaTip_mem : S.sigmaTip ∈ Set.Icc (-2.2490776515195) (-2.2490776505754)` | `s1_tight/README.md`; needed by `chi_of_ge_34`, `chi_of_le_31`, `normRhoSq_nonneg` |
| `Endgame.lam1 : ℝ` | `P₁.lam` for the hand-off `P₁ : Step3.FramePt` | |
| `HandOffH1.alpha` | `P₁.alpha` | |
| `HandOffH1.sqrtLam`, `NHOneSqrtLamTotal : sqrtLam ≤ 2.29e-8` | `Step3.LamOf S D P₁.alpha u₁ ≤ (2.29e-8)^2` | `u₁` the (GS) graph function at `P₁`; avoids `Real.sqrt` |
| `HandOffH1.Ybar` | unchanged (a step-4 internal) | |
| `HandOffH2`, `HandOffH2f` (`E0..E2`, `G0..G2`) | shell energies of `f − U₁` | definitions are WP-9's |
| PLAN §4 sketch `S.tipTurning 10.2491`, `S.tipLength 10.2491` | `S.turning S.X0`; no `tipLength` | the length bound `20.53` is derived in `author_items.tex:218` from GS, it is not a number about `S` |

The closed-arithmetic theorems (`tip_turning_const`, …) need no change.

## 6. Not done

- No statement of (H1)–(H6), `BS`, the shell and window energies, `U₁`, the boxes: WP-9.
- `k` even; `p′ = −kq`, `q′ = 1 + kp` as lemmas; `ψ = ψ(38.25) + φ − φ(38.25)` beyond `38.25`.
- No link lemma to WP-14's `frameCurve` or WP-17's `V0sq` (they are `rfl`-level, but need an import of those files).
- Independent review of this layer (PLAN review R3).
