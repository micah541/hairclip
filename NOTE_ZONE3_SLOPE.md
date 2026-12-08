# NOTE: strict ray slope in zone III (A7c) and on [14, 28] (A7a)

Date 2026-12-07. Read-only investigation: no Lean builds, no `.lean` edits. One small float recomputation in Python
of the certificate formulas (see section 3). Tags: **[R]** = I read it in the file cited. **[I]** = my inference or
arithmetic.

Abbreviations. `v44/` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`. `z5/` = `s1spec/writeup/lemmaU/bulk/fix13_v37chain/t5_zone3/`.
`Hc/` = `lean/CWFlow/Hairclip/`.

## Verdict

**The answer is (a) plus (c).** The paper does argue this step, and the bound the Lean agent needs is a short lemma
from facts that are already compiled.

* The §36 premise "no hand-off field gives a pointwise slope at τ₁ on [253, 700]" is wrong. **`Hc/Glue/ChartReg.lean:304–351`
  `sup_v_τ₁`** is compiled: it proves `|f(τ₁,y) − U(α₁,y)| ≤ 0.02` on all of `[14, 700]`, from `HandOffWith.h2`, `h2f`
  and 1-D Sobolev in `s = ln y`. **[R]**
* The member axis is, by definition, the unit tangent of `γ(t₁,·)` at the centre. See `Hc/Defs2Families.lean:93–94`
  `IsMemberCyl`, which sets `C.e = c′(θc)/|c′(θc)|`; the centres are `θc = ϑ₁(y_c)` (`:158`, `:164`). **[R]**
  `FramePt.curve` is `(γ − ξ)/λ` with real `λ`, so there is no rotation (`Hc/DefsChart.lean:48`). **[R]**
  So the axis-vs-ray angle at a centre is `atan|f(τ₁, y_c)|`, which `sup_v_τ₁` already controls. **[I]**
* With a sharper (still elementary) bound on `U`, this gives `κ₁ ≤ 0.182 < 2/9`. Then `axis_slope_compose` (§36)
  gives `κc ≤ 0.453 < ½`. No new certificate is needed for item 1. **[I]**
* Coverage/identification (§36 item 2) is still real Lean work. The paper does it with Lemma O conclusion regions
  and a "tilt slack" (section 1). **[R]**

## 1. How the paper justifies the zone-III slope

**Member G and the bootstrap.**
* `v44/bootstrap_v44.tex:42`: G = normal graph over the S₁ ray with `|f| ≤ ½` on `{14 ≤ y, r ≤ 700λ₁}`. **[R]**
* `:63` (strict-improvement row G): "`|f|≤0.11` ([14,60]), `<0.15` (zones I/II), `≤0.10032` (`[253,379.5]λ₁`),
  `≤0.2276` (`[253,700]λ₁`), all `<½`". **[R]**
* `:81` (order table): G consumes "B2′, B3U(b), Z1, Z2; B4, D5a". **[R]**
* `:100`: Open step, "G: Lemma C:lem:G ('Open')". **[R]**

**Lemma G.**
* `v44/continuation_v44.tex:44`, Strictness: "`|f|≤0.1003` on `[253,379.5]λ₁` (Z1) and `≤0.2276` on `[253,700]λ₁`
  (Z2), all `<½`". **[R]**
* Same line, Open: "at τ* the slope is <½ with a uniform gap on the compact set Ω(τ*); normal graphs … with slope
  bounded away from the critical value are stable under C¹-small perturbations". **[R]**
* So openness = strict bound Z1/Z2 at τ* plus the tube argument. The tube argument is already Lean A8. **[R]/[I]**

**Where Z1 and Z2 come from.**
* `v44/lemmaU_v44.tex:513–514` lists the Z1 box `(0.10032, 0.41974, 0.014291)` (`SZ: box_III_380`) and the Z2 box
  `(0.22757, 0.54234)` (`SZ: box_III_700`), both certified (`\tC`). **[R]**
* `:399` uses Z2 inside Lemma N. **[R]**
* The producer is D5a. The formula is in the docstring of `z5/z1_box.py:5–20` and is implemented in
  `z5/z3lib.py:35–57`. Output: `z5/out/zone3_interface.json` keys `box_III_380`, `box_III_700`. **[R]**

The formula, verbatim from `z1_box.py`:
```
D5a (Lemma O, under B4): on the conclusion region |x| <= 1 of a member … (frame: tangent at the member centre at t_1),
    |g| <= d0, |g_x| <= d1, |g_xx| <= d2, g = h - h_0 …
|f(t_1)| <= F0 = U_1(y_b) + S_0        [S_0 from (H3) windows by window Sobolev]
psi(r,t) <= atan F0(r') + d1   -> b0 = tan(.)        [r' = t_1-point with the same member abscissa x]
Z2 beyond the last window (r > 379.6875): psi(r,t_1) <= atan F0_last + (0.04/113) sqrt(1+F^2)(r - 379.5)
Tilt slack: … th = atan(F0max) (axis vs ray) …
```

The key point **[R]**: the paper does not compose B4's `|h_x| ≤ ¼` with an axis angle. It uses the conclusion of
Lemma O, a deviation bound `|h_x(t,x) − h₀_x(x)| ≤ d1` in the member's own frame. At a fixed abscissa `x` the axis
cancels. The tangent angle at time t is within `d1` of the tangent angle of the t₁-curve at the same `x`. That angle,
measured against the ray, is `atan|f(τ₁, r′)|` and comes from hand-off data:
* on `r′ ≤ 379.69`: from (H3);
* beyond `379.69`: by chaining the far (H5) curvature threshold `0.04/113`.

The axis-vs-ray angle enters only in the coverage geometry, through the tilt `th = atan(F0max)` (`z3lib.py:35–38`).
There it is again the t₁ ray slope, not `s₀`.

**My recomputation [I]** (float; it matches the arb values):
* `d1`: cone 0.007477, far 0.004372 (`lemmaO_v32_consts.json`, "deviation_upper_at_needed_time").
* Window `F0`: 0.0193, 0.0284, 0.0420, 0.0623, 0.0928 (last window ends at 379.69).
* Z1 = tan(atan 0.0928 + 0.0075) = 0.10031.
* Chained `f(t₁)` = 0.137 at 490, 0.182 at 600, 0.2230 at 700.
* Z2 = tan(atan 0.2230 + 0.0044) = 0.22757.

**Minor bookkeeping issue in the certificate [I, not run].** `tilt()` uses the window maximum `F0max = 0.0928` for
the far family too. A far centre at `y_c ∈ [490, 700]` has axis angle up to `atan 0.137 … atan 0.223` by the
certificate's own chained bound.
* Effect: the far tilt `e` rises from about 0.020 to about 0.03–0.06, and the conclusion half-length shrinks from
  110.7 to about 106–109 (λ₁ units).
* The Z2 scan uses far members only on `[379.5, 700]`. With the corrected `e`, the cells `[379.5, ≈380.7]` would not be
  far-admissible.
* They are inside the cone coverage, which reaches 428.56 (`continuation_v44.tex:67`). So nothing breaks, but the
  script's covering assertion is not exactly right. Worth a one-line fix in any re-certification.

## 2. What the hand-off and the Lean structures provide

* **`HandOffWith`** (`Hc/HandOff.lean:163–179`) **[R]**:
  * `h2f`: shell energies of `f − U` on `[60, 700]` are `≤ (1e-6, 5e-6, 1e-5)`.
  * `h3`: windows `[y_w, 1.5y_w]`, `y_w ∈ [50, 253.125]`, `j < 4`.
  * `h5 = H5`: `OData`, where `slope ≤ s₀` is measured in the member's frame (`Defs2Families.lean:112–116`).
  * `h1_alpha`: `|α₁| ≤ 1.5e-4`.
  * The Lean agent is right that `s₀` is not an axis angle.
* **Already compiled from these fields** **[R]**:
  * `sup_v_τ₁` (`Hc/Glue/ChartReg.lean:306`): `|f(τ₁) − U| ≤ 0.02` on `[14, 700]`.
  * `slope_half_τ₁` (`:354`).
  * `abs_Uprof_le_lin` (`Hc/Glue/InitGapInst.lean:105`): `|U| ≤ 2c_U α₁ y`. This gives 0.274 at y = 700, too crude.
* **Member families** **[R]**:
  * `coneFam = ⟨50, 3, 0.12, 0.18, 0.08, 0.03, 0.004⟩`, `farFam = ⟨113, 2, 0.15, 0.3, 0.08, 0.04, 0.004⟩`
    (`Defs2Families.lean:59, 64`).
  * Axis = tangent at the centre at t₁ (`:93–94`).
  * `coneCentres = ϑ₁ '' [300, 380]` (`:158`). `farCentres = uIcc (ϑ₁ 490) θend` (`:164`); this includes centres beyond
    y = 700, for which no axis bound is available. Use only the centres with `y_c ≤ 700`.
  * `OApriori` = HypA `|h_x| ≤ ¼` etc. on the whole cylinder `[−X, X]` (`:137–140`).
* **Lemma O conclusion is proved in Lean** **[R]**:
  * `lemmaO_statement` (`Hc/LemmaO/OStatement.lean`): on `|x| ≤ 1`, `|h_x − h₀_x| ≤ C₁√t`. Proof:
    `lemmaO_holds` (`Hc/LemmaO/OFull.lean:153`).
  * Constants: `cone_C1 ≤ 18.69` (`Hc/LemmaO/NumbersCone.lean:168`), `far_C1 ≤ 55.82` (`NumbersFar.lean:168`).
  * Time ratios: `timeRatio_cone ≤ 1.6001e-7`, `timeRatio_far ≤ 6.134e-9` (`Defs2Families.lean:206, 214`).
  * So `d1 = C₁√ratio ≈ 0.0075 / 0.0044` **[I]**. This is the paper's D5a, available if the paper's route is wanted.

## 3. The short lemma (route (c)), with numbers

**Lemma (axis angle at t₁).** For every centre with `y_c ∈ [300, 700]` (cone, or far with `y_c ≤ 700`):
`0 < Re(e d̄)` and `|Im(e d̄)| ≤ κ₁ Re(e d̄)`, where `d = rayDir` and
`κ₁ = 0.02 + 1.3056·1.5e-4·1.18·y_c`, so `κ₁ ≤ 0.182` (and `≤ 0.108` for cone centres, `y_c ≤ 380`).

Proof sketch **[I]**:
1. `e = c′(ϑ₁ y_c)/|·|`. By `ray_vec`, `rayH(c′)/rayY(c′) = f(τ₁, y_c)`, and `rayY(c′) > 0` from the chart's `dir`.
2. `|f| ≤ |U| + 0.02` by `sup_v_τ₁`.
3. `|U(α, y)| ≤ c_U α₁ · 1.18 · y`, from `y^{0.0246} ≤ 700^{1/40} ≤ 1.18`, because `1.18^40 ≈ 750 ≥ 700`. This is the
   same pattern as `abs_Uprof_le_lin` with `2` replaced by `1.18`.

Result: `|U(700)| ≤ 0.1618`, so `κ₁ ≤ 0.1818 < 2/9 = 0.2222`.

**Composition** (`axis_slope_compose`): `κc = (4κ₁+1)/(4−κ₁)`.
* Far: `κc ≤ 0.4524 < ½` (margin about 10%).
* Cone: `κ₁ ≤ 0.1078`, `κc ≤ 0.368`.
* Optional sharpening: a local Sobolev bound from `h2f` alone gives `sup|f−U| ≤ 0.0110` on `[60, 700]`, so
  `κ₁ ≤ 0.172` and `κc ≤ 0.441`.

SCOPE's "≈0.34" is close for the cone only because `s₀ = 0.08` happens to be near the true t₁ ray slope at y ≈ 380
(0.09–0.11). The reasoning behind it was wrong.

**Paper route (better margin, more coverage work)** **[I]**: use Lemma O's deviation on `|x| ≤ 1` instead of B4's ¼.
Then `|f(σ)| ≤ tan(atan κ₁(r′) + d1) ≤ tan(atan 0.182 + 0.0075) ≈ 0.19`. This needs the zone-III points at σ to lie in
conclusion regions (`r_c ± 50(1−e)`, `±113(1−e)`) rather than whole cylinders. It also needs Lemma O's `OHyp`
(B4 on `[τ₁, σ]`, `HypI` from `OData.hI`, the time ratio from F2).

**Minimal fix.**
1. Add `axis_angle_τ₁`, about 80–150 lines: `sup_v_τ₁`, the sharpened U bound, `ray_vec`/`dir`. It produces `κ₁ ≤ 0.182`.
2. Use the B4 + `axis_slope_compose` route (κc ≤ 0.453).
3. Restrict far members to `y_c ≤ 700`.
4. Correct row A7c in SCOPE and §36 item 1: the axis angle comes from `sup_v_τ₁`, not (H5); no NEEDS-CERT.
5. Item 2 (coverage/identification) remains the large part. The whole cylinder may be used, since B4 holds on
   `[−X, X]`, so the cone `±150λ₁` and far `±226λ₁` axial extents comfortably cover `[253, 700]λ₁` with tilt ≤ atan 0.182.

## 4. A7a, `[14, 28]` (brief)

**Paper source** **[R]**:
* `v44/continuation_v44.tex:44`: on `[14, 28]`, "the verifier's ramp value `≤7.13·10⁻³`".
* `v44/lemmaS_A_v44.tex:99` (ramp row): `|f| ≤ s_{I1} + U(28) + sup_ramp|d| + sup|χ₀^add| ≤ 7.13e-3`.
* The conversion is the chart lemma, `v44/chart_lemma_body_v44.tex:40–57`, Lemma C:lem:id(b):
  `Γ′ = T₁((1−ku) + i b)`, `f = tan(δ + arctan(b/(1−ku)))`.
  * δ is the angle between the S₁ arm tangent and the ray: `θ₁ − θ_∞`.
  * C:lem:bd(i) gives `|δ| ≤ k_b/μ` from the step-1 tail theorem (`hstail.profile_bounds`).
  * (ii): on `σ ∈ [14 − 2⁻¹⁹, 28 + 2⁻¹⁹]`, `sup|χ₀^add| ≤ 2.087e-8` and `|e| ≤ 4.39e-10` (certificate `n1_chart.json`).

So the paper gets the ramp slope from the tip chart plus a certified S₁ chart correction, not from (A)'s energies.

**Shrinker fact needed in Lean** **[I]**: a bound on the arm-vs-ray angle `|δ(σ)| = |arg(S.Γ′(σ) · conj rayDir)|` on
`σ ∈ [≈16, ≈31]`, i.e. `Y⁻¹([14, 28])` with `yOf x ≈ x − 2.249`, and `rayY` on that arc.
* Any `|δ| ≤ 0.1` is ample. The true value is about 1e-8, since the arm is exponentially close to its ray.
* It is not in `Num.TipS` and must come from step-1 tail data (NEEDS-CERT, small).

**Tip-side inputs:**
* `|u′| ≤ 1`, `|ku| ≤ ½` from member GS are useless: they give `|b/(1−ku)| ≤ 2`.
* Use instead either the B1(c) boxes on `[16.25, 31.25]` (`|w|, |w′| ≤ 0.01`, `|α| ≤ 1e-3`) plus sups of `ψ̂₃′`, `ĥ₂′`
  (SlowData), or GS-2 strict (0.041, A5, NEEDS-CERT).
* With `|u′| ≲ 0.05` and `|ku| ≲ 1e-3`: `|f| ≤ tan(|δ| + atan(0.05/0.999)) ≈ 0.05 + |δ|`. That is far below ½. **[I]**
