# SCOPE_LEMMA_U.md: plan for proving G2 (Lemma U) and G3 (Lemma W / Lemma O step 2) in Lean

Scoping only (2026-12-06, Opus). No Lean was built or run. Tags: **[V]** = verified by reading the file or
running a JSON query; **[I]** = inferred, not checked. Paths are relative to `C:\agy\hairclip-main`.
`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex` line n (572 lines, read in full).
`LO:n` = `s1spec/writeup/lemmaO_v32/lemmaO_v32.tex` line n (114 lines, read in full).

## 0. Summary

* **The statements do not match.** Two of the four assumed facts are weaker than the paper and too weak for the
  bootstrap fields they are meant to feed. One fact assumes a constant that is slightly below its certificate value.
  * `energy_crude` concludes `≤ 2·B̂`. That is the bootstrap level (B3U(a)) itself, not the improved bound.
    The paper (Prop. U with (K2)) gives `≤ B_j(cell) ≤ B̂_j`. `late_open` needs that strict bound.
  * `v_bounds_zoneI_II` (`|v| ≤ 0.09`, `|z₁| ≤ 0.45`) only reproduces B3U(b,c) at ratio 1.0.
    `improve` needs ratio `0.45`.
  * `ray_to_cyl` assumes the strip `K₃ ≤ 0.0541452`, but the certified value is `0.05414522335…`, which is
    larger. The downstream `ufineStrip_of_ufine` relaxes the bound to `0.054146`, so only the hypothesis
    literal is wrong.
  * `energy_fine` matches the paper.
* **The c' = 0.45 claim checks out, with one condition.** It is certified only if per-cell energy bounds are used
  (§1.5). With the uniform `B̂` the worst ratio is about 0.462 > 0.45 [I, my arithmetic].
* **What the proof needs.** Lemma U is a weighted-energy argument of about the same size as Lemma S(A). Lemma S(A)
  took about 35k Lean lines here (`SA/`, `SAD1/`, `SAProof/`: 34,913 lines [V]). The generic tools carry over:
  comparison, layer cake, sup-free and window Sobolev, divergence-form tables generic in the weight jets, and the
  L⁴/S33 identities. The weight-specific numeric bounds and the moving weight are new.
* **Estimate.** About 25k Lean lines (range 15k–40k) in about 70–110 modules, plus about 5–8k for prerequisites
  outside Lemma U proper (§2.0). Confidence is low.
* **Missing inputs.** Several trajectory inputs have no Lean producer. The main ones: the far-field slope PDE
  (`SlopeEqAt`) on the moving region; the verifier (D1) outputs `ā, b̄ = 2.14039e-7` and `β̄`; the zone-III ramp
  norms (D5a); `SAHypT`; and `FrameLaw` (G4). None of these creates a circularity (§3).

## 1. The four assumed facts against the sources

### 1.1 `energy_crude` (`LemmaU/Closure.lean:116–119`) [V]
Lean statement, verbatim:
```lean
  energy_crude :
    P3.P3_corA_statement →
    ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ : ℝ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * K.Bh j
```
**Paper: Prop. U (LU:247–278).** Hypotheses (U1)–(U6) on `[τ_ρ, τ']` give
`𝔈^ρ_j(τ) + (retained dissipation) ≤ 𝔅_j`. With (K2) (LU:447, 456) this gives `𝔅_j ≤ 𝒰_j(2) ≤ B̂_j` per y_c-cell,
with `B̂ = (4.8735e-6, 5.5941e-4, 0.36712)`.

**Discrepancies.**
1. The conclusion level is `2B̂` (the B3U(a) membership itself) where the paper has `B̂`, and per cell.
   As stated, the field cannot feed `late_open`, which needs `𝔈 ≤ B̂ < 2B̂` plus continuity (LU:464).
2. The premise `P3.P3_corA_statement` plays no role in the paper. P3 is the Lemma O/cylinder interior-regularity
   corollary (`P3/P3Statement.lean:92`). It is proved anyway (`P3/Main.lean:85`, `P3_corA_holds`). Drop it.
3. Prop. U uses ten trajectory inputs (§3). The current hypothesis structure hides all of them.

Definitions match the paper [V]:
* `energyU`/`PsiU`/`Launched` (`Defs2Far.lean:237–254`) match LU:93–98.
* The Lean integral runs over `[ln 28, ln(379.5λ₁/λ)]`. That is exactly the support of Ψ.
* `Launched` uses `∃ τρ ∈ [τ₁,τ], ρ = 56λ(τρ)`. This agrees with the paper when λ is continuous and decreasing.

### 1.2 `v_bounds_zoneI_II` (`Closure.lean:120–122`) [V]
```lean
  v_bounds_zoneI_II :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.v τ y| ≤ 0.09 ∧ |y * deriv (B.v τ) y| ≤ 0.45
```
**Paper: Lemma W with the covering (LU:374–383) and (K3) (LU:448, 456).** On each window, `|v| ≤ S₀(B)` and
`|z₁| ≤ S₁(B)`, where B is that centre's own (cell) energy bound. Then `|f| ≤ Ū+S₀ < 0.15`,
`|yf_y| ≤ pŪ+S₁ < 0.52` and `S₀ < 0.16`.

**Certified values** (U_cert, see §1.5):
* `S₀ ≤ 0.0123`.
* `S₁ ≤ 0.2022` (late centre) and `≤ 0.1676` (present centres).

So the Lean bounds `0.09` and `0.45` are true consequences but much weaker. Combined with the crude
`|U₁| ≤ 0.06` (`abs_U1At_le_zoneI_II`), `lemmaU_closure` returns exactly the bootstrap box `(0.15, 0.52, 0.16)`,
that is, no improvement at all.

### 1.3 `energy_fine` (`Closure.lean:123–125`, `Bfine` at :34) [V]
```lean
  energy_fine :
    ∀ τ ∈ Icc B.τ₁ τ', ∀ ρ ∈ Icc (150 * B.lam1) (168.67 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bfine j
```
**Paper: Prop. U-fine (LU:474–477).** It is the per-cell value of `𝔅_j` on the cells `[150,159]` and
`[159,168.67]`. It is not a separate estimate.

**Match.** `Bfine = (4.8722e-6, 2.6267e-4, 0.025848)` rounds up the certified
`(4.872140e-6, 2.626626e-4, 0.02584716)` (U_cert `ufine.Bhat`) [V]. It follows from the per-cell Prop. U with no
extra mathematics.

### 1.4 `ray_to_cyl` (`Closure.lean:310–316`) [V]
```lean
  ray_to_cyl :
    Curve.IsCDF I γ → Icc B.t1 ((B.P τ').t) ⊆ I → 0 < B.lam1 →
    (∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ) →
    UFine B Bfine τ' →
    H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) 0.1015028 0.0476842 0.0541452
```
**Paper.**
* LU:475: windows `[150,225]λ₁` and `[168.67,253]λ₁` with Lemma W give `K₂ ≤ 0.046957` and strip
  `K₃ ≤ 0.054146` in units `L_c = 50λ₁`.
* LO:79–94 (steps 2, 4, 5, 6): the frame changes `h_xx = sec³φ k` and `h_xxx = sec⁴φ(k_σ + 3tanφ k²)`, and from
  the ray chart `|k| ≤ |f'|`, `|k_σ| ≤ |f''| + 3|f|f'²`.
* The code is `zone3.py` (`fix13_v37chain/t5_zone3/zone3.py:150–207`) [V]:
  `s_str = tan(atan s₀ + 2S₀)`, `K2_str = (1+s_str²)^{3/2}·max_w L_c(pŪ+S₁)/y₀`, plus the `strip_part` formula.

**Certified values** (`zone3_interface.json` `cone_family.H6.at_Bhat_ref.cone`, sha `9fcafb6b…`, matches LU:49) [V]:

| quantity | certified | Lean literal | status |
|---|---|---|---|
| `slope.ufine` | 0.101502754 | 0.1015028 | OK |
| `K2.ufine` | 0.047684179 | 0.0476842 | OK |
| `K3.parts.ufine` | **0.054145223** | **0.0541452** | literal is below the bound |

**Discrepancies.**
1. **The K₃ literal is rounded the wrong way.** Use `0.0541453`.
2. **Missing premises.** The conversion uses the hand-off cone data `s₀ = 0.08` (H5, LO:52/68), which fixes the
   cylinder axis against the ray at `t₁`. It also needs the τ↔t correspondence (`t' = λ⁴`, so FrameLaw, G4) to
   cover every cylinder time in `[0,(t−t₁)/L⁴]`. Neither is among the premises.
3. **Frame drift.** `stripSet` is defined in the hand-off frame `(ξ₁, λ₁)`, but the ray chart and Lemma W live in
   the current frame `(ξ(τ), λ(τ))`, and `|ξ(τ)−ξ₁| ≲ āλ₁/c⁻ ≈ 1e-6 λ₁`. A point at hand-off radius `253λ₁ − ε`
   can sit just outside the window `[168.67, 253]λ₁` in the current frame. `zone3.py` ignores this. The Lean proof
   needs a small slop: shrink the strip, enlarge the last window slightly, or use the drift lemmas in `Zone3/`
   (`h6GeomDrift_holds`, `Zone3/Assemble.lean:299`).
4. The conversion consumes `UFine` at `τ = τ₁` too (LU:475 / zone3.py comment "Lemma U bound holds at t₁ too").
   `UFine` quantifies over `Icc τ₁ τ'`, so this is fine.

### 1.5 The B3U(b,c) improvement ratio 0.45 (GAPS addenda)
**Source.** `s1spec/writeup/lemmaU/bulk/fix13_v37chain/runs/prod1/t4_cert/U_cert_v36_pass2.json`. Its sha256
`645b3a80…` equals the pin at LU:48 [V].

`BootstrapInst.lean:116` normalises B3U(b,c) as `max(|f|/0.15, |fD|/0.52, |v|/0.16)`. Over the 14 zone-I/II
present cells and the late centre, the certified worst ratio is **0.449411**, at present cell
`y_c ∈ [159, 168.67]` (M0 margin ×2.225136) [V].

| centre | ratio | which bound |
|---|---|---|
| late | 0.2044 | M0 |
| late | 0.4250 | M1 |
| worst present cell | 0.449411 | M0 |
| `M0z` (all centres) | ≤ 1/12.99 | |

**So `c' = 0.45` is certified, with only 0.13% slack.** The certificate gets there with:
* (a) per-cell energy bounds `B(cell)`, not the uniform `B̂`;
* (b) `Ū = U₁(1.5·y_right·λ₁)` per cell. For the worst cell, `Ū = 0.0567737`, so `S₀ ≤ 0.0675 − 0.05677`.

**Consequences:**
* Lean's `|U₁| ≤ 0.06` (`Closure.lean:51`) is too crude: 0.06 + 0.01064 = 0.0706 gives ratio 0.47.
* With the uniform `B̂` I get `S₀(B̂) ≈ 0.01259`, so ratio ≈ 0.462 > 0.45 [I].
* A Lean proof of `improve` at 0.45 therefore needs U-crude in per-cell form, plus rpow bounds on `U₁` accurate to
  about 1e-4.
* Alternative: raise `bsC' .b3bc` to, say, 0.47 or 0.48. `gap` only needs `< 1`. The certificate's uniform-`B̂`
  margin then suffices, and the per-cell bookkeeping is needed only for `energy_fine`. **Recommended; owner
  decision.**

Other ratios in `bsC'` [V, from LU:456 and the certificate]:
* `0.2141 ≥ 2.14039e-7/1e-6`.
* `0.473 ≥ 1/2.116 = 0.4726`; the core margins ×5.745, ×4.407, ×5.450 are looser.
* B1(c) `0.79`: not checked here.

## 2. Proof decomposition (dependency order)

Size tags: SMALL ≤ 80 lines, MEDIUM 80–600, LARGE > 600, NEEDS-CERT = a fixed-number fact for an external verifier.
`CERT-U` = `U_cert_v36_pass2.json`. `CERT-Z` = `zone3_interface.json` (both under `fix13_v37chain/runs/prod1/`;
the paper cites `fix13_v37chain/t4_cert/out`, `t5_zone3/out`; `t5_zone3/out` copy diff-identical [V]).
**No file under `certificates/` covers Lemma U** [V: `certificates/` contains only cert1–cert4 and sonnet_checks].
A new `certificates/cert5_lemmaU/` would be needed.

### 2.0 Prerequisites outside Lemma U (trajectory facts)
| # | item | status |
|---|---|---|
| P-a | Far-field slope equation `SlopeEqAt` (`SA/Defs.lean:134`) on the **moving** region `s ∈ (ln 28, ln(379.5λ₁/λ(τ)))`. For late τ this goes beyond `ln 700`, so `SAHypT.slope` (only `(ln14, ln700)`) does not suffice. | **No Lean producer.** `SAHypT.slope` assumes it too (`SAD1/HypT.lean:41`). Derive from `IsCDF` + FrameLaw + ray chart, on the template of `GraphOpAssemble.graphEquation_of` (tip normal graph; proved, `GraphOpMain.lean:19`). Ingredients exist: `Gauge.curv_graph`, `dS_curv_graph` (`Gauge/Reparam.lean:114,140`). LARGE (1.5–3k). |
| P-b | Joint smoothness of `f` in `(τ,s)` on the moving region | EXISTS: `U1P.U1dV_holds` (`U1P/U1DV.lean:29`, proved) + `f_smoothV_of_U1dV` (:114). Its hypotheses need two-sided frame derivatives within `[τ₁,τ']` and smooth modulation fields (G4/G5). |
| P-c | FrameLaw (`λ' = −(¼−a)λ`, `t' = λ⁴`, `ξ' = −λb`) on `(τ₁,τ')`; λ continuous, strictly decreasing | G4 (no producer). Used everywhere: ∂_τΨ, launch times, ray↔cylinder time. |
| P-d | `|a|,|b| ≤ ā = 2.14039e-7`, `|α_τ − λ̃α| ≤ β̄ = 2.35488e-9`, `|α(τ₁)| ≤ 1.5e-4` | Verifier D1 outputs (`modsups_fin13v4c/final_alpha_points_5e-8.json`). F2 only gives 1e-6, and β̄ is not a member. Same inputs as `SAHypT.ab`, `.alpha_mod`. NEEDS-CERT + Lean bridge "path in verifier box ⇒ sup applies". |
| P-e | (A) conclusions at the conclusion level: `E^A ≤ Ê`; Lemma D windows `∫X_k ≤ C0_k + C1_k T`, k = 0,1 | EXISTS conditionally: `SA.D1.SA_theorem_holdsT` (`SAD1/CoreChartProof.lean:158`). Proved given `NumD1`, `NumD1L2` (numeric) **and** `SAHypT` (28 trajectory fields, `HypT.lean:32–62`, unproduced). The `SAHypT` producer is shared with `improve`. |
| P-f | Zone III (D5a): box Z1; ramp norms `N_k² ≥ sup_τ ∫_{ramp} z_k²` (k ≤ 2) and time-integrated `N_3²`; Z2/Z3 `n^III` (LU:341, 394–399) | **No Lean.** Needs Lemma O conclusions (EXISTS: `LemmaO/OCoreHolds`, `H6.lemmaOArc` `H6/Arc.lean:111`) converted cylinder → ray coordinates (the reverse of P-g). NEEDS-CERT for values (CERT-Z `DeltaR_detail.N_sq`, `box_III_380`, `n_III`). LARGE (2–4k). |
| P-g | Ray → cylinder frame change (Lemma O step 2) | Partly EXISTS: `Gauge.curv_graph`/`curv_reparam`/`curv_affine`; `H6.EndFace.axis_angle_of_slopes` (`H6/EndFace.lean:49`), `H6.TwoArcs.slope_ratio` (`H6/TwoArcs.lean:62`). |

### 2.1 Lemma U proper (U-crude) — paper order LU:57–383
1. **Weight calculus.** MEDIUM 250.
   * Support of `PsiU`; `η = χ = 1`, `D, φ ≥ 1` on windows.
   * `w_min = W(0) ≥ 0.73492` (tight: `e^{−1.2} ≤ 0.301196` is needed to about 2e-6). SMALL–MEDIUM via `Real.exp`
     Taylor bounds; the minimum over `[0, ℓ₁]` sits at the ends by convexity of `1/W`.
   * `(Dφ)'/(Dφ) = −4θ − K_b e^{−s}`.
   * `∂_τΨ_ρ = −c ∂_s[χ²W]·η²Dφ` (needs P-c).
2. **Frozen profile and mismatch.** MEDIUM 250.
   * Prop. B′: `∂_τU₁ + (¼−a)yU₁' = 0`.
   * Lemma dU (LU:77–85): `|∂_s^kδU| ≤ p^k c_δU y^p`, with `c_δU ≤ 1.46343e-8` (NEEDS-CERT, or Lean arithmetic
     from P-d).
   * The existing `deriv_U1At_eq` (`Closure.lean:89`) helps.
3. **v-equation.** MEDIUM 250. `∂_τ v = −c v_s − εL(G(f)−G(U₁)) + R̂` on the moving region, from P-a. Analogue of
   `SAD1/UEq.lean` (`u_equation`) with `U₁` in place of `U(α(τ),·)`.
4. **Lemma T (transport).** MEDIUM 400–600 (LU:110–138).
   * (i) the exact co-moving cancellation and (ii) signs: pointwise, by integration by parts on a fixed s-interval
     (Ψ has compact support).
   * (iii) the b-term with `Γ₁(Θ) ≤ 4 + 5.4e-22`: NEEDS-CERT, CERT-U `Gamma`.
   * (iv) outer `Δ^{R,b}`: NEEDS-CERT, CERT-Z.
   * Template: `SAD1/Transport.lean`.
5. **Energy identity** `d/dτ 𝔈^ρ_j`, j = 0,1,2. LARGE 1.5–3k.
   * Integrate over a fixed interval `[ln 28, L*]` with `L* ≥ ln(379.5λ₁/λ(τ))` locally in τ; Ψ vanishes outside,
     which **avoids the moving-domain issue**.
   * Needs local product neighbourhoods inside `regionV` (SMALL) and `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`
     (used in `LemmaO/CutoffEnergy.lean:122`, `EnergyV0.lean:87`).
   * The divergence-form tables `SAD1/DivAlg.lean` are generic in the weight jets `X m = Ξ^{(m)}` (header :26–33)
     and are reusable at levels 0,1 for `Ξ = εΨ_ρ`. Level 2 needs the analogue of the PW2 identities.
   * Ψ is only C² in s; `Ψ'''` has τ-dependent break points (`y = 56`, `r = r_χλ₁`). SAD1 handles break points as a
     `Finset` (`Toolkit/Interp.lean:35`).
6. **Base terms, Ĝ** (Step 1–2, LU:293–318). LARGE 3–6k.
   * L⁴ and S33 identities: generic EXISTS (`SAD1/PW1L4Gen`, `PW2L4Gen.l4_X`, `PW2S33Gen.s33_gen`,
     `SAProof/LemmaL.lemmaL_interp`).
   * The one-Young-step reserve argument (LU:301–310).
   * Ĝ entries, `Γ_m(Θφ)`, `κ̃`, `κ̃₂`, `Y_next`, `a_min`, (R2)/(R<2) margins: NEEDS-CERT (CERT-U `Ghat`, `Gamma`,
     `kappa*`, `rate_margin`; `u1_ghat.json`). Model: a `NumU` structure like `SAD1/NumD1.lean`.
7. **Inner ramp, Steps 3–6.** LARGE 3–5k.
   * K table: NEEDS-CERT, `u2_K.json`, CERT-U `K`.
   * Cubic classes via Lemma S: EXISTS `Toolkit2.SupFree.cubic_le`/`quartic_le` (`Toolkit2/SupFree.lean:39,99`).
   * Foot terms.
   * Conversion to (A) data: Prop. Xterm via EXISTS `Toolkit2.layer_cake` (`Toolkit2/LayerCake.lean:32`) + P-e.
   * Sweeps `Σ_in, Σ_E, S_X, Σ_X, Σ_rs` and their monotonicity in `x`, `y_c` (MEDIUM; values NEEDS-CERT, CERT-U
     `sweeps`).
8. **Couplings and b-coupling** (Step 7). MEDIUM 300.
9. **Outer ramp** (Step 8, LU:337–357). MEDIUM 1–2k given P-f. Values `Δ^R`: NEEDS-CERT, CERT-Z `DeltaR`.
10. **Forcing** (Step 9). MEDIUM 500. `|∂_s^j[εL G(U₁)]| ≤ c'_j U₁ ε` with `c' = (0.0520, 0.1446, 0.4324)`.
    The paper takes this from v3.2 Prop. B′ "[paper]". Provable for the explicit power profile, or NEEDS-CERT.
11. **Launch data** (LU:143–162). MEDIUM 800–1500.
    * (a) present centres from (H2) for `f−U₁` and (H3) at `τ₁`: hand-off thresholds, Cert4/S4.
    * (b) late centres from P-e at `τ_ρ` and B3U(a) neighbours at `τ_ρ`.
    * `c₂, c₃, C_A^D, q^D, Δ^in`: NEEDS-CERT, CERT-U `launch.*`.
12. **Prop. U assembly** (Step 10) with EXISTS `Toolkit2.cmp` (`Toolkit2/Comparison.lean:140`, continuous
    densities). MEDIUM 800.
13. **Cells.** MEDIUM 600. Per-cell instances, the sup over the cell (monotone in y_c), and (K2):
    `𝔅 ≤ B(cell) ≤ B̂`. NEEDS-CERT, CERT-U `margins.present_rows`, `supersolution`.
14. **U-fine.** SMALL 100. Restriction of item 13 to the cells `[150, 168.67]`.
15. **Lemma W + covering ⇒ B3U(b,c) strictly.** MEDIUM 300.
    * Window Sobolev EXISTS: `Toolkit2.WindowSobolev.abs_le_of_energy` (`Toolkit2/WindowSobolev.lean:107`, the
      exact `S₀` form).
    * Per-cell numerics: NEEDS-CERT, or kernel `norm_num` with rpow/sqrt bounds.
16. **Joint continuity** of `(τ,ρ) ↦ 𝔈^ρ_j(τ)` on 𝒦 (LU:462–464), for `late_open`/`late_closed`. MEDIUM 600.

### 2.2 G3 (ray → cylinder, `ray_to_cyl`)
1. Pointwise ray-chart → cylinder frame-change inequalities for slope, `h_xx`, `h_xxx` (LO:82–84). MEDIUM 600,
   from `Gauge.curv_graph`, `curv_reparam`, `curv_affine`.
2. Strip geometry: hand-off-frame strip ⊂ union of the two current-frame windows, with drift slop. Each cone-cylinder
   strip point is identified with a ray-chart point at the same physical time (τ ↔ t surjective, P-c).
   MEDIUM–LARGE 800–1500. Reuse `H6/EndFace.lean`, `H6/Arc.lean`.
3. Window energies → strip `L²` of `h_xxx` (the `strip_part` formula of zone3.py). MEDIUM 500.
4. Numeric `(0.1015028, 0.0476842, 0.0541453)` from `Bfine`: NEEDS-CERT (CERT-Z `ufine`, `cone_family.H6`) or
   kernel arithmetic.

## 3. Trajectory inputs and bootstrap members (for use inside `improve` / `late_open` on `[τ₁, σ]`)

Members from `BSMembers.lean`, each available as a hypothesis on `[τ₁, σ]` via `Step3.BS`:

| Lemma U input (paper) | Source in the bootstrap | Available from `BS(σ)`? |
|---|---|---|
| (U1) box on inner ramp/core | B2′ (`MemB2.f0/.f1`), plus `v = v_A − δU` | yes |
| (U1) box on zones I/II | B3U(b,c) (`MemB3Ubc`) | yes |
| (U1) `|z₁| ≤ M₁ᶻ` on zones I/II | B3U(a) at 2B̂ via Lemma W (`S₁(2B̂) ≤ 0.28593`, CERT-U `M1z_hyp_check` [V]) | yes |
| (U1) box on zone III | Z1 from D5a, i.e. B4 (`MemB4`) + (H5) + horizon | B4 yes; D5a conversion missing (P-f) |
| `U_max = 0.09` | `|α(τ₁)| ≤ 1.5e-4` (hand-off) | hand-off, not a member |
| (U3) `E^A ≤ Ê`, Lemma D `C0`, `C1` | (A) at the **conclusion level** (D3′ step) | via P-e (`SAHypT` unproduced). Using the members instead (`E^A ≤ 2Ê`, F1 at 2(C0+C1T)) would change every certified number. |
| (U4) neighbours `≤ 2B̂` | B3U(a) (`MemB3Ua`) | yes |
| (U5) outer-ramp norms `N_k²` | D5a from B4 | missing (P-f) |
| (U6) `ā`, `b̄`, `β̄` | D1 verifier outputs | **not members** (F2 gives only 1e-6; β̄ appears nowhere). P-d |
| (P1) smoothness | `MemG` + U1dV | yes, modulo G4/G5 |
| far PDE | — | missing (P-a) |
| ray→cyl: `s₀ = 0.08` at `t₁` | (H5) hand-off | hand-off |
| ray→cyl: τ↔t | FrameLaw | G4 |

**Circularity check.** I found none. The paper's order table (LU:420–434) is:
D1 → D5a → D3′(A) → U-crude → U-fine → D5b.

U-crude uses B3U(a) and B3U(b,c) only at the hypothesis level, and (A) only at the conclusion level. (A) in turn
uses B3U only at the hypothesis level (`SAHypT.box_seg`; Lemma N at 2B̂). So in Lean, `improve` must run in order:
1. D1 (no producer);
2. SA (P-e);
3. U-crude;
4. Lemma W;
5. H6.

`late_open` must reuse the same chain at σ, then add continuity.

**Places where the paper uses more than the bootstrap gives:**
* the D1 outputs `ā`, `β̄` (P-d);
* the hand-off data (H2) for `f−U₁`, (H3), (H5), α₁: Cert4/S4 numbers about the solution at `τ₁`. GAPS rule 1 says
  these may not be certificates, so they need a hand-off theorem;
* the far PDE (P-a).

## 4. Recommended module sequence

Each module compiles alone against already-built modules. Imports: `CWFlow.Hairclip.Defs2Far`,
`CWFlow.Hairclip.Toolkit2.All`, `CWFlow.Hairclip.BSMembers`. All three are light [I: built per STATUS].
The statements below are written without compiling; expect minor elaboration fixes.

**M1 `LemmaU/Weight.lean` [SONNET, ~200 lines].** Support and window lower bound of Ψ_ρ.
```lean
namespace CWFlow.Hairclip.Step3.LemmaU
open Set Real
/-- `w_min ≥ 0.73492` (`LU:93`; CERT-U `launch.wmin` = 0.7349215962…). -/
def wminU : ℝ := 73492 / 100000
theorem DU_ge_one (s : ℝ) : 1 ≤ DU s
theorem phiU_ge_one (s : ℝ) : 1 ≤ phiU s
theorem WU_zero_ge : wminU ≤ WU 0            -- needs exp (6/5) ≥ 3.320097 (Taylor partial sum)
theorem WU_ge_wmin {σ : ℝ} (hσ : σ ∈ Icc 0 ell1) : wminU ≤ WU σ   -- 1/W convex, WU_symm
theorem PsiU_eq_zero_of_le (lam1 lam ρ : ℝ) {s : ℝ} (hs : s ≤ Real.log 28) : PsiU lam1 lam ρ s = 0
theorem PsiU_eq_zero_of_ge {lam1 lam ρ s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hs : Real.log (379.5 * lam1 / lam) ≤ s) : PsiU lam1 lam ρ s = 0
theorem PsiU_window_ge {lam1 lam ρ s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hρ : 0 < ρ)
    (h56 : 56 ≤ Real.exp s) (hr : lam * Real.exp s ≤ rChi * lam1)
    (hσ : s - Real.log (ρ / lam) ∈ Icc 0 ell1) : wminU ≤ PsiU lam1 lam ρ s
```
Proof hints:
* use `etaU_of_le/_of_ge`, `chiU_of_le/_of_ge`, `WU_pos`, `WU_symm` (`Defs2Far.lean:199–232`);
* for `WU_ge_wmin`: on `[0, ℓ₁]` the denominator `Q(σ) = e^{−4(σ+.3)} + 1 + e^{4(σ−ℓ₁−.3)}` is convex with
  `Q(0) = Q(ℓ₁)`, so `Q ≤ Q(0)`.

**M2 `LemmaU/WindowSob.lean` [SONNET, ~200 lines].** Lemma W (LU:374) in the Lean objects.
```lean
def S0U (B : ℕ → ℝ) : ℝ := √(B 0 / (wminU * ell1) + 2 * √(B 0 * B 1) / wminU)
def S1U (B : ℕ → ℝ) : ℝ := √(B 1 / (wminU * ell1) + 2 * √(B 1 * B 2) / wminU)
theorem window_energy_le {lam1 lam ρ : ℝ} {v : ℝ → ℝ} {j : ℕ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hρ56 : 56 * lam ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hint : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam))) :
    (∫ s in Real.log (ρ / lam)..Real.log (ρ / lam) + ell1, sDer j v s ^ 2)
      ≤ energyU lam1 lam ρ v j / wminU
theorem windowSobolev {lam1 lam ρ : ℝ} {v : ℝ → ℝ} {B : ℕ → ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hρ56 : 56 * lam ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hv : ∀ s ∈ Icc (Real.log (ρ / lam)) (Real.log (ρ / lam) + ell1),
      ContDiffAt ℝ 3 (fun s => v (Real.exp s)) s)
    (hint : ∀ j < 3, IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam)))
    (hE : ∀ j < 3, energyU lam1 lam ρ v j ≤ B j) :
    ∀ y ∈ Icc (ρ / lam) (3 / 2 * ρ / lam), |v y| ≤ S0U B ∧ |sDer 1 v (Real.log y)| ≤ S1U B
```
Proof route:
* `Toolkit2.abs_le_of_energy` with `G = sDer 0 v` (resp. `sDer 1 v`) on `[ln(ρ/λ), ln(ρ/λ)+ℓ₁]`;
* `window_energy_le` gives `B_k / w_min`;
* `√(B₀B₁/w²) = √(B₀B₁)/w`;
* `ln(ρ/λ) + ℓ₁ = ln(1.5ρ/λ) ≤ ln(253λ₁/λ)`, inside the integration range.

**M3 `LemmaU/B3bcStrict.lean` [OPUS for the table and statement, SONNET for the numerics, ~250 lines].**
B3U(b,c) at ratio 0.45 from per-cell energies.
```lean
def cellEnd : Fin 15 → ℝ := ![56, 60, 64, 70, 76, 84, 92, 100, 110, 120, 130, 140, 150, 159, 168.67]
/-- upper roundings of CERT-U `margins.present_rows[i].B` (zone I/II rows) -/
def Bcell : Fin 14 → ℕ → ℝ
/-- upper rounding of CERT-U `margins.late_window.B` -/
def Blate : ℕ → ℝ
theorem qB3bc_le_045 {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hle : B.lam τ ≤ B.lam1)
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hcell : ∀ i : Fin 14, ∀ ρ ∈ Icc (cellEnd i.castSucc * B.lam1) (cellEnd i.succ * B.lam1),
      ∀ j < 3, energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Bcell i j)
    (hlate : ∀ ρ ∈ Ico (56 * B.lam τ) (56 * B.lam1), ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ Blate j)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, ∀ j < 3, IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2)
      volume (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    ∀ y : ℝ, 56 ≤ y → B.lam τ * y < rChi * B.lam1 →
      |B.f τ y| ≤ 0.45 * 0.15 ∧ |B.fD τ y| ≤ 0.45 * 0.52 ∧ |B.v τ y| ≤ 0.45 * 0.16
```
How it goes:
* Covering (LU:383): `ρ = λy` if `λy ≤ 168.67λ₁`, else `ρ = 168.67λ₁`.
* `fD = sDer 1 v + pU₁`: the computation is in `Closure.lean:289–302`.
* `U₁` is increasing in r.
* The 15 × 3 numeric facts `U₁hi + S0U ≤ 0.0675`, `pU₁hi + S1U ≤ 0.234`, `S0U ≤ 0.072` need `U₁(253λ₁)` to about
  1e-4. Either prove them with `Real.exp`/`Real.log` bounds, or put them in a `NumB3` structure backed by a new
  `certificates/cert5_lemmaU/` script reading CERT-U.
* If the owner raises `c'` (§1.5), Bcell collapses to `B̂` and M3 shrinks to about 100 lines.

**Then:**

| order | module | content | size | tier |
|---|---|---|---|---|
| M4 | `LemmaU/Spec.lean` | Corrected target statements replacing `LemmaUHyp`. Named per-cell `uCrude_statement` and `UCrudeInputs`, one field per row of §3, each with its named producer (GAPS rule 3). Drop the P3 premise. | ~200 | OPUS |
| M5 | `LemmaU/Profile.lean` | Prop. B′, Lemma dU (item 2) | ~250 | SONNET |
| M6 | `Far/SlopeEq*.lean` | P-a. Statement OPUS, then 3–6 proof modules | 1.5–3k | OPUS sig, SONNET proofs |
| M7 | `LemmaU/VEq.lean` | Item 3 | ~250 | SONNET |
| M8 | `LemmaU/Transport.lean` | Lemma T | 400–600 | OPUS sig, SONNET |
| M9 | `LemmaU/EnergyId*.lean` | Item 5 | 4–6 modules | OPUS |
| M10 | `cert5_lemmaU` + `LemmaU/NumU*.lean` | Generated `NumU` structures from CERT-U, CERT-Z, `u1_ghat`, `u2_K`, `u34_primary` (model: `SAD1/NumD1.lean` + `gen_numd1.py`) | — | HAIKU/SONNET |
| M11–M14 | `LemmaU/{Base, InnerRamp, OuterRamp, Forcing}*.lean` | Items 6, 7, 9, 10 | 15–30 modules | — |
| M15 | `Zone3/RampNorms*.lean` | P-f | — | — |
| M16 | `LemmaU/Launch.lean` | Item 11 | — | — |
| M17 | `LemmaU/PropU.lean` | Item 12 | — | — |
| M18 | `LemmaU/Cells.lean` | Item 13 | — | — |
| M19 | `LemmaU/Fine.lean` | Item 14 | — | — |
| M20 | `LemmaU/JointCont.lean` | Item 16 | — | — |
| M21 | `LemmaW/RayToCyl*.lean` | §2.2 | 3–5 modules | — |
| M22 | `LemmaU/ClosureV2.lean` | Feed `improve` and `late_open` | — | — |

M1, M2, M5 and M10 can start immediately and in parallel. M3 waits on the owner's c′ decision.

## 5. Size, confidence, risks

**Size.**

| part | lines |
|---|---|
| Lemma U proper (items 1–16) | ~20k (12k–32k) |
| G3 | ~2.5k |
| P-a | ~2k |
| P-f | ~3k |
| **Total** | **~25–30k in ~70–110 modules** (excluding the `SAHypT`/D1 producers, which are shared with `improve` and counted under G1) |

Basis: Lemma S(A) cost about 35k here [V], and Lemma U has the same architecture (3 levels, Ĝ, ramp tables, cubic
classes) plus a moving weight, launch and sweep data, and an outer ramp. Reuse of the generic identities might save
30–40%. **Confidence: low (±50%).**

**Top risks.**
1. **The far PDE (P-a) is unproved everywhere.** Both SA and U assume it. Deriving the ray-graph slope equation from
   `IsCDF` in rescaled coordinates, with the transport term `b cθ e^{−s}`, is new work. The sign conventions for b
   (`BSMembers.lean:29–33`) are a known trap.
2. **Moving weight and break points.**
   * Differentiating `∫Ψ_ρ(s,τ) z_j²` in τ needs λ differentiable (G4) and smoothness of f on a τ-dependent
     region (`regionV` is not a product).
   * The fixed-superset-interval trick (Ψ has compact support) should avoid moving-domain calculus, but it needs a
     uniform local product neighbourhood.
   * `Ψ'''` jumps at τ-dependent points, so integration by parts must be split per τ.
3. **Certificate volume.** Lemma U carries about 40 certified tables and numbers (Ĝ, K, sweeps, launch, `Δ^R`,
   cells), and no `certificates/` verifier exists for them. The level-2 dissipation budget has **zero slack**
   (LU:301), so any constant inflation in Lean breaks closure. The Lean identities must match the scripts'
   classes exactly, as SAD1 did with generated tables.
4. **Tight margins.** c′ = 0.45 has 0.13% slack and needs per-cell energies. `w_min` needs exp to about 2e-6.
   (K6) is ×1.188, U-fine `B̂₀` ×1.026 (design only).
5. **Missing producers** P-d (D1 `ā`, `β̄`), P-e (`SAHypT`) and P-f (D5a) gate Lemma U. Without them Lemma U can
   only be proved as an implication from a named input structure, which is acceptable under GAPS rule 3 if listed.
6. **G3 geometry.** The hand-off-frame strip versus current-frame windows (drift), and the time
   reparametrisation τ ↔ t.
7. **Paper items marked [paper] without detail.** `c'_j` of v3.2 Prop. B′ (LU:275, 512) and the (A)-table reuse
   "L4_general_weight.md" (LU:293). Those sources were not read in this session (`step3_proof_v32.tex` and
   `L4_general_weight.md` were not located).

**Sources I could not find in the repo:**
* `STATEMENTS_r2.tex`, `L4_general_weight.md`, `continuation_v33.tex`: not searched exhaustively;
  `continuation_v44.tex` exists in `fix27_texts_v44/`;
* the separate certificate `lemmaR_consts.json` (not needed for this scope).
