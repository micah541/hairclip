# WP-9 (Definitions II): design record

24 Nov 2026. Lean files, all new, in `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`:
`Defs2Far.lean`, `Defs2Families.lean`, `HandOff.lean`, `BSMembers.lean`. Compile status, hashes and logs: `WP9_REPORT.md`,
`SHA256SUMS`, `logs/`.

This layer states the hand-off, the members of `BS`, the shell and window energies and the Lemma O families.
**It has been read by nobody but its author.** Section 5 lists what a reviewer should check first.
No theorem of step 3 is proved here, and nothing here shows that step 3 is closed.

Paths: texts relative to `/home/claude/s1spec/writeup/`; `v44/` = `lemmaU/bulk/fix27_texts_v44/`; `v32` =
`step3_proof_v32/step3_proof_v32.tex`; `AI` = `author_items/author_items.tex`; `S4` = `step4_proof_v3/step4_proof_v3.tex`.
Source hashes (sha256, first 16 hex) at the time of reading: `v44/step3_v44_main.tex` acf59ffb1ce196bb,
`v44/bootstrap_v44.tex` baefe7bd8b9ddc5c, `v44/step4_handoff_v44.tex` 3c498a8690461409, `v44/lemmaU_v44.tex`
5535e826f3bd31f6, `v44/lemmaS_A_v44.tex` 9fd4f000897b077b, `v44/continuation_v44.tex` fd05adcc42342595,
`v44/ei_lemma_v4c_v44.tex` 7093faed63ae8466, `v44/chart_lemma_body_v44.tex` 03882c0d53b14cc9, `v44/numbers_A_v44.tex`
0fb33062def6f208.

Namespace: `CWFlow.Hairclip.Step3` (as WP-8). Imports: `DefsEnergy` (WP-8), `LemmaO.Smoothstep` and `Gauge.Defs`
(WP-1, WP-6: `sstep`, `Cyl`, `GraphArc`, `graphFn`, `HypA`, `HypI`, `dx`). Nothing from WP-10 is imported:
`BSMembers.lean` groups the members the way WP-10's `BootstrapData` needs them (§2), and the instantiation is WP-12's.

## 1. Conventions

| Item | Convention | Where fixed |
|---|---|---|
| Flow, curve | `γ : ℝ × ℝ → ℂ` (physical, lift parameter). "The curve" of the hand-off is the slice `γ(P₁.t, ·)`. | PLAN R4 |
| Frame | `P = (t, λ, ξ, α)`, `Γ_P = (γ(t) − ξ)/λ` (`FramePt.curve`, WP-8). | `v44/U1_regularity_v44.tex:123` |
| Tip parameter | `θ₀` stays an argument. (H6) asks `c(2θ₀ − θ) = conj c(θ)`, so `θ₀` is a fixed point of the reflection; with `θ₀ = 0` this is PLAN's `γ(t, −θ) = conj γ(t, θ)` (`H6.sym_zero`). | WP-8 A2; `v44/step3_v44_main.tex:50` |
| Chart witnesses | Explicit functions: `u, θ` (tip chart, `|x| ≤ 60`), `h, ϑ` (ray chart, `y ∈ [14, Ymax]`), tied to one arc by `IsCharts`. `HandOff` is an existential over them; `BSData` carries them as functions of `(τ, x)`, `(τ, y)`. | WP-8 A2–A4 |
| Far-field `y` | the **ray coordinate** `Re(e^{−iθ_∞}Γ)`; `s = ln y`; physical radius `r = λy`. | `v44/chart_lemma_body_v44.tex:23`; WP-8 A3 |
| Slope | `f = dh/dy = derivWithin h [14, Ymax]` (`slopeOf`); `y f_y` = `slopeD`. | `v44/chart_lemma_body_v44.tex:23` |
| `s`-derivatives | `z_j = ∂_s^j v` = `iteratedDeriv j (s ↦ v(e^s))` (`sDer`), two-sided; used only under integrals. | `v44/lemmaU_v44.tex:68` |
| Energies | interval integrals in `s`; weight `ω = 28/y = 28 e^{−s}`. | `v44/lemmaS_A_v44.tex:55, 312` |
| Arm | only the arm `x > 0` carries far-field statements and Lemma O members (as WP-8's `GRayWith`); the other arm is the mirror image under (H6). | WP-8 A4 |
| Half-line norms | `Λ`, `A`, `W₁` are WP-8's (half line); nothing new. | WP-8 A6 |
| Pointwise `w`-boxes | `w′`, `w″` are derivatives within `[−60, 60]` (`wD1`, `wD2`), so the boxes make sense at `x = 60`. | – |
| `χ₃₂` regions | the strip is `x ∈ [29 − σ_tip, 32 − σ_tip]` (`S.xChi0`, `S.xChi1`), exact in `σ`. The D-2a box is on `x ∈ [16.25, 31.25]`, as the text states it. | `AUDIT_chi32/AUDIT_CHI32.md` §2(c) |
| Smoothstep of (A), Lemma U | `LemmaO.sstep` = `t³(10 − 15t + 6t²)` clipped; not `S₇`. | `v44/lemmaS_A_v44.tex:57`; `v44/lemmaU_v44.tex:92` |
| Lemma O members | a `Gauge.Cyl` fixed in physical space: origin `γ(t₁, θc)`, axis the unit tangent there, `L = Lrel·λ₁`, half-width `X`; graph functions in cylinder units, cylinder time `(t − t₁)/L⁴`. | `AI:127–145`; `S4:733–737` |
| Sign of `b` | `BSData.a`, `BSData.b` are the **frame** functions: `λ′ = −(¼ − a)λ`, `ξ′ = −λb` (`FrameLaw`, the hypotheses of WP-14's statement). The graph equation of `EI_SPEC.md` §2.1 uses `b_graph = −b_frame` (WP-16). The hand-off has no `b`; the one member with `b`, (F2), bounds `|b|`. | `v44/U1_regularity_v44.tex:139`; `lean_wp/WP16/WP16_REPORT.md` |
| Decimals | written as decimal literals in statements; named constants are rationals with an `_eq` lemma. | – |

## 2. Lean definition ↔ text

### `Defs2Far.lean`

| Lean | Text | Note |
|---|---|---|
| `pExp`, `cU` | `v44/lemmaS_A_v44.tex:55, 65`; `v44/lemmaU_v44.tex:66` | `1.0246`, `1.3056` |
| `Uprof α y` | `v44/lemmaS_A_v44.tex:65`; `v44/chart_lemma_body_v44.tex:23` | `U(α, y) = 1.3056 α y^p` |
| `U1 α₁ λ₁ r`, `U1At` | `v44/lemmaU_v44.tex:66, 70`; `v44/step3_v44_main.tex:32` | frozen profile; `U1At_handoff`: at `λ = λ₁` it is `U(α(τ₁), ·)` |
| `dProf D α y` | `v44/lemmaS_A_v44.tex:65–69` | `d = α(ψ̂₃′ − 1.3056 y^p) + α²ĥ₂′`, `x = y + 2.2490776515` |
| `sDer j v s` | `v44/lemmaU_v44.tex:68`; `v44/lemmaS_A_v44.tex:61` | `sDer_one`: `∂_s v = y v_y` |
| `shellE v j y₀ y₁` | `v44/lemmaS_A_v44.tex:312`; `step4/p2/v33/win_arb.py:4–6` | `∫_{ln y₀}^{ln y₁} (28/y)(∂_s^j v)² ds`, no cutoff |
| `etaIn`, `etaOut`, `etaA` | `v44/lemmaS_A_v44.tex:59–60` | `etaA_of_mem`: `η_A = 1` on `[28, 350]` |
| `energyA vA j` | `v44/lemmaS_A_v44.tex:61`; `v44/lemmaU_v44.tex:99` | `E^A_j` over `[14, 700]` |
| `ell1`, `WU`, `gU`, `DU`, `Kb`, `phiU` | `v44/lemmaU_v44.tex:93–94` | `WU_symm`, `WU_le_one` |
| `etaU`, `rChi`, `chiU` | `v44/lemmaU_v44.tex:95` | `chiU_of_le/_of_ge` (ends `253λ₁`, `379.5λ₁`) |
| `PsiU λ₁ λ ρ s` | `v44/lemmaU_v44.tex:96–97` | `χ` evaluated at `r = λe^s` |
| `energyU λ₁ λ ρ v j` | `v44/lemmaU_v44.tex:98, 102` | integral over the support bound `[ln 28, ln(379.5λ₁/λ)]` |
| `Launched λ₁ λ(·) τ₁ τ ρ` | `v44/lemmaU_v44.tex:96` | present: `ρ ≥ 56λ₁`; late: `ρ = 56λ(τ_ρ)`, `τ_ρ ∈ [τ₁, τ]` |

### `Defs2Families.lean`

| Lean | Text | Note |
|---|---|---|
| `OFamily`, `coneFam`, `farFam` | `v44/step3_v44_main.tex:49`; `v44/bootstrap_v44.tex:41`; `v44/lemmaU_v44.tex:409`; `lemmaO_v32/lemmaO_v32.tex:65–70`; `v32:97` | `(50, 3, 0.12, 0.18; 0.08, 0.03, 0.004)`, `(113, 2, 0.15, 0.3; 0.08, 0.04, 0.004)` |
| `coneR0/R1`, `farR0` | `v44/step3_v44_main.tex:35, 49` | `300, 380, 490` |
| `IsMemberCyl c θc L X C` | `lemmaO_v32/lemmaO_v32.tex:51`; `S4:733, 737` | relational, so no proof arguments |
| `ArcAt γ C t θc a b` | `AI:127–129, 163` | single-time `GraphArc` through the centre |
| `h0Fn` | `AI:128, 144` | `graphFn` at `t₁`; slice `τ = 0` |
| `OData F γ C t₁ a b` | `lemmaO_v32/lemmaO_v32.tex:52–55` (H2–H5) | `HypI` + thresholds `s₀, m₂, n₃` |
| `OHandOff`, `H5` | `v44/step3_v44_main.tex:49` | H1 (arc) + data, every member |
| `OGraph`, `OMembersAt` | `v44/continuation_v44.tex:38`; `v44/bootstrap_v44.tex:42` | the `OMembers` parameter of WP-8's `G` |
| `OApriori`, `B4` | `v44/bootstrap_v44.tex:41`; `lemmaO/lemmaO.tex:25`; `lemmaO_v32/lemmaO_v32.tex:110` | `HypA` with `K₂ = K₃ = K` on `[t₁, t]` |
| `coneCentres ϑ₁`, `farCentres ϑ₁ θend` | `v44/step3_v44_main.tex:35, 49`; `S4:737` | lift parameters (B3, B4) |
| `K4At γ t₁ λ₁ θc` | `v44/step3_v44_main.tex:47`; `v32:95`; `S4:677` | B5 |
| `timeRatio`, `timeRatio_cone/_far` | `lemmaO_v32/lemmaO_v32.tex:29, 57, 62`; `v44/step4_handoff_v44.tex:41` | H7 as closed arithmetic: `≤ 1.6001e-7`, `≤ 6.134e-9` at `ā ≤ 2.14039e-7` |

Lemmas: `coneFam_halfwidth` (150), `farFam_halfwidth` (226), `coneFam_K`, `farFam_K`, `OApriori.oGraph`,
`B4.oMembersAt`, `OHandOff.mono`, `OApriori.mono`.

### `HandOff.lean`

| Lean | Text | Note |
|---|---|---|
| `IsCharts S c θ₀ Ymax u θ h ϑ` | `v44/continuation_v44.tex:35` | witness form of `GRayWith` without slope bound |
| `slopeOf`, `slopeD` | `v44/chart_lemma_body_v44.tex:23` | `f`, `y f_y` |
| `GSOf` | `v44/GS_lemma_v44.tex:39` | witness form of `GSWith`; `GSOf.gsWith` |
| `alpha1`, `sqrtLam1` | `v44/step3_v44_main.tex:43` | `1.5e-4`, `5e-8` |
| `H2thr`, `H2fthr`, `H3thr` | `v44/step3_v44_main.tex:44–47`; `v44/numbers_A_v44.tex:155–156` | `(1e-8, 1e-6, 1e-3)`, `(1e-6, 5e-6, 1e-5)`, `(2e-7, 1e-5, …)` |
| `yWin0`, `yWin1` | `v44/step3_v44_main.tex:47` | `50`, `253.125` |
| `H6 c θ₀` | `v44/step3_v44_main.tex:50`; `v44/step4_handoff_v44.tex:43` | smooth, `2π`-periodic, immersed, symmetric |
| `HandOffWith … u θ h ϑ θend` | `v44/step3_v44_main.tex:41–52`; `v44/step4_handoff_v44.tex:39–47` | one field per item (docstring) |
| `HandOff S D γ θ₀ P₁` | same | `∃ u θ h ϑ θend, HandOffWith …` |

Lemmas: `IsCharts.gRayWith`, `H6.sym_zero`, `H6.tip_im`, `HandOffWith.gsOf`, `.gsAt` (hand-off ⇒ WP-8's `GSat`),
`.h1_Lam'` (`Λ ≤ 2.5e-15`), `.h1_alpha'`, `.U1_eq`, `.tip_im`, `.oMembersAt` ((H5) ⇒ the Lemma O clause of G at `t₁`),
`HandOff.gsAt`.

### `BSMembers.lean`

| Lean | Member | Text |
|---|---|---|
| `BSData`, `BSConsts` | data, constants | `v44/bootstrap_v44.tex:32, 48` |
| `FrameLaw B τ` | (not a member) frame ODE; fixes the sign of `b` | `v44/U1_regularity_v44.tex:137–139` |
| `MemGS` | GS | `v44/bootstrap_v44.tex:36` |
| `MemB1a`, `MemB1b` | B1(a), B1(b) | `:37` |
| `ValidityBox`, `B1cBox`, `MemB1c` | B1(c) | `:37`; `v44/ei_lemma_v4c_v44.tex:47–57` |
| `MemF1`, `MemF2` | BF | `:38` |
| `MemB2` | B2′ | `:39`; `v44/lemmaU_v44.tex:407` |
| `MemB3Ua`, `MemB3Ubc` | B3U | `:40` |
| `MemB4` | B4 | `:41` |
| `MemG` | G | `:42`; `v44/continuation_v44.tex:38` |
| `MemReg`, `MemScalar`, `MemLate`, `MemNoGap`, `Mem`, `BS` | the set, grouped as the closure proof groups it | `:34`, `:46`, `:96`, `:100` |
| `InBmod` | `𝔅_mod` | `:44` |
| `UFine` | U-fine | `v44/lemmaU_v44.tex:474`; `v44/bootstrap_v44.tex:79–80` |

Correspondence with WP-10's `BootstrapData`: `Reg = MemReg`, the scalar family = the conjuncts of `MemScalar`,
`Late = MemLate`, `NoGap = MemNoGap`. Writing each scalar member as `Q i τ ≤ c i` needs sups over regions and is left
to WP-12.

Lemmas: `BSData.v_τ₁` (`v = v_A` at `τ₁`), `MemGS.gsAt`, `MemG.gat` (member G ⇒ WP-8's `Gat` with
`OMembers := OMembersAt`), `MemB4.oMembersAt`, `BS.mono`, `BS.inBmod`, `launched_of_fine`, `UFine.of_BS`,
`HandOffWith.isCharts_τ₁`.

## 3. Ambiguities and findings

Ordered by effect on a statement. "Chosen" is what the Lean files do.

**B1. (H4) range.** `v44/step3_v44_main.tex:48` states the graph property on `y ∈ [48, 700]`, but (H2) is an integral
of `f − U₁` over `[14, 60]`, and `v44/continuation_v44.tex:46` says "G at `τ₁` needs (H4) on `[14, 700]`"
(certified there). Chosen: the ray chart of the hand-off is on `[14, 700]`. This is a stronger hypothesis than the
theorem's sentence; the text of (H4) should say `[14, 700]`.

**B2. No link between the tip chart and the ray chart in the texts.** (H2) uses `f`, (H1) uses `u`; that they
describe one arc is implicit ("the arc `Γ_tip`"). Chosen: `IsCharts` (link + same direction), as WP-8 A4.
Also: on the overlap `x ∈ [16.25, 60]` / `y ∈ [14, 57.75]` the two charts are related by the chart lemma
(`v44/chart_lemma_body_v44.tex:25–39`), not by `y = x − 2.2490776515`. The boxes of B1(c) are in `x`, those of B2′ in
the ray `y`, and B2′ `s1` (`S^V_1 = sup y|w″|` on `x ∈ [34.25, 60]`) mixes them through `y = x − 2.2490776515`
(`yOf`), as `v44/ei_lemma_v4c_v44.tex:53` does. Stated literally.

**B3. "Centres `[300, 380]λ₁`", "centres `≥ 490λ₁`": radius of what?** Radius from the frame centre, distance
along the ray, or arclength (`S4:737` discusses "read as arclength or as radius"). Chosen: the ray coordinate of the
hand-off frame; the cone centres are `ϑ₁([300, 380])`.

**B4. The far family has no upper end in the texts.** "Centres `≥ 490λ₁`" cannot be a ray coordinate beyond `700`
(the arm leaves the graph region; it crosses the axis at arclength `≈ 3.3·10⁴`, `S4:742`). Step 4 certifies "every
centre on the arm (and its mirror) from the first far centre to the far end" (`S4:737`). Chosen: the far centres are
all lift parameters between `ϑ₁(490)` and `θend`, where `θend = θ₀ ± π` is the far fixed point of the reflection, on
the side of the arm `x > 0` (`HandOffWith.far_end`). This uses that the lift parameter is `2π`-periodic and the
reflection is `θ ↦ 2θ₀ − θ`. The mirror arm is not stated (convention "Arm").
If the paper means something weaker (e.g. only up to some radius), B4 and (H5) here are stronger than the text.

**B5. `K₄ ≤ 0.06` of (H3).** `v44/step3_v44_main.tex:47` says "on the cone cylinders at `τ₁` (as v3.2)"; v3.2 and
`v44/main_v3_v44.tex:310` say "on `y ∈ [50, 350]`"; step 4 certifies it on one cylinder, `r_c = 200`, `L = 50`,
`X = 3` (`S4:677`). The v44 cone cylinders have centres `[300, 380]` and cover `[150, 530]λ₁`, so "the cone
cylinders" and "`[50, 350]`" are different regions. Chosen: the certified cylinder (centre `ϑ₁(200)`),
`K₄ = L³ sup|h⁗|` over the centre tangent. Note: on the v44 members the fourth jet is already bounded by `M = 0.12`
in (H5). I found no consumer of `K₄ ≤ 0.06` in the v44 texts; it may be vestigial. To be decided by the authors.

**B6. (H5) "graph test, time ratio".** Graph test = Lemma O H1, read as "there is a graph arc through the centre"
(`AI:163`). The time ratio (H7) and H9 are "internal to step 3" (`v44/step4_handoff_v44.tex:47`): H7 is arithmetic
in `ā` (`timeRatio_cone/_far`; the comparison with `t*` is WP-5), H9 is the smoothness of the flow. Neither is a field
of `HandOff`. The box height `H` and `C₀` of H1 are dropped (`AI:164`).

**B7. Barrier functions of B1(a,b).** "The `α`-barrier of the march", "`a*λ` in the tail", `L(τ)`, `ℓ(τ)` are
outputs of the verifier's rate table (`v44/flux2_lemma_v44.tex:168, 188`). In the tail `λ` is the scaling variable
`λ² = ℓ/L*`, **not** the frame scale `λ(τ)`; the text of B1(a) does not say so. Chosen: parameters
`BSConsts.alphaBar`, `Lbar`, `twoC`.

**B8. (H6) "the forcing norm is determined by `α(τ₁)`"** is a remark, not a condition on the curve. No field.

**B9. (H1) "the modulated decomposition exists at `τ₁`".** Chosen: the tip chart exists (`charts`) and the three
constraints hold for `w = u − αψ̂₃ − α²ĥ₂` (`v32:93`: "with all three constraints satisfied"). `(a, b, β)` at `τ₁`
are not part of the hand-off.

**B10. B2′ "`sup|v_A| + sup_core|d| ≤ 0.0153`"** is a sum of two sups; stated as `|v_A(y)| + |d(y′)| ≤ 0.0153` for
all `y, y′ ∈ [28, 60]` (equivalent). "`S^V_1 ≤ 0.6`" is read with `v44/ei_lemma_v4c_v44.tex:53`; the improvement
table (`v44/bootstrap_v44.tex:60`) derives it as `S^v_1 + sup|Dd|` in the ray chart, a different expression for the
same input.

**B11. Box regions of B1(c).** Taken as printed (`x`-intervals), except the strip (`σ ∈ [29, 32]`, exact). The
`[0, 8]` box of (E2) is in `x` per the region labels of the verifier (`KREG`, `"4<x<=8"`); I did not check whether
its certificate integrates in `σ`. `|w| ≤ 0.02 on [0, 34.25]` and `|w| ≤ ½ on [34.25, 60]` overlap at `34.25`
consistently.

**B12. (F2) `|(a, b)| ≤ 10⁻⁶`** read componentwise (`ā = b̄` in the texts).

**B13. Launch of late centres.** "The unique `τ_ρ` with `ρ = 56λ(τ_ρ)`" presupposes `λ` strictly decreasing.
`Launched` asks for some `τ_ρ ∈ [τ₁, τ]`; under a monotone `λ` that is the text's condition.

**B14. Regularity.** The chart structures ask `C¹` only (WP-8). The energies use up to `∂_s³ f` and `w̃″`; where a
function is not differentiable Lean's derivative is `0`. Under (H6) the charts are smooth (implicit function
theorem), which is not proved here. Until it is, a hand-off hypothesis such as `shellE … ≤ thr` is weaker than the
text's if the witness `h` were not smooth. A reviewer may prefer explicit `ContDiffOn` fields in `IsCharts`.

**B15. Well-definedness.** `HandOff` and `BS` are stated for witnesses, so they do not need uniqueness of the charts.
Uniqueness of `u` is WP-8 (`tipChart_unique`); uniqueness of the ray chart `h` given the arc is not proved.

**Smaller points.** (H3) window range: v44 `253.125`, v3.2 and `main_v3_v44.tex:310` `253`; chosen `253.125`.
`U₁` is "frozen in physical space" as a function of `r`; `r = λy` with `y` the ray coordinate (B3).
`energyU` integrates over `[ln 28, ln(379.5λ₁/λ)]`, the text's support, rather than over `ℝ`.

## 4. Parameters left abstract (PLAN WP-9: "recorded as such")

| Parameter | Where | Why | Who supplies it |
|---|---|---|---|
| `alphaBar`, `Lbar : ℝ → ℝ`, `twoC` | `BSConsts` | march cells and tail data of the verifier (B7) | verifier package (WP-19/21), flux lemma |
| `Eh`, `Bh`, `C0`, `C1 : ℕ → ℝ` | `BSConsts` | certified numbers, not members | `Numerics` |
| `a`, `b : ℝ → ℝ` | `BSData` | defined through the constraints by (P2′); here only tied to the frame by `FrameLaw` | (P2′) package |
| `P : ℝ → FramePt`, `u, θ, h, ϑ` | `BSData` | the modulation path and the chart functions along the flow | (P2′), U-1 |
| `ϑ₁`, `θend` | `BSData` | the centre data of the Lemma O families, fixed at the hand-off | `HandOffWith` witnesses |
| `SlowData` (`ψ̂₃, ĥ₂, f₃, λ̃`) | WP-8 | numerically built functions | `Numerics` |
| `Bfine` | `UFine` | certified number | `Numerics` |

Supplied here (was abstract in WP-8): the `OMembers` parameter of `G` is `OMembersAt` (`MemG.gat`).
WP-8's open choices: tip parameter `θ₀` — kept general, tied to the symmetry in (H6); half-line norms — unchanged;
(G)'s ray coordinate, `x > 0` arm — kept.

## 5. What a reviewer should check first

1. B4 (far family to the far end, via lift parameters) and B3.
2. B1 ((H4) on `[14, 700]`) and B5 (`K₄`).
3. `OData`/`OApriori` against `lemmaO_v32.tex:49–60` and the cylinder-unit scaling (`C.L = Lrel·λ₁`, time `(t − t₁)/L⁴`).
4. B1(c) field by field against `v44/bootstrap_v44.tex:37`; B2′ `s1` (B2, B10).
5. B14: whether smoothness of the chart witnesses should be a field.
6. The sign convention of `b` (`FrameLaw`) against WP-14 and WP-16.

## 6. Not done

- No non-vacuity example for `HandOff` or `BS` (the line shrinker of WP-8 has no far field of this kind).
- No instance of WP-10's `BootstrapData` (WP-12).
- `shellE` in the `y`-form `∫ (28/y²)(D^j v)² dy` (change of variables) is not proved.
- `Numerics.lean` not edited; `HandOffH2`, `HandOffH2f` there should become bounds on `shellE` (WP-13).
- Independent review (PLAN R3).
