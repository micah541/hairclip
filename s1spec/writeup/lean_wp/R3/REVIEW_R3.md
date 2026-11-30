# Review R3: `HandOff` and `BS` (WP-8, WP-9) against text v44 and the step-4 certificates

24 Nov 2026. Reviewer: Fable (independent of the WP-8/WP-9 author). Read-only; nothing compiled; no proof tree file touched.

## Verdict: OK WITH FIXES

The statements are faithful to text v44 where the text is unambiguous, and on every flagged open choice the Lean choice is
the one the certificates support. No vacuity or contradiction found. Nothing here shows step 3 is closed: this is a
statement review only.

Three fixes should be made before WP-12/WP-13 build on these files (F-1, F-2, F-3). Seven findings are about the texts
themselves (section 4).

Scope: statements and definitions only, by reading. Proofs of the sanity lemmas, Lemma O definitions (`HypA`, `HypI`,
review R1/R2) and the `Gauge` layer were read only as far as `HandOff`/`BS` use them.

Labels: [read] = read in the cited file; [cert] = a certified number read from a pinned JSON; [est] = my estimate, not a bound.

Files reviewed (sha256, first 16 hex): `HandOff.lean` 0d6baefaf529edba, `BSMembers.lean` b8a11f5f871de5fb,
`Defs2Families.lean` c156e2501f7f3380, `Defs2Far.lean` 089619c554baefb7, `DefsChart.lean` 912a5cafa5441e9c,
`DefsEnergy.lean` 2685a64df13add16, `Shrinker.lean` 4cb7ac9fee0d4a6d, `DefsCutoff.lean` 4251bededd1ca8da.
Texts: `step3_v44_main.tex` acf59ffb1ce196bb, `bootstrap_v44.tex` baefe7bd8b9ddc5c, `step4_handoff_v44.tex`
3c498a8690461409, `continuation_v44.tex` fd05adcc42342595 (same hashes as the design records).

Paths: Lean files in `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/`; `v44/` =
`/home/claude/s1spec/writeup/lemmaU/bulk/fix27_texts_v44/`; `S4/` = `/home/claude/s1spec/step4/`.

---

## 1. The open choices

### (a1) The tip parameter `θ₀`: correct

- **Texts.** "A sub-arc containing the tip" (`v44/GS_lemma_v44.tex:39`); the tip is never defined.
- **Certificate.** `GS_tau1` takes the base point `ξ = 0` (`s = −1` of element 0, `θ̃ = −π/2`) and proves `X(0) = 0` from
  symmetry plus uniqueness of the foot (`v44/GS_lemma_v44.tex:76`). So the certified tip is the fixed point of the
  parameter reflection.
- **Lean.** `θ₀` is an argument; `H6.sym` is `c(2θ₀ − θ) = conj c(θ)` (`HandOff.lean:124`); (GS) asks `θ(0) = θ₀`
  (`DefsChart.lean:78`). This is the certified object.
- **"S₁ crosses the axis more than once" is not an ambiguity under this reading.** The self-crossing is a pair of
  parameters `θ ≠ 2θ₀ − θ`, not a fixed point. The fixed points are `θ₀` and `θ₀ ± π` (the far end). `S₁` has a single
  fixed point, `x = 0`.
- The other fixed point cannot be mistaken for the tip: `gs_ku`, `gs_du` with `θ(0) = θ₀` fail at the far end.
- With `θ(0) = θ₀`, `u` is even (reflect the chart, apply `tipChart_unique`). That is the "even class" the verifier
  assumes. The literal reading "`θ₀ ∈ θ([−60, 60])`" would not give it. Keep the Lean form.
- Owed by WP-12: the top-level theorem must say which `θ₀` (for the Lean flow of `Γ₀`: `0` or `π`).

### (a2) Half-line norms: correct

`S4/p2/t9h/h1.py:140–177` evaluates `Λ(τ₁)` on dyadic cells tiling `x ∈ [0, 60]` only [read]. `ipRho`, `normRhoSq`,
`VSq` (`DefsEnergy.lean`) are the same integrals. The threshold `√Λ ≤ 5·10⁻⁸` and the verifier start
(`step3nl_v4c/verifier/closure.py:105`, `Ly1 = sqrtL1²`) are in this normalisation.

### (a3) (G): ray coordinate, arm `x > 0`: correct

- Step 4 computes every far-field item in `y = Re(((Γ̃ − x_c)/λ) e^{−iΘ})`, `f = tan(θ̃ − Θ)`
  (`S4/p2/t9h/win.py:3–4, 30–34`) [read]. That is `IsRayChart`/`slopeOf` (`DefsChart.lean:122–127`,
  `HandOff.lean:55`).
- Orientation agrees: `Θ = 1.8617…` (`S4/STEP4_RESULT.md:21`) is `−π/2 +` the total turning `3.4325`, consistent with
  `T(0) = −i` and `rayDir = lim T`.
- The upper end `y ≤ 700λ₁/λ` covers (A)'s fixed range `[14, 700]` because `λ ≤ λ₁`.
- The mirror arm is not stated. That is acceptable for `HandOff` and `BS`; see F-6 for where it will be needed.

### (b1) (H4) on `[14, 700]`: correct, and the theorem text is wrong

- **Consumed:** `[14, 700]`. (H2) integrates `f − U₁` over `[14, 60]`; (A)'s inner ramp is `[14, 28]`; "G at `τ₁` needs
  (H4) on `[14, 700]`" (`v44/continuation_v44.tex:46`).
- **Certified:** `[14, 700]`, coverage assertion (e) of `S4/p2/v33/win_arb.py:16, 95` (stage 12). Output: first cell
  below `y = 11.3`, last above `720`, `min cos φ ≥ 0.99203` [cert, `out_v33/m9/win_arb_*.json` `coverage`].
- **Stated:** `[48, 700]` (`v44/step3_v44_main.tex:48`); `v44/step4_handoff_v44.tex:42` even says "step 3 v3.3 uses
  the graph property on `[48, 700]`". Both sentences are inconsistent with (H2) in the same theorem. Paper finding P-1.
- Caveat on the certificate: P-6.

### (b2) Far family upper end: correct

- Step 4 certifies "from the first far centre to the far end", through the far end on the doubled curve
  (`S4/p2/t9_lemmaO_far.py:2, 11`; `S4/p2/v33/h4far_v33.py:2–3, 18–19`) [read].
- The text does say so, once: `v44/continuation_v44.tex:141` ("through the far end and the mirror arm"). The design
  record's "no upper end in the texts" (DEFS2 B4) missed this line. The theorem and B4 do not say it (P-7).
- `farCentres = uIcc (ϑ₁ 490) θend`, `θend = θ₀ ± π` (`Defs2Families.lean:164`, `HandOff.lean:177`) matches.
- The family must run to the far end for B4 to close on itself (each member's cylinder is covered by its
  neighbours' conclusion regions), so this is also what step 3 consumes.

### (b3) `K₄ ≤ 0.06`: the Lean choice matches a certificate; the item is vestigial

- Certified under all three readings [cert]:
  - cylinder `r_c ∈ [200, 210]`, `L = r_c/4`: `5.59·10⁻³` (`S4/p2/out/t9_cone_kch.json`, first row) — the quoted ×10.7;
  - all v3.2 cone cylinders: `1.23·10⁻²`;
  - the v44 fixed-`L` cylinders: `8.37·10⁻⁴` (`S4/p2/out_v33/t9_cone_v33.json` `cone_max.K4`).
- Lean (`h3_K4`, `HandOff.lean:174`; `K4At`, `Defs2Families.lean:193`) states the first. Faithful.
- **No consumer in v44.** In v3.2 it was Lemma O H3 for the old cone family (`step3_proof_v32.tex:223`). v44's cone
  family carries "jets `≤ 0.12`" inside (H5). Lemma U uses levels 0–2 of (H3) at the five windows `y_k = 50·1.5^k`
  (`v44/lemmaU_v44.tex:148, 159`). The level-3 window energy `E₃ ≤ 10⁻⁵` has no v44 consumer either.
- Finding F-4; paper finding P-2.

### (b4) B1(a) tail "`a*λ`": the design record is right

`λ` there is the tail scaling variable `√(ℓ/L*)`, not the frame scale (`step3nl_v4c/verifier/TAIL_LEMMA.tex:72, 75`;
`closure.py` `tail` docstring: "alpha-barrier `κ√ℓ`, `κ = a*/√L*`") [read]. So the tail member is
`|α| ≤ κ√ℓ(τ)`, `ℓ = max(L_F, L* e^{−ρτ})`. `BSConsts.alphaBar` as a parameter is acceptable. See F-5, P-3.

### (b5) Chart witnesses only `C¹`: acceptable, one lemma owed

- For a smooth immersed `c`, a `C¹` ray chart is automatically smooth: `Y(θ) := Re(e^{−iθ_∞}c(θ))` is smooth and
  `Y(ϑ(y)) = y` forces `Y′ ≠ 0` on the arc, so `ϑ` is the inverse of a smooth monotone map and `h = Im(e^{−iθ_∞}c∘ϑ)`
  is smooth. The same holds for the tip chart when `|k u| < 1` (which (GS) gives).
- So `ContDiffOn` fields would be redundant. But the lemma is not in Lean, and until it is, every integral member is
  exposed to Lean's junk values. Finding F-3.

---

## 2. Findings

Severity: S2 = fix before WP-12/13 use the definition; S3 = should fix or record; S4 = note.

**F-1 (S2). Centres of the Lemma O families are in a different variable from the certificates.**
`Defs2Families.lean:158` (`coneCentres = ϑ₁ '' [300, 380]`), `:164`, `HandOff.lean:174–175`.
- Lean: ray coordinate of the hand-off frame.
- Step 4: radius. Cone jets: `r = |Γ̃|` per cell, rows `r_c ∈ [rlo, rlo+10]`, support `r_c ± 151`
  (`S4/p2/v33/t9_cone_v33.py:4–5, 9, 37, 52`). Cone H1: centre arcs at base arclength `[rlo + 2.0, rlo + 12.6]`
  (`S4/p2/v33/t9_lemmaO_v33.py:2, 98–99`). Far: "hand-off radius `ρ = |Γ̃ + eN − x_c|/λ ≥ 490`"
  (`S4/p2/v33/h4far_v33.py:16`).
- Far family: harmless. Ray coordinate `≥ 490` implies radius `≥ 490`, so Lean's set is inside the certified set.
- Cone family: Lean's centre at ray coordinate `380` has radius about `380.2` and base arclength about `382.5` [est,
  from `f ≈ 1.53·10⁻⁴ y^{1.0246}`], against the certified row ends `380` (+ slack 1, which the script reserves for the
  frame) and `382.6`. Probably covered, with about `0.07` of room in arclength [est]. Not a margin to rely on unchecked.
- Fix: either define the centre sets by radius `‖Γ₁(θ)‖` on the arm (what step 4 certifies), or keep the ray coordinate
  and make WP-13 prove `ϑ₁([300, 380])` lies in the certified centre arcs. Step 3's coverage (Z5: regions
  `[251.44, 348.56]`, `[331.44, 428.56]` for `[253, 379.5]`) tolerates either by more than `1.4`. Author question Q-1.
- Same remark for the `K₄` centre `ϑ(200)`: inside the certified row `[200, 210]` (radius `≥` ray coordinate).

**F-2 (S2). `BSData` leaves the path and the centre data untied; `BS` alone is weaker than the text's `BS`.**
`BSMembers.lean:48–61`, `:147–151`, `:234`, `:257`.
- Text: `P(τ)` is "the modulation path of (P2′)" (`v44/bootstrap_v44.tex:32`), so the three constraints hold at every
  `τ`, the frame ODE holds, and `P(τ₁)` is the hand-off frame.
- Lean: `P`, `a`, `b`, `ϑ₁`, `θend` are free. `Constraints` is asserted only in `HandOffWith` (at `τ₁`); `FrameLaw` is
  defined but is no part of `BS`; `B.ϑ₁`, `B.θend` are not tied to the hand-off witnesses `ϑ`, `θend`.
- Not an error (the design record says so), but every consumer will need the same extra hypotheses.
- Fix: one named predicate, e.g. `IsModPath S D γ B`, bundling: `Constraints S D (B.w D τ)` and `FrameLaw B τ` for all
  `τ` in the interval, `0 < B.lam τ`, and `HandOffWith S D γ θ₀ (B.P B.τ₁) (B.uAt τ₁) … (B.ϑ₁) B.θend` (which ties
  `ϑ₁ = ϑ(τ₁, ·)`). State once which members are meaningless without it.

**F-3 (S2). Regularity lemma owed; until then the integral members can be satisfied by junk.**
`DefsChart.lean:63–68, 122–127`; `Defs2Far.lean:78, 97, 157, 248`; `DefsEnergy.lean` (`VSq`, `normRhoSq`, `JInt`);
`BSMembers.lean:197–201`.
- `shellE`, `energyA`, `energyU`, `LamOf`, the (F1) double integral and `JInt` are Lean integrals of iterated
  derivatives. Where the integrand is not integrable the value is `0`, and "`≤ threshold`" holds trivially.
- `HandOff` is only ever a hypothesis and contains (H6), so the lemma of (b5) removes the issue there.
- `BS` is also a conclusion (closure). Its integral members mean what the text means only for a flow smooth in
  `(t, θ)`; the `τ`-integrals of (F1) need joint regularity (U-1(d)).
- Fix: prove `IsRayChart.contDiffOn_of_smooth` and `IsTipChart.contDiffOn_of_smooth` (1-D inverse function theorem),
  and state the integrability of each integrand as a lemma before any theorem concludes `BS`. No field needs adding.

**F-4 (S3). `h3_K4` and the level-3 window energy have no consumer.** `HandOff.lean:172–174`, `Defs2Families.lean:193`.
Faithful to the theorem text and certified, so harmless as hypotheses. If the authors drop `K₄` from (H3) (Q-2),
delete `h3_K4` and `K4At`; `h3` could then run over `j < 3`.

**F-5 (S3). Nothing in Lean's `BS` bounds `|α(τ)|` by `α₁`.** `BSMembers.lean:67–73, 155, 182`.
- (A)'s profile-difference tables are certified at `|α| ≤ α₁ = 1.5·10⁻⁴`, and `v44/lemmaS_A_v44.tex:69` uses
  "`|α| ≤ α₁` at every `τ` (B1)".
- In Lean, B1(a) is `|α| ≤ K.alphaBar τ` with `alphaBar` free; B1(c) gives only `2.5·10⁻⁴`.
- Fix: a predicate on `BSConsts` recording what the consumers need (`alphaBar τ ≤ α₁`, `twoC ≤ 5.304·10⁻²⁶`, the
  certified bounds on `Eh`, `Bh`, `C0`, `C1`), to be discharged by the verifier package. See P-3 for the text side.

**F-6 (S3). The mirror arm will be needed by the proof of B4 at the far end.** `Defs2Families.lean:164, 172`.
A far cylinder within `226λ₁` of `θend` contains arc on the mirror arm; its covering neighbours are mirror members.
`B4` states only centres on the arm `x > 0`. The D5b package will need the flow symmetry
`γ(t, 2θ₀ − θ) = conj γ(t, θ)` for all `t` as a hypothesis (the Lean theorem `cdf_symmetric` supplies it). Record this
in the design; no change to `B4`.

**F-7 (S3). `MemB2.s0` reads `sup_core|d|` at the current `α(τ)`.** `BSMembers.lean:215`.
In the text it is a certified constant (the sup at `|α| ≤ α₁`, `v44/lemmaS_A_v44.tex:69`). The Lean form is the weakest
one that still gives "so `sup|w′| ≤ 0.0153`", and is implied by the text's form when `|α(τ)| ≤ α₁`. Acceptable; say
so in the docstring, and note the dependence on F-5.

**F-8 (S3). (H1) of Lemma O drops the box height.** `Defs2Families.lean:99–100, 122–124`.
`ArcAt` is "a graph arc through the centre". The text's H1 also has `sup|h₀| ≤ H − C₀√t₁`
(`S4/p2/t9_lemmaO_far.py:3–4`; certified). The design record cites `author_items.tex:164` for dropping it. I did not
verify that Lemma O's Lean statement (WP-1 to WP-6) never uses `H`; review R2 should confirm.

**F-9 (S4). Vacuous cases, all excluded by `HandOffWith`.**
- `IsMemberCyl` has no witness when `deriv c θc = 0` or `lam1 ≤ 0` (`Cyl` carries `norm_e`, `L_pos`), so `OHandOff`,
  `B4`, `K4At` are vacuously true then. `HandOffWith` has `lam_pos` and `h6.immersed`; `BS` alone does not (F-2).
- `GraphArc` needs `∂_θ ξ > 0`; the axis `c′(θc)/‖c′(θc)‖` makes that the lift direction at the centre. Consistent.
- Interval integrals with an endpoint on the chart boundary (`y = 14`, `x = ±60`): the two-sided derivative of
  `slopeOf` is junk only at the endpoint, a null set. No effect.

**F-10 (S4). Records.** `DEFS2_DESIGN.md` B4 ("no upper end in the texts") and B5 ("covers `[150, 530]λ₁`": correct) —
update B4 to cite `v44/continuation_v44.tex:141`. `HandOff.lean:160–161` could cite the same line.

No finding against: `Shrinker`, `DefsCutoff`, `DefsEnergy`, `GSUnique*`, `DefsWellDefined`, the thresholds
(`alpha1`, `sqrtLam1`, `H2thr`, `H2fthr`, `H3thr`, `yWin0/1`), `Uprof`/`U1`/`dProf`, `etaA`, `PsiU`, `Launched`,
`coneFam`/`farFam` data, `timeRatio_*`.

---

## 3. Does each list match?

### `HandOffWith` field ↔ step-4 certificate

| Field (`HandOff.lean`) | Text | Certificate | Match |
|---|---|---|---|
| `lam_pos` :165 | implicit | hand-off frame (h1 stage) | yes |
| `charts` :166 (ray chart `[14, 700]`, link to tip chart) | (H4) | stage 12 `win_arb` (e); the link follows from "cells consecutive in curve order" plus `GS_tau1` on the same base parameter, not from a separate assertion | yes; see P-1, P-6 |
| `h1_constr`, `h1_alpha`, `h1_Lam` :167–169 | (H1) | `t9h/h1.py` (Krawczyk for the three constraints, `Λ` on the half line): `1.1739·10⁻⁴`, `2.29·10⁻⁸` | yes |
| `h2` :170 | (H2), `f − U₁`, `[14, 60]` | `h2u_v33` (stages 11, 15) | yes |
| `h2f` :171 | (H2f) | stage 16 | yes |
| `h3` :172 (`y_w ∈ [50, 253.125]`, `j ≤ 3`) | (H3) | `win_arb`: sliding cover step 0.5 to `y_w = 253.5`, coverage `[50, 380.25]` | yes |
| `h3_K4` :174 | (H3) `K₄` | `t9_cone_kch.json` row `[200, 210]` (closed manifest) | yes; F-1, F-4 |
| `h5` cone :175 | (H5) | stages 5–7: `t9_cone_v33` (slope ×2.64, `|h₀″|` ×3.04, `n₃` ×27.4, jets), `h4loc_v33` (H4), `t9_lemmaO_v33` (H1) | yes, up to F-1 |
| `h5` far :175 | (H5) "as v3.2" | `t9_far_v32` (data), `t9_lemmaO_far` (H1, centres `≥ 376`), `h4far` stage 18 (H4, `≥ 490`) | yes; Lean set ⊂ certified set |
| `h6` :176 | (H6) | Theorem C-1 + Lean `cdf_exists_maximal`, `cdf_symmetric`; `C1_ke` stage 22 | yes (not a numerical certificate) |
| `far_end` :177 | not in the theorem | structural: second fixed point of the reflection | extra witness, harmless |
| `gs_ku`, `gs_du` :178–179 | (GS) | `GS_tau1` stage 23, on `|x| ≤ 60.25` | yes |

In the text's list but not fields, correctly: H7 (arithmetic in `ā`, a verifier output), H9, "the forcing norm is
determined by `α(τ₁)`" (no content). Dropped: the box height of H1 (F-8).

So `HandOff` lists what step 4 certifies, with one variable mismatch (F-1) and one stronger-than-text range that the
text needs anyway (P-1).

### `BS` member ↔ `v44/bootstrap_v44.tex:35–43`

| Member | Lean (`BSMembers.lean`) | Match |
|---|---|---|
| GS | `MemGS` :142 | yes |
| B1(a), B1(b) | `MemB1a` :155, `MemB1b` :159 (barriers are parameters) | yes as a parametrised form; F-5 |
| B1(c) | `B1cBox` :181–189, `ValidityBox` :165–169 | yes, field by field against `:37` and `v44/ei_lemma_v4c_v44.tex:49–57`; strip in `σ` exactly; `[0, 8]` in `x` (the verifier's region labels are in `x`) |
| BF (F1), (F2) | `MemF1` :197, `MemF2` :205 | yes |
| B2′ | `MemB2` :214–219 | yes; F-7 |
| B3U(a), (b,c) | `MemB3Ua` :223, `MemB3Ubc` :228 | yes |
| B4 | `MemB4` :234 | yes, up to F-1, F-6 |
| G | `MemG` :147 | yes |
| "for every `τ ∈ [τ₁, τ′]`" | `BS` :257 | yes |
| `𝔅_mod` | `InBmod` :261 | yes |

`BS` lists the members. What the bootstrap also uses and `BS` does not carry: that `P` is the modulation path (F-2),
regularity (F-3), `|α| ≤ α₁` (F-5).

---

## 4. Findings about the texts (paper findings)

- **P-1.** (H4) is stated on `[48, 700]` (`v44/step3_v44_main.tex:48`; `v44/step4_handoff_v44.tex:42` "uses
  `[48, 700]`") but used and certified on `[14, 700]` (`v44/continuation_v44.tex:46`; (H2) on `[14, 60]`). The theorem
  should say `[14, 700]`.
- **P-2.** (H3) "`K₄ ≤ 0.06` on the cone cylinders at `τ₁` (as v3.2)" (`v44/step3_v44_main.tex:47`) names v44's cone
  cylinders but quotes v3.2's number for the cylinder `r_c = 200`; `v44/main_v3_v44.tex:310` says "`y ∈ [50, 350]`" and
  windows "`[50, 253]`". The item has no consumer in v44; neither has the level-3 window energy.
- **P-3.** B1(a): "`≤ a*λ` in the tail" (`v44/bootstrap_v44.tex:37, 55`) uses `λ` for `√(ℓ/L*)`. Also: the table says
  the march barrier is "`≤ 1.6·10⁻⁴`" (the rate-table level), while `v44/lemmaS_A_v44.tex:69` needs "`|α| ≤ α₁` at
  every `τ` (B1)". The run supports the stronger statement (`alpha_next ≤ 1.4691·10⁻⁴` on all 10 march cells,
  `a* = 3.685·10⁻⁵` [cert, `rate_table_fin13v4c_a0.00015.json`]), but B1(a) as worded does not give it.
- **P-4.** `y` has three meanings: `x − 2.2490776515` (`v44/step3_v44_main.tex:30`), the ray coordinate (the
  certificates), "the rescaled radius" (`v44/lemmaU_v44.tex:59`). Lemma O centres are "`[300, 380]λ₁`" with no
  variable; step 4 uses radius and base arclength (F-1).
- **P-5.** "The tip" of `Γ_P` is undefined. Suggested wording: the point of the curve at the fixed parameter of the
  reflection symmetry that lies on the tip chart.
- **P-6.** The (H4) certificate cited as [C] for "the arc" (`win_arb` item (e)) is an assertion about the **base**
  curve `Γ̃`. The step-4 text adds the error angle `5.5·10⁻⁴` only "over the ray to `y = 350`"
  (`step4_proof_v3.tex:677`). For the true curve on `[14, 48]` and `[350, 700]` I found no stated error bound. The room
  is large (`cos φ ≥ 0.992`; `|e′| ≤ 1.5·10⁻³` in the P2 boxes quoted by GS-1), so this is a wording and records item.
  I did not check whether another stage covers it (Q-5).
- **P-7.** The far family's upper end ("through the far end and the mirror arm") appears only in
  `v44/continuation_v44.tex:141`; (H5) and B4 say "centres `≥ 490λ₁`".

Already recorded by WP-8 and confirmed here: `χ₃₂` breakpoints are rounded in `x` (A1). `v44/bootstrap_v44.tex:37`
and `v44/ei_lemma_v4c_v44.tex:52` state the `|w|` boxes on different intervals (`[0, 34.25] / [34.25, 60]` against
`[16.25, 26] / [26, 60]`); with (E0) they are consistent.

---

## 5. Questions only the author can answer

- **Q-1.** Lemma O centres "`[300, 380]λ₁`", "`≥ 490λ₁`": radius from the frame centre (as step 4 certifies), ray
  coordinate, or arclength?
- **Q-2.** Keep `K₄ ≤ 0.06` and the level-3 window energy in (H3), or drop them as unused in v3.3?
- **Q-3.** Restate (H4) in the theorem as `y ∈ [14, 700]`?
- **Q-4.** Is the far family meant to run to the far end of the clip, mirror arm included, in (H5) and B4?
- **Q-5.** For (H4) on `[14, 48]` and `[350, 700]`: which certificate bounds the angle between the true curve and the
  base there?
- **Q-6.** Should B1(a) state `|α(τ)| ≤ α₁` on the march explicitly?
- **Q-7.** "The tip" = the fixed point of the reflection: is that the intended definition for the paper?

---

## 6. Not checked

- Lemma O's own Lean statement and its use of `HypA`/`HypI` (R1, R2); the `Gauge` layer beyond the definitions read.
- The sanity-lemma proofs; no file was compiled.
- Step 4's certificates were read at the level of script headers, the lines cited and the JSON keys cited; no stage
  was rerun and no manifest pin re-hashed.
- The estimates marked [est] in F-1.
- `Numerics.lean`, `BootstrapStatement.lean` (WP-10) and their fit with `Mem*`.
