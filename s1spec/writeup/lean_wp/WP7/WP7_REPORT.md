# WP-7 report: H6 closure (D5b, v44) and Lemma O read arc by arc

Nov 24, 2026. Package WP-7 of `writeup/lean_plan/PLAN.md`, **with review R1 item 2.2**: the closure is the v44 one
(fixed-L cone family, centres [300,380]λ₁, L = 50λ₁, X = 3, (M,K) = (0.12,0.18); far family, centres ≥ 490λ₁,
L = 113λ₁, X = 2, (0.15,0.3); strip [150,253)λ₁ by U-fine; `v44/bootstrap_v44.tex:41,62,80`,
`v44/step3_v44_main.tex:49,79`, `v44/lemmaU_v44.tex:475`). The argument is `lemmaO_v32.tex:78–87`; the numbers are
`zone3.py:161–207` (`zone3_interface.json` `cone_family.H6.at_Bhat_ref`).

## Result

Five new light files in `CWFlow/Hairclip/H6/` (1,041 lines): `Defs` 247, `Arc` 233, `TwoArcs` 190, `Numbers` 268,
`Closure` 103. Lint `heavy=[]` (2,877–2,897 MB). All compiled with `lq.sh <file> 4000`, rc=0; final logs
`raw/raw_H6_{Defs_2,Arc_4,TwoArcs_4,Numbers_3,Closure_2}.log` (source sha256 at start = end = `snap/SHA256SUMS`).
No `sorry`/`axiom`/`native_decide`/`implemented_by`/`maxHeartbeats` (token scan). `Closure.lean` carries 12
`#guard_msgs in #print axioms` checks, all `[propext, Classical.choice, Quot.sound]`. No existing file edited, no
commit.

**Status in one line:** the H6 closure is proved in Lean *modulo two explicit Prop hypotheses*: `UFineStrip` (the
U-fine input, as asked) and `H6Geom` (steps 2–6 of the H6 proof: frame change, covering, the `K₃` pieces). Step 1
(Lemma O in every member, arc by arc, at the horizon), the arithmetic of step 7 and `AI` §2's Proposition O3 and
Lemma O4 are proved. Do not call H6 "closed" in Lean: `H6Geom` is open.

## Headline theorems

| Lean | Text | Status |
|---|---|---|
| `H6.h6Closure : h6Closure_statement` | D5b/H6 v44: B4 on [t₁,t] ⇒ cone (0.1016, 0.0707, 0.0718), far (0.0876, 0.1313, 0.1614) on every member's whole base | proved, from `UFineStrip`, `H6Geom` |
| `H6.h6_strict` | margins ×2.46, ×2.54, ×2.50 (cone), ×2.85, ×2.28, ×1.85 (far) vs (¼, K, K) | proved (zone3: ×2.463, ×2.548, ×2.511, ×2.856, ×2.286, ×1.861) |
| `H6.h6Closure_B4` | "D5b gives B4 strictly" (`bootstrap_v44.tex:94`) | proved, same hypotheses |
| `H6.h6_numbers` | the zone3 closure table at the Lean deviations | proved (`norm_num`, `tan(arctan s+d) ≤ (s+d)/(1−d²/2−sd)`) |
| `H6.memberDev_cone`, `memberDev_far` | step 1: Lemma O in every member under B4, (H5), horizon | proved; deviations (0.007481, 0.03956, 0.023915), (0.0043727, 0.038095, 0.028771) vs json (0.00747719, 0.0395462, 0.0239123), (0.00437207, 0.0380937, 0.0287707) |
| `H6.lemmaOArc : lemmaOArc_statement` | `AI` Prop. O3 (Lemma O for an arc) | proved (= WP-6 `graphGauge` + WP-4 `lemmaO_core_holds`) |
| `H6.lemmaO4_mem`, `lemmaO4_meet` | `AI` Lemma O4, both parts | proved |
| `H6.noEndMeet_of_faces` | `AI` Remark Ogap, geometric form ⇒ O4's end-point hypothesis | proved |
| `H6.arcAt_unique`, `ends_eq` | uniqueness of the arc through the centre at one time | proved |
| `H6.OBounds.oApriori` | improved bounds give B4 back | proved |

## Open hypotheses (all explicit `Prop`s, docstrings cite sources)

1. **`UFineStrip γ t₁ λ₁ ϑ₁ t strip sS kS nS`** (the U-fine input, per the brief), used at the certified values
   (0.10151, 0.047685, 0.054146) (zone3 `cone.slope.ufine` 0.1015028, `cone.K2.ufine` 0.0476842,
   `cone.K3.parts.ufine` 0.0541452). It is U-fine *after* Lemma W and the ray-chart → cylinder frame change
   (`lemmaU_v44.tex:475`, `zone3.py:153–184`); the energy form is `BSMembers.UFine`. That conversion is not in Lean.
2. **`H6Geom γ t₁ λ₁ ϑ₁ θend t strip`**: steps 2–6 of `lemmaO_v32.tex:79–86` in the zone3 form, stated generically
   for all deviations `0 ≤ d`, `d₁ ≤ 1/10` (the range keeps `tan(arctan s₀ + d₁)` from wrapping past π/2; without it
   the hypothesis would be false and the theorem vacuous — caught and fixed during this package). Contains the frame
   identities, the covering, and the `K₃` piece decomposition. Its covering part would use Lemma O4 and hence the
   end-face condition (item 4).
3. **`Horizon λ₁ ā t₁ t`**: `t − t₁ ≤ λ₁⁴/(1 − 4ā)`, `ā ≤ 2.14039·10⁻⁷`; follows from `M1FrameLaw.scale_tau` (WP-11)
   and the certified `ā`; not joined here.
4. **End-face condition** (`AI` Remark Ogap, flagged as asked): `lemmaO4_meet` takes it in parameter form
   (`upc s ≠ umm s ∧ upm s ≠ umc s`), `noEndMeet_of_faces` derives it from the geometric form (faces disjoint
   within the arc height `H`). It is not needed by any proved theorem except O4 itself; it sits inside `H6Geom`.
   For far members beyond 700λ₁ it is **unrecorded** (no certificate found).
5. The strip set is a parameter `strip : Set ℂ` shared by items 1 and 2; the intended instance is
   `stripSet rayY ξ₁ λ₁` (ray coordinate in [150,253) in the hand-off frame).

## Faithfulness map

- **B4, (H5)**: WP-9's `Step3.B4`, `Step3.H5` (`Defs2Families.lean`), unchanged. Lemma O's (A) and (I) are WP-1's
  `HypA`, `HypI`; Lemma O's constants are WP-5's (`lemmaO_numbers_cone/far`).
- **Step 1** ("Lemma O in every member gives |g_x| ≤ C₁√t, |g_xx| ≤ C₂√t, ∫g_xxx² ≤ C₃t on its conclusion region")
  → `MemberDev`, proved. Time: cylinder time `(t−t₁)/L⁴ ≤ timeRatio ≤ 1.6001e-7` (cone), `6.134e-9` (far) from
  the horizon (`Defs2Families.timeRatio_cone/far`). The arc of B4 and the arc of (H5) are identified by
  `arcAt_unique` (WP-9's definitions do not tie them; uniqueness makes this harmless — note for R3, not a defect).
- **Steps 2–6** → `H6Geom` (hypothesis). Formulas transcribed from `zone3.py`: `sCov = tan(atan s₀ + max(d₁ᶜ,d₁ᶠ))`,
  `kCovC = (1+s₀²)^{3/2} m₂ + max(d₂ᶜ, (50/113) d₂ᶠ)`, `K₂ = max((1+s²)^{3/2} k, kS)`, `piece` (= `zone3.py:178`),
  `K₃ = √(Σ pieces²)` with the pieces [253,350], [350,428], [428,530] (cone) and [253,350], [350,428], 2×226 (far).
  `x^{3/2}` is written `x√x`, `x^{1/4}` as `√√x`.
- **Step 7** ("bounds strictly below (¼,K₂,K₃), uniform over compact families, so t̄ = t") → `h6_strict` gives the
  uniform gap (fixed numbers); the continuity argument itself is WP-10's abstract closure (B4 is a member with a
  uniform gap). `h6Closure` is the implication step.
- **AI Prop. O3** → `lemmaOArc`: "If h satisfies (A) and (I) then the conclusions of Lemma O hold with the same
  constants" — exactly, with `C.X = P.X`, admissible data, `ta < tb`.
- **AI Lemma O4** → `lemmaO4_mem` (+ `lemmaO4_meet`). Differences: (i) only the slope of `c` is assumed (the text
  assumes both; `∂_uξ_m > 0` on `J_m` is in the definition of a graph arc); (ii) the angle condition
  `ω + arctan¼ < π/2` is `|Im(e_c ē_m)| < 4 Re(e_c ē_m)` (equivalent: `tan ω < 4`); (iii) "J_c ∪ J_m ≠ S¹" is replaced
  by working with lift intervals, "J_c ∩ J_m ≠ ∅" means the lift intervals meet.

## Findings for the text (not blocking)

- **F-1 (step 4/5, rigor, tiny).** Step 4 compares the angle at a point p (time t) with the angle at the time-t₁
  point p′ with the same member coordinate x_m, and uses the data slope s₀ of the *frame c* at p′. (H5) gives that
  only when p′ lies in the base of c; near c's end faces p′ can lie outside it (displacement ≲ C₀√t L ≈ 0.0023 L).
  An extra term ≈ |k|·dist (≲ 1e-4 rad) or (H5) on a slightly larger base fixes it; margins ×1.86+ absorb it. Same
  for the data curvature term of step 5. Recorded in the `H6Geom` docstring.
- **F-2 (wording).** `lemmaO_v32.tex` Theorem H6 is the v3.2 statement (Proposition B′, `L_m = r_m/4`); the v44 texts
  cite "D5b as in v3.2, with U-fine" (`lemmaU_v44.tex:450`) but the v44 closure numbers exist only in `zone3.py` /
  `Z5_REPORT.md`. A short v44 statement of H6 (as `h6Closure_statement`) would help the paper.
- **F-3 (records).** U-fine's conversion to cylinder bounds (Lemma W + ray-chart frame change, `zone3.py:153–184`)
  is certified in zone3 but has no written lemma statement in v44 beyond `lemmaU_v44.tex:475`.

## Not done / next

- `H6Geom` in Lean (frame identities `h_xx = sec³φ k`, `h_xxx = sec⁴φ(k_σ + 3tanφ k²)` for `graphFn`, covering by O4,
  change of variables for the L² pieces): est. 800–1,500 lines; `Gauge/Reparam.lean` (`curv_graph`, `dS_curv_graph`)
  and `slope_ratio` here are the starting points.
- Joining `Horizon` to `M1FrameLaw.scale_tau`; `UFineStrip` from `BSMembers.UFine` (needs Lemma W).
- Independent statement review (AT: "checked line by line by a reviewer who did not write it").

Files: `/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/H6/*.lean`; snapshot `snap/H6/` + `snap/SHA256SUMS`;
logs `raw/`; `WP7_LOG.md`; `compile.sh`.
