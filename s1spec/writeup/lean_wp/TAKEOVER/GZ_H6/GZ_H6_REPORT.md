# GZ-H6 report: the restated H6 closure and the ray→cylinder step, all inputs certified

Dec 9, 2026. Python gate for track Z (`Z0/Z0_REVIEW.md` §2–§4). **Verdict: PASS. 78 checks, 0 failures; no STOP.**

The gate recomputes every number in Z0's proposal. Inputs that Z0 marked [est] now come from pinned files or Lean literals. The final
choices are fixed and every proposed Lean literal is checked exactly. Two runs gave byte-identical output (`out/run1`, `out/run2`,
compared with `cmp`). Peak memory was 40 MB, run time 4.4 s, at nice 19, with a VmRSS watchdog polling every 0.5 s.

## Files

| file | content |
|---|---|
| `gz_h6.py` (sha 318ec18e…) | the gate. It evaluates the same formulas in two backends: arb (192 bits) and `ri.py` |
| `ri.py` (sha b61baa66…) | exact outward rational intervals. Transcendental functions are replaced by the bounds a Lean proof would use: `tanAdd_bounds`, `atan A ≤ A`, `cos ≥ 1 − A²/2`, `sin ≤ A`, `y^p` checked as `q^5000 ≥ y^5123`, `e^{6/5} ≥ 3.3201` (LemmaU/Weight), `ln 1.5 ≥ 0.4054` (exact Taylor check), `ln x ≤ (x−1)/√x` |
| `out/gz_h6.json` (sha 74add6ec…) | all quantities, both backends, 78 checks, records: args block, input hashes asserted against `FINAL_manifest_v39` (72bf1de5), Lean per-file sha256 plus 35 literal regexes |
| `out/LITERAL_TABLE.{json,md}` | the literal table with 24 `@cert` tags. Each tag was read back with `numerics_table.read_raw` and compared exactly |
| `mk_table.py`, `LOG.md` | table builder; work log |

Every literal is at least the RI bound, compared exactly with `Fraction`. The RI backend is the Lean-shaped route, so this comparison is
the exact-rational pre-check of the `norm_num` targets.

## Decisions taken

* **R_lo = 145.**
  * The strip is the hand-off ray coordinate in `[146, 252)`. It lies inside the present-radius U-fine coverage `[145, 253]` even with
    the 1e-5 frame drift.
  * Low-end lemma (A3), certified for every cone centre in `[300, 380]` in cells of 5: the ray-chart point at Y = 146 has
    `ξ_C ≤ −152.388`, a **margin of 2.388 λ₁** (arb 2.395).
  * Ray range [253, 300]: the bound uses the slope inside the cone-300 conclusion region (memberDev plus the t₁ axis angle). It does
    **not need Z1**, which is still OPEN in Lean. With Z1 the margin would be 2.630.
  * R_lo = 141 would give 6.36 but costs more on the strip. The rule "take 145 if its RI margin is ≥ 1 λ₁" chose 145.
* **Route B for the strip slope:** `sS = tan(atan F₀ + atan AX_cone)`. Route A needs an [est] allowance of 1e-3, so it cannot be
  certified.
* **Piece lengths** (x_c-measure, λ₁), as Z0 proposed: cone 100 / 85 / 115; far 100 / 85 (cone pieces), 232 (own), 120 (×2).
  Certified worst cases:
  * cone pieces 89.32 / 81.36 / 110.95;
  * far: cone pieces 83.86 / 82.33; far-490 piece 117.51; own 226; side 113.
* **The far-base covering differs from Z0's** (D1 follow-up). Z0's "±170, split at 603" has a hole.
  * The lower side member at `ξ_F = −170` is a far member (ray ≥ 490) only for centres ≥ about 662.
  * Below that, the far-490 piece of the lower half reaches about 139 > 120.
  * **Fixed choice:** side offset ±145 and regime split 640.
  * Centres in `[490, 640)`: cone 300, cone 380, far 490 (as the lower side), own, upper side.
  * Centres ≥ 640: own plus two sides. The lower-side centre is at ray ≥ 493.13 (margin 3.13). Beyond ray 700 the existence of the lower
    side follows from arclength: the side offset is ≤ 146.09, which is < 210 (the arclength between ray 490 and ray 700). The step-4
    inputs are Jmax and ξ′min from `t9_lemmaO_far`.
  * The side region in ξ_F covers `[113, 226]`, using F's own t₁ data (axis angle ≤ atan 0.08).

## Literal table (Lean literal ≥ certified value; room vs arb)

| name | literal | arb | note |
|---|---|---|---|
| AX_cone | 0.09308 | 0.0930763 | t₁ axis angle on cone centres [300, 380] |
| AX_300 / AX_490 / AX_640 / AX_700 | 0.07357 / 0.1228 / 0.1596 / 0.1743 | | per-centre axis angles |
| wminExt (down) | 0.715876 | 0.7158774 | RI 0.71587635 |
| S0 / S1 | 0.0108035 / 0.0904424 | | |
| U₁(225) / U₁(253) | 0.050344 / 0.0567726 | | |
| F₀ / D₁(ρ=150) / D₁(ρ=253/1.5) | 0.0675761 / 0.142025 / 0.148612 | | |
| **strip (sS, kS, nS)** | **0.163, 0.051, 0.0589** | 0.16167, 0.050906, 0.058783 | RI 0.16238, 0.050924, 0.058814 |
| cone slope / K₂ / K₃ | 0.163 / 0.07074 / 0.07549 | | margins vs 0.25 / 0.18 / 0.18: ×1.53 / ×2.54 / ×2.38 |
| far slope / K₂ / K₃ | 0.08756 / 0.1315 / 0.1662 | | margins vs 0.25 / 0.3 / 0.3: ×2.85 / ×2.28 / ×1.80 |
| s_cov / k_cov / kf_cov | 0.087552 / 0.0699285 / 0.129972 | | closure ingredients |

* AX_cone is the replacement for Z0's [est] 0.0928.
* The N5 margin lemma holds exactly as stated: 0.163·1.53 ≤ ¼, 0.07074·2.54 ≤ 0.18, 0.07549·2.38 ≤ 0.18, 0.08756·2.85 ≤ ¼,
  0.1315·2.28 ≤ 0.3, 0.1662·1.80 ≤ 0.3.
* **Minimum margin: ×1.53, the cone slope (route B).** The next lowest is far K₃ at ×1.80.

## Z0 numbers that are wrong or too low (they must not go into Lean)

1. **The axis angle 0.0928 is too low.** It was evaluated at y = 379.6875, where the (H3) windows end. The cone centre 380 lies outside
   those windows. The certified value at 380 is 0.0930763: (H3) up to 379.6875, then a Cauchy–Schwarz increment from (H2f). **Use
   0.09308.**
2. **wminExt: 0.71588 is false** (true minimum 0.7158774). 0.715877 holds in arb but fails on the Lean-shaped route (bound 0.7158764
   with `e^{6/5} ≥ 3.3201`). **Use 0.715876.**
3. **S₁ ≤ 0.090442 and F₀ ≤ 0.067576** (Z0 §3.3) hold in arb but fail on the Lean route, by 4e-7 and 4e-8. **Use 0.0904424 and
   0.0675761.**
4. **Route-B strip literals (0.162, 0.0501, 0.0577)** were computed at strip 147 with the [est] axis angle. At strip 145 with the
   certified angle they are **(0.163, 0.051, 0.0589)**. The Lean-shaped `sS` bound is 0.16238 > 0.162.
5. **Covering split** (see Decisions above): ±170 / 603 does not fit the 120 piece length; use ±145 / 640.

## D4 quantified (frame drift; base of the centre-300 cylinder)

* **Present design** (strip from hand-off 150; point at Y = 150 + 1e-5, the lowest point inside U-fine coverage): the best certified
  bound is `ξ_C ≤ −148.42` (arb −148.43; Z1 route −148.66). This is **1.58 λ₁ short** of −150.
  * D4 is therefore real for the argument: "the base of the centre-300 cylinder stays at radius ≥ 150" cannot be proved this way.
* **Restated strip** (R_lo 145): +2.388 λ₁.
* **Frame drift** enters only through the strip ↔ present-radius translation: `[146, 252) ± 1e-5 ⊂ [145, 253]`, a margin of
  1 − 1e-5 at both ends.

## Covering (N4), certified, worst over cells

**Conclusion regions in ray coordinates** (from t₁ data plus the C⁰ deviation):

| member | region |
|---|---|
| cone 300 | [250.438, 349.562] |
| cone 380 | [330.599, 429.401] |
| far 490 | [378.974, 601.026] |

These are wider than the chain's tilt e (251.44 / 428.56 / 379.25), because the height bound used here is the honest `s₀|x| + d₀` at
`|x| = 1`.

**Cut points:**

| cut | margins to the region ends |
|---|---|
| 252 | 1.56 above the cone-300 lower end |
| 340 | 9.40 / 9.56 |
| 420 | 41.0 / 9.40 |

**Base ends:**
* Cone base upper end: ≤ 533.50 ≤ 601.03.
* Far base lower end: ≥ 256.98 > 252, so far bases never meet the strip.
* Own region of F, lower end: ≤ 529.90 ≤ 601.03.

## Far end vs the step-4 far-family certificate (D3)

All checks pass. The parametrisations agree:

* **Start of the family.** Lean's far centres are `uIcc(ϑ₁ 490, θend)`, with ray coordinate ≥ 490. That gives radius ≥ 490, so base
  arclength ≥ XSTART = 471.898 (`h4far_v38`). Also `XSTART − G = 244.77 ≥ XK = 148`, so every far-centre arc lies in the `t9_far_v32` /
  `t9_lemmaO_far` region. The arc covers the whole base: `ξ_end_min = 226.18 ≥ 226`.
* **End of the family.** The H4 rows run contiguously from 471 to ⌈ELLHI⌉ = 369991. That is ≥ ell_hi = 369990.405, the upper end of
  the half-length enclosure. The last row is marked mirror, so its cylinders continue on the doubled curve. The H5 data (x ≥ 148) and
  the arcs hold on the doubled curve by reflection.
* **Mirror members.** For F within about 146 λ₁ of θend the upper side member is a mirror member. Its reflected centre has base arclength
  `≥ ell_lo − 145.71`, far above XSTART, so it is the reflection of a genuine far member.
* **What Lean still needs:** either `SymAbout` plus a transport lemma (A4), or `farCentres` extended past θend by ≥ 146.1 λ₁ of
  arclength. Step 4 certifies both readings.

## Open items (honest status)

* **Hand derivations, not machine-checked:**
  * the geometric formulas the numbers rest on: region, ΔH, the ξ bounds, and the piece lengths as `ΔY + ∫|slope|·sin a`;
  * the use of member-region slopes (memberDev + axis angle). Arc identification of these points is Lean's (A2).
* **Taken from Z0, not re-derived:**
  * the extended-window claim (`PsiU = W` on `[s_ρ − ε, s_ρ]`, i.e. η = χ = 1 and D, φ ≥ 1);
  * the strip L² formula (`zone3.py strip_part`).
* **Not done:** the addendum pin stage for `out/gz_h6.json`, and the erratum lines. The latter are: the chain's minimum H6 margin
  ×1.86 → ×1.80 (far K₃); with route B the cone slope is the new minimum at ×1.53; and the Z0 literal corrections above.
* The re-tune certificate (BhFine) is still unpinned; its hash matches its own SHA256SUMS.
