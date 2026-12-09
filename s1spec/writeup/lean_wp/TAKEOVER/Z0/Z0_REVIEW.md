# Z0 / RZ5: truth review and restatement of `Zone3GeomHyp` and the ray→cylinder step

Date: Dec 9, 2026. Read-only review (no compile, no repo edit). Repo `/mnt/c/Users/micahw/hairclip` at `fa9efc4`
plus the uncommitted re-tune edits (`BhFine` = (4.87165e-6, 2.62614e-4, 0.02582)).

Files read: `Zone3/Assemble.lean` (all), `H6/Defs.lean`, `H6/Closure.lean`, `H6/EndFace.lean` (header, §4, statements),
`H6/Numbers.lean` (statements), `LemmaU/Closure.lean:295–354`, `LemmaU/WindowSob.lean` (statements), `Defs2Families.lean`,
`Defs2Far.lean` (weights), `HandOff.lean:136–186`, `Glue/Zone3CoverLate.lean` (header, `frame_bounds`, `cover_core`,
statements), `BSMembers.lean:255–275`; paper `lemmaO_v32.tex:63–111`, `lemmaU_v44.tex:400–412, 470–480`,
`author_items.tex` Remark Ogap; chain `fix13_v37chain/t5_zone3/zone3.py` (all), `z3lib.py` (all),
`out/zone3_interface.json` (H6 block); `LU_SCOPE.md` track Z, `AUDIT.md` §2.4, `LU_GATE/GATE_REPORT.md` F-2,
`step3nl_v4c_lemmaU_bhat101/RETUNE_REPORT.md` §2.
Not read: the proofs inside `H6/EndFace.lean` §1–3 and `Glue/Zone3Cover*.lean`; `step4/p2/h6/fable/DESIGN.md` beyond a
grep (it is the step-4 hand-off design and has nothing on the closure geometry).

Scripts (this directory, python-flint arb, nice 19, peak RSS 25 MB):
`z0_h6_replay.py` (sha fdf082fa…, output `z0_h6_replay.json`), `z0_h6_proposal.py` (sha 1f76364c…).
Labels: **[cert]** = arb outward-rounded from typed inputs that are themselves certified literals;
**[est]** = estimate; **[read]** = established by reading code or text.

---

## 0. Verdict in five lines

1. `Zone3GeomHyp` is **equivalent to `H6.H6GeomDrift`** (given (H5), `λ₁ > 0`): the `OverlapWitness` /
   `OverlapCompat` layer adds nothing. It is not vacuous.
2. As stated it is **not what the paper's argument proves, and it cannot be proved by that argument**. I found no
   evidence that it is false for the real flow (the true quantities are far below the formulas), but five
   idealisations of `zone3.py` are frozen into the statement, and one of them (far cylinders covered by *two* far
   pieces) is geometrically impossible. Verdict: **RESTATE**.
3. The restatement closes with large room **[cert]**: cone (0.103, 0.0708, 0.0738) against (0.25, 0.18, 0.18),
   far (0.0876, 0.1316, 0.1663) against (0.25, 0.3, 0.3); minimum margin ×1.80 (far K₃; it was ×1.86).
4. **`h6_strict` is not tight.** The factors 2.46, 2.54, 2.50 … are *reported margins*, not requirements. The only
   consumer (`OBounds.oApriori`) needs `σ ≤ ¼`, `κ₂ ≤ K`, `κ₃ ≤ K`. The three ray→cylinder literals have room
   ×2.4 / ×3.6 / ×3.1 **[cert]**, not "almost none" as `LU_SCOPE.md` says.
5. Blast radius of the restatement: `Zone3/Assemble.lean` §"H6 geometric covering" and the two closure theorems in
   `H6/EndFace.lean` (`h6_numbers_drift`, `h6Closure_drift`, `h6Closure_B4_drift`, `h6_strict_drift`). Nothing
   else consumes them **[read: grep]**.

---

## 1. Is `Zone3GeomHyp` true as stated?

### 1.1 The exact Lean text (`Zone3/Assemble.lean:212–253`, cone field; the far field is the same with `F`, `farFam`)

```lean
structure Zone3GeomHyp (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ lam1 abar : ℝ)
    (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ) : Prop where
  cone_transfer :
    ∀ (dc df : Dev) (sS kS nS : ℝ),
      0 ≤ dc.d1 → … → 0 ≤ nS → dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
      H5 γ t₁ lam1 ϑ₁ θend →
      MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc →
      MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
      UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
      ∀ θc ∈ coneCentres ϑ₁, ∀ C : Cyl, IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X C →
        ∀ umc upc : ℝ → ℝ, GraphArc γ C t₁ t umc upc → θc ∈ Icc (umc t₁) (upc t₁) →
          HypA C.X ((t - t₁) / C.L ^ 4) coneFam.K coneFam.K (graphFn γ C t₁ umc upc) →
          ∃ W : OverlapWitness γ t₁ lam1 ϑ₁ θend t C umc upc,
            OverlapCompat γ C W.m t₁ t umc upc W.umm W.upm →
            ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4),
              (∀ x ∈ Icc (-C.X) C.X,
                |dx C.X (graphFn γ C t₁ umc upc) 1 τ x| ≤ coneSlopeDrift dc df 1.6e-5 sS ∧
                |dx C.X (graphFn γ C t₁ umc upc) 2 τ x| ≤ coneK2Drift dc df 1.6e-5 8e-5 kS) ∧
              ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ umc upc) 3 τ x ^ 2 ≤
                coneK3Drift dc df 1.6e-5 8e-5 nS ^ 2
  far_transfer : … (same, with farSlopeDrift, farK2Drift, farK3Drift)
```

Instantiated only in `memB4_closure_of_bs` at `t = (B.P τ').t`,
`strip = H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1` (hand-off-frame ray coordinate in `[150, 253)`), and then only at
`dc = devC`, `df = devF`, `(sS, kS, nS) = (0.10151, 0.047685, 0.054146)`.

### 1.2 Structure: the witness layer is empty [read]

To prove `∃ W, OverlapCompat … → bounds` one may take `W` to be the cylinder `C` itself (`Fm` = the same family,
`θm = θc`, `m = C`, arc and data from the premise `H5`, `umm = umc`, `u₀ = θc`, `|C.xi(γ(t₁, θc))| = 0`) and then
prove the bounds ignoring the `OverlapCompat` premise. Conversely `h6GeomDrift_holds` derives `H6GeomDrift` from
it. So

> `Zone3GeomHyp I γ t₁ λ₁ ā ϑ₁ θend t strip`  ⟺  `H6.H6GeomDrift γ t₁ λ₁ ϑ₁ θend t strip`  (under (H5), IsCDF, horizon).

A covering proof needs **several** members per cylinder (3 for a cone base, up to 5 for a far base), each with its
own arc identification. One witness cannot carry that, so the structure does not help the proof either. The
parameters `I`, `abar` are unused; there is no `IsCDF`, horizon, `λ₁ > 0` or symmetry premise. As a per-trajectory
`Prop` that is legal, but a theorem producing it needs all four.

**Non-vacuity:** the premises are satisfiable for the real flow (they are what `h6Closure_drift` supplies) and the
conclusion is a real bound. Not vacuous.

### 1.3 What the paper proves

`lemmaO_v32.tex:78–87` (Theorem H6, steps 1–7), transplanted to the v44 families by `zone3.py:161–207` and quoted in
`lemmaU_v44.tex:475`. The argument is sound in outline. I re-derived the three pointwise ingredients and they are
**exact for every valid deviation triple** (so the `∀ dc df` quantifier is harmless, and it is not why the statement
fails):

* slope (step 4): `p = γ(t,u)` on `J_c ∩ J_m`, `p′` the `t₁`-point of `J_m` at the same `x_m`. Tangent angles differ
  by `|atan h^m_x(τ) − atan h^m_x(0)| ≤ d₁^m`; the angle of `p′` in frame `c` is `≤ atan s₀` by (H5) for `c`
  **if `p′` is in the base of `c`**. Hence `tan(atan s₀ + d₁)`.
* `K₂` (step 5): `|h^m_xx(0)| = L_m|k(p′)|(1+h_x²)^{3/2} ≤ (L_m/L_c) m₂^c (1+s₀²)^{3/2}` (again (H5) for `c` at `p′`),
  so `L_c|k(p)| ≤ (L_c/L_m)(|h^m_xx(0)| + d₂^m) ≤ (1+s₀²)^{3/2} m₂^c + (L_c/L_m) d₂^m`. This is `kCovC`/`kCovF`
  exactly, for both cross-family cases. (The data term has no ratio precisely because it comes from the *target*
  cylinder's (H5).)
* `K₃` (step 6): with the exact identity `h^c_xxx = sec⁴φ_c L_c²(k_σ + 3 tanφ_c k²)` the leading term is
  `sec^{7/2}φ_c cos^{7/2}φ_m (L_c/L_m)^{3/2} ‖h^m_xxx‖_{L²(|x_m|≤1)}`; `piece` has `(1+s_c²)²(1+s_m²)^{1/4}` there,
  which is larger. Fine.

The end-face correction `p′ ∉ base(c)` by `≤ 0.0182 λ₁` is what `H6/EndFace.lean` §4 adds (`1.6e-5` rad from
`m₂·Δx`, `8e-5` from `n₃·√Δx`). Those two numbers come from Lemma O's `C⁰` bound at the horizon, not from `dc, df`,
so hard-coding them is consistent **provided the horizon and B4 are premises**.

### 1.4 Where the statement departs from what the argument gives

| # | Item | Status | Effect |
|---|---|---|---|
| **D1** | **Far cylinders: "two far pieces of length 226"** (`farK3`, `zone3.py:192–195`). A far base has length `452 λ₁ = 2 × 226`. A member's conclusion region is `|ξ_m| ≤ 113 λ₁` along *its own* tangent; seen from `F` it is shorter than `226 λ₁` by the factor `cos a` and the height term (the chain's own tilt `e_far ≤ 0.0200` **[cert]**). Two regions cannot cover the base. The argument needs **own member + two side members** (and for centres in `[490, 603)` two cone pieces + three far pieces). | chain idealisation, real | far `K₃`: 0.1613 → **0.1662** [cert]; ×1.86 → ×1.80. Still closes. |
| **D2** | **Piece lengths 97, 79, 102** are lengths in the ray coordinate with zero margin (`253→350`, `350→428`, `428→530`); `piece` needs the `x_c`-measure, which carries `sec`-type factors `≤ (1+s²)^{1/2}`, and the cut points must sit inside the *shrunk* conclusion regions (`e_cone ≤ 0.0288` [cert]: member 300 covers ray `[251.44, 348.56]`, member 380 `[331.44, 428.56]`, far 490 `[379.26, 600.74]`). | chain idealisation | relative `1e-5` on cone `K₃`; removed by honest lengths 100 / 85 / 115. |
| **D3** | **Far end.** `farCentres = uIcc (ϑ₁ 490) θend`, `θend = θ₀ ± π` (the far point of the symmetry axis, `HandOff.far_end`). The base of a far member within `226 λ₁` of `θend` runs onto the **mirror arm**, where no member of `farCentres` exists. Coverage there is by mirror images, i.e. by the symmetry `γ(t, 2θ₀ − θ) = conj γ(t, θ)`. No symmetry premise appears in `Zone3GeomHyp`, `H6GeomDrift`, `h6Closure_drift` or `memB4_closure_of_bs`. | missing premise | true for the real flow; unprovable without `SymAbout` + a transport lemma for mirror members. |
| **D4** | **Strip, low end.** The strip is hand-off ray `[150, 253)`; U-fine controls present-frame radius `[150, 253] λ₁`. (a) The two frames differ by `|ξ(τ) − ξ₁| ≤ 1e-5 λ₁` (`frame_bounds`), so a strip point can lie `1e-5 λ₁` outside every U-fine window, at either end. (b) Nothing shows that the base of the cone cylinder with centre `300` stays at radius `≥ 150`: `ray = 300 − 150 cos a − η sin a`, and the sign of `η sin a` is not controlled by any hypothesis. For a `U₁`-like profile the margin is about `+0.13 λ₁` **[est]**. A base point at radius `149.99` is neither "strip" nor covered by a member, and the statement still claims the bound for it. | zero-margin design; likely true, not provable | fixed by extending the `ρ = 150` window downward (the weight `W` never vanishes): strip from `145 λ₁` costs 1.3 % on the three strip literals [cert]. |
| **D5** | **Strip slope** `tan(atan s₀ + 2S₀)` (`zone3.py:166–168`) uses (H5) of `c` at the `t₁`-point `p′` of the same ray coordinate. `p′` can lie outside the base of `c` by `≈ 0.25 λ₁` at the low end face **[est]** (transverse motion `≤ 2S₀ × 110 λ₁`, times `sin a`), where (H5) says nothing and no member covers. | small gap in the chain's argument | `+ ≤ 1e-3` rad **[est]**; 0.1015 → 0.1028. Or use the v3.2 route (angle to ray + axis angle), 0.161. Both close. |
| **D6** | No `IsCDF`, horizon, `λ₁ > 0` in the `Prop`; `I`, `abar` unused; drift constants hard-coded; one-witness layer. | statement hygiene | none numerically. |

D1 is the only item where the literal Lean formula is *below* what the argument yields by a visible amount
(3 % on far `K₃`). I could not show the Lean statement false: the true `∫h_xxx²` is surely far below either number.
But "true for an unknown reason" is not a usable hypothesis: there is no route to a proof. The honest status of
`Zone3GeomHyp` is **unprovable as written; restate**.

A second, independent reason not to keep it: the chain number `far K₃ ≤ 0.16122` and the paper's "minimum margin
×1.860" rest on D1. That is a (small) **chain/text erratum**: minimum H6 margin ×1.80, not ×1.86.

---

## 2. Restatement

### 2.1 Shape

Drop `Zone3GeomHyp`, `Zone3GeomNoDriftHyp`, `OverlapWitness`, `OverlapCompat` (as a structure field) and the generic
`H6Geom`/`H6GeomDrift` predicates. Replace by **one theorem with explicit premises**, at the concrete deviations:

```lean
theorem h6Geom_v2
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θ₀) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t)
    (hH : Horizon lam1 abar t₁ t)
    (h5 : H5 γ t₁ lam1 ϑ₁ θend) (hend : θend = θ₀ + π ∨ θend = θ₀ - π)
    (hB : B4 γ t₁ lam1 ϑ₁ θend t)                          -- gives HypA and, via memberDev_*, devC / devF
    (hRay : RayData …)                                      -- §2.3 (P1): ray chart at t₁ and on [t₁, t], axis angles
    (hU : UFineStrip₂ γ t₁ lam1 ϑ₁ t strip₂ sS kS nS) :     -- strip₂ = hand-off ray ∈ [R_lo, 252)
    OBounds coneFam γ t₁ lam1 (coneCentres ϑ₁) t (coneSlope₂ sS) (coneK2₂ kS) (coneK3₂ nS) ∧
    OBounds farFam  γ t₁ lam1 (farCentres ϑ₁ θend) t farSlope₂ farK2₂ farK3₂
```

with the formulas of `H6/EndFace.lean` (`sCovDrift`, `kCovCDrift`, `kCovFDrift` unchanged) and

```
coneK3₂ nS = √( nS² + piece(50, …, 50, n₃ᶜ, d₃ᶜ, s_mᶜ, 100)² + piece(50, …, 50, …, 85)² + piece(50, …, 113, n₃ᶠ, d₃ᶠ, s_mᶠ, 115)² )
farK3₂     = √( piece(113, …, 50, …, 100)² + piece(113, …, 50, …, 85)²
               + piece(113, …, 113, …, 232)² + 2·piece(113, …, 113, …, 120)² )
```

Keeping the formulas generic in `(dc, df)` is optional. I recommend fixing `devC`, `devF` (they are the only
instance) and keeping `(sS, kS, nS)` free, because the strip literals are what gate GZ may still move.

`UFineStrip₂` = `UFineStrip` with `strip₂`; the definition itself is fine.

### 2.2 Numbers [cert] (`z0_h6_proposal.py`; strip `[145, 253] λ₁`, pieces as above, drift `1.6e-5`, `8e-5`)

| quantity | present Lean | restated | against | margin |
|---|---|---|---|---|
| strip `(sS, kS, nS)` computed | 0.1015013, 0.0476756, 0.0541191 | 0.1027965, 0.0497521, 0.0566164 | | |
| strip literals | 0.10151, 0.047685, 0.054146 | **0.103, 0.0498, 0.0567** | | |
| cone slope | 0.1016 | **0.103** | 0.25 | ×2.43 |
| cone `K₂` | 0.0708 | **0.0708** (0.070734) | 0.18 | ×2.54 |
| cone `K₃` | 0.0719 | **0.0738** (0.073779) | 0.18 | ×2.44 |
| far slope | 0.0876 | **0.0876** (0.087550) | 0.25 | ×2.85 |
| far `K₂` | 0.1316 | **0.1316** (0.131469) | 0.3 | ×2.28 |
| far `K₃` | 0.1616 | **0.1663** (0.166183) | 0.3 | ×1.80 |

Room of the strip literals, each alone, before a threshold is reached: `sS` ×2.43, `kS` ×3.61, `nS` ×3.06 (to 0.1737).
Strip energies ×2 still close with minimum ×1.80; ×4 with ×1.46; ×10 fails (cone `K₃`) (runs R7 of `z0_h6_replay.py`, strip from 147). With the crude
`2B̂_new` on the strip the closure fails (cone `K₃` 0.280): **U-fine is needed, U-crude does not suffice.**
A strip from `140 λ₁` instead of 145: `(0.10315, 0.05207, 0.05951)`, cone `K₃` 0.0760, all else unchanged.

### 2.3 Pieces: pure numbers vs analysis

**Pure numbers (certifiable; `norm_num` or a small arb stage). ~250–400 Lean lines, low risk.**

* (N1) `h6_numbers_v2`: the six inequalities of §2.2 from `devC`, `devF`, family data, the literals. Reuses
  `H6/Numbers.lean` lemmas (`tanAdd_bounds`, `piece_le`, `P_cf`, `P_fc`); new `√(len/L)` witnesses for
  100, 85, 115, 232, 120.
* (N2) `wminExt`: `W(σ) ≥ 0.71587` on `[−ln(150/145), ℓ₁]` (convexity of `1/W`; one `exp` bound).
* (N3) the strip constants: `S₀ ≤ 0.010804`, `S₁ ≤ 0.090442`, `U₁(225)`, `U₁(253)` at `|α₁| ≤ 1.5e-4`,
  `F₀ ≤ 0.067576`, `D₁`, and the three strip outputs `≤ (0.103, 0.0498, 0.0567)`. Needs `rpow` bounds for
  `y^{1.0246}` (`LemmaU/B3bcStrict.rpow_pExp_le` exists).
* (N4) covering arithmetic: tilt `e` for `|x| ≤ 1`, cut points `252 / 340 / 420` inside the shrunk regions,
  far-base low end `≥ 260 > 252`, low-end lemma numbers (§2.3 (A3)).
* (N5) `h6_strict_v2` if wanted at all; it is decoration. Only `σ ≤ ¼`, `κ ≤ K` are consumed.

**Analysis.**

* (A1) *Frame change* (Z0): graph over axis `e` ↔ over `e′`; `h_xx = sec³φ L k`, `h_xxx = sec⁴φ L²(k_σ + 3tanφ k²)`,
  `dx_c = cosφ_c/cosφ_m · (L_m/L_c) dx_m`; change of variables in the `L²` integral over a piece. Ray chart ↔
  cylinder graph for the strip (`k = f_r/(1+f²)^{3/2}`, `|k_σ| ≤ |f_rr| + 3|f|f_r²`).
* (A2) *Covering with arc identification*: every point of a base at time `s ∈ [t₁, t]` is in the strip or on the
  arc of a named member within `|x_m| ≤ 1`; uses `meet_and_mem_of_handoff_overlap` (exists) per member pair; the
  `t₁`-point `p′` is on `J_c(t₁)` up to the end-face drift (exists as numbers, the geometric lemma is not written).
  Three regimes: cone base (members 300, 380, far 490, fixed); far base meeting ray `< 603` (300, 380, 490, own,
  one side member); far base beyond (own + two side members chosen by IVT on the `t₁`-arc at `ξ_F = ±170 λ₁`).
* (A3) *Low-end lemma*: for every cone cylinder the ray-chart point at present radius `R_lo` has `ξ_C < −150 λ₁`,
  hence strip part ⊂ ray-chart image of `[R_lo, 253]` and no base point has radius `< R_lo`. With `R_lo = 145`:
  `ξ_C ≤ −153.2 λ₁` (axis angle `tan ≤ 0.0928`) or `−150.3` (Lean's present `0.182`) **[est inputs, arb arithmetic]**.
  Thin with the crude angle; `R_lo = 141` gives `−152.7` even with crude inputs.
* (A4) *Mirror members* (D3): `IsMemberCyl`, `GraphArc`, `MemberDev`, `OData` transport under `conj`; coverage of
  far bases across `θend`.
* (A5) *Ray→cylinder on the strip* = §3.
* (A6) measurability/integrability of the piecewise `L²` sum (indicator sets, `stripPart`).

(P1) `RayData` is the one new premise bundle: the ray chart on `[τ₁, τ']` (`MemG`, `MemReg`), `FrameLaw` + `MemF2`
(drift, surjectivity of `τ ↦ t(τ)` onto `[t₁, t]`), and the `t₁` axis-angle bound. All are available where
`memB4_closure_of_bs` is called.

---

## 3. The ray→cylinder step (replaces `LemmaWStep2Hyp`)

### 3.1 What is wrong with the present one [read]

`LemmaWStep2Hyp.ray_to_cyl` concludes `UFineStrip … 0.1015028 0.0476842 0.0541452` from `IsCDF`, `MemG`, `UFine B Bfine`.
(i) It is a hypothesis structure, not a theorem. (ii) Its premises cannot give the conclusion: no `|α₁| ≤ 1.5e-4`,
no (H5) (the slope route uses `s₀`), no frame law (the time map), no B4/arc identification, no regularity.
(iii) Literal `0.0541452` was below the certified `0.054145223` at the old `BhFine`. After the re-tune
(`BhFine` lowered) the three literals are numerically valid (0.1015013, 0.0476756, 0.0541191 **[cert]**, reproducing
`RETUNE_REPORT` §2), with rooms ×1.000015, ×1.00018, ×1.0005. Those rooms are too small for D4/D5 and for any
Lean-side rounding. There is no reason to keep them.

### 3.2 Replacement statement

```lean
theorem ufineStrip₂_of_ufine
    (hγ : IsCDF I γ) (hI : Icc B.t1 (B.P τ').t ⊆ I) (hτ : B.τ₁ ≤ τ')
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ) (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (hF2 : ∀ τ ∈ Icc B.τ₁ τ', MemF2 B τ)
    (hα : |B.alpha B.τ₁| ≤ 1.5e-4)
    (hG : ∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ) (hReg : ∀ τ ∈ Icc B.τ₁ τ', MemReg S γ θ₀ B τ)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend) (hB4 : ∀ τ ∈ Icc B.τ₁ τ', MemB4 γ B τ)
    (hax : AxisAngle₁ …)                      -- tan of the angle (member axis, ray) at t₁ ≤ 0.0928 on centres [300, 380]
    (hU : UFine B Bfine τ') :
    H6.UFineStrip γ B.t1 B.lam1 B.ϑ₁ (B.P τ').t
      {z | R_lo + 1 ≤ S.rayY ((z - (B.P B.τ₁).xi) / B.lam1) ∧ S.rayY ((z - (B.P B.τ₁).xi) / B.lam1) < 252}
      0.103 0.0498 0.0567
```

with `R_lo = 145` (strip `[146, 252)` in the hand-off frame, inside the present-frame coverage `[145, 253]` for
every drift `≤ 1e-5 λ₁`).

Proof content:

1. **Time map.** A cylinder time `τ_c ∈ [0, (t − t₁)/L⁴]` is `t(τ)` for some `τ ∈ [τ₁, τ']` (`t` continuous,
   monotone: `frame_bounds`).
2. **Arc identification on the strip** ((A3) + `mem_arc_of_preconnected'`): a point of `J_C(s)` with hand-off ray in
   the strip is the ray-chart point `γ(s, ϑ(τ, r/λ(τ)))`, `r ∈ [145, 253] λ₁`.
3. **Extended window lemma** (new, 80–150 lines): `window_energy_le` and `windowSobolev` on
   `[s_ρ − ε, s_ρ + ℓ₁]`, `ε = ln(150/145)`, with `wminExt` (η = χ = 1 there, `D, φ ≥ 1`). Use `ρ = 150 λ₁` extended
   and `ρ = (253/1.5) λ₁` (exactly; `168.67` violates `3ρ/2 ≤ r_χ λ₁`).
4. **Pointwise**: `|f| ≤ F₀ = U₁(1.5ρ) + S₀`, `|r f_r| ≤ D₁ = pU₁(1.5ρ) + S₁`;
   slope in `c`: `tan(atan s₀ + 2S₀ + δ)` (route A, `δ = 1e-3` covers D5) — or route B
   `tan(atan F₀ + atan 0.0928) ≤ 0.1614`, which needs no `p′`, no U-fine at `t₁`, no (H5), and still leaves ×1.55.
   **I recommend route B for Lean** (then `sS = 0.162`, `kS = 0.0501`, `nS = 0.0577`; cone `K₃ ≤ 0.0746` [cert, run R5
   at strip 147; redo at GZ]). `K₂`: `(1+sS²)^{3/2} · 50 D₁/R_lo`.
5. **`L²`**: `zone3.py strip_part`, checked term by term in this review (it is correct given step 4):
   `(1+sS²)²(1+F₀²)^{1/4} 50^{3/2} [Σ_w (y₀^{−3/2}(√E₂ + √E₁) + ((p²−p)U₁ + 3(F₀+sS)D₁²)(∫y⁻⁴)^{1/2})²]^{1/2}`.

### 3.3 Literals needed [cert unless marked]

`Bfine = (4.87165e-6, 2.62614e-4, 0.02582)`; `wminExt ≥ 0.715877` (was `w_min = 0.734921`); `ℓ₁ = ln 1.5`;
`S₀ ≤ 0.0108034`, `S₁ ≤ 0.0904416`; `F₀ ≤ 0.0675760`; `p = 1.0246`, `c = 1.3056`, `α₁ ≤ 1.5e-4`;
`s₀ = 0.08`; window sub-ranges `[145, 253/1.5]`, `[253/1.5, 253]`; outputs `(0.103, 0.0498, 0.0567)` route A.
Axis-angle literal `0.0928` **[cert as arithmetic from (H3) thresholds: 0.0927675; the Lean lemma deriving it from
`HandOffWith.h3` does not exist]**.

### 3.4 Does `h6_strict` close?

Yes, trivially, and it was never at risk:

* `h6_strict_drift` as written: `0.0708·2.54 = 0.179832 ≤ 0.18`, `0.0719·2.50 = 0.17975`, `0.1616·1.85 = 0.29896`
  (exact). These are statements *about the margin factors*. Nothing downstream uses the factors.
* What is consumed: `0.0708 ≤ 0.18` etc. With the restated numbers: `0.103 ≤ 0.25`, `0.0708 ≤ 0.18`, `0.0738 ≤ 0.18`,
  `0.0876 ≤ 0.25`, `0.1316 ≤ 0.3`, `0.1663 ≤ 0.3`.
* If a margin lemma is kept for the record, state it as `(0.103)·2.42 ≤ ¼`, `0.0708·2.54 ≤ 0.18`, `0.0738·2.43 ≤ 0.18`,
  `0.0876·2.85 ≤ ¼`, `0.1316·2.27 ≤ 0.3`, `0.1663·1.80 ≤ 0.3` (all true, exact arithmetic).

`LU_SCOPE.md` §3 ("Z4's three literals have almost no room") should be corrected.

---

## 4. Unit split

Sizes in Lean lines. "Gate" = what must be true before the unit starts.

| unit | content | size | risk | gate |
|---|---|---|---|---|
| **GZ-H6** (Python, part of gate GZ) | Lean-shaped replay of §2.2/§3.3 with final choices (`R_lo`, route A/B, piece lengths), low-end lemma (A3) and tilt numbers from **certified** inputs, `t₁` axis angle from (H3) incl. the far centre 490 (chained curvature, `z3lib` "chained"), exact-rational pre-check of every `norm_num` target. Pin as an addendum stage; erratum line for D1 (min margin ×1.80) and D4/D5. | 300–500 py | low | none. **Decides the literals.** |
| **Z0** `Far/FrameChange*.lean` | (A1): two-frame derivative identities to order 3, `dx` ratio, `L²` change of variables on a piece; ray chart ↔ cylinder graph. Pure calculus on graphs, no flow. | 600–1000 | medium | none (parallel with GZ-H6) |
| **Z1** `Zone3/D5a*.lean` | as `LU_SCOPE` (cylinder → ray: Z1 box, ramp norms, `n^III`). Not reviewed here. Shares Z0 and the covering lemmas of Z5a. | 2–4k | high | GZ |
| **Z2** `Zone3/LemmaN.lean` | as `LU_SCOPE`. Not reviewed here. | 600–1000 | medium | Z1 |
| **Z3** `Zone3/Boxes.lean` | as `LU_SCOPE`. Not reviewed here. | 300–600 | low–medium | Z1 |
| **Z4** `LemmaW/RayToCyl*.lean` | §3: extended window lemma (N2, step 3), low-end lemma (A3), strip arc identification, pointwise + `L²` conversion, `ufineStrip₂_of_ufine`. New small prerequisite **Z4a**: `t₁` axis-angle lemma from `HandOffWith.h3` (150–300). | 1.6–2.6k | medium–high | GZ-H6; Z0; **statement review of §3.2 as typed in Lean** |
| **Z5** `Zone3/Geom*.lean` | §2: **Z5a** covering + arc identification for the three regimes incl. end-face drift lemma (1.2–2k); **Z5b** mirror members (A4) (300–600); **Z5c** slope / `K₂` / `K₃` transfer per piece and the sum (700–1200); **Z5d** numbers (N1, N4) (250–400). Deletes `Zone3GeomHyp*`, `OverlapWitness`, `H6Geom*`, `h6GeomDrift_holds`, `h6Geom_holds`; rewrites `h6Closure_drift`, `h6Closure_B4_drift`. | 2.5–4.2k | **high** | GZ-H6; Z0; RZ5 = this review + **Fable check of the typed `h6Geom_v2` statement** |
| **Z6** `Glue/B4Open.lean` | as `LU_SCOPE`: strict `OBounds` at `σ` from Z4 + Z5, arc extension, continuity of the end slice. Any gap suffices; no margin literal is consumed. | 500–900 | medium | Z4, Z5 |

Track Z total stays in the `LU_SCOPE` range (7.4–13.9k); Z5 moves from "2–4k" to **2.5–4.2k** and Z4 gains Z4a.

Order: GZ-H6 ∥ Z0 → statement reviews → Z5a ∥ Z4 → Z5b, Z5c, Z5d → Z6. Z1 can share Z5a's covering lemmas; write
them once (cone-base regime first).

Housekeeping that can be done at once, independent of everything: stop importing `LemmaU/Closure` from
`Zone3/Assemble` (move `Bfine`, `ufineStrip_mono` out); mark `memB4_closure_of_bs*` do-not-use.

---

## 5. Risks, stated plainly

1. **Z5a is the real cost and it has no precedent in the repo.** The pointwise algebra is easy; the bookkeeping
   "this point of this arc at this time is on that member's arc inside `|x_m| ≤ 1`" for three regimes, with
   parameters rather than ray coordinates beyond `700 λ₁`, is where the lines go. My size is an estimate from
   `Zone3CoverLate.cover_core` (≈ 250 lines for one point and one member).
2. **Far end (D3).** I did not check the geometry of the clip at `θend` against the far-family data beyond the
   paper's sentence ("certified through the far end and the mirror arm", `continuation_v44.tex:141`). If Lean's
   `H5` on `uIcc (ϑ₁ 490) θend` is what step 4 certifies, mirror transport suffices. If the step-4 certificate
   uses a different centre parametrisation near the end ("centres 471–584 in base arclength"), there is a
   hand-off-statement question, not a Z question. Not resolved here.
3. **Low-end lemma (A3) with the crude axis angle is thin** (`−150.3` vs `−150` at `R_lo = 145`). Either write Z4a
   (fine angle) or take `R_lo = 141`. Both are cheap; decide at GZ-H6.
4. **Route A needs U-fine at `τ₁` and (H5) at a point that may be just outside the base** (D5). Route B avoids both
   and costs margin only on the cone slope (×1.55). I would not spend Lean lines on route A.
5. **Numbers I typed, not read from certificates:** `devC`, `devF`, family data and `Bfine` are Lean literals (those
   are the right inputs for a Lean-shaped check); `0.0928` and the low-end inputs (`0.10032`, `0.0876`, `0.00227`) are
   from the chain/Lean text and enter only **[est]** lines. GZ-H6 must redo them from pinned files.
6. **Not reviewed:** Z1–Z3 content, the proofs of `meet_and_mem_of_handoff_overlap` and `cover_core`, whether
   `MemReg` gives the smoothness the `L²` change of variables needs (third `x`-derivative of the ray chart in `L²`,
   i.e. `sDer 2` continuous: `windowSobolev` already asks `ContDiffAt ℝ 3`).
7. **Chain/text consequences** (for the erratum list, no certified number that step 3 consumes changes):
   H6 minimum margin ×1.86 → ×1.80 (D1); strip slope/`K` literals +1.3 % (D4, D5); `lemmaU_v44.tex:475` quotes;
   `zone3.py` H6 block is an idealised covering and should say so or be patched.

## 6. Answers to the four questions

1. **True as stated?** Not provable; no evidence of falsity; equivalent to `H6GeomDrift`; non-vacuous. The paper
   proves the same bounds *for an idealised covering*; done honestly the far `K₃` number is 0.1662, not 0.1613, and
   three premises (symmetry, horizon/IsCDF, a strip that U-fine actually covers) are missing.
2. **Restatement:** §2.1, numbers §2.2, split §2.3.
3. **Ray→cylinder:** statement §3.2, literals §3.3; `h6_strict` closes with ×1.80 minimum and was never tight.
4. **Units:** §4.
