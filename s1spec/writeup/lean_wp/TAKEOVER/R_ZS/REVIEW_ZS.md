# R_ZS: statement review of the Zone III v2 units (before proofs)

Date: Dec 9, 2026. Read-only review: no compile, no repo edit. Reviewed: untracked
`/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/Zone3V2/{Statements,Assemble,Numbers,Strip,Cover,Lit}.lean`
against `ZS/ZS_REPORT.md`, `Z0/Z0_REVIEW.md`, `GZ_H6/GZ_H6_REPORT.md`, `GZ_H6/gz_h6.py`, and the consumers
`Glue/BootstrapInst.lean` (`late_open_statement`), `H6/Closure.lean` (`OBounds.oApriori`), `H6/Arc.lean`,
`H6/EndFace.lean`, `Glue/Zone3CoverLate.lean`, `Glue/RegOpenZone3.lean`, `Glue/ChartReg.lean`, `U1P/U1DV.lean`,
`HandOff.lean`, `BSMembers.lean`, `Defs2Families.lean`, `Defs2Far.lean`.

Own checks: `R_ZS/rzs_check.py` (sha d4bbd606…), output `rzs_check.json` (sha 4feaa2bd…). 24 checks, all pass.
Exact `Fraction`/big-int for the tight rows; python-flint arb (192 bit) for the Q6 cover. nice 19, RSS watchdog, a few
seconds. Labels: **[cert]** arb or exact; **[hand]** derived by hand in this review, not machine-checked;
**[read]** established by reading code.

---

## 0. Verdict

| statement | file:line | verdict |
|---|---|---|
| `AxisAngles` | Statements.lean:52 | **OK** |
| `axisAngle_statement` (Z4a) | Statements.lean:61 | **OK** |
| `frameChange_statement` (A1) | Statements.lean:83 | **FIX** (false for `n < 0`; end points not usable as typed) |
| `mirror_statement` (A4) | Statements.lean:121 | **OK** |
| `PathData` | Statements.lean:133 | **OK** |
| `StripReg` | Statements.lean:144 | **OK** (keep as a premise) |
| `ufineStrip2_statement` (Z4) | Statements.lean:163 | **OK**, one recommended premise |
| `h6Geom_v2_statement` (Z5) | Statements.lean:186 | **BLOCKING** for the far part: one premise missing, with no producer today |
| `b4Open_v2_statement` (Z6) | Statements.lean:205 | **FIX**: cannot be fed by `late_open` as typed |
| `memB4_closure_v2` | Assemble.lean:64 | proved; inherits the Z5 premise and the `ā` interface question |

No statement is vacuous. The numbers N1–N5 are exact Lean proofs, not float (section 4).
The one item that needs Micah's decision is the missing far-order premise of Z5 (section 2.1): it is a fact about
the hand-off curve that `HandOffWith` does not state.

---

## 1. Statement by statement

### 1.1 `AxisAngles`, `axisAngle_statement` (Z4a): OK

**True and provable.** `|f| ≤ |U(α₁,y)| + |v|`, with `|v|` from the window Sobolev bound of (H3) or (H2f). I
re-derived the three bounds of `gz_h6.py:245–260` against `shellE` (`Defs2Far.lean:97`, weight `28/y` in `ds`)
**[hand]**:

* (H3) window `[y_w, 1.5 y_w]`, `y_w = max(50, y/1.5) ≤ 253.125`: `∫ z_j² ds ≤ (max(75,y)/28) E_j`.
* (H2f) sub-window `[y/1.5, y] ⊂ [60, 700]` for `y ≥ 90`: `∫ z_j² ds ≤ (y/28) G_j`.
* increment from `379.6875`: `|v(y) − v(379.6875)| ≤ √ln(y/379.6875) · √((y/28) G₁)`.

The regularity needed for the Sobolev step exists: `Glue/ChartReg.vexp_τ₁_contDiffOn` (`ChartReg.lean:257`) gives
`s ↦ v(e^s)` smooth on `[ln 14, ln 700]` from exactly the premises of the statement (`IsCDF`, `P₁.t ∈ I`,
`HandOffWith`). `sup_v_τ₁` (`ChartReg.lean:306`) is the same proof with cruder windows; Z4a is its sharpening.

**Feeding.** The consumers take `AxisAngles (B.f B.τ₁)`; Z4a gives `AxisAngles (slopeOf 700 h)`. The bridge is
`Glue.HandOffId` (`HandOffInst.lean:46`: `B.h (τ₁, y) = h y`) plus `B.Ymax τ₁ = 700`. About 20 lines; no gap.

**Notes for the prover.** The end point `y = 700` is a one-sided derivative; the bound extends by continuity of `f` on
`[14, 700]`. The range `[300, 380]` has two cases (see Q6).

### 1.2 `frameChange_statement` (A1): FIX

I re-derived all three conclusions **[hand]**. With `κ_c = g_c″/(1+g_c′²)^{3/2}`:

`g_c‴ = (1+g_c′²)² [ (L_c/L_m)² g_m‴/(1+g_m′²)² + 3 (g_c′ − g_m′) κ_c² ]`, `dx_c ≤ (L_m/L_c)(1+s_m²)^{1/2} dx_m`.

This gives the slope bound, the signed curvature identity (both frames are rotations, same orientation), and the
`L²` bound with exactly the `piece` expression. Three defects:

* **F-A1 (false as typed).** `n` enters as `∫ g_m‴² ≤ n²` (line 97) and then linearly in
  `piece C.L sc kc M.L n 0 sm …` (line 98). For `n < 0` the conclusion fails. Example: `C = M`, `x_m = id`,
  `g = εx³/6`, `n = −2ε`: the hypotheses hold, the right side is negative for small `ε`, the left side is positive.
  Fix: add `0 ≤ n`. (The consumer has `n = n₃ + d₃ ≥ 0`.)
* **F-A2 (end points).** The hypotheses ask `ContDiffAt ℝ 3 gc x` at every `x ∈ Icc p q` and use two-sided
  `deriv`/`iteratedDeriv`. The consumer's `g_c` is a slice of `graphFn`, and `LemmaO.dx` is
  `iteratedDerivWithin … (Icc (−X) X)` (`LemmaO/Defs.lean:112`). At `x = ±X` the slice is not two-sided `C³`, so
  the statement cannot be applied to the first and last piece of a base. Choose one before the proof:
  (a) restate with `ContDiffOn ℝ 3 gc (Icc p q)` and `iteratedDerivWithin k gc (Icc p q)` for `g_c` (the member side
  `g_m` is evaluated in `[−1, 1]`, interior of `[−X_m, X_m]`, and can stay two-sided); or
  (b) keep it and add a closure lemma (apply on `[p+ε, q−ε]`, pass to the limit). (a) is cleaner; ~40 lines of
  `Within` bookkeeping at the consumer.
* **F-A3 (harmless).** `StrictMonoOn xm` is implied by the other hypotheses: `x_m′ = L_c / (L_m (cos δ − sin δ · g_m′))`
  with `|δ| ≤ β`, and `arctan s_m + β < π/2` makes the denominator positive. Keep or drop.

Corrected text (option (a), only the changed lines):

```lean
def frameChange_statement : Prop :=
  ∀ (C M : Cyl) (gc gm xm : ℝ → ℝ) (p q β sm sc kc n : ℝ),
    p < q → ContDiffOn ℝ 3 gc (Icc p q) → (∀ x ∈ Icc p q, ContDiffAt ℝ 3 gm (xm x)) →
    ContinuousOn xm (Icc p q) → MapsTo xm (Icc p q) (Icc (-1) 1) →
    (∀ x ∈ Icc p q, cpt C x (gc x) = cpt M (xm x) (gm (xm x))) →
    0 ≤ β → 0 ≤ sm → 0 ≤ n → Real.arctan sm + β < π / 2 →
    Real.cos β ≤ (C.e * conj M.e).re → |(C.e * conj M.e).im| ≤ Real.sin β →
    (∀ x ∈ Icc p q, |deriv gm (xm x)| ≤ sm) →
    (∀ x ∈ Icc p q, |derivWithin gc (Icc p q) x| ≤ Real.tan (Real.arctan sm + β)) ∧
    (∀ x ∈ Icc p q, iteratedDerivWithin 2 gc (Icc p q) x / (1 + derivWithin gc (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) =
        C.L / M.L * (iteratedDeriv 2 gm (xm x) / (1 + deriv gm (xm x) ^ 2) ^ ((3 : ℝ) / 2))) ∧
    ((∀ x ∈ Icc p q, |derivWithin gc (Icc p q) x| ≤ sc) →
      (∀ x ∈ Icc p q, |iteratedDerivWithin 2 gc (Icc p q) x| / (1 + derivWithin gc (Icc p q) x ^ 2) ^ ((3 : ℝ) / 2) ≤ kc) →
      (∀ x ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 3 gm x) →
      ∫ x in (-1 : ℝ)..1, iteratedDeriv 3 gm x ^ 2 ≤ n ^ 2 →
      √(∫ x in p..q, iteratedDerivWithin 3 gc (Icc p q) x ^ 2) ≤ piece C.L sc kc M.L n 0 sm (C.L * (q - p)))
```

### 1.3 `mirror_statement` (A4): OK

Checked **[hand]**: with `ψ = 2c − φ`, `ξ′(γ(s,ψ)) = −ξ(γ(s,φ))`, `η′ = η`, so `∂_ψ ξ′ > 0` on `[2c − up, 2c − um]`,
the graph function is `h(τ, −x)`, and every bound in `OData`, `HypA`, `MemberDev` is on an absolute value or a square
over a symmetric interval. The member cylinder at `2c − θ_c` is `Cyl.mirror` of the one at `θ_c` (`γ′(2c−φ) = −conj γ′(φ)`).
`Cyl.mirror` is an involution, so the pre-image cylinder exists. True, non-vacuous, provable from `IsCDF` alone.

### 1.4 `PathData`, `StripReg`: OK

`PathData` holds where the closure is called: `lam_pos`, `frame` from the modulation solution, `f2`, `reg` from
`BS(σ)`, `theta1` from `HandOffId`. It gives `t₁ ≤ t`, `λ ≤ λ₁`, the drift `10⁻⁵λ₁` and an F2-horizon through
`Glue.frame_bounds` (`Zone3CoverLate.lean:201`).

`StripReg`: see Q1. It is true and it is needed (`UFine` with a non-integrable integrand would be a statement about
junk `0`).

### 1.5 `ufineStrip2_statement` (Z4): OK, one recommended premise

**True [hand].** Route B: the tangent at a strip point makes angle `≤ arctan F₀` with the ray (present ray chart;
the ray direction is the same in all frames), the axis makes `≤ arctan AX_cone`. `k = f_r/(1+f²)^{3/2}` gives
`kS`. For `nS` I re-derived `strip_part`:

`|g_c‴| ≤ (1+sS²)² L_c² [ |f_rr| + 3(|f| + sS) f_r² ]`, `dx_c ≤ (1+F₀²)^{1/2} dr/L_c`, `r² f_rr = (p²−p)U₁ + z₂ − z₁`,

which is `Strip.nWin`/`stripNS` term by term. The extended window is covered: `η = χ = 1`, `D, φ ≥ 1` on present radius
`[145, 253]λ₁` because `y ≥ 145λ₁/λ ≥ 56` and `r ≤ 253λ₁`. The window length is `≥ ℓ₁`, so using `ℓ₁` in `S0X` is safe.

**Simplification the prover should know [hand, cert number].** Arc identification on the strip does not need the
slope-integrated low-end lemma. `rayY` is linear (`Shrinker.lean:115`), so every base point of a cone cylinder has
hand-off ray coordinate `Y = y_c + (ξ cos a − η sin a)/λ₁`. With `|η| ≤ (d₀ + ¾)·50λ₁` (B4 slope `¼` and the `C⁰`
deviation `0.00227`) and `tan a ≤ 0.09308`: `Y ≥ 146.514 > 146` and `Y ≤ 533.486 < 700 − 10⁻⁵` (`rzs_check`). Hence
`J_C(s)` contains neither end of the ray-chart parameter interval, so `J_C(s) ⊂ ϑ(τ, [14, Ymax])`; no base point lies
below the strip. Margin 0.51 instead of the gate's 1.86, but no member-300 identification is needed inside Z4.

**Premise note (S-Z4).** Either route needs the `C⁰` deviation, i.e. a horizon. It is derivable from `PathData`
(`frame_bounds` + `horizon_shift`, as `eta_far` does, `Zone3CoverLate.lean:331`), so the statement is provable as
typed. If the proof is to call `memberDev_cone`/`arc_eta_le_of_C0` directly, add
`Horizon B.lam1 abar B.t1 ((B.P τ').t)` as a premise; `memB4_closure_v2` has it in scope before it calls `hZ4`
(Assemble.lean:77–78). See 2.2 before choosing.

### 1.6 `h6Geom_v2_statement` (Z5): BLOCKING (far part)

The cone part is provable from the typed premises. The far part is not: see 2.1. Everything else checks:

* formulas: `coneK3_2`/`farK3_2` match the covering (cone: strip + 300/380/490; far R1: 300, 380, 490-as-lower-side,
  own, upper side; R2: own + two sides ⊂ the same sum). `piece` is scale-invariant in `(L_x, L_m, len)`, so the
  physical arguments of `frameChange` match the `λ₁`-unit formulas (a 10-line lemma).
* `n = n₃ + d₃` by Minkowski from `OData.l2` and `MemberDev`; `s_m = tan(arctan s₀ + d₁) ≥ s₀ + d₁`. Consistent.
* the non-strip part of a cone base is an `x`-interval: `dY/dx = 50(cos a − h_x sin a) > 0`. So the `L²` split is
  indicator(strip) + three intervals; measurability is trivial.
* same-orientation (Q3) holds for every pair, including mirror members.

### 1.7 `b4Open_v2_statement` (Z6): FIX

True, but `late_open_statement` (`BootstrapInst.lean:357`) cannot supply its premises: see 2.3.

---

## 2. Gaps

### 2.1 G-1 (BLOCKING, Z5/Z6/closure): the far family must contain the chart range `[490, 700]`

`farCentres = uIcc (ϑ₁ 490) θend` (`Defs2Families.lean:164`). The far-base covering uses side members at
`ξ_F = ±145λ₁` on `F`'s `t₁` arc (they exist by IVT; `∂_u ξ > 0` fixes which side is which). To be members they must
lie in `farCentres` or in its mirror about `θend`. That needs

```lean
hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend
```

i.e. the ray chart runs towards `θend` and does not pass it before `y = 700`. The typed premises give only
`θend = θ₀ ± π`. `HandOffWith.far_end` adds the orientation sign but not "`ϑ₁(700)` is not past `θend`".

* **Not derivable [hand].** A curve whose arm crosses the axis perpendicularly at some ray coordinate
  `Y_e ∈ (490, 635)` satisfies every typed premise that I can see. There `farCentres = ϑ₁([490, Y_e])`, a far base
  reaches the mirror cone region, and `farK3_2` has too few pieces. So the statement is not a consequence of its
  premises.
* **With `hfar`, no arclength premise is needed [hand, numbers exact].** The points at ray 490 and 700 are
  `≥ 210λ₁` apart. A portion of `F`'s `t₁` arc with `ξ_F` in an interval of length `145λ₁` has diameter
  `≤ √(145² + 23.2²) = 146.84λ₁` (slope `≤ 0.08` from H5). If the lower side centre were before `ϑ₁(490)`, or the
  mirror of the upper side centre were, both points (or their mirror images) would lie in such a portion.
  Contradiction. For centres in `ϑ₁([640, 700])` `Cover.far_R2_side` already gives ray `≥ 492.98`.
* **Producer.** None in Lean. Options:
  (a) a new hand-off-side premise (same shape as `hfar`, on the witnesses `ϑ`, `θend`). Step 4 certifies it in
  substance: the far rows run from base arclength 471 to the far end, 369991. It touches the hypothesis list of the
  main theorem, so it is Micah's call. No new numerics.
  (b) derive it. Excluding `θend` from the ray-chart range is elementary (`Y + h f = 0` is impossible with
  `|f| ≤ ½`, `|h(14)| ≤ 65`, `Zone3/Assemble.anchor_le_65`), but excluding it from the tip-chart range needs S₁
  numerics that do not exist. I recommend (a).

Corrected `h6Geom_v2_statement`: insert after the `θend` premise (line 190)

```lean
    B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend →
```

and the same line in `b4Open_v2_statement` and as a hypothesis `hfar` of `memB4_closure_v2` (passed through to
`hZ5`). The cone part of Z5 does not use it (`ϑ₁(490)` is an end point of `farCentres`); if a decision on (a)
is slow, Z5 can be split into a cone statement (provable now) and a far statement.

### 2.2 G-2 (FIX, interface): `|a| ≤ ā ≤ 2.14039·10⁻⁷`

`Horizon` (`H6/Defs.lean:209`) carries `abar ≤ 2.14039e-7`; `memB4_closure_v2` and `b4Open_v2` ask
`|B.a τ| ≤ abar` with that cap (Assemble.lean:68–69, Statements.lean:208). `BS(σ)` gives only `MemF2`: `|a| ≤ 10⁻⁶`.
`improve` gives `0.5·10⁻⁶`. The takeover audit puts the Lean-derivable modulation bound at `2.19·10⁻⁷`, above the
cap. So at `late_open` there is no producer for this premise today.

The cap is not needed. Exact (`rzs_check`): `(1/50)⁴/(1 − 4·10⁻⁶) ≤ 1.6001·10⁻⁷`,
`(1/113)⁴/(1 − 4·10⁻⁶) ≤ 6.134·10⁻⁹`, and the shifted families `coneFam′`, `farFam′` (`Zone3CoverLate.lean:287–301`)
at `abar = 0` satisfy the same two ratios. So `devC`, `devF` hold under (F2) alone, by the device `eta_far` already
uses (`frame_bounds` → `horizon_shift` → primed family; the cylinders are the same since `L′λ₁′ = Lλ₁`).

Recommendation: drop `Horizon … abar` from `h6Geom_v2_statement` and `ha`, `habar` from the closure and Z6;
obtain the deviations inside Z5 from `PathData` (about 60–100 lines, once, as `memberDev_cone_F2`/`_far_F2`).
This is the same inherited interface as `memB4_closure_of_bs`; it does not block the Z4/Z5 proofs, only the feed.

### 2.3 G-3 (FIX, Z6): premises beyond `σ`

`late_open` supplies `BS(σ)` and `MemReg` on `[τ₁, ρ]`. `b4Open_v2` asks `PathData … ρ`, which contains
`MemF2` on `(σ, ρ]`, and `|a| ≤ abar` on `[τ₁, ρ]`. Neither is available past `σ`. The proof does not need them
(Q4). Corrected text (with G-1; with G-2 delete the two `abar` lines):

```lean
def b4Open_v2_statement : Prop :=
  ∀ (S : Shrinker) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (σ ρ abar : ℝ),
    σ < ρ → IsCDF I γ → U1.SymAbout I γ θ₀ → Icc B.t1 ((B.P ρ).t) ⊆ I →
    PathData S γ θ₀ B σ →
    (∀ τ ∈ Icc σ ρ, 0 < B.lam τ ∧ FrameLaw B τ ∧ MemReg S γ θ₀ B τ) →
    (∀ τ ∈ Icc B.τ₁ σ, |B.a τ| ≤ abar) → abar ≤ 2.14039e-7 →
    |B.alpha B.τ₁| ≤ alpha1 →
    H5 γ B.t1 B.lam1 B.ϑ₁ B.θend → (B.θend = θ₀ + π ∨ B.θend = θ₀ - π) →
    B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend →
    MemB4 γ B σ → AxisAngles (B.f B.τ₁) → StripReg B σ → UFine B Bf σ →
    ∀ᶠ τ in 𝓝[≥] σ, MemB4 γ B τ
```

### 2.4 Feed check: `memB4_closure_v2` → consumers

* `OBounds.oApriori`: used correctly (Assemble.lean:85); `h6_consumed_v2` supplies `σ ≤ ¼`, `0 ≤ κ₃`, `κ ≤ K`.
* The `MemB4 γ B τ'` conclusion is the hypothesis `hB4` again; the real output is the strict `OBounds`.
* Premises at `late_open`: `IsCDF`, `SymAbout`, time window (G6); `PathData σ` (above); `hα` from `h1_alpha` +
  `HandOffId`; `h5` by `h5_of_handOff`; `hend` from `far_end.1`; `hax` from Z4a + bridge; `hreg` from U-1(d) (Q1);
  `hU` from Lemma U (U-fine, track LU; not reviewed here). Open: G-1 (`hfar`), G-2 (`ha`).
* B4 is a late member, so the only consumers are `late_open` (Z6) and `late_closed` (existing
  `Glue/BootstrapLate.oApriori_closed`, per member). No other hidden consumer **[read: grep]**.

---

## 3. Q1–Q6

**Q1. Do `MemReg`/U-1(d) supply `StripReg`?** `MemReg` alone does not: `IsRayChart` is `C¹`
(`DefsChart.lean:122`). U-1(d) does: `U1P.f_smoothV_of_modulation` (`U1P/U1DV.lean:158`) gives
`(τ, s) ↦ B.f τ (e^s)` smooth on `{τ ∈ [τ₁, τ'], s ∈ [ln 14, ln Ymax τ]}`. The two windows and the integration range
`[ln 28, ln(379.5λ₁/λ)]` are interior to that set (`λ ≤ λ₁`), and `U1At` is smooth. But it needs the modulation
solution clause, `SymAbout`, `Num.TipS`, the tip box: none are Z4 premises. Keep `StripReg` as a premise; discharge
it in the glue (80–150 lines).

**Q2. Far-side member existence beyond ray 700.** The side points exist from H5 alone. That they are members is
not derivable; it needs the parameter-order premise of G-1, not an arclength premise. With it the Euclidean argument
`210 > 146.84` closes without `Jmax`/`ξ′min`.

**Q3. `StrictMonoOn xm`.** Yes, that is how the covering supplies it: member axes are unit tangents and `GraphArc`
has `∂_u ξ > 0`, so on a common parameter interval `x_m` increases with `x_c`; mirror members too (`Cyl.mirror` has
`e = −conj e`). It is also implied by the angle hypotheses (F-A3).

**Q4. `UFine`, `StripReg` only at `σ`.** Confirmed. The closure at `σ` gives strict `OBounds` on `[t₁, t(σ)]`; past
`σ` only continuity is used. What Z6 needs on `(σ, ρ]`: `MemReg` (arcs from `OMembersAt`), `FrameLaw`, `λ > 0`,
`IsCDF` on the window. See G-3 for the over-demand. Note the real cost of Z6: `∀ᶠ τ, MemB4` is **uniform in the
member**. `late_closed` is per member (`ArcEndCont`); Z6 needs compactness of the centre sets (`ϑ₁` continuous on
`[300, 380]` from the `τ₁` chart; `uIcc` compact) and joint continuity in `(θ_c, s, x)`, with end motion controlled
by uniform transversality.

**Q5. Mirror at `c = θend`.** Fine. `γ(s, 2θend − φ) = γ(s, 2θ₀ − φ ± 2π) = conj γ(s, φ)` by `SymAbout` and the
`2π`-periodicity of the flow. A 15–30 line corollary; no statement change.

**Q6. Axis-angle ranges and monotonicity.** Not a sampling claim, provided Z4a proves it the right way.

* The gate certifies `A(y) = U + V` only at `y = 300, 380, 490, 640, 700`; "monotone in y" is a docstring
  (`gz_h6.py:271–273`), not a check.
* Monotonicity is a closed-form fact **[hand]**: `U = c α₁ y^p` is increasing; `V_H3 = C₃ √(max(75, y)/28)`,
  `V_H2f = C₂f √(y/28)` and `V_inc` are nondecreasing; a minimum of nondecreasing bounds is nondecreasing. For
  each range the bound at the top end is by a formula valid on the whole range:
  * `[50, 300]`: (H3) at every `y`; top value at 300.
  * `[300, 380]`: (H3) up to `379.6875`, then the increment on `(379.6875, 380]`; `V_H3(379.6875) ≤ V_inc(380)`.
  * `[380, 490]`, `[490, 640]`, `[640, 700]`: (H2f) sub-window at every `y` (490 uses `V_H2f`, which is the smaller
    one there: 0.01102 against 0.01143).
* Independent certified cover **[cert]** (`rzs_check.py`, `y` as an arb ball per cell, no monotonicity used inside
  a cell): `[50,300]` 4000 cells, worst 0.0735677 ≤ 0.07357; `[300,379.6875]` worst 0.0927675 and
  `[379.6875,380]` worst 0.0930763 ≤ 0.09308; `[380,490]` 0.1227766 ≤ 0.1228; `[490,640]` 0.1595244 ≤ 0.1596;
  `[640,700]` 0.1742309 ≤ 0.1743. The worst cell is always the top one, as monotonicity says.
* For Lean no certified cover is needed: prove `|f(y)| ≤ U(α₁, y_top) + V(y_top)` by monotonicity (`rpow` and
  `sqrt` monotone), then five end-point numbers. Those are new pure-number lemmas (not in `Strip.lean`): `rpow`
  certificates for `300, 380, 490, 640, 700` as `Strip.pow_cert`, the two Sobolev constants, and
  `ln(380/379.6875) ≤` a rational. The gate's RI column is the pre-check; every literal dominates it.

---

## 4. Tight rows: exact, not float

All of N1–N5 are kernel proofs (`norm_num`, `nlinarith`, `sqrt_le_q` with rational witnesses; `decide +kernel` on
naturals for the two `rpow` certificates). No `native_decide`, no float **[read]**. I recomputed the final
steps exactly (`rzs_check`):

| row | Lean step | exact check | room |
|---|---|---|---|
| cone K₃ | `0.0589² + 0.032088² + 0.031801² + 0.013697² ≤ 0.07549²` (Numbers.lean:98–105) | pass | 8.6e-5 rel on K₃ |
| far K₃ | `0.104966² + 0.104305² + 0.046019² + 2·0.042457² ≤ 0.1662²` (Numbers.lean:122–131) | pass | 3.8e-5 rel on K₃ |
| N2 | `1 + c(810000/707281 + 707281/4100625) ≤ 1/0.715876`, `c ≤ 1/3.3201` (Strip.lean:87–95) | pass | **4.9e-7 rel** |
| `rpow` | `225¹²³·10³⁵⁰⁰⁰ ≤ 11425197⁵⁰⁰⁰`, `253¹²³·10³⁰⁰⁰⁰ ≤ 1145821⁵⁰⁰⁰` | pass | |
| N5 | six products | pass | |

Record correction: the N2 room on the Lean route is 4.9e-7, not 1.6e-6 as `ZS_REPORT.md` says (1.9e-6 is the room
against the arb minimum). It does not matter: the inequality is exact.

Not rechecked: the per-cell arithmetic of `Cover.lean` (N4) beyond reading the definitions. It is closed
arithmetic compiled with rc=0 per the ZS log; its geometric meaning is Z5a/Z4 work. With the simplification of 1.5,
`lowEnd_cells` is not needed by Z4.

---

## 5. Proof units: order and sizes (Lean lines)

| # | unit | content | size | gate |
|---|---|---|---|---|
| 0 | statement round v2b | F-A1, F-A2; G-3; G-2 decision; G-1 premise (or cone/far split of Z5) | 1 h | Micah: G-1 option (a) yes/no |
| 1 | Z4a | window Sobolev at `t₁` on (H3)/(H2f) windows, increment, five end-point numbers, bridge to `B.f τ₁` | 300–450 | none |
| 2 | Z0 (A1) | `frameChange` in the corrected form; `piece` scale lemma | 600–1000 | unit 0 |
| 3 | Z5b (A4) | `mirror_statement`, `θend` corollary | 300–600 | none |
| 4 | Z4 | time map; `J_C ⊂` ray-chart range by the linear `Y` bound; extended window lemma (N2); pointwise + `L²` conversion (N3) | 1.3–2.2k | units 1, 2 |
| 5 | Z5a | covering + arc identification: cone regime first, then far R1, R2, mirror; side-member lemma (`210 > 146.84`) | 1.2–2k | units 2, 3; G-1 for the far regimes |
| 6 | Z5c | slope / K₂ / K₃ transfer per piece, sums; `memberDev_*_F2` if G-2 is taken | 700–1200 | unit 5 |
| 7 | Z6 | corrected `b4Open_v2`: strict bounds at `σ`, arc uniqueness, uniform right-continuity over the family | 600–1000 | units 4–6 |
| 8 | glue | `StripReg` from U-1(d); `hfar` producer; feed into `late_open` | 150–300 | units 4–7 |

Units 1, 2, 3 run in parallel now. Unit 4 and the cone regime of unit 5 can start as soon as unit 2's statement is
fixed. Total 5.2–8.8k, inside Z0's range for Z4–Z6.

## 6. Records and limits

* Nothing in the repo or the proof tree was edited. New files: this report, `rzs_check.py`, `rzs_check.json`.
* **[hand]** items (frame-change identity, strip `L²` formula, mirror algebra, the G-1 counter-model and the
  side-member argument, monotonicity) are my derivations; none is machine-checked.
* The G-1 counter-model is a geometric argument that the premises do not force the conclusion. I did not construct
  a CDF flow realising it; the conclusion "premise needed" rests on the proof having no route without it.
* Not reviewed: Lemma U's production of `UFine B Bf`, `Cover.lean` proofs, `late_closed`.
* `gz_h6.json` and the re-tune certificate are still unpinned (as ZS says). `rzs_check.json` is a review record, not
  a certificate stage.
