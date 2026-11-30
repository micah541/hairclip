# M1 "endgame": exact Lean statements (written before implementation)

Date: 2026-11-24. Spec: `writeup/lean_scope2/SCOPE2.md` §3 row M1 and §2 item 3.14. Texts formalized:
`v44/continuation_v44.tex` §5 (l.100–125) and gap item 6; `author_items/author_items.tex` Theorem 9 ("S", l.182–226);
`v44/main_v3_v44.tex` Main Theorem (i)–(iii) (l.115–135). `v44/` = `writeup/lemmaU/bulk/fix27_texts_v44/`.

Any change made during implementation is recorded in `M1_LOG.md` and in `M1_REPORT.md` ("deviations").

**Implementation note (after compile):** as implemented, `Trapped` = `TrappedCore` (all fields except `lam_pos`, `scale`, `centre`) `extends`-ed by those three, so that `TrappedCore.trapped_of_frameLaw` can build `Trapped` from the derivative form; `unbdd_near` gives `t₀ ∈ Ico t₁ T` (not just `t₀ < T`). The compiled statements are in `snap_1/` and quoted in `M1_REPORT.md`.

## 0. Setting (existing, compiled)

`Φ : ℝ → Circle → ℂ` is the flow of `IsFlow E1 Jc`, `lift (Φ t) θ = Φ t (e^{iθ})`, `curv c = ⟪c'', i c'⟫/|c'|³`,
`bendingEnergy c = ∫₀^{2π} κ² |c'|`. Maximality = clauses (2), (3) of `cdf_exists_maximal` (T1, `Curve/Criterion.lean`).
Time is **absolute** (as in the Main Theorem: γ(0) = Γ0, hand-off at t₁ ≈ 4.598), not the shifted time of
`continuation_v44.tex` §4's convention; `cdf_maximal_shift` (`Curve/MaxShift.lean`) translates.

## 1. Definitions (new file `Curve/Endgame.lean`)

```lean
/-- The frame interval `[t₁, Tmax)`. -/
def frameDom (t₁ : ℝ) (Tmax : ℝ≥0∞) : Set ℝ := {t | t₁ ≤ t ∧ ENNReal.ofReal t < Tmax}

/-- `Φ` is the maximal curve diffusion flow from `Φ 0`, with maximal time `Tmax`
(clauses (2), (3) of `cdf_exists_maximal`). -/
structure IsMaximalCDF (Tmax : ℝ≥0∞) (Φ : ℝ → Circle → ℂ) : Prop where
  flow : ∀ T : ℝ, 0 < T → ENNReal.ofReal T < Tmax → IsFlow E1 Jc T Φ
  maximal : ∀ (T : ℝ) (Ψ : ℝ → Circle → ℂ), 0 < T → IsFlow E1 Jc T Ψ → Ψ 0 = Φ 0 →
    ENNReal.ofReal T < Tmax ∧ ∀ t ∈ Icc (0 : ℝ) T, Ψ t = Φ t

/-- The constants of the endgame. -/
structure EndgameConsts where
  abar : ℝ   -- ā = sup |a|,      certified ≤ 2.14039e-7 (modsups_fin13v4c)
  Cp   : ℝ   -- centre drift per unit decrease of λ,  = C b̄ / (1/4 − ā)  (finite, not certified)
  Θ    : ℝ   -- turning of the tip arc,  6.782   (author_items Thm 9(b))
  ℓ    : ℝ   -- length of the tip arc / λ, 20.53
  ρtip : ℝ   -- radius of the tip arc about p / λ, 13.2
  R    : ℝ   -- far-field threshold (distance / λ)  (finite; ≥ 66 suffices [hand], §3 (v))
  Cfar : ℝ   -- far-field curvature constant (finite, not certified)
  Kfar : ℝ   -- Lemma O curvature bound 0.3/(50 λ₁)
```

## 2. Hypotheses: `structure Trapped (Tmax Φ t₁ lam p k)`

`D := frameDom t₁ Tmax`, `c t := lift (Φ t)`. Every field is a statement about `Φ`, `lam`, `p` only.

| field | Lean | text | discharged later by |
|---|---|---|---|
| `t₁_pos`, `t₁_lt` | `0 < t₁`, `ofReal t₁ < Tmax` | Main Thm (i): t₁ ∈ [4.5978574775, 4.5978586144]; flow exists at t₁ (C-1) | step 4 + C-1 (`C1_identification_v44.tex`) |
| `abar_nonneg`, `abar_lt` | `0 ≤ ā`, `4ā < 1` | (S1); `continuation` §5.1 | `modsups_fin13v4c` (ā ≤ 2.14039e-7) |
| `Θ_pos`, `ℓ_pos` | `0 < Θ`, `0 < ℓ` | Thm 9(b) | arithmetic |
| `lam_pos` | `∀ t ∈ D, 0 < lam t` | frame `γ = p + λΓ`, λ > 0 | (P2′) modulation |
| (i) `scale` | `∀ s t ∈ D, s ≤ t → (1−4ā)(t−s) ≤ lam s⁴ − lam t⁴ ≤ (1+4ā)(t−s)` | (S1) `λ_τ = −(¼−a)λ`, `|a| ≤ ā`, `dτ = λ⁻⁴dt`; `continuation` §5.1, gap 6 | (P2′) (`U1_regularity_v44.tex` Prop. (P2′)) + verifier `ā`; also `frameLaw` theorem below (derivative form ⇒ this) |
| (iv) `centre` | `∀ s t ∈ D, s ≤ t → ‖p t − p s‖ ≤ Cp (lam s − lam t)` | (S1) `|p_τ| ≤ C b̄ λ`; Thm 9(a); `continuation` §5.2 | (P2′) + verifier `b̄`; `frameLaw` theorem below (`‖p′‖ ≤ C_b λ⁻³` ⇒ this with `Cp = C_b/(¼−ā)`) |
| `axis` | `∀ t ∈ D, (p t).im = 0` | "p(t) on the symmetry axis" (Notation of author_items; (S4.2)) | frame convention + `cdf_symmetric` |
| (ii) `energy` | `∀ δ > 0, ∃ K, ∀ t ∈ D, δ ≤ lam t → bendingEnergy (c t) ≤ K` | proof of Prop. `C:prop:global` (i), (ii): `∫κ² ≤ λ⁻¹(tip) + C′² L(t₁)` | BS members B1, D1, B2′, B3U(b), Z1, B4 (M3), length decrease |
| (iii) `tip` | `∀ t ∈ D, ∃ a b, a ≤ b ∧ ∫_a^b ‖c t′‖ ≤ ℓ·lam t ∧ Θ ≤ |∫_a^b curv (c t)·‖c t′‖| ∧ ∀ θ ∈ [a,b], ‖c t θ − p t‖ ≤ ρtip·lam t` | Thm 9(b): arc `|x| ≤ X₀` has length ≤ 20.53λ, turning ≥ 6.782, lies in the disc of radius 13.2λ about p(t) | GS (`GS_boot_v4c.json`: sup|ku| ≤ 5.3903e-4, sup|u′| ≤ 0.040936) + S1 turning ≥ 3.4321 (`prof_tight.txt`) + reparametrization invariance of ∫κ ds (M3 chart layer) |
| (v) `far` | `∀ t ∈ D, ∀ θ, R·lam t ≤ ‖c t θ − p t‖ → |curv (c t) θ| ≤ Cfar/‖c t θ − p t‖ + Kfar` | Thm 9 (c), (d) with inputs (S4), (S5); `continuation` §3 table and §5.2 | B3U(b) (|f| ≤ 0.15, |yf_y| ≤ 0.52 ⇒ κ_Γ ≤ C/y), Z1, B4 (|κ| ≤ 0.3/(50λ₁)), and "distance ≥ Rλ ⇒ not on the tip arc, y ≥ |Γ|/2.3" (M3) |

## 3. Conclusions: `structure EndgameConclusion (… T pstar)`

```
T_eq          : Tmax = ENNReal.ofReal T
t₁_lt_T       : t₁ < T
T_le          : T − t₁ ≤ lam t₁ ^ 4 / (1 − 4ā)                                   -- Main Thm (i)
scale_bounds  : ∀ t ∈ Ico t₁ T, lam t^4/(1+4ā) ≤ T − t ∧ T − t ≤ lam t^4/(1−4ā)    -- Main Thm (iii), (S1)
lam_tendsto   : Tendsto lam (𝓝[<] T) (𝓝 0)                                       -- (W5) λ → 0
not_extendable: ∀ T' Ψ, 0 < T' → IsFlow E1 Jc T' Ψ → Ψ 0 = Φ 0 → T' < T          -- T is the maximal time
pstar_axis    : pstar.im = 0                                                      -- Main Thm (ii)
centre_bound  : ∀ t ∈ Ico t₁ T, ‖p t − pstar‖ ≤ Cp · lam t                        -- Thm 9(a)
centre_tendsto: Tendsto p (𝓝[<] T) (𝓝 pstar)                                     -- Main Thm (iii)
rate          : ∀ t ∈ Ico t₁ T, ∃ θ, ‖c t θ − pstar‖ ≤ (ρtip + Cp)·lam t ∧
                  Θ/(ℓ·(1+4ā)^(1/4)) · (T − t)^(−1/4) ≤ |curv (c t) θ|             -- Thm 9(b), Main Thm (ii)
tip_energy    : ∀ t ∈ Ico t₁ T, ∃ a ≤ b, Θ²/(ℓ·lam t) ≤ ∫_a^b κ² ds  (arc in the disc above) -- Thm 9(b)
bdd_off       : ∀ r₀ > 0, ∃ C, ∀ t ∈ Ico t₁ T, ∀ θ, r₀ ≤ ‖c t θ − pstar‖ → |curv (c t) θ| ≤ C  -- Thm 9(d)
unbdd_near    : ∀ r₀ > 0, ∀ K, ∃ t₀ < T, ∀ t ∈ Ico t₀ T, ∃ θ, ‖c t θ − pstar‖ < r₀ ∧ K < |curv (c t) θ|  -- Thm 9(d)
```

Main theorems:

```lean
theorem endgame (hΦ : IsMaximalCDF Tmax Φ) (h : Trapped Tmax Φ t₁ lam p k) :
    ∃ T pstar, EndgameConclusion Tmax Φ t₁ lam p k T pstar

/-- Frame law in derivative form (physical time): λ′ = −(¼ − a) λ⁻³, |a| ≤ ā, ‖p′‖ ≤ C_b λ⁻³
(the paper's λ_τ = −(¼−a)λ, |p_τ| ≤ C b̄ λ with dτ = λ⁻⁴ dt) gives fields (i), (iv) with Cp = C_b/(¼ − ā). -/
theorem FrameLaw.scale / FrameLaw.centre

/-- From an immersed initial curve: the maximal flow exists (T1), and if it is trapped it blows up as above. -/
theorem endgame_of_immersion (hF₀ : IsLagImmersion E1 Jc F₀) :
    ∃ Tmax Φ, Φ 0 = F₀ ∧ IsMaximalCDF Tmax Φ ∧
      ∀ t₁ lam p k, Trapped Tmax Φ t₁ lam p k → ∃ T pstar, EndgameConclusion …

/-- The paper's numbers (kernel-checked by norm_num): with ā ≤ 2.15e-7, Θ = 6.782, ℓ = 20.53,
the rate constant is ≥ 0.33 and Θ²/ℓ ≥ 2.24; with λ₁ ≤ 6.75e-5 also T − t₁ ≤ 2.1e-17. -/
theorem hairclip_constants …
```

## 4. Not in M1 (by design)

Thm 9 (c) for m ≥ 1 and (e), Main Thm (v) (need (P3′): M4); Main Thm (iv) (bootstrap: M3+); (vi) (step 4).
Thm 9(c) (m = 0) is not stated in the arclength-from-the-tip variable; its use, (d), follows from (v) directly.
