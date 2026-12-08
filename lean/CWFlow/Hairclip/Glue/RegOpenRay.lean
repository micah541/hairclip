import CWFlow.Hairclip.Glue.RegClosedRay
import CWFlow.Hairclip.U1P.Graph2

/-!
# The bootstrap field `reg_open`: the ray-chart tube (A8), (GS) openness (A6), slope assembly (A7b)

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.RegOpenRay` succeeds; all axiom guards pass;
PROGRESS_LOG §35). `reg_open_statement` itself is NOT concluded (open: A5, A7a, A7c, A8-link, A9, A10).

`SCOPE_REG_CONT_SLOPE.md` §1 (Block A, rows A5–A10); `PROGRESS_LOG.md` §33, §34 ("what `reg_open` additionally
needs").

`reg_open_statement` (`Glue/BootstrapInst.lean`) asks, for `σ ≥ τ₁` below `τmod` with `BS σ`, for `δ > 0` with
`MemReg` on `[σ, σ + δ]`. For `B = bsCanon …` and `τ > σ ≥ τ₁` (so `τ ≠ τ₁`), `memReg_bsCanon_of_wit` reduces
`MemReg τ` to a `RegWit` at `(B.P τ, B.Ymax τ)` plus the chart-free `OMembersAt` at `t(τ)`. The layers:

* **A5** GS-2 (`GSWith … 5.40e-4 0.0410` from `MemB1c ∧ MemB1b ∧ MemGS`) — OPEN, NEEDS-CERT (`GS_boot_v4c.json`).
* **A6** (GS) on `[σ, σ+δ]` from a strict gap at `σ` — PROVED here (`gs_open_path`, `gsOpen_bsOfMod`), via the
  existing `U1P.gsGap_open_holds`. Its gap premise is exactly the conclusion of A5 (any `c₁ < ½`, `c₂ < 1`).
* **A7** strict slope `|f(σ)| ≤ κ < ½` on `[14, Ymax(σ)]` — the assembly from its three parts is PROVED here
  (`slope_strict_of_parts`): A7b (`[28, 60]` from B2′ `f0`, zones I/II from B3U(b)) is read off the members; A7a
  (`[14, 28]`, tip→ray conversion, P-e) and A7c (zone III, B4 + (H5) axis angles, P-f) are OPEN and enter as
  premises that are exactly their conclusions.
* **A8** the ray-chart tube — PROVED here (`ray_tube`, `ray_tube_frame`, `rayTube_bsOfMod`): from a ray chart at `σ`
  with strict slope `≤ κ < ½` (the conclusion of A7) and continuity of the frame path to the right of `σ`, every
  `τ ∈ [σ, σ+δ]` has a ray chart of `Γ_{P(τ)}` on `[14, Ymax(τ)]` with `|f| ≤ ½`, with parameter uniformly close to
  the chart at `σ`. **The moving top.** `Ymax(τ)` may exceed `Ymax(σ)`. No far-field information is used to extend
  the chart: for `y ∈ (Ymax σ, Ymax τ]` the window of the IFT root is centred at the old top point `ϑ_σ(Ymax σ)`
  (`ray_near`, roles of the curves swapped); since `|Ymax τ − Ymax σ| ≤ ε` and `|rayY(c′)| ≥ c₀/3` there, the root
  exists, and its slope is within `O(ε + ω(ε))` of `f_σ(Ymax σ)`, hence `≤ ½` by strictness.
  Not covered: the `link` of the new chart to the (GS) chart at `τ` (see PROGRESS_LOG §35, "A8-link").
* **A9** uniform arc extension (`OMembersAt` beyond `t(σ)`) — OPEN, not started.
* **A10** assembly — OPEN (needs A5, A7a, A7c, A8-link, A9).

## Standing premises of the field-level theorems (all global; none asserts a chart or `MemReg` at `τ > σ`)
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow facts (G6a; `flowIend_of_maxCDF` / `flowIend_of_gamma0`);
* `hτm : ↑τ₁ < τm`, `hsol` — the solution clause of `U1P.modulation_bc` on `[τ₁, τm)` (G4/G5), identical to
  `regClosed_bsCanon`, `contLeft_field_bsOfMod`;
* `hBS : Step3.BS … σ` — the premise of `reg_open_statement` itself;
* layer premises: `hgap` (= conclusion of A5), `hstrict` (= conclusion of A7), `hA7a`, `hA7c` (= conclusions of
  A7a, A7c).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift

/-! ### Generic facts -/

section generic

theorem abs_rayH_le (S : Shrinker) (z : ℂ) : |S.rayH z| ≤ ‖z‖ := by
  have := Complex.abs_im_le_norm (conj S.rayDir * z)
  simpa [Shrinker.rayH, norm_mul, Complex.norm_conj, S.norm_rayDir] using this

theorem rayH_sub' (S : Shrinker) (z w : ℂ) : S.rayH (z - w) = S.rayH z - S.rayH w := by
  rw [← rayHL_apply, ← rayHL_apply, ← rayHL_apply, map_sub]

/-- **The strict gap absorbs a perturbation of the tangent** (real arithmetic): if `|H₀| ≤ κ|A₀|`, `|A₀| ≥ 2c₀/3`,
`κ < ½`, and the tangent moves by `e ≤ (½ − κ)c₀/9` (so `|H| ≤ |H₀| + e`, `|A₀| ≤ |A| + e`), then `|H| ≤ ½|A|`. -/
theorem gap_absorb {A A0 Hv H0 e κ c0 : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1 / 2) (hc0 : 0 < c0)
    (heb : e ≤ 2 * ((1 / 2 - κ) * c0 / 18)) (q1 : Hv ≤ H0 + e) (q2 : A0 ≤ A + e) (hH0 : H0 ≤ κ * A0)
    (hA0 : 2 * c0 / 3 ≤ A0) : Hv ≤ 1 / 2 * A := by
  have hκc : 0 ≤ κ * c0 := mul_nonneg hκ0 hc0.le
  have he18 : e ≤ c0 / 18 := by linarith
  have q4 : c0 / 6 ≤ A := by linarith
  have hgp : 0 ≤ 1 / 2 - κ := by linarith
  rcases le_or_gt e 0 with he | he
  · have k1 : κ * A0 ≤ κ * (A + e) := mul_le_mul_of_nonneg_left q2 hκ0
    have k0 : κ * A ≤ 1 / 2 * A := mul_le_mul_of_nonneg_right hκ.le (by linarith)
    have k5 : 0 ≤ κ * (-e) := mul_nonneg hκ0 (by linarith)
    linarith
  · have k1 : κ * A0 ≤ κ * (A + e) := mul_le_mul_of_nonneg_left q2 hκ0
    have k2 : κ * e ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right hκ.le he.le
    have k3 : 3 / 2 * e ≤ (1 / 2 - κ) * (c0 / 6) := by linarith
    have k4 : (1 / 2 - κ) * (c0 / 6) ≤ (1 / 2 - κ) * A := mul_le_mul_of_nonneg_left q4 hgp
    linarith

/-- A right window from continuity within `[τ₁, ρ]` at `σ ∈ [τ₁, ρ)`. -/
theorem right_window {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {τ₁ σ ρ : ℝ} (hσ : τ₁ ≤ σ) (hσρ : σ < ρ)
    (hf : ContinuousWithinAt f (Icc τ₁ ρ) σ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), dist (f τ) (f σ) < r := by
  obtain ⟨δ0, hδ0, H⟩ := Metric.continuousWithinAt_iff.1 hf r hr
  refine ⟨min (δ0 / 2) ((ρ - σ) / 2), lt_min (by linarith) (by linarith), fun τ hτ => H ?_ ?_⟩
  · have := min_le_right (δ0 / 2) ((ρ - σ) / 2)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · have := min_le_left (δ0 / 2) ((ρ - σ) / 2)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]
    linarith [hτ.2]

end generic

/-! ### A8: the ray-chart tube for one curve -/

section tube

/-- **The ray-chart tube (layer A8, one curve).** `c` is a `C^∞`, `2π`-periodic regular curve with a ray chart
`(h₀, ϑ₀)` on `[14, Y₀]` whose slope satisfies the **strict** bound `|f₀| ≤ κ < ½`. For every `η > 0` there is
`ε > 0` such that every `C^∞` curve `cₙ` that is `ε`-close to `c` in `C¹`, and every top `Yₙ` with `|Yₙ − Y₀| ≤ ε`
(possibly `Yₙ > Y₀`), carry a ray chart `(h, ϑ)` of `cₙ` on `[14, Yₙ]` with `|f| ≤ ½` and
`|ϑ(y) − ϑ₀(min(y, Y₀))| ≤ η`.
Route: `ray_near` with the roles of the curves swapped (the window root of `rayY ∘ cₙ = y` near `ϑ₀(min(y, Y₀))`;
past the old top the window sits at `ϑ₀(Y₀)`); the slope `rayH/rayY(cₙ′(ϑ(y)))` is within `O(ε + ω(ε))` of
`f₀(min(y, Y₀))`, and the strict gap `½ − κ` absorbs it.
Premises: hypotheses on the curves only (supplied by the flow and the path in `ray_tube_frame`); `hf` is the
conclusion of layer A7 (strict slope). No hypothesis concerns a ray chart of `cₙ`. -/
theorem ray_tube (S : Shrinker) {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) (hreg : ∀ θ, deriv c θ ≠ 0) {Y0 κ : ℝ}
    (hY0 : yG0 < Y0) (hκ : κ < 1 / 2) {h0 ϑ0 : ℝ → ℝ} (hr : IsRayChart S c yG0 Y0 h0 ϑ0)
    (hf : ∀ y ∈ Icc yG0 Y0, |derivWithin h0 (Icc yG0 Y0) y| ≤ κ) :
    ∀ η > 0, ∃ ε > 0, ∀ (cn : ℝ → ℂ) (Yn : ℝ), ContDiff ℝ ∞ cn →
      (∀ θ, ‖cn θ - c θ‖ ≤ ε ∧ ‖deriv cn θ - deriv c θ‖ ≤ ε) → |Yn - Y0| ≤ ε →
      ∃ h ϑ : ℝ → ℝ, IsRayChart S cn yG0 Yn h ϑ ∧
        (∀ y ∈ Icc yG0 Yn, |derivWithin h (Icc yG0 Yn) y| ≤ 1 / 2) ∧
        ∀ y ∈ Icc yG0 Yn, |ϑ y - ϑ0 (min y Y0)| ≤ η := by
  intro η hη
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hf yG0 ⟨le_rfl, hY0.le⟩)
  have hgp : 0 < 1 / 2 - κ := by linarith
  obtain ⟨c0, hc0, hlow⟩ := exists_lower_bound_deriv hc hper hreg
  have hg : 0 < (1 / 2 - κ) * c0 / 18 := div_pos (mul_pos hgp hc0) (by norm_num)
  obtain ⟨ρA, hρA, hucA⟩ := periodic_uc_deriv hc hper (c0 / 48) (by positivity)
  obtain ⟨ρB, hρB, hucB⟩ := periodic_uc_deriv hc hper ((1 / 2 - κ) * c0 / 18) hg
  have hYg : 0 < (Y0 - yG0) / 2 := by linarith
  set ε : ℝ := min (c0 / 96) (min ((1 / 2 - κ) * c0 / 18) (min (c0 * ρA / 96)
    (min (c0 * ρB / 24) (min (c0 * η / 24) ((Y0 - yG0) / 2))))) with hεdef
  have hεp : 0 < ε := lt_min (by positivity) (lt_min hg (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) hYg))))
  have e1 : ε ≤ c0 / 96 := min_le_left _ _
  have r1 : ε ≤ min ((1 / 2 - κ) * c0 / 18) (min (c0 * ρA / 96)
    (min (c0 * ρB / 24) (min (c0 * η / 24) ((Y0 - yG0) / 2)))) := min_le_right _ _
  have e2 : ε ≤ (1 / 2 - κ) * c0 / 18 := r1.trans (min_le_left _ _)
  have r2 := r1.trans (min_le_right _ _)
  have e3 : ε ≤ c0 * ρA / 96 := r2.trans (min_le_left _ _)
  have r3 := r2.trans (min_le_right _ _)
  have e4 : ε ≤ c0 * ρB / 24 := r3.trans (min_le_left _ _)
  have r4 := r3.trans (min_le_right _ _)
  have e5 : ε ≤ c0 * η / 24 := r4.trans (min_le_left _ _)
  have e6 : ε ≤ (Y0 - yG0) / 2 := r4.trans (min_le_right _ _)
  refine ⟨ε, hεp, fun cn Yn hcn hcl hYY => ?_⟩
  have hcnd : Differentiable ℝ cn := hcn.differentiable (by simp)
  -- the constants of `ray_near` for the target `cₙ`
  have hlow' : ∀ θ, c0 / 2 ≤ ‖deriv cn θ‖ := fun θ => by
    have h1 := hlow θ
    have h2 := (hcl θ).2
    have h3 := norm_sub_norm_le (deriv c θ) (deriv c θ - deriv cn θ)
    rw [sub_sub_cancel, norm_sub_rev] at h3
    linarith
  have hucn : ∀ a b : ℝ, |a - b| ≤ ρA → ‖deriv cn a - deriv cn b‖ ≤ c0 / 2 / 12 := by
    intro a b hab
    have h1 := hucA a b hab
    have h2 := (hcl a).2
    have h3 : ‖deriv c b - deriv cn b‖ ≤ ε := by rw [norm_sub_rev]; exact (hcl b).2
    have e : deriv cn a - deriv cn b =
        (deriv cn a - deriv c a) + (deriv c a - deriv c b) + (deriv c b - deriv cn b) := by abel
    rw [e]
    calc _ ≤ ‖deriv cn a - deriv c a‖ + ‖deriv c a - deriv c b‖ + ‖deriv c b - deriv cn b‖ := norm_add₃_le
      _ ≤ c0 / 2 / 12 := by linarith
  have hε1 : ε ≤ c0 / 2 / 12 := by linarith
  have hε2 : 12 * ε / (c0 / 2) ≤ ρA / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hYn14 : yG0 < Yn := by have := abs_le.1 hYY; linarith
  have hYY' : |Y0 - Yn| ≤ ε := by rw [abs_sub_comm]; exact hYY
  have hcl' : ∀ θ, ‖c θ - cn θ‖ ≤ ε ∧ ‖deriv c θ - deriv cn θ‖ ≤ ε := fun θ => by
    rw [norm_sub_rev, norm_sub_rev (deriv c θ)]; exact hcl θ
  have hf' : ∀ y ∈ Icc yG0 Y0, |derivWithin h0 (Icc yG0 Y0) y| ≤ 1 / 2 := fun y hy => (hf y hy).trans hκ.le
  obtain ⟨h, ϑ, hrn, hcls⟩ := ray_near S hcn (by positivity : (0 : ℝ) < c0 / 2) hlow' hρA hucn hεp hε1 hε2
    hY0 hYn14 hYY' hcd hcl' hr hf'
  have hpar : 12 * ε / (c0 / 2) ≤ min ρB η := by
    have p1 : 12 * ε / (c0 / 2) ≤ ρB := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have p2 : 12 * ε / (c0 / 2) ≤ η := by rw [div_le_iff₀ (by positivity)]; nlinarith
    exact le_min p1 p2
  refine ⟨h, ϑ, hrn, fun y hy => ?_, fun y hy => (hcls y hy).trans (hpar.trans (min_le_right _ _))⟩
  -- the slope of the new chart
  have hy0 : min y Y0 ∈ Icc yG0 Y0 := ⟨le_min hy.1 hY0.le, min_le_right _ _⟩
  obtain ⟨a1, a2, -⟩ := ray_vec S hYn14 (hrn.h_contDiffOn.differentiableOn one_ne_zero)
    (hrn.ϑ_contDiffOn.differentiableOn one_ne_zero) hrn.graph hy (hcnd (ϑ y)).hasDerivAt
  obtain ⟨b1, b2, b3⟩ := ray_vec S hY0 (hr.h_contDiffOn.differentiableOn one_ne_zero)
    (hr.ϑ_contDiffOn.differentiableOn one_ne_zero) hr.graph hy0 (hcd (ϑ0 (min y Y0))).hasDerivAt
  have hf0 := hf _ hy0
  -- old chart: `rayH v₀ = f₀ rayY v₀`, `|rayY v₀| ≥ 2c₀/3`
  have hH0 : S.rayH (deriv c (ϑ0 (min y Y0))) =
      derivWithin h0 (Icc yG0 Y0) (min y Y0) * S.rayY (deriv c (ϑ0 (min y Y0))) := by
    linear_combination (-S.rayH (deriv c (ϑ0 (min y Y0)))) * b1 + (S.rayY (deriv c (ϑ0 (min y Y0)))) * b2
  have hH0' : |S.rayH (deriv c (ϑ0 (min y Y0)))| ≤ κ * |S.rayY (deriv c (ϑ0 (min y Y0)))| := by
    rw [hH0, abs_mul]; exact mul_le_mul_of_nonneg_right hf0 (abs_nonneg _)
  have hA0 : 2 * c0 / 3 ≤ |S.rayY (deriv c (ϑ0 (min y Y0)))| := by
    have h6 : |derivWithin ϑ0 (Icc yG0 Y0) (min y Y0)| * |S.rayY (deriv c (ϑ0 (min y Y0)))| = 1 := by
      rw [← abs_mul, b1, abs_one]
    have hd : |derivWithin ϑ0 (Icc yG0 Y0) (min y Y0)| * c0 ≤ 3 / 2 :=
      (mul_le_mul_of_nonneg_left (hlow _) (abs_nonneg _)).trans (b3.trans (by linarith))
    have : c0 ≤ 3 / 2 * |S.rayY (deriv c (ϑ0 (min y Y0)))| :=
      calc c0 = c0 * (|derivWithin ϑ0 (Icc yG0 Y0) (min y Y0)| * |S.rayY (deriv c (ϑ0 (min y Y0)))|) := by
            rw [h6, mul_one]
        _ = (|derivWithin ϑ0 (Icc yG0 Y0) (min y Y0)| * c0) * |S.rayY (deriv c (ϑ0 (min y Y0)))| := by ring
        _ ≤ 3 / 2 * |S.rayY (deriv c (ϑ0 (min y Y0)))| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    linarith
  -- closeness of the tangents
  have hv : ‖deriv cn (ϑ y) - deriv c (ϑ0 (min y Y0))‖ ≤ 2 * ((1 / 2 - κ) * c0 / 18) := by
    have hθ : |ϑ y - ϑ0 (min y Y0)| ≤ ρB := (hcls y hy).trans (hpar.trans (min_le_left _ _))
    have h1 := hucB _ _ hθ
    have h2 := (hcl (ϑ y)).2
    have e : deriv cn (ϑ y) - deriv c (ϑ0 (min y Y0)) =
        (deriv cn (ϑ y) - deriv c (ϑ y)) + (deriv c (ϑ y) - deriv c (ϑ0 (min y Y0))) := by abel
    rw [e]
    calc _ ≤ ‖deriv cn (ϑ y) - deriv c (ϑ y)‖ + ‖deriv c (ϑ y) - deriv c (ϑ0 (min y Y0))‖ := norm_add_le _ _
      _ ≤ 2 * ((1 / 2 - κ) * c0 / 18) := by linarith
  have hRY : |S.rayY (deriv cn (ϑ y)) - S.rayY (deriv c (ϑ0 (min y Y0)))| ≤ 2 * ((1 / 2 - κ) * c0 / 18) := by
    rw [← rayY_sub']; exact (abs_rayY_le S _).trans hv
  have hRH : |S.rayH (deriv cn (ϑ y)) - S.rayH (deriv c (ϑ0 (min y Y0)))| ≤ 2 * ((1 / 2 - κ) * c0 / 18) := by
    rw [← rayH_sub']; exact (abs_rayH_le S _).trans hv
  -- the strict gap absorbs the perturbation: `|rayH v| ≤ ½ |rayY v|`
  have hHv : |S.rayH (deriv cn (ϑ y))| ≤ 1 / 2 * |S.rayY (deriv cn (ϑ y))| := by
    have q1 : |S.rayH (deriv cn (ϑ y))| ≤ |S.rayH (deriv c (ϑ0 (min y Y0)))| + 2 * ((1 / 2 - κ) * c0 / 18) := by
      have := abs_sub_abs_le_abs_sub (S.rayH (deriv cn (ϑ y))) (S.rayH (deriv c (ϑ0 (min y Y0))))
      linarith
    have q2 : |S.rayY (deriv c (ϑ0 (min y Y0)))| ≤ |S.rayY (deriv cn (ϑ y))| + 2 * ((1 / 2 - κ) * c0 / 18) := by
      have := abs_sub_abs_le_abs_sub (S.rayY (deriv c (ϑ0 (min y Y0)))) (S.rayY (deriv cn (ϑ y)))
      rw [abs_sub_comm] at this
      linarith
    exact gap_absorb hκ0 hκ hc0 le_rfl q1 q2 hH0' hA0
  -- conclusion `|f| ≤ ½`
  have h6 : |derivWithin ϑ (Icc yG0 Yn) y| * |S.rayY (deriv cn (ϑ y))| = 1 := by
    rw [← abs_mul, a1, abs_one]
  rw [← a2, abs_mul]
  calc |derivWithin ϑ (Icc yG0 Yn) y| * |S.rayH (deriv cn (ϑ y))|
      ≤ |derivWithin ϑ (Icc yG0 Yn) y| * (1 / 2 * |S.rayY (deriv cn (ϑ y))|) :=
        mul_le_mul_of_nonneg_left hHv (abs_nonneg _)
    _ = 1 / 2 * (|derivWithin ϑ (Icc yG0 Yn) y| * |S.rayY (deriv cn (ϑ y))|) := by ring
    _ = 1 / 2 := by rw [h6, mul_one]

end tube

/-! ### A8 for frame points -/

section frame

/-- `C¹` closeness of the rescaled curves near a frame point `q* = (t*, λ*, ξ*)` with `t* ∈ I`, `λ* ≠ 0`, and the
smoothness, periodicity and regularity of `Γ_{q*}` (the argument of `U1P.gs_limit_frame` / `ray_limit_frame`, as a
neighbourhood statement). Premise: `hγ` — flow `IsCDF` (G6a). -/
theorem frame_C1_close {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {qs : ℝ × ℝ × ℝ}
    (hI : qs.1 ∈ I) (hl : qs.2.1 ≠ 0) :
    ContDiff ℝ ∞ (fun θ => frameFam γ (qs, θ)) ∧
      (∀ θ, frameFam γ (qs, θ + 2 * Real.pi) = frameFam γ (qs, θ)) ∧
      (∀ θ, deriv (fun θ' => frameFam γ (qs, θ')) θ ≠ 0) ∧
      ∀ ε > 0, ∀ᶠ q in 𝓝 qs, ContDiff ℝ ∞ (fun θ => frameFam γ (q, θ)) ∧
        ∀ θ, ‖frameFam γ (q, θ) - frameFam γ (qs, θ)‖ ≤ ε ∧
          ‖deriv (fun θ' => frameFam γ (q, θ')) θ - deriv (fun θ' => frameFam γ (qs, θ')) θ‖ ≤ ε := by
  obtain ⟨hDo, hDs⟩ := frameFam_smooth hγ
  set D' : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ I ∧ p.2.1 ≠ 0} with hD'
  have hD'o : IsOpen D' :=
    (hγ.isOpen.preimage continuous_fst).inter (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)
  have hsl : ∀ p ∈ D', ContDiff ℝ ∞ (fun θ => frameFam γ (p, θ)) := fun p hp =>
    contDiffOn_univ.1 (hDs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun θ _ => (show (p, θ) ∈ frameDom I
      from hp))
  have hqs : qs ∈ D' := ⟨hI, hl⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD'o qs hqs
  have hcb : closedBall qs (r / 2) ⊆ D' := (closedBall_subset_ball (half_lt_self hr)).trans hrD
  set K : Set ((ℝ × ℝ × ℝ) × ℝ) := closedBall qs (r / 2) ×ˢ Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKD : K ⊆ frameDom I := fun p hp => hcb hp.1
  have huc1 := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous (hDs.continuousOn.mono hKD))
  have huc2 := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous
    ((continuousOn_pzF hDo hDs).mono hKD))
  have hder : ∀ p ∈ D', ∀ θ, deriv (fun θ' => frameFam γ (p, θ')) θ = pzF (frameFam γ) (p, θ) := fun p hp θ =>
    (frameFam_slice_hasDerivAt hγ hp θ).deriv
  refine ⟨hsl qs hqs, frameFam_periodic hγ qs, fun θ => ?_, fun ε hε => ?_⟩
  · have h1 : HasDerivAt (fun θ' => γ (qs.1, θ')) (deriv (fun θ' => γ (qs.1, θ')) θ) θ :=
      (((hγ.smooth.contDiffAt (hγ.isOpen.prod isOpen_univ |>.mem_nhds ⟨hI, mem_univ _⟩)).comp θ
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun θ' => frameFam γ (qs, θ')) (deriv (fun θ' => γ (qs.1, θ')) θ / (qs.2.1 : ℂ)) θ := by
      have := (h1.sub_const (qs.2.2 : ℂ)).div_const (qs.2.1 : ℂ)
      simpa [frameFam] using this
    rw [h2.deriv]
    exact div_ne_zero (hγ.reg qs.1 hI θ) (by exact_mod_cast hl)
  · obtain ⟨η1, hη1, h1⟩ := huc1 ε hε
    obtain ⟨η2, hη2, h2⟩ := huc2 ε hε
    have hball : ball qs (min (r / 2) (min η1 η2)) ∈ 𝓝 qs := ball_mem_nhds _ (lt_min (by linarith) (lt_min hη1 hη2))
    filter_upwards [hball] with q hn
    have hn' : dist q qs < min (r / 2) (min η1 η2) := hn
    have hqn : q ∈ closedBall qs (r / 2) := (le_of_lt (lt_of_lt_of_le hn' (min_le_left _ _)))
    have hqD := hcb hqn
    have hmemK : ∀ p ∈ closedBall qs (r / 2), ∀ θ ∈ Icc 0 (2 * Real.pi), (p, θ) ∈ K := fun p hp θ hθ => ⟨hp, hθ⟩
    have hqsK : qs ∈ closedBall qs (r / 2) := mem_closedBall_self (by linarith)
    have hdist : ∀ θ, dist ((q, θ) : (ℝ × ℝ × ℝ) × ℝ) (qs, θ) = dist q qs := fun θ => by
      simp [Prod.dist_eq]
    refine ⟨hsl _ hqD, fun θ => ?_⟩
    have hp1 : Function.Periodic (fun θ => ‖frameFam γ (q, θ) - frameFam γ (qs, θ)‖) (2 * Real.pi) := fun θ => by
      simp only [frameFam_periodic hγ]
    have hp2 : Function.Periodic (fun θ => ‖deriv (fun θ' => frameFam γ (q, θ')) θ -
        deriv (fun θ' => frameFam γ (qs, θ')) θ‖) (2 * Real.pi) := fun θ => by
      simp only [deriv_frameFam_periodic hγ]
    obtain ⟨y1, hy1, e1⟩ := hp1.exists_mem_Ico₀ (by positivity) θ
    obtain ⟨y2, hy2, e2⟩ := hp2.exists_mem_Ico₀ (by positivity) θ
    refine ⟨?_, ?_⟩
    · rw [show ‖frameFam γ (q, θ) - frameFam γ (qs, θ)‖ = ‖frameFam γ (q, y1) - frameFam γ (qs, y1)‖ from e1]
      have := h1 _ (hmemK _ hqn y1 (Ico_subset_Icc_self hy1)) _ (hmemK _ hqsK y1 (Ico_subset_Icc_self hy1))
        (by rw [hdist]; exact lt_of_lt_of_le hn' ((min_le_right _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm] at this; exact this.le
    · rw [show ‖deriv (fun θ' => frameFam γ (q, θ')) θ - deriv (fun θ' => frameFam γ (qs, θ')) θ‖ =
        ‖deriv (fun θ' => frameFam γ (q, θ')) y2 - deriv (fun θ' => frameFam γ (qs, θ')) y2‖ from e2,
        hder _ hqD, hder _ hqs]
      have := h2 _ (hmemK _ hqn y2 (Ico_subset_Icc_self hy2)) _ (hmemK _ hqsK y2 (Ico_subset_Icc_self hy2))
        (by rw [hdist]; exact lt_of_lt_of_le hn' ((min_le_right _ _).trans (min_le_right _ _)))
      rw [dist_eq_norm] at this; exact this.le

/-- **The ray-chart tube at a frame point (layer A8, frame form).** If `Γ_{q*}` (`t* ∈ I`, `λ* ≠ 0`) has a ray chart
on `[14, Y₀]` with strict slope `≤ κ < ½`, then for every `η > 0` there is `ε > 0` such that for all `q` near `q*`
and all tops `Yₙ` with `|Yₙ − Y₀| ≤ ε`, `Γ_q` has a ray chart on `[14, Yₙ]` with `|f| ≤ ½` and parameter within `η`
of `ϑ₀(min(y, Y₀))`. Premises: `hγ` — flow (G6a); `hf` — conclusion of A7 (strict slope). -/
theorem ray_tube_frame (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {qs : ℝ × ℝ × ℝ}
    (hI : qs.1 ∈ I) (hl : qs.2.1 ≠ 0) {Y0 κ : ℝ} (hY0 : yG0 < Y0) (hκ : κ < 1 / 2) {h0 ϑ0 : ℝ → ℝ}
    (hr : IsRayChart S (fun θ => frameFam γ (qs, θ)) yG0 Y0 h0 ϑ0)
    (hf : ∀ y ∈ Icc yG0 Y0, |derivWithin h0 (Icc yG0 Y0) y| ≤ κ) :
    ∀ η > 0, ∃ ε > 0, ∀ᶠ q in 𝓝 qs, ∀ Yn : ℝ, |Yn - Y0| ≤ ε →
      ∃ h ϑ : ℝ → ℝ, IsRayChart S (fun θ => frameFam γ (q, θ)) yG0 Yn h ϑ ∧
        (∀ y ∈ Icc yG0 Yn, |derivWithin h (Icc yG0 Yn) y| ≤ 1 / 2) ∧
        ∀ y ∈ Icc yG0 Yn, |ϑ y - ϑ0 (min y Y0)| ≤ η := by
  obtain ⟨hcs, hper, hreg, hclose⟩ := frame_C1_close hγ hI hl
  intro η hη
  obtain ⟨ε, hε, H⟩ := ray_tube S hcs hper hreg hY0 hκ hr hf η hη
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hclose ε hε] with q hq
  exact fun Yn hYn => H _ Yn hq.1 hq.2 hYn

/-- **(GS) with a gap persists along a right-continuous frame path (layer A6, generic).** If
`τ ↦ (t, λ, ξ)(Q τ)` is continuous at `σ` within `[τ₁, ρ]` (`τ₁ ≤ σ < ρ`), `t(Q σ) ∈ I`, `λ(Q σ) > 0`, and (GS)
holds at `Q σ` with a strict gap `c₁ < ½`, `c₂ < 1`, then (GS) holds at `Q τ` for all `τ ∈ [σ, σ + δ]`.
Premises: `hγ`, `hsym` — flow (G6a); `hQ`, `hI`, `hl` — path; `hgap` — the conclusion of A5 (GS-2). Proof:
`U1P.gsGap_open_holds`. -/
theorem gs_open_path (S : Shrinker) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} (hγ : IsCDF I γ)
    (hsym : SymAbout I γ θtip) {Q : ℝ → FramePt} {τ₁ σ ρ : ℝ} (hσ : τ₁ ≤ σ) (hσρ : σ < ρ)
    (hQ : ContinuousWithinAt (fun τ => ((Q τ).t, (Q τ).lam, (Q τ).xi)) (Icc τ₁ ρ) σ)
    (hI : (Q σ).t ∈ I) (hl : 0 < (Q σ).lam) {c₁ c₂ : ℝ} (hc₁ : c₁ < 1 / 2) (hc₂ : c₂ < 1)
    (hgap : GSWith S ((Q σ).curve γ) θtip XS c₁ c₂) :
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), GS S ((Q τ).curve γ) θtip := by
  have hev := gsGap_open_holds S I γ θtip hγ hsym c₁ c₂ hc₁ hc₂ ((Q σ).t, (Q σ).lam, (Q σ).xi) hI hl hgap
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, H⟩ := right_window hσ hσρ hQ hr
  exact ⟨δ, hδ, fun τ hτ => hball (H τ hτ)⟩

end frame

/-! ### A7: assembly of the strict slope bound from its parts -/

section slope

/-- **Strict slope at `σ` from its parts (layer A7 assembly; A7b proved).** With the members at `σ`:
`[28, 60]` from B2′ (`|f| ≤ 0.11`) and zones I/II (`y ≥ 56`, `λy < r_χλ₁`) from B3U(b) (`|f| ≤ 0.15`) — this is
A7b; `[14, 28]` from `hA7a` and zone III (`λy ≥ r_χλ₁`) from `hA7c`. Every `y ∈ [14, Ymax]` lies in one of the four
pieces. Premises: `hM` — `Step3.Mem` at `σ` (from `BS σ`); `hA7a` — the conclusion of A7a (`slope_strict_ramp`,
OPEN, tip→ray conversion, shared with `SAHypT.box_ramp`); `hA7c` — the conclusion of A7c
(`slope_strict_zoneIII`, OPEN, B4 + (H5) axis angles). -/
theorem slope_strict_of_parts {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ : ℝ} (hM : Step3.Mem S D γ θ₀ B K σ) {κa κc : ℝ}
    (hA7a : ∀ y ∈ Icc yG0 28, |B.f σ y| ≤ κa)
    (hA7c : ∀ y ∈ Icc yG0 (B.Ymax σ), rChi * B.lam1 ≤ B.lam σ * y → |B.f σ y| ≤ κc) :
    ∀ y ∈ Icc yG0 (B.Ymax σ), |B.f σ y| ≤ max κa (max 0.15 κc) := by
  intro y hy
  have hB2 : MemB2 D B K σ := hM.2.1.2.2.1
  have hB3 : MemB3Ubc B σ := hM.2.1.2.2.2.1
  rcases le_or_gt y 28 with h28 | h28
  · exact (hA7a y ⟨hy.1, h28⟩).trans (le_max_left _ _)
  rcases le_or_gt y 60 with h60 | h60
  · exact (hB2.f0 y ⟨h28.le, h60⟩).trans
      ((by norm_num : (0.11 : ℝ) ≤ 0.15).trans ((le_max_left _ _).trans (le_max_right _ _)))
  rcases lt_or_ge (B.lam σ * y) (rChi * B.lam1) with hz | hz
  · exact (hB3 y (by linarith) hz).1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hA7c y hy hz).trans ((le_max_right _ _).trans (le_max_right _ _))

end slope

/-! ### Field level for modulation-built data -/

section field

open M1

/-- **Layers A8 and A6 along the modulation path.** For `B = bsOfMod …` (hence `bsCanon`), `σ ≥ τ₁` below `τmod`
with `BS σ`:
* (A8) given the strict slope `|f(σ)| ≤ κ < ½` on `[14, Ymax(σ)]` (`hstrict`, the conclusion of A7), for every
  `η > 0` there is `δ > 0` such that every `τ ∈ [σ, σ + δ]` has a ray chart `(h′, ϑ′)` of `Γ_{P(τ)}` on
  `[14, Ymax(τ)]` with `|f| ≤ ½` and `|ϑ′(y) − ϑ_σ(min(y, Ymax σ))| ≤ η`;
Premises: `hγ` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution clause (G4/G5); `hBS` — the premise of
`reg_open_statement` (used: `MemG` at `σ` for the chart, `MemF2` on `[τ₁, σ]` for `Ymax(σ) ≥ 700`); `hstrict` —
conclusion of A7 (`slope_strict_of_parts` from A7a, A7c and the members). -/
theorem rayTube_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K σ)
    {κ : ℝ} (hκ : κ < 1 / 2)
    (hstrict : ∀ y ∈ Icc yG0 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax σ),
      |(bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).f σ y| ≤ κ) :
    ∀ η > 0, ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), ∃ h' ϑ' : ℝ → ℝ,
      IsRayChart S (((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).curve γ) yG0
        ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax τ) h' ϑ' ∧
      (∀ y ∈ Icc yG0 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax τ),
        |slopeOf ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax τ) h' y| ≤ 1 / 2) ∧
      ∀ y ∈ Icc yG0 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax τ),
        |ϑ' y - (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).ϑ
          (σ, min y ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax σ))| ≤ η := by
  intro η hη
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  -- a window `[τ₁, ρ]` past `σ`
  have hσ' : (σ : EReal) < τm := (coe_lt_toWithTop_iff hτm σ).1 hστ
  obtain ⟨ρ, hσρ, hρτ⟩ := EReal.lt_iff_exists_real_btwn.1 hσ'
  have hσρ' : σ < ρ := EReal.coe_lt_coe_iff.1 hσρ
  have hρ' : (ρ : WithTop ℝ) < toWithTop τm := (coe_lt_toWithTop_iff hτm ρ).2 hρτ
  have hw := hsol_window hτm hsol hρ'
  have hBP : ∀ τ ∈ Icc τ₁ ρ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have hσI : σ ∈ Icc τ₁ ρ := ⟨hσ, hσρ'.le⟩
  have hO' := (hw σ hσI).1
  have hPc : ContinuousOn P (Icc τ₁ ρ) := path_continuousOn_of_sol fun τ hτ => (hw τ hτ).2
  have h3 : ContinuousOn (fun τ => ((P τ).1, (P τ).2.1, (P τ).2.2.1)) (Icc τ₁ ρ) :=
    (continuous_fst.comp_continuousOn hPc).prodMk
      (((continuous_fst.comp continuous_snd).comp_continuousOn hPc).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hPc))
  have hg : ContinuousOn (fun τ => ((B.P τ).t, (B.P τ).lam, (B.P τ).xi)) (Icc τ₁ ρ) := by
    refine h3.congr fun τ hτ => ?_
    simp only [hBP τ hτ, toFP]
  have hlc : ContinuousOn (fun τ => (P τ).2.1) (Icc τ₁ ρ) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hPc
  have hBlam : ∀ τ ∈ Icc τ₁ ρ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hBP τ hτ]; rfl
  have hYc : ContinuousOn B.Ymax (Icc τ₁ ρ) :=
    ymax_continuousOn hlc (fun τ hτ => (hw τ hτ).1.1.2.1) hBlam
  -- `Ymax(σ) ≥ 700` (from (F2) on `[τ₁, σ]`: `a ≤ ¼`, so `λ ≤ λ₁`)
  have hY700 : 700 ≤ B.Ymax σ := by
    have hsub' : Icc τ₁ σ ⊆ Icc τ₁ ρ := Icc_subset_Icc_right hσρ'.le
    have hd : ∀ τ ∈ Icc τ₁ σ, HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ := by
      intro τ hτ
      have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
        (hw τ (hsub' hτ)).2.mono fun z hz => hz.1
      have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
      exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hpos : ∀ τ ∈ Icc τ₁ σ, 0 < (P τ).2.1 := fun τ hτ => (hw τ (hsub' hτ)).1.1.2.1
    have hA : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := by
      intro τ hτ
      have hF2 : MemF2 B τ := (hBS τ hτ).2.1.2.1
      have := a_le_quarter_of_F2 hF2
      change AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 ≤ 1 / 4 at this
      rwa [extPath_of_le hτ.1] at this
    have hl := lam_le_of_path hd hpos hA σ ⟨hσ, le_rfl⟩
    have hτ1 : τ₁ ∈ Icc τ₁ ρ := ⟨le_rfl, hσ.trans hσρ'.le⟩
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam σ hσI]; exact hpos σ ⟨hσ, le_rfl⟩
    · show B.lam σ ≤ B.lam τ₁
      rw [hBlam σ hσI, hBlam τ₁ hτ1]; exact hl
  have hY0 : yG0 < B.Ymax σ := by unfold yG0; linarith
  -- the chart at `σ` (member G) and the tube
  have hMσ := hBS σ ⟨hσ, le_rfl⟩
  have hrσ : IsRayChart S (fun θ' => frameFam γ (((B.P σ).t, (B.P σ).lam, (B.P σ).xi), θ')) yG0 (B.Ymax σ)
      (fun y => B.h (σ, y)) (fun y => B.ϑ (σ, y)) := hMσ.1.2.1.ray
  have hIσ : ((B.P σ).t, (B.P σ).lam, (B.P σ).xi).1 ∈ I := by
    show (B.P σ).t ∈ I; rw [hBP σ hσI]; exact hO'.1.1
  have hlσ : ((B.P σ).t, (B.P σ).lam, (B.P σ).xi).2.1 ≠ 0 := by
    show (B.P σ).lam ≠ 0; rw [hBP σ hσI]; exact hO'.1.2.1.ne'
  obtain ⟨ε, hε, hev⟩ := ray_tube_frame S hγ hIσ hlσ hY0 hκ hrσ hstrict η hη
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ1, hδ1, H1⟩ := right_window hσ hσρ' (hg σ hσI) hr
  obtain ⟨δ2, hδ2, H2⟩ := right_window hσ hσρ' (hYc σ hσI) hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun τ hτ => ?_⟩
  have hτ1 : τ ∈ Icc σ (σ + δ1) := ⟨hτ.1, hτ.2.trans (by linarith [min_le_left δ1 δ2])⟩
  have hτ2 : τ ∈ Icc σ (σ + δ2) := ⟨hτ.1, hτ.2.trans (by linarith [min_le_right δ1 δ2])⟩
  have hq : dist ((B.P τ).t, (B.P τ).lam, (B.P τ).xi) ((B.P σ).t, (B.P σ).lam, (B.P σ).xi) < r := H1 τ hτ1
  have hYY : |B.Ymax τ - B.Ymax σ| ≤ ε := by
    have := H2 τ hτ2; rw [Real.dist_eq] at this; exact this.le
  exact hball hq (B.Ymax τ) hYY

/-- **Layer A6 along the modulation path.** For `B = bsOfMod …` (hence `bsCanon`), `σ ≥ τ₁` below `τmod`: if (GS)
holds at `P(σ)` with a strict gap (`hgap`, the conclusion of A5 = GS-2 `gs2_of_members`, OPEN, NEEDS-CERT
`GS_boot_v4c.json`), then (GS) holds at `P(τ)` for all `τ ∈ [σ, σ + δ]`.
Premises: `hγ`, `hsym` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution clause (G4/G5); `hgap` — A5. -/
theorem gsOpen_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ)
    (ϑ₁ : ℝ → ℝ) (θend : ℝ) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm) {c₁ c₂ : ℝ} (hc₁ : c₁ < 1 / 2)
    (hc₂ : c₂ < 1)
    (hgap : GSWith S (((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).curve γ) θtip XS c₁ c₂) :
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ),
      GS S (((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ).curve γ) θtip := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hσ' : (σ : EReal) < τm := (coe_lt_toWithTop_iff hτm σ).1 hστ
  obtain ⟨ρ, hσρ, hρτ⟩ := EReal.lt_iff_exists_real_btwn.1 hσ'
  have hσρ' : σ < ρ := EReal.coe_lt_coe_iff.1 hσρ
  have hρ' : (ρ : WithTop ℝ) < toWithTop τm := (coe_lt_toWithTop_iff hτm ρ).2 hρτ
  have hw := hsol_window hτm hsol hρ'
  have hBP : ∀ τ ∈ Icc τ₁ ρ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have hσI : σ ∈ Icc τ₁ ρ := ⟨hσ, hσρ'.le⟩
  have hO' := (hw σ hσI).1
  have hPc : ContinuousOn P (Icc τ₁ ρ) := path_continuousOn_of_sol fun τ hτ => (hw τ hτ).2
  have h3 : ContinuousOn (fun τ => ((P τ).1, (P τ).2.1, (P τ).2.2.1)) (Icc τ₁ ρ) :=
    (continuous_fst.comp_continuousOn hPc).prodMk
      (((continuous_fst.comp continuous_snd).comp_continuousOn hPc).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hPc))
  have hg : ContinuousOn (fun τ => ((B.P τ).t, (B.P τ).lam, (B.P τ).xi)) (Icc τ₁ ρ) := by
    refine h3.congr fun τ hτ => ?_
    simp only [hBP τ hτ, toFP]
  refine gs_open_path S hγ hsym (Q := B.P) hσ hσρ' (hg σ hσI) ?_ ?_ hc₁ hc₂ hgap
  · rw [hBP σ hσI]; exact hO'.1.1
  · rw [hBP σ hσI]; exact hO'.1.2.1

end field

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.ray_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_tube

/-- info: 'CWFlow.Hairclip.Glue.ray_tube_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ray_tube_frame

/-- info: 'CWFlow.Hairclip.Glue.gs_open_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gs_open_path

/-- info: 'CWFlow.Hairclip.Glue.slope_strict_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slope_strict_of_parts

/-- info: 'CWFlow.Hairclip.Glue.rayTube_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rayTube_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.gsOpen_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gsOpen_bsOfMod

end CWFlow.Hairclip.Glue
