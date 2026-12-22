import CWFlow.Hairclip.Glue.Zone3CoverLate

/-!
# The bootstrap field `reg_open` for `bsCanon`: the link of the new ray chart (A8-link) and the assembly (A10)

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.RegOpenField` succeeds; all axiom guards pass;
PROGRESS_LOG §41). `reg_open_statement` is PROVED for `bsCanon` (`regOpen_bsCanon_gs2`) modulo exactly ONE layer
premise, the conclusion of A5 in the GS-2 form (`RegOpenGS2`), plus the new shrinker facts `ArmEndS`, `ArmRampS`.
A8-link, A7a and A10 are proved here; A5 is OPEN (needs slow-manifold numbers about `D`, not only `S`).

## A7a (`ramp_slope_curve`, `rampSlope_bsCanon`)
From the GS-2 chart at `σ` (identified with the member chart by `tipChart_unique`): every ray-chart point `ϑ_σ(y)`,
`y ∈ [14, 28]`, is a tip-chart point `θ(x)`, `x ∈ (15, 60]`, and there
`f = (α rayH T + u′ rayY T)/(α rayY T − u′ rayH T)` with `|1 − α| ≤ 5.4·10⁻⁴`, `|u′| ≤ 0.041`, arm angle `≤ 0.1`
(`ArmRampS`): `|f| ≤ 1/5`. Member bounds used: only the `MemG` charts at `σ` and (F2); no B1(c)/`ψ̂₃`/`ĥ₂` number.

`PROGRESS_LOG.md` §35–§40 (the `reg_open` layer table); `SCOPE_REG_CONT_SLOPE.md` §1, rows A5–A10.

## A8-link (`link_curve`, `regWit_open_bsOfMod`, `regWit_open_bsCanon`)
A6 (`gsGap_open_holds`) gives a (GS) chart `(uₙ, θₙ)` at every `τ ∈ [σ, σ+δ]`, A8 (`ray_tube_frame`) a ray chart
`(hₙ, ϑₙ)` on `[14, Ymax(τ)]` with `|f| ≤ ½` and `|ϑₙ(y) − ϑ_σ(min(y, Ymax σ))| ≤ η`. What `RegWit` needs in addition
is `IsCharts.link` and `.dir` of the new ray chart relative to the new (GS) chart. The argument:
* **At `σ` the link point is interior**, `x₀ ∈ (0, 60)` (`tip_ends`): `rayY(Γ_σ(θ_σ(x₀))) = 14`, while
  `rayY(Γ_σ(θ_σ(0))) ≤ ‖S₁(0)‖ + |u(0)| ≤ 4 < 14` (`Num.TipS`) and
  `rayY(Γ_σ(θ_σ(60))) = rayY(S₁(60)) − u(60)·rayH(S₁′(60)) ≥ 57 − 61·0.1 > 14` (new shrinker fact `ArmEndS`; `|u(60)| ≤ 61`
  from member GS alone: `|k(0)u(0)| ≤ ½`, `k(0) ≥ 3/2`, `|u′| ≤ 1`). No bound on `w`, `α`, `ψ̂₃`, `ĥ₂` is used.
* So `d := min(|θ_σ x₀ − θ_σ 0|, |θ_σ 60 − θ_σ x₀|, |ϑ_σ(Y*) − ϑ_σ(14)|) > 0` (`Y* = (14 + Ymax σ)/2`).
* `tip_close` (GS-4 quantitative, `RegClosedRay`) puts `θₙ` within `40ε/c₀ ≤ d/4` of `θ_σ` on `[−60, 60]`; with
  `η = d/4`, `ϑₙ(14)` lies strictly between `θₙ(0)` and `θₙ(60)` (IVT: `link`), and the signs of `θₙ(60) − θₙ(0)` and
  `ϑₙ(Ymax τ) − ϑₙ(14)` are those at `σ` (`dir` at `σ`).

## A10 (`regOpen_bsCanon`)
`τ = σ`: `MemReg σ` is part of `BS σ`. `τ ∈ (σ, σ+δ]`: `memReg_bsCanon_of_wit` with the witness above and `OMembersAt`
from A9 (`oMembers_open_bsCanon`). The strict slope (A7) is `slope_strict_of_parts` from A7a (layer premise) and A7c
(`zone3_slope_late_bsCanon`, proved).

## Premises (no new `…Hyp` structure over the trajectory)
* standard global: `Num.TipS S`, `SigmaTipBox S`, `IsCDF I γ`, `SymAbout I γ θtip`, `hτm`, `hsol`
  (`modulation_bc` solution clause), hand-off `HandOffWith` and identification `toFP (P τ₁) = P₁`;
* new fixed-number shrinker facts `ArmEndS S` (A8-link) and `ArmRampS S` (A7a) (mention only `S`);
* layer premises, each exactly the conclusion of a named layer: in `regOpen_bsCanon`, `RegOpenA5` (A5, strict GS gap)
  and `RegOpenA7a` (A7a); in `regOpen_bsCanon_gs2`, only `RegOpenGS2` (A5, GS-2 form; A7a is then discharged by
  `rampSlope_bsCanon` with the new shrinker fact `ArmRampS`).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift

/-! ### The new shrinker fact -/

/-- **Shrinker fact `ArmEndS` (fixed numbers about `S₁` only; OPEN certificate item).** At arclength `x = 60` from
the tip, on the arm `x → +∞`:
* `rayY(S₁(60)) = Re(e^{−iθ_∞} S₁(60)) ≥ 57` (true value `≈ 60 − 2.2490776515 = 57.7509`, `yOf 60`; margin `≈ 0.75`);
* `|rayH(S₁′(60))| = |Im(e^{−iθ_∞} S₁′(60))| = |sin(θ₁(60) − θ_∞)| ≤ 0.1` (the arm-vs-ray angle at `x = 60`; true
  value exponentially small, `≪ 10⁻⁶`; any value `≤ 0.1` suffices).
What a certificate must verify: a rigorous (interval/arb) integration of the `S₁` profile ODE
(`p′ = −kq, q′ = 1 + kp, k′ = m, m′ = p/4`, `step3_proof_v32.tex:44–48`) from the tip to `σ = 60 + σ_tip`, giving
enclosures of `S₁(60)` and of the tangent angle `θ₁(60)`, together with an enclosure of `θ_∞` from the step-1 tail
theorem (`hstail.profile_bounds`, `chart_lemma_body_v44.tex:40–57`, C:lem:bd(i): `|θ₁(σ) − θ_∞| ≤ k_b/μ`). Then
`rayY(S₁(60)) = Re(e^{−iθ_∞}S₁(60))` and `sin(θ₁(60) − θ_∞)` are enclosed directly. Used only in `tip_ends`
(A8-link: the link abscissa at `σ` is `< 60`).
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmEndS.rayY/raw raw=57.75092234848055 lit=57 dir=down kind=c -/
def ArmEndS (S : Shrinker) : Prop := 57 ≤ S.rayY (S.Γ 60) ∧ |S.rayH (S.T 60)| ≤ 1 / 10

/-! ### Layer premises (conclusions of named OPEN layers) -/

/-- **Conclusion of layer A5** (strict GS gap; SCOPE row A5, GS-2 `gs2_of_members`, OPEN, NEEDS-CERT
`GS_boot_v4c.json`): at every bootstrap time `σ` (`B.τ₁ ≤ σ < τmod`, `BS σ`) the curve `Γ_{P(σ)}` has a (GS) chart
with a strict gap `sup|k u| ≤ c₁ < ½`, `sup|u′| ≤ c₂ < 1`. (GS-2 gives `c₁ = 5.40·10⁻⁴`, `c₂ = 0.0410`.) -/
def RegOpenA5 (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod → Step3.BS S D γ θ₀ B K σ →
    ∃ c₁ c₂ : ℝ, c₁ < 1 / 2 ∧ c₂ < 1 ∧ GSWith S ((B.P σ).curve γ) θ₀ XS c₁ c₂

/-- **Conclusion of layer A7a** (strict slope on the ramp `[14, 28]`; SCOPE row A7a, `slope_strict_ramp`, OPEN):
at every bootstrap time `σ`, `|f(σ, y)| ≤ κa < ½` on `y ∈ [14, 28]`. -/
def RegOpenA7a (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod → Step3.BS S D γ θ₀ B K σ →
    ∃ κa : ℝ, κa < 1 / 2 ∧ ∀ y ∈ Icc yG0 28, |B.f σ y| ≤ κa

/-! ### A8-link, one curve -/

section link

theorem rayY_Psi (S : Shrinker) (x n : ℝ) :
    S.rayY (S.Psi x n) = S.rayY (S.Γ x) - n * S.rayH (S.T x) := by
  simp only [Shrinker.rayY, Shrinker.rayH, Shrinker.Psi, Shrinker.nu, mul_add, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **The ends of the tip arc in the ray coordinate.** For a (GS) chart `(u, θ)` of `c` (`|ku| ≤ ½`, `|u′| ≤ 1`):
`rayY(c(θ 0)) < 14 < rayY(c(θ 60))`. Premises: `Num.TipS` (`k(0) ≥ 3/2`, `‖S₁(0)‖ ≤ 3`) and `ArmEndS`. -/
theorem tip_ends (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) {c : ℝ → ℂ} {θtip : ℝ}
    {u θ : ℝ → ℝ} (hGS : GSOf S c θtip (1 / 2) 1 u θ) :
    S.rayY (c (θ 0)) < 14 ∧ 14 < S.rayY (c (θ XS)) := by
  obtain ⟨hch, -, hk, hd⟩ := hGS
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by norm_num [XS], by norm_num [XS]⟩
  have hXI : XS ∈ Icc (-XS) XS := ⟨by norm_num [XS], le_rfl⟩
  have hk0 := tipS_k0 hN
  have hu0 : |u 0| ≤ 1 := by
    have h1 : |S.k 0| * |u 0| ≤ 1 / 2 := by rw [← abs_mul]; exact hk 0 h0I
    have h2 : (3 / 2 : ℝ) ≤ |S.k 0| := hk0.trans (le_abs_self _)
    nlinarith [abs_nonneg (u 0)]
  have hux : ‖u XS - u 0‖ ≤ 1 * ‖XS - 0‖ :=
    (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le
      (hch.u_contDiffOn.differentiableOn (by norm_num)) (fun y hy => by
        rw [Real.norm_eq_abs]; exact hd y hy) h0I hXI
  have hu60 : |u 60| ≤ 61 := by
    have e : ‖(XS : ℝ) - 0‖ = 60 := by norm_num [XS]
    rw [e, Real.norm_eq_abs] at hux
    have h3 := abs_sub_abs_le_abs_sub (u XS) (u 0)
    have h4 : |u XS| ≤ 61 := by linarith
    exact h4
  refine ⟨?_, ?_⟩
  · rw [hch.graph 0 h0I]
    have hP : ‖S.Psi 0 (u 0)‖ ≤ ‖S.Γ 0‖ + |u 0| := by
      unfold Shrinker.Psi
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, S.norm_nu, mul_one]
    have := tipS_D hN
    linarith [rayY_le_norm S (S.Psi 0 (u 0))]
  · rw [hch.graph XS hXI, rayY_Psi]
    show 14 < S.rayY (S.Γ 60) - u 60 * S.rayH (S.T 60)
    obtain ⟨h1, h2⟩ := hA
    have h3 : |u 60 * S.rayH (S.T 60)| ≤ 61 * (1 / 10) := by
      rw [abs_mul]; exact mul_le_mul hu60 h2 (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (u 60 * S.rayH (S.T 60))]

/-- **A8-link for one curve.** Let `c` (smooth, `2π`-periodic, regular) carry a (GS) chart `(us, θs)` and charts
`IsCharts … Y us θs hs ϑs` (as at a bootstrap time `σ`). There are `η, ε > 0` such that for every curve `cₙ`
`ε`-close to `c` in `C¹`, every top `Yₙ` with `|Yₙ − Y| ≤ ε`, every (GS) chart `(uₙ, θₙ)` of `cₙ` and every ray chart
`(hₙ, ϑₙ)` of `cₙ` on `[14, Yₙ]` with `|ϑₙ(y) − ϑs(min(y, Y))| ≤ η`, the four functions are `IsCharts` of `cₙ`
(i.e. `link` and `dir` hold). Premises: `Num.TipS`, `ArmEndS` (shrinker numbers); the rest are hypotheses on curves
and charts. -/
theorem link_curve (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) {c : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) (hreg : ∀ θ, deriv c θ ≠ 0)
    {θtip Y : ℝ} (hY : yG0 < Y) {us θs hs ϑs : ℝ → ℝ} (hGS : GSOf S c θtip (1 / 2) 1 us θs)
    (hch : IsCharts S c θtip Y us θs hs ϑs) :
    ∃ η > 0, ∃ ε > 0, ∀ (cn : ℝ → ℂ) (Yn : ℝ) (un θn hn ϑn : ℝ → ℝ), Differentiable ℝ cn →
      (∀ θ, ‖cn θ - c θ‖ ≤ ε ∧ ‖deriv cn θ - deriv c θ‖ ≤ ε) → |Yn - Y| ≤ ε →
      GSOf S cn θtip (1 / 2) 1 un θn → IsRayChart S cn yG0 Yn hn ϑn →
      (∀ y ∈ Icc yG0 Yn, |ϑn y - ϑs (min y Y)| ≤ η) → IsCharts S cn θtip Yn un θn hn ϑn := by
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by linarith, hXS.le⟩
  have hXI : XS ∈ Icc (-XS) XS := ⟨by linarith, le_rfl⟩
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  obtain ⟨c0, hc0, hlow⟩ := exists_lower_bound_deriv hc hper hreg
  obtain ⟨ε1, hε1, htc⟩ := tip_close S hc hc0 hlow hGS
  obtain ⟨hlo, hhi⟩ := tip_ends S hN hA hGS
  obtain ⟨x0, hx0, hx0e⟩ := hch.link
  have hchs := hGS.1
  have h14I : yG0 ∈ Icc yG0 Y := ⟨le_rfl, hY.le⟩
  have hYI : Y ∈ Icc yG0 Y := ⟨hY.le, le_rfl⟩
  have h14 : S.rayY (c (θs x0)) = 14 := by
    rw [← hx0e]; exact rayY_eq_of_ray hch.ray yG0 h14I
  have hx0ne0 : x0 ≠ 0 := fun h => by rw [h] at h14; linarith
  have hx0neX : x0 ≠ XS := fun h => by rw [h] at h14; linarith
  have hx0p : 0 < x0 := lt_of_le_of_ne hx0.1 (Ne.symm hx0ne0)
  have hx0X : x0 < XS := lt_of_le_of_ne hx0.2 hx0neX
  have hθsc : ContinuousOn θs (Icc 0 XS) := hchs.θ_contDiffOn.continuousOn.mono hsub
  have hmono := hθsc.strictMonoOn_of_injOn_Icc' hXS.le (hchs.θ_injOn.mono hsub)
  have hϑc : ContinuousOn ϑs (Icc yG0 Y) := hch.ray.ϑ_contDiffOn.continuousOn
  have hmono' := hϑc.strictMonoOn_of_injOn_Icc' hY.le hch.ray.ϑ_injOn
  have hmem0 : (0 : ℝ) ∈ Icc 0 XS := ⟨le_rfl, hXS.le⟩
  have hmemX : XS ∈ Icc 0 XS := ⟨hXS.le, le_rfl⟩
  have hYm1 : yG0 < (yG0 + Y) / 2 := by linarith
  have hYmI : (yG0 + Y) / 2 ∈ Icc yG0 Y := ⟨hYm1.le, by linarith⟩
  have hA0 : 0 < |θs x0 - θs 0| :=
    abs_pos.2 (sub_ne_zero.2 fun e => hx0ne0 (hchs.θ_injOn (hsub hx0) h0I e))
  have hB0 : 0 < |θs XS - θs x0| :=
    abs_pos.2 (sub_ne_zero.2 fun e => hx0neX (hchs.θ_injOn hXI (hsub hx0) e).symm)
  have hC0 : 0 < |ϑs ((yG0 + Y) / 2) - ϑs yG0| :=
    abs_pos.2 (sub_ne_zero.2 fun e => by
      have := hch.ray.ϑ_injOn hYmI h14I e; linarith)
  set d : ℝ := min |θs x0 - θs 0| (min |θs XS - θs x0| |ϑs ((yG0 + Y) / 2) - ϑs yG0|) with hd
  have hdA : d ≤ |θs x0 - θs 0| := min_le_left _ _
  have hdB : d ≤ |θs XS - θs x0| := (min_le_right _ _).trans (min_le_left _ _)
  have hdC : d ≤ |ϑs ((yG0 + Y) / 2) - ϑs yG0| := (min_le_right _ _).trans (min_le_right _ _)
  have hdpos : 0 < d := lt_min hA0 (lt_min hB0 hC0)
  have hεp : 0 < min ε1 (min (c0 * d / 160) ((Y - yG0) / 2)) :=
    lt_min hε1 (lt_min (by positivity) (by linarith))
  refine ⟨d / 4, by positivity, min ε1 (min (c0 * d / 160) ((Y - yG0) / 2)), hεp, ?_⟩
  intro cn Yn un θn hn ϑn hcn hcl hYY hGSn hrn hcls
  have e1 : min ε1 (min (c0 * d / 160) ((Y - yG0) / 2)) ≤ ε1 := min_le_left _ _
  have e2 : min ε1 (min (c0 * d / 160) ((Y - yG0) / 2)) ≤ c0 * d / 160 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have e3 : min ε1 (min (c0 * d / 160) ((Y - yG0) / 2)) ≤ (Y - yG0) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hθcl := htc _ hεp e1 cn un θn hcn hcl hGSn
  have h40 : 40 * min ε1 (min (c0 * d / 160) ((Y - yG0) / 2)) / c0 ≤ d / 4 := by
    rw [div_le_iff₀ hc0]; nlinarith
  have hcl0 := abs_le.1 ((hθcl 0 h0I).trans h40)
  have hclX := abs_le.1 ((hθcl XS hXI).trans h40)
  have hYn : (yG0 + Y) / 2 ≤ Yn := by have := abs_le.1 hYY; linarith
  have hYn14 : yG0 < Yn := by linarith
  have hb14' := hcls yG0 ⟨le_rfl, hYn14.le⟩
  rw [min_eq_left hY.le, hx0e] at hb14'
  have hb14 := abs_le.1 hb14'
  have hbY := abs_le.1 (hcls Yn ⟨hYn14.le, le_rfl⟩)
  have hminI : min Yn Y ∈ Icc yG0 Y := ⟨le_min hYn14.le hY.le, min_le_right _ _⟩
  have hYm_le : (yG0 + Y) / 2 ≤ min Yn Y := le_min hYn (by linarith)
  have hθnc : ContinuousOn θn (Icc 0 XS) := hGSn.1.θ_contDiffOn.continuousOn.mono hsub
  have hIVT : ∀ a ∈ uIcc (θn 0) (θn XS), ∃ x ∈ Icc (0 : ℝ) XS, θn x = a := by
    intro a ha
    have hc' : ContinuousOn θn (uIcc 0 XS) := by rw [uIcc_of_le hXS.le]; exact hθnc
    obtain ⟨x, hx, hxa⟩ := intermediate_value_uIcc hc' ha
    exact ⟨x, by rwa [uIcc_of_le hXS.le] at hx, hxa⟩
  have hdir := hch.dir
  rcases hmono with hm | ha
  · -- `θs` increasing on `[0, 60]`
    have a1 := hm hmem0 hx0 hx0p
    have a2 := hm hx0 hmemX hx0X
    rw [abs_of_pos (by linarith : 0 < θs x0 - θs 0)] at hdA
    rw [abs_of_pos (by linarith : 0 < θs XS - θs x0)] at hdB
    have hϑm : StrictMonoOn ϑs (Icc yG0 Y) := by
      rcases hmono' with h | h
      · exact h
      · exfalso
        have q1 := h h14I hYI hY
        have q2 : 0 < θs XS - θs 0 := by linarith
        linarith [mul_neg_of_pos_of_neg q2 (by linarith : ϑs Y - ϑs yG0 < 0)]
    have b1 := hϑm h14I hYmI hYm1
    rw [abs_of_pos (by linarith : 0 < ϑs ((yG0 + Y) / 2) - ϑs yG0)] at hdC
    have b2 : ϑs ((yG0 + Y) / 2) ≤ ϑs (min Yn Y) := hϑm.monotoneOn hYmI hminI hYm_le
    refine ⟨hGSn.1, hGSn.2.1, hrn, ?_, ?_⟩
    · obtain ⟨x, hx, hxe⟩ := hIVT (ϑn yG0) (by
        rw [mem_uIcc]; left; constructor <;> linarith)
      exact ⟨x, hx, hxe.symm⟩
    · apply mul_nonneg <;> linarith
  · -- `θs` decreasing on `[0, 60]`
    have a1 := ha hmem0 hx0 hx0p
    have a2 := ha hx0 hmemX hx0X
    rw [abs_of_neg (by linarith : θs x0 - θs 0 < 0)] at hdA
    rw [abs_of_neg (by linarith : θs XS - θs x0 < 0)] at hdB
    have hϑa : StrictAntiOn ϑs (Icc yG0 Y) := by
      rcases hmono' with h | h
      · exfalso
        have q1 := h h14I hYI hY
        have q2 : θs XS - θs 0 < 0 := by linarith
        linarith [mul_neg_of_neg_of_pos q2 (by linarith : 0 < ϑs Y - ϑs yG0)]
      · exact h
    have b1 := hϑa h14I hYmI hYm1
    rw [abs_of_neg (by linarith : ϑs ((yG0 + Y) / 2) - ϑs yG0 < 0)] at hdC
    have b2 : ϑs (min Yn Y) ≤ ϑs ((yG0 + Y) / 2) := hϑa.antitoneOn hYmI hminI hYm_le
    refine ⟨hGSn.1, hGSn.2.1, hrn, ?_, ?_⟩
    · obtain ⟨x, hx, hxe⟩ := hIVT (ϑn yG0) (by
        rw [mem_uIcc]; right; constructor <;> linarith)
      exact ⟨x, hx, hxe.symm⟩
    · apply mul_nonneg_of_nonpos_of_nonpos <;> linarith

end link

/-! ### A6 + A8 + A8-link along the modulation path: a `RegWit` at every `τ ∈ [σ, σ+δ]` -/

section field

open M1

/-- **A `(GS)+(G)` witness on a right window (layers A6, A8, A8-link combined), `bsOfMod`.** For `σ ≥ τ₁` below
`τmod` with `BS σ`, a strict (GS) gap at `σ` (`hgap`, the conclusion of A5) and a strict slope `|f(σ)| ≤ κ < ½`
(`hstrict`, the conclusion of A7), every `τ ∈ [σ, σ+δ]` has a `RegWit` at `(P(τ), Ymax(τ))`.
Premises: `hN`, `hA` — shrinker numbers; `hγ`, `hsym` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution clause;
`hBS` — the premise of `reg_open_statement` (used: `MemGS`, `MemG` at `σ`, `MemF2` on `[τ₁, σ]`); `hgap` — A5;
`hstrict` — A7. -/
theorem regWit_open_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (D : SlowData6)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ : ℝ) (τm : EReal)
    (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K σ)
    {c₁ c₂ : ℝ} (hc₁ : c₁ < 1 / 2) (hc₂ : c₂ < 1)
    (hgap : GSWith S (((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).curve γ) θtip XS c₁ c₂)
    {κ : ℝ} (hκ : κ < 1 / 2)
    (hstrict : ∀ y ∈ Icc yG0 ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax σ),
      |(bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).f σ y| ≤ κ) :
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), ∃ w, RegWit S γ θtip
      ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P τ)
      ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax τ) w := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  -- a window `[τ₁, ρ]` past `σ` (as in `rayTube_bsOfMod`)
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
  -- `Ymax(σ) ≥ 700` (from (F2) on `[τ₁, σ]`)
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
    have hA' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := by
      intro τ hτ
      have hF2 : MemF2 B τ := (hBS τ hτ).2.1.2.1
      have := a_le_quarter_of_F2 hF2
      change AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 ≤ 1 / 4 at this
      rwa [extPath_of_le hτ.1] at this
    have hl := lam_le_of_path hd hpos hA' σ ⟨hσ, le_rfl⟩
    have hτ1 : τ₁ ∈ Icc τ₁ ρ := ⟨le_rfl, hσ.trans hσρ'.le⟩
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam σ hσI]; exact hpos σ ⟨hσ, le_rfl⟩
    · show B.lam σ ≤ B.lam τ₁
      rw [hBlam σ hσI, hBlam τ₁ hτ1]; exact hl
  have hY0 : yG0 < B.Ymax σ := by unfold yG0; linarith
  -- the data at `σ`
  have hMσ := hBS σ ⟨hσ, le_rfl⟩
  have hIσ : ((B.P σ).t, (B.P σ).lam, (B.P σ).xi).1 ∈ I := by
    show (B.P σ).t ∈ I; rw [hBP σ hσI]; exact hO'.1.1
  have hlσ' : 0 < ((B.P σ).t, (B.P σ).lam, (B.P σ).xi).2.1 := by
    show 0 < (B.P σ).lam; rw [hBP σ hσI]; exact hO'.1.2.1
  have hlσ : ((B.P σ).t, (B.P σ).lam, (B.P σ).xi).2.1 ≠ 0 := hlσ'.ne'
  obtain ⟨hcs, hper, hreg, hclose⟩ := frame_C1_close (qs := ((B.P σ).t, (B.P σ).lam, (B.P σ).xi)) hγ hIσ hlσ
  have hGSσ : GSOf S (fun θ' => frameFam γ (((B.P σ).t, (B.P σ).lam, (B.P σ).xi), θ')) θtip (1 / 2) 1
      (B.uAt σ) (fun x => B.θ (σ, x)) := hMσ.1.1
  have hchσ : IsCharts S (fun θ' => frameFam γ (((B.P σ).t, (B.P σ).lam, (B.P σ).xi), θ')) θtip (B.Ymax σ)
      (B.uAt σ) (fun x => B.θ (σ, x)) (fun y => B.h (σ, y)) (fun y => B.ϑ (σ, y)) := hMσ.1.2.1
  obtain ⟨η, hη, ε, hε, Hl⟩ := link_curve S hN hA hcs hper hreg hY0 hGSσ hchσ
  obtain ⟨ε', hε', hev1⟩ := ray_tube_frame S hγ hIσ hlσ hY0 hκ hchσ.ray hstrict η hη
  have hev2 := gsGap_open_holds S I γ θtip hγ hsym c₁ c₂ hc₁ hc₂ ((B.P σ).t, (B.P σ).lam, (B.P σ).xi) hIσ hlσ'
    hgap
  have hev3 := hclose ε hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hev1.and hev2).and hev3)
  obtain ⟨δ1, hδ1, H1⟩ := right_window hσ hσρ' (hg σ hσI) hr
  obtain ⟨δ2, hδ2, H2⟩ := right_window hσ hσρ' (hYc σ hσI) (lt_min hε hε')
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun τ hτ => ?_⟩
  have hτ1 : τ ∈ Icc σ (σ + δ1) := ⟨hτ.1, hτ.2.trans (by linarith [min_le_left δ1 δ2])⟩
  have hτ2 : τ ∈ Icc σ (σ + δ2) := ⟨hτ.1, hτ.2.trans (by linarith [min_le_right δ1 δ2])⟩
  have hq : dist ((B.P τ).t, (B.P τ).lam, (B.P τ).xi) ((B.P σ).t, (B.P σ).lam, (B.P σ).xi) < r := H1 τ hτ1
  have hYY : |B.Ymax τ - B.Ymax σ| ≤ min ε ε' := by
    have := H2 τ hτ2; rw [Real.dist_eq] at this; exact this.le
  obtain ⟨⟨h1, h2⟩, h3'⟩ := hball hq
  obtain ⟨h', ϑ', hr', hsl', hcl'⟩ := h1 (B.Ymax τ) (hYY.trans (min_le_right _ _))
  obtain ⟨un, θn, hGSn⟩ := h2
  have hch' := Hl (fun θ' => frameFam γ (((B.P τ).t, (B.P τ).lam, (B.P τ).xi), θ')) (B.Ymax τ) un θn h' ϑ'
    (h3'.1.differentiable (by simp)) h3'.2 (hYY.trans (min_le_left _ _)) hGSn hr' hcl'
  exact ⟨(un, θn, h', ϑ'), hGSn, hch', hsl'⟩

/-- `regWit_open_bsOfMod` for the canonical chart family (`bsCanon` is `bsOfMod` with spliced chart parameters and
`ϑ₁ = ϑ`). Same premises. -/
theorem regWit_open_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (D : SlowData6)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (τ₁ : ℝ) (τm : EReal)
    (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {c₁ c₂ : ℝ} (hc₁ : c₁ < 1 / 2) (hc₂ : c₂ < 1)
    (hgap : GSWith S (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).curve γ) θtip XS c₁ c₂)
    {κ : ℝ} (hκ : κ < 1 / 2)
    (hstrict : ∀ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ),
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).f σ y| ≤ κ) :
    ∃ δ > 0, ∀ τ ∈ Icc σ (σ + δ), ∃ w, RegWit S γ θtip
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ) w :=
  regWit_open_bsOfMod S hN hA D I γ θtip hγ hsym τ₁ τm P _ _ _ _ ϑ θend K hτm hsol σ hσ hστ hBS hc₁ hc₂ hgap hκ
    hstrict

/-- **The bootstrap field `reg_open` for the canonical chart family (layer A10).**
Premises:
* standard global: `hN : Num.TipS S`, `htip : SigmaTipBox S` (shrinker numerics), `hγ : IsCDF I γ`,
  `hsym : SymAbout I γ θtip` (flow, G6a), `hτm`, `hsol` (`modulation_bc` solution clause, G4/G5), `hP`, `H`
  (hand-off identification and hand-off data, used by A7c);
* new shrinker fact `hA : ArmEndS S` (A8-link);
* layer premises: `hA5 : RegOpenA5 …` (conclusion of A5, strict GS gap), `hA7a : RegOpenA7a …` (conclusion of A7a,
  ramp slope).
The members are those of `reg_open_statement` itself (`BS σ`). -/
theorem regOpen_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (D : SlowData6)
    (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hA5 : RegOpenA5 S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K (toWithTop τm))
    (hA7a : RegOpenA7a S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm)) :
    reg_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) := by
  intro σ hσ hστ hBS
  have hσ1 : τ₁ ≤ σ := hσ
  obtain ⟨κa, hκa, hfa⟩ := hA7a σ hσ hστ hBS
  have hA7c := zone3_slope_late_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H σ hσ1
    hστ hBS
  have hMσ := hBS σ ⟨hσ, le_rfl⟩
  have hstrict := slope_strict_of_parts hMσ hfa hA7c
  have hκ : max κa (max 0.15 0.453) < (1 / 2 : ℝ) := max_lt hκa (max_lt (by norm_num) (by norm_num))
  obtain ⟨c₁, c₂, hc₁, hc₂, hgap⟩ := hA5 σ hσ hστ hBS
  obtain ⟨δ1, hδ1, Hw⟩ := regWit_open_bsCanon S hN hA D I γ θtip hγ hsym τ₁ τm P u θ h ϑ θend K hτm hsol σ hσ1
    hστ hBS hc₁ hc₂ hgap hκ hstrict
  obtain ⟨δ2, hδ2, HO⟩ := oMembers_open_bsCanon S D I γ θtip hγ τ₁ τm P u θ h ϑ θend K hτm hsol σ hσ1 hστ hBS
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun τ hτ => ?_⟩
  have hτ1 : τ ∈ Icc σ (σ + δ1) := ⟨hτ.1, hτ.2.trans (by linarith [min_le_left δ1 δ2])⟩
  have hτ2 : τ ∈ Icc σ (σ + δ2) := ⟨hτ.1, hτ.2.trans (by linarith [min_le_right δ1 δ2])⟩
  rcases hτ.1.eq_or_lt with heq | hlt
  · rw [← heq]; exact hMσ.1
  · exact memReg_bsCanon_of_wit (ne_of_gt (lt_of_le_of_lt hσ1 hlt)) (Hw τ hτ1) (HO τ hτ2)

end field

/-! ### A7a: the strict ramp slope on `[14, 28]` from GS-2 and the arm-vs-ray angle -/

/-- **Shrinker fact `ArmRampS` (fixed numbers about `S₁` only; OPEN certificate item).**
* `rayY(S₁(x)) ≤ 13.25` for `x ∈ [0, 15]` (true maximum `≈ rayY(S₁(15)) ≈ 15 − 2.2491 = 12.751`, margin `≈ 0.5`;
  for `x ≤ 10.7` it already follows from `‖S₁(x)‖ ≤ D + x ≤ 13.21`);
* for `x ∈ [15, 60]`: `rayY(S₁′(x)) = cos(θ₁(x) − θ_∞) ≥ 0.99` and `|rayH(S₁′(x))| = |sin(θ₁(x) − θ_∞)| ≤ 0.1`, i.e.
  the arm-vs-ray angle `|δ(x)| ≤ 0.1` (true value exponentially small, `≈ 10⁻⁸` on `[16, 31]`,
  `NOTE_ZONE3_SLOPE.md` §4; `chart_lemma_body_v44.tex:40–57`, C:lem:bd(i)).
What a certificate must verify: the same rigorous `S₁` profile integration as for `ArmEndS` (enclosures of `S₁(x)`
and `θ₁(x)` on `x ∈ [0, 60]`, e.g. on a grid with a Lipschitz/derivative bound between grid points: `|rayY(S₁)′| ≤ 1`,
`|θ₁′| = |k|`) plus the enclosure of `θ_∞` from the step-1 tail theorem. Used only in `ramp_slope_curve` (A7a).
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmRampS.rayY_Gamma/raw raw=12.751000000000053 lit=13.25 dir=up kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmRampS.rayY_T/raw raw=0.9999999999999896 lit=0.99 dir=down kind=c
@cert file=s1spec/step3nl_v4c_premises/out/s1_arms.json key=fields/ArmRampS.rayH_T/raw raw=1.4371610722123154e-07 lit=0.1 dir=up kind=c -/
def ArmRampS (S : Shrinker) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) 15, S.rayY (S.Γ x) ≤ 13.25) ∧
    ∀ x ∈ Icc (15 : ℝ) 60, 0.99 ≤ S.rayY (S.T x) ∧ |S.rayH (S.T x)| ≤ 0.1

/-- **Conclusion of layer A5 in the GS-2 form** (`gs2_of_members`, `GS_lemma_v44.tex:79–107`; SCOPE row A5; OPEN,
NEEDS-CERT `GS_boot_v4c.json`): at every bootstrap time `σ`, `Γ_{P(σ)}` has a (GS) chart with
`sup|k u| ≤ 5.40·10⁻⁴`, `sup|u′| ≤ 0.0410` (the consumer `M1Inputs.gs2` needs exactly this). It implies
`RegOpenA5` (`regOpenA5_of_gs2`) and, with `ArmRampS`, the conclusion of A7a (`rampSlope_bsCanon`). -/
def RegOpenGS2 (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod → Step3.BS S D γ θ₀ B K σ →
    GSWith S ((B.P σ).curve γ) θ₀ XS 5.40e-4 0.0410

theorem regOpenA5_of_gs2 {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τmod : WithTop ℝ} (h : RegOpenGS2 S D γ θ₀ B K τmod) : RegOpenA5 S D γ θ₀ B K τmod :=
  fun σ hσ hστ hBS => ⟨5.40e-4, 0.0410, by norm_num, by norm_num, h σ hσ hστ hBS⟩

section ramp

theorem ray_chartvec (S : Shrinker) (x a b : ℝ) :
    S.rayY ((a : ℂ) * S.T x + (b : ℂ) * S.nu x) = a * S.rayY (S.T x) - b * S.rayH (S.T x) ∧
      S.rayH ((a : ℂ) * S.T x + (b : ℂ) * S.nu x) = a * S.rayH (S.T x) + b * S.rayY (S.T x) := by
  constructor <;>
  · simp only [Shrinker.rayY, Shrinker.rayH, Shrinker.nu, mul_add, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring

/-- **A7a for one curve.** If `c` carries charts `IsCharts … Y u θ h ϑ` with `Y ≥ 28` and a GS-2 chart
(`GSWith … 5.40·10⁻⁴ 0.0410`), then `|f| ≤ 1/5` on `[14, 28]`. Route: the GS-2 chart equals the linked tip chart
(`tipChart_unique`); every ray-chart point `ϑ(y)`, `y ∈ [14, 28]`, is a tip-chart point `θ(x)` with `x ∈ [x₀, 60]`
(IVT; `rayY(c(θ 60)) > 28` by `ArmEndS`), and `x > 15` (`rayY(c(θ x)) < 14` on `[0, 15]` by `ArmRampS`); there
`f = (α rayH T + u′ rayY T)/(α rayY T − u′ rayH T)`, `α = 1 − ku` (`chart_vec`, `ray_vec`), so
`|f| ≤ 0.1421/0.98 < 1/5`. Premises: shrinker numbers `Num.TipS`, `ArmEndS`, `ArmRampS`; the rest are hypotheses on
the curve. -/
theorem ramp_slope_curve (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    {c : ℝ → ℂ} (hc : Differentiable ℝ c) {θtip Y : ℝ} (hY : 28 ≤ Y) {u θ h ϑ : ℝ → ℝ}
    (hch : IsCharts S c θtip Y u θ h ϑ) (hGS2 : GSWith S c θtip XS 5.40e-4 0.0410) :
    ∀ y ∈ Icc yG0 28, |slopeOf Y h y| ≤ 1 / 5 := by
  obtain ⟨u₂, θ₂, hch2, h02, hk2, hd2⟩ := hGS2
  have hXS : (0 : ℝ) < XS := by norm_num [XS]
  have h0I : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by linarith, hXS.le⟩
  have hXI : XS ∈ Icc (-XS) XS := ⟨by linarith, le_rfl⟩
  have hsub : Icc (0 : ℝ) XS ⊆ Icc (-XS) XS := Icc_subset_Icc_left (by linarith)
  have hY14 : yG0 < Y := by unfold yG0; linarith
  have h14I : yG0 ∈ Icc yG0 Y := ⟨le_rfl, hY14.le⟩
  have hYI : Y ∈ Icc yG0 Y := ⟨hY14.le, le_rfl⟩
  -- the GS-2 chart is the linked tip chart
  have huq := tipChart_unique S c XS u₂ θ₂ u θ hch2 hch.tip (h02.trans hch.tip0.symm)
    (fun x hx => (hk2 x hx).trans_lt (by norm_num))
  obtain ⟨x0, hx0, hx0e'⟩ := hch.link
  have hx0e : ϑ yG0 = θ₂ x0 := hx0e'.trans (huq x0 (hsub hx0)).1.symm
  have hdir : 0 ≤ (θ₂ XS - θ₂ 0) * (ϑ Y - ϑ yG0) := by
    rw [(huq XS hXI).1, (huq 0 h0I).1]; exact hch.dir
  -- `u₂` bounds
  have hk0 := tipS_k0 hN
  have hu0 : |u₂ 0| ≤ 3.6e-4 := by
    have h1 : |S.k 0| * |u₂ 0| ≤ 5.40e-4 := by rw [← abs_mul]; exact hk2 0 h0I
    have h2 : (3 / 2 : ℝ) ≤ |S.k 0| := hk0.trans (le_abs_self _)
    have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (u₂ 0))
    linarith
  have hux : ∀ x ∈ Icc (0 : ℝ) XS, |u₂ x| ≤ 3.6e-4 + 0.0410 * x := by
    intro x hx
    have h1 : ‖u₂ x - u₂ 0‖ ≤ 0.0410 * ‖x - 0‖ :=
      (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le
        (hch2.u_contDiffOn.differentiableOn (by norm_num)) (fun z hz => by
          rw [Real.norm_eq_abs]; exact hd2 z hz) h0I (hsub hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at h1
    have := abs_sub_abs_le_abs_sub (u₂ x) (u₂ 0)
    linarith
  have hF : ∀ x ∈ Icc (0 : ℝ) XS, S.rayY (c (θ₂ x)) = S.rayY (S.Γ x) - u₂ x * S.rayH (S.T x) := by
    intro x hx; rw [hch2.graph x (hsub hx), rayY_Psi]
  have hnT : ∀ x, |S.rayH (S.T x)| ≤ 1 := fun x => (abs_rayH_le S _).trans (S.norm_T x).le
  have hF60 : 28 < S.rayY (c (θ₂ XS)) := by
    rw [hF XS ⟨hXS.le, le_rfl⟩]
    show 28 < S.rayY (S.Γ 60) - u₂ 60 * S.rayH (S.T 60)
    obtain ⟨h1, h2⟩ := hA
    have h3 : |u₂ 60| ≤ 3.6e-4 + 0.0410 * 60 := hux XS ⟨hXS.le, le_rfl⟩
    have h4 : |u₂ 60 * S.rayH (S.T 60)| ≤ (3.6e-4 + 0.0410 * 60) * (1 / 10) := by
      rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (u₂ 60 * S.rayH (S.T 60))]
  have hFlow : ∀ x ∈ Icc (0 : ℝ) 15, S.rayY (c (θ₂ x)) < 14 := by
    intro x hx
    have hxX : x ∈ Icc (0 : ℝ) XS := ⟨hx.1, (show x ≤ 60 by linarith [hx.2])⟩
    rw [hF x hxX]
    have h1 := hR.1 x hx
    have h3 : |u₂ x| ≤ 3.6e-4 + 0.0410 * 15 := (hux x hxX).trans (by linarith [hx.2])
    have h4 : |u₂ x * S.rayH (S.T x)| ≤ (3.6e-4 + 0.0410 * 15) * 1 := by
      rw [abs_mul]; exact mul_le_mul h3 (hnT x) (abs_nonneg _) (by norm_num)
    linarith [neg_abs_le (u₂ x * S.rayH (S.T x))]
  -- monotonicity
  have hθc : ContinuousOn θ₂ (Icc 0 XS) := hch2.θ_contDiffOn.continuousOn.mono hsub
  have hmono := hθc.strictMonoOn_of_injOn_Icc' hXS.le (hch2.θ_injOn.mono hsub)
  have hϑc : ContinuousOn ϑ (Icc yG0 Y) := hch.ray.ϑ_contDiffOn.continuousOn
  have hmono' := hϑc.strictMonoOn_of_injOn_Icc' hY14.le hch.ray.ϑ_injOn
  have hmem0 : (0 : ℝ) ∈ Icc 0 XS := ⟨le_rfl, hXS.le⟩
  have hmemX : XS ∈ Icc 0 XS := ⟨hXS.le, le_rfl⟩
  intro y hy
  have hyI : y ∈ Icc yG0 Y := ⟨hy.1, hy.2.trans hY⟩
  have hϑy : S.rayY (c (ϑ y)) = y := rayY_eq_of_ray hch.ray y hyI
  have hϑcy : ContinuousOn ϑ (Icc yG0 y) := hϑc.mono (Icc_subset_Icc_right hyI.2)
  have hθcx : ContinuousOn θ₂ (Icc x0 XS) := hθc.mono (Icc_subset_Icc_left hx0.1)
  -- the ray-chart point is a tip-chart point with `x ∈ [x₀, 60]`
  have hex : ∃ x ∈ Icc x0 XS, θ₂ x = ϑ y := by
    rcases hmono with hm | ha
    · have hϑm : StrictMonoOn ϑ (Icc yG0 Y) := by
        rcases hmono' with h' | h'
        · exact h'
        · exfalso
          have q1 := h' h14I hYI hY14
          have q2 : 0 < θ₂ XS - θ₂ 0 := by linarith [hm hmem0 hmemX hXS]
          linarith [mul_neg_of_pos_of_neg q2 (by linarith : ϑ Y - ϑ yG0 < 0)]
      have a1 : θ₂ x0 ≤ θ₂ XS := hm.monotoneOn hx0 hmemX hx0.2
      have a2 : ϑ yG0 ≤ ϑ y := hϑm.monotoneOn h14I hyI hy.1
      by_cases hle : ϑ y ≤ θ₂ XS
      · obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc hx0.2 hθcx
          (show ϑ y ∈ Icc (θ₂ x0) (θ₂ XS) from ⟨by rw [← hx0e]; exact a2, hle⟩)
        exact ⟨x, hx, hxe⟩
      · exfalso
        push Not at hle
        obtain ⟨y', hy', hy'e⟩ := intermediate_value_Icc hy.1 hϑcy
          (show θ₂ XS ∈ Icc (ϑ yG0) (ϑ y) from ⟨by rw [hx0e]; exact a1, hle.le⟩)
        have := rayY_eq_of_ray hch.ray y' ⟨hy'.1, hy'.2.trans hyI.2⟩
        rw [hy'e] at this
        linarith [hy'.2, hy.2]
    · have hϑa : StrictAntiOn ϑ (Icc yG0 Y) := by
        rcases hmono' with h' | h'
        · exfalso
          have q1 := h' h14I hYI hY14
          have q2 : θ₂ XS - θ₂ 0 < 0 := by linarith [ha hmem0 hmemX hXS]
          linarith [mul_neg_of_neg_of_pos q2 (by linarith : 0 < ϑ Y - ϑ yG0)]
        · exact h'
      have a1 : θ₂ XS ≤ θ₂ x0 := ha.antitoneOn hx0 hmemX hx0.2
      have a2 : ϑ y ≤ ϑ yG0 := hϑa.antitoneOn h14I hyI hy.1
      by_cases hle : θ₂ XS ≤ ϑ y
      · obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' hx0.2 hθcx
          (show ϑ y ∈ Icc (θ₂ XS) (θ₂ x0) from ⟨hle, by rw [← hx0e]; exact a2⟩)
        exact ⟨x, hx, hxe⟩
      · exfalso
        push Not at hle
        obtain ⟨y', hy', hy'e⟩ := intermediate_value_Icc' hy.1 hϑcy
          (show θ₂ XS ∈ Icc (ϑ y) (ϑ yG0) from ⟨hle.le, by rw [hx0e]; exact a1⟩)
        have := rayY_eq_of_ray hch.ray y' ⟨hy'.1, hy'.2.trans hyI.2⟩
        rw [hy'e] at this
        linarith [hy'.2, hy.2]
  obtain ⟨x, hx, hxe⟩ := hex
  have hxX : x ∈ Icc (0 : ℝ) XS := ⟨hx0.1.trans hx.1, hx.2⟩
  have hx15 : 15 < x := by
    by_contra hcon
    push Not at hcon
    have h1 := hFlow x ⟨hxX.1, hcon⟩
    rw [hxe, hϑy] at h1
    linarith [hy.1, show yG0 = 14 from rfl]
  have hx60 : x ≤ 60 := hx.2
  obtain ⟨hrY, hrH⟩ := hR.2 x ⟨hx15.le, hx60⟩
  -- the two tangent formulas
  have hv := chart_vec S hXS (hch2.u_contDiffOn.differentiableOn (by norm_num))
    (hch2.θ_contDiffOn.differentiableOn (by norm_num)) hch2.graph (hsub hxX) (hc (θ₂ x)).hasDerivAt
  obtain ⟨r1, r2, -⟩ := ray_vec S hY14 (hch.ray.h_contDiffOn.differentiableOn (by norm_num))
    (hch.ray.ϑ_contDiffOn.differentiableOn (by norm_num)) hch.ray.graph hyI (hc (ϑ y)).hasDerivAt
  rw [← hxe] at r1 r2
  set t := derivWithin θ₂ (Icc (-XS) XS) x with ht
  set A := S.rayY (deriv c (θ₂ x)) with hAdef
  set Bv := S.rayH (deriv c (θ₂ x)) with hBdef
  set f := derivWithin h (Icc yG0 Y) y with hfdef
  set s := derivWithin ϑ (Icc yG0 Y) y with hsdef
  set al := GraphOp.alG (S.k x) (u₂ x) with hal
  set up := derivWithin u₂ (Icc (-XS) XS) x with hup
  have v1 : t * A = al * S.rayY (S.T x) - up * S.rayH (S.T x) := by
    have := congrArg S.rayY hv
    rw [rayY_smul', (ray_chartvec S x al up).1] at this; exact this
  have v2 : t * Bv = al * S.rayH (S.T x) + up * S.rayY (S.T x) := by
    have := congrArg S.rayH hv
    rw [rayH_smul', (ray_chartvec S x al up).2] at this; exact this
  have key : f * (al * S.rayY (S.T x) - up * S.rayH (S.T x)) = al * S.rayH (S.T x) + up * S.rayY (S.T x) := by
    rw [← v1, ← v2]; linear_combination (-(t * A)) * r2 + (t * Bv) * r1
  -- numbers
  have hku : |S.k x * u₂ x| ≤ 5.40e-4 := hk2 x (hsub hxX)
  have hal1 : 1 - 5.40e-4 ≤ al := by
    simp only [hal, GraphOp.alG]; linarith [le_abs_self (S.k x * u₂ x)]
  have hal2 : al ≤ 1 + 5.40e-4 := by
    simp only [hal, GraphOp.alG]; linarith [neg_abs_le (S.k x * u₂ x)]
  have hupb : |up| ≤ 0.0410 := hd2 x (hsub hxX)
  have hrY1 : S.rayY (S.T x) ≤ 1 := (le_abs_self _).trans ((abs_rayY_le S _).trans (S.norm_T x).le)
  have hN1 : 0.98 ≤ al * S.rayY (S.T x) - up * S.rayH (S.T x) := by
    have m1 : (1 - 5.40e-4) * 0.99 ≤ al * S.rayY (S.T x) :=
      mul_le_mul hal1 hrY (by norm_num) (by linarith)
    have m2 : |up * S.rayH (S.T x)| ≤ 0.0410 * 0.1 := by
      rw [abs_mul]; exact mul_le_mul hupb hrH (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (up * S.rayH (S.T x))]
  have hN2 : |al * S.rayH (S.T x) + up * S.rayY (S.T x)| ≤ 0.1421 := by
    have m1 : |al * S.rayH (S.T x)| ≤ (1 + 5.40e-4) * 0.1 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < al)]
      exact mul_le_mul hal2 hrH (abs_nonneg _) (by norm_num)
    have m2 : |up * S.rayY (S.T x)| ≤ 0.0410 * 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ S.rayY (S.T x))]
      exact mul_le_mul hupb hrY1 (by linarith) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  show |f| ≤ 1 / 5
  have h1 : |f| * (al * S.rayY (S.T x) - up * S.rayH (S.T x)) ≤ 0.1421 := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < al * S.rayY (S.T x) - up * S.rayH (S.T x)), ← abs_mul, key]
    exact hN2
  have h2 : |f| * 0.98 ≤ |f| * (al * S.rayY (S.T x) - up * S.rayH (S.T x)) :=
    mul_le_mul_of_nonneg_left hN1 (abs_nonneg _)
  linarith

end ramp

section rampfield

open M1

/-- `Ymax(σ) ≥ 700` and `t(σ) ∈ I` at a bootstrap time (the window argument of `rayTube_bsOfMod`). Premises:
`hτm`, `hsol` — `modulation_bc` solution clause; `hBS` — (F2) on `[τ₁, σ]`. -/
theorem ymax_t_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (τ₁ : ℝ)
    (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K σ) :
    700 ≤ (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax σ ∧
      ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).P σ).t ∈ I := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hw := hsol_window hτm hsol hστ
  have hBP : ∀ τ ∈ Icc τ₁ σ, B.P τ = toFP (P τ) := fun τ hτ => bsOfMod_P_of_le hτ.1
  have hσI : σ ∈ Icc τ₁ σ := ⟨hσ, le_rfl⟩
  have hO' := (hw σ hσI).1
  have hBlam : ∀ τ ∈ Icc τ₁ σ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hBP τ hτ]; rfl
  refine ⟨?_, by show (B.P σ).t ∈ I; rw [hBP σ hσI]; exact hO'.1.1⟩
  have hd : ∀ τ ∈ Icc τ₁ σ, HasDerivWithinAt (fun τ => (P τ).2.1)
      (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ := by
    intro τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      (hw τ hτ).2.mono fun z hz => hz.1
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
  have hpos : ∀ τ ∈ Icc τ₁ σ, 0 < (P τ).2.1 := fun τ hτ => (hw τ hτ).1.1.2.1
  have hA' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := by
    intro τ hτ
    have hF2 : MemF2 B τ := (hBS τ hτ).2.1.2.1
    have := a_le_quarter_of_F2 hF2
    change AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 ≤ 1 / 4 at this
    rwa [extPath_of_le hτ.1] at this
  have hl := lam_le_of_path hd hpos hA' σ hσI
  have hτ1 : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hσ⟩
  refine ymax_ge_of_lam_le ?_ ?_
  · rw [hBlam σ hσI]; exact hpos σ hσI
  · show B.lam σ ≤ B.lam τ₁
    rw [hBlam σ hσI, hBlam τ₁ hτ1]; exact hl

/-- **Layer A7a for `bsCanon`** (strict ramp slope `|f(σ, y)| ≤ 1/5` on `[14, 28]` at a bootstrap time). Premises:
`hN`, `hA`, `hR` — shrinker numbers; `hγ` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution clause; `hBS` — the
premise of `reg_open_statement` (used: `MemG` charts at `σ`, `MemF2` on `[τ₁, σ]`); `hgs2` — the GS-2 conclusion of
layer A5 at `σ`. Member bounds used: only the chart part of `MemG` at `σ` (`IsCharts`: tip chart, ray chart, `link`,
`dir`) and (F2); no B1(c), B2′ or (A) bound, and no slow-manifold (`ψ̂₃`, `ĥ₂`) number. -/
theorem rampSlope_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (τ₁ : ℝ) (τm : EReal)
    (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hgs2 : GSWith S (((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).curve γ) θtip XS 5.40e-4 0.0410) :
    ∀ y ∈ Icc yG0 28, |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).f σ y| ≤ 1 / 5 := by
  have hYt : 700 ≤ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ ∧
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P σ).t ∈ I :=
    ymax_t_bsOfMod S D I γ θtip τ₁ τm P _ _ _ _ ϑ θend K hτm hsol σ hσ hστ hBS
  have hMσ := hBS σ ⟨hσ, le_rfl⟩
  have key := ramp_slope_curve S hN hA hR ((curve_contDiff hγ hYt.2).differentiable (by simp))
    (by linarith [hYt.1]) hMσ.1.2.1 hgs2
  intro y hy
  exact key y hy

/-- **The bootstrap field `reg_open` for `bsCanon` with ONE layer premise (A5 in the GS-2 form).** A7a is
discharged by `rampSlope_bsCanon` (κa = 1/5), A6 by the GS-2 gap. Premises: the standard global ones (`Num.TipS`,
`SigmaTipBox`, `IsCDF`, `SymAbout`, `hτm`, `hsol`, `hP`, `H`), the shrinker facts `ArmEndS`, `ArmRampS`, and
`hGS2 : RegOpenGS2 …` (conclusion of A5). -/
theorem regOpen_bsCanon_gs2 (S : Shrinker) (hN : Hairclip.Num.TipS S) (hA : ArmEndS S) (hR : ArmRampS S)
    (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (htip : SigmaTipBox S) (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hGS2 : RegOpenGS2 S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm)) :
    reg_open_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) :=
  regOpen_bsCanon S hN hA D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H (regOpenA5_of_gs2 hGS2)
    (fun σ hσ hστ hBS => ⟨1 / 5, by norm_num,
      rampSlope_bsCanon S hN hA hR D I γ θtip hγ τ₁ τm P u θ h ϑ θend K hτm hsol σ hσ hστ hBS
        (hGS2 σ hσ hστ hBS)⟩)

end rampfield

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.tip_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_ends

/-- info: 'CWFlow.Hairclip.Glue.link_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms link_curve

/-- info: 'CWFlow.Hairclip.Glue.regWit_open_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regWit_open_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.regWit_open_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regWit_open_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.regOpen_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regOpen_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.ramp_slope_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_slope_curve

/-- info: 'CWFlow.Hairclip.Glue.rampSlope_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampSlope_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.regOpen_bsCanon_gs2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regOpen_bsCanon_gs2

end CWFlow.Hairclip.Glue
