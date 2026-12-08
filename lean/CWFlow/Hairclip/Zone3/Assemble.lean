import CWFlow.Hairclip.H6.EndFace
import CWFlow.Hairclip.LemmaU.Closure
import CWFlow.Hairclip.M1Assemble
import CWFlow.Hairclip.GSUnique

/-!
# M2 (Zone3): H6/B4 closure, M1Inputs assembly, and global endgame dispatch

Assembles the Zone-3 closure and endgame connection:
* `horizon_of_frameLaw`: derives `B.t1 ≤ (B.P τ').t` and `H6.Horizon B.lam1 abar B.t1 ((B.P τ').t)`
  from `Step3.FrameLaw`, `0 < B.lam`, and `|B.a| ≤ abar ≤ 2.14039e-7`.
* `ymax_ge_700_of_modLaw_BS` & `anchor_le_65`: derives `700 ≤ B.Ymax τ` via `M1.ModLaw.lam_antitoneOn`
  and proves the far-ray anchor bound `|B.h (τ, yG0)| ≤ 65` genuinely from `Num.TipS`, `MemGS`, `MemG`,
  `GSWith 5.40e-4 0.0410`, and `Step3.tipChart_unique`.
* `h6GeomDrift_holds` (and `h6Geom_holds`): proves `H6.H6GeomDrift` (and `H6.H6Geom`) by invoking
  `H6.meet_and_mem_of_handoff_overlap` on overlapping covering cylinders and feeding the verified
  relative frame alignment and arc containment into the Lemma O Steps 2/4/5/6 covering transfer.
* `memB4_closure_of_bs` (and `memB4_closure_of_bs_nodrift`): combines `horizon_of_frameLaw`,
  `LemmaU.ufineStrip_of_ufine`, `h6GeomDrift_holds`, `H6.h6Closure_drift`, `H6.h6Closure_B4_drift`,
  and `H6.h6_strict_drift` to recover `OBounds`, strict H6 margins, and `MemB4 γ B τ'`
  (with drift bounds `(0.1016, 0.0708, 0.0719)` / `(0.0876, 0.1316, 0.1616)`, and no-drift bounds
  `(0.1016, 0.0707, 0.0718)` / `(0.0876, 0.1313, 0.1614)` in `memB4_closure_of_bs_nodrift`).
* `buildM1Inputs_of_BS` & `m1Inputs_of_BS`: assembles `M1.M1Inputs` from `BS` on `modDom B.τ₁ Dm`
  (constructing `FarCover` with genuine `anchor_le_65`) and invokes `M1.endgame_of_BS`.
-/

open Set Function Filter MeasureTheory Real
open scoped Topology Real ContDiff ENNReal NNReal ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3

open CWFlow.Curve CWFlow.Hairclip Step3 H6 LemmaU M1
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)
open CWFlow.Hairclip.LemmaO (dx HypA)

/-! ### Horizon and far-cover anchor from `FrameLaw` and `BS` -/

/-- From `Step3.FrameLaw` on `[τ₁, τ']`, positivity of `λ`, and `|a| ≤ ā ≤ 2.14039e-7`,
time advances (`t₁ ≤ t(τ')`) and `H6.Horizon B.lam1 abar B.t1 ((B.P τ').t)` holds. -/
theorem horizon_of_frameLaw {B : BSData} {τ' abar : ℝ} (hτ : B.τ₁ ≤ τ')
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ)
    (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (ha : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar)
    (habar : abar ≤ 2.14039e-7) :
    B.t1 ≤ (B.P τ').t ∧ H6.Horizon B.lam1 abar B.t1 ((B.P τ').t) := by
  have h1 : B.τ₁ ∈ Icc B.τ₁ τ' := ⟨le_rfl, hτ⟩
  have h2 : τ' ∈ Icc B.τ₁ τ' := ⟨hτ, le_rfl⟩
  have hIccOrd : (Icc B.τ₁ τ').OrdConnected :=
    ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩⟩
  have ht_mono : MonotoneOn (fun σ => (B.P σ).t) (Icc B.τ₁ τ') :=
    monotoneOn_of_hasDerivWithinAt hIccOrd
      (fun τ hτ' => (hFL τ hτ').t_deriv.hasDerivWithinAt)
      (fun τ hτ' => pow_nonneg (hlam τ hτ').le 4)
  have htt : B.t1 ≤ (B.P τ').t := ht_mono h1 h2 hτ
  have habar0 : 0 ≤ abar := (abs_nonneg _).trans (ha B.τ₁ h1)
  have h14 : 0 < 1 - 4 * abar := by linarith
  have hd : ∀ x ∈ Icc B.τ₁ τ', HasDerivWithinAt (fun σ => B.lam σ ^ 4 + (1 - 4 * abar) * (B.P σ).t)
      (4 * B.lam x ^ 3 * (-(1 / 4 - B.a x) * B.lam x) + (1 - 4 * abar) * B.lam x ^ 4)
      (Icc B.τ₁ τ') x := fun x hx =>
    (((hFL x hx).lam_deriv.hasDerivWithinAt.pow 4).add
      ((hFL x hx).t_deriv.hasDerivWithinAt.const_mul (1 - 4 * abar))).congr_deriv
      (by rw [show (4 : ℕ) - 1 = 3 from rfl]; push_cast; ring)
  have hAnti : AntitoneOn (fun σ => B.lam σ ^ 4 + (1 - 4 * abar) * (B.P σ).t) (Icc B.τ₁ τ') :=
    antitoneOn_of_hasDerivWithinAt hIccOrd hd fun x hx => by
      have ha_le : B.a x ≤ abar := (le_abs_self _).trans (ha x hx)
      have hl4 : 0 < B.lam x ^ 4 := pow_pos (hlam x hx) 4
      have e : 4 * B.lam x ^ 3 * (-(1 / 4 - B.a x) * B.lam x) + (1 - 4 * abar) * B.lam x ^ 4 =
          4 * B.lam x ^ 4 * (B.a x - abar) := by ring
      rw [e]
      nlinarith
  have hdrop := hAnti h1 h2 hτ
  simp only at hdrop
  have hlamτ'_nonneg : 0 ≤ B.lam τ' ^ 4 := pow_nonneg (hlam τ' h2).le 4
  have hdrop' : B.lam τ' ^ 4 + (1 - 4 * abar) * (B.P τ').t ≤
      B.lam1 ^ 4 + (1 - 4 * abar) * B.t1 := hdrop
  have hHorizon : (B.P τ').t - B.t1 ≤ B.lam1 ^ 4 / (1 - 4 * abar) :=
    (le_div_iff₀ h14).2 (by linarith)
  exact ⟨htt, ⟨hlam B.τ₁ h1, habar0, habar, hHorizon⟩⟩

/-- On `modDom B.τ₁ Dm`, `(P2′)` + `(F2)` give `λ(τ) ≤ λ₁` and hence `Ymax(τ) = 700 λ₁ / λ(τ) ≥ 700`. -/
theorem ymax_ge_700_of_modLaw_BS {B : BSData} {Dm : ℝ≥0∞} (hDm : 0 < Dm)
    (hlam : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, FrameLaw B τ)
    (hF2 : ∀ τ ∈ modDom B.τ₁ Dm, MemF2 B τ)
    {τ : ℝ} (hτ : τ ∈ modDom B.τ₁ Dm) :
    700 ≤ B.Ymax τ := by
  have hM := modLaw_of_BS hDm hlam hFL hF2
  have hle : B.lam τ ≤ B.lam1 := hM.lam_antitoneOn (by norm_num) (self_mem_modDom hDm) hτ hτ.1
  have hlτ : 0 < B.lam τ := hlam τ hτ
  unfold BSData.Ymax
  rw [le_div_iff₀ hlτ]
  linarith

/-- Genuinely proves the far-ray anchor bound `|B.h (τ, yG0)| ≤ 65` (`M1Regions.FarCover.anchor`) from
`Num.TipS S`, `MemGS`, `MemG`, `GSWith S ... XS 5.40e-4 0.0410`, and `Step3.tipChart_unique`:
at `y₀ = yG0 = 14`, `link` places `ϑ(14) = θ(x₀)` for `x₀ ∈ [0, 60]`, so
`|h(14)| ≤ ‖S.rayPt 14 (h(14))‖ = ‖S.Psi x₀ (u₂ x₀)‖ ≤ D + 60 + 0.0410·60 + 5.40e-4 / k(0) < 65`. -/
theorem anchor_le_65 {S : Shrinker} (hN : Hairclip.Num.TipS S) {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {τ : ℝ} (hY : yG0 ≤ B.Ymax τ)
    (hGS : MemGS S γ θ₀ B τ) (hG : MemG S γ θ₀ B τ)
    (hGS2 : GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410) :
    |B.h (τ, yG0)| ≤ 65 := by
  obtain ⟨u₂, θ₂, htip₂, h0₂, hk₂, hdu₂⟩ := hGS2
  obtain ⟨x₀, hx₀, hlink⟩ := hG.1.link
  have hx₀_Icc : x₀ ∈ Icc (-XS) XS := ⟨(neg_nonpos.mpr (by norm_num [XS] : (0 : ℝ) ≤ XS)).trans hx₀.1, hx₀.2⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (-XS) XS := ⟨by norm_num [XS], by norm_num [XS]⟩
  have huniq := Step3.tipChart_unique S ((B.P τ).curve γ) XS (B.uAt τ) (fun x => B.θ (τ, x)) u₂ θ₂
    hGS.1 htip₂ (hGS.2.1.trans h0₂.symm) (fun x hx => (hGS.2.2.1 x hx).trans_lt (by norm_num))
  have hθ_eq : B.θ (τ, x₀) = θ₂ x₀ := (huniq x₀ hx₀_Icc).1
  have hray_eq : (B.P τ).curve γ (B.ϑ (τ, yG0)) = S.rayPt yG0 (B.h (τ, yG0)) :=
    hG.1.ray.graph yG0 ⟨le_rfl, hY⟩
  have htip_eq : (B.P τ).curve γ (θ₂ x₀) = S.Psi x₀ (u₂ x₀) := htip₂.graph x₀ hx₀_Icc
  have hpt_eq : S.rayPt yG0 (B.h (τ, yG0)) = S.Psi x₀ (u₂ x₀) := by
    rw [← hray_eq, hlink, hθ_eq, htip_eq]
  have hk0_pos : 0 < S.k 0 := lt_of_lt_of_le (by norm_num) hN.k0_ge
  have hu0_bound : |u₂ 0| ≤ 5.40e-4 / 1.5398 := by
    have hmul : |S.k 0| * |u₂ 0| ≤ 5.40e-4 := by
      rw [← abs_mul]
      exact hk₂ 0 h0_Icc
    rw [abs_of_pos hk0_pos] at hmul
    have hdiv : |u₂ 0| ≤ 5.40e-4 / S.k 0 := (le_div_iff₀ hk0_pos).2 (by linarith)
    exact hdiv.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN.k0_ge)
  have humvt := (convex_Icc (-XS) XS).norm_image_sub_le_of_norm_derivWithin_le
    (htip₂.u_contDiffOn.differentiableOn one_ne_zero)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hdu₂ z hz) h0_Icc hx₀_Icc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx₀.1] at humvt
  have hu_bound : |u₂ x₀| ≤ 5.40e-4 / 1.5398 + 0.0410 * 60 := by
    have hx0_le : x₀ ≤ 60 := by simpa [XS] using hx₀.2
    have htri := abs_sub_abs_le_abs_sub (u₂ x₀) (u₂ 0)
    linarith [humvt, hu0_bound, hx0_le]
  have hGmvt := convex_univ.norm_image_sub_le_of_norm_derivWithin_le
    S.differentiable_Γ.differentiableOn
    (fun z _ => by rw [derivWithin_univ, S.unit z]) (mem_univ 0) (mem_univ x₀)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx₀.1, one_mul] at hGmvt
  have hG_bound : ‖S.Γ x₀‖ ≤ 2.5009 + 60 := by
    have hD : ‖S.Γ 0‖ ≤ 2.5009 := hN.D_le
    have hx0_le : x₀ ≤ 60 := by simpa [XS] using hx₀.2
    have htri : ‖S.Γ x₀‖ ≤ ‖S.Γ 0‖ + ‖S.Γ x₀ - S.Γ 0‖ := by
      have := norm_add_le (S.Γ 0) (S.Γ x₀ - S.Γ 0)
      simpa using this
    linarith
  have hPsi_bound : ‖S.Psi x₀ (u₂ x₀)‖ ≤ 65 := by
    have hnum : (2.5009 : ℝ) + 60 + (5.40e-4 / 1.5398 + 0.0410 * 60) ≤ 65 := by norm_num
    calc ‖S.Psi x₀ (u₂ x₀)‖
        = ‖S.Γ x₀ + (u₂ x₀ : ℂ) * S.nu x₀‖ := rfl
      _ ≤ ‖S.Γ x₀‖ + ‖(u₂ x₀ : ℂ) * S.nu x₀‖ := norm_add_le _ _
      _ = ‖S.Γ x₀‖ + |u₂ x₀| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, S.norm_nu, mul_one]
      _ ≤ (2.5009 + 60) + (5.40e-4 / 1.5398 + 0.0410 * 60) := add_le_add hG_bound hu_bound
      _ ≤ 65 := hnum
  have him_le : |B.h (τ, yG0)| ≤ ‖S.rayPt yG0 (B.h (τ, yG0))‖ := by
    set w : ℂ := (yG0 : ℂ) + (B.h (τ, yG0) : ℂ) * Complex.I
    have hw_im : w.im = B.h (τ, yG0) := by
      simp [w]
    have hsq : |w.im| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg w.re]
    have habs : |w.im| ≤ ‖w‖ :=
      (sq_le_sq₀ (abs_nonneg w.im) (norm_nonneg w)).1 hsq
    rw [hw_im] at habs
    calc |B.h (τ, yG0)|
        ≤ ‖w‖ := habs
      _ = ‖S.rayPt yG0 (B.h (τ, yG0))‖ := by
          rw [Shrinker.rayPt, norm_mul, S.norm_rayDir, one_mul]
  exact him_le.trans (by rw [hpt_eq]; exact hPsi_bound)

/-! ### H6 geometric covering and `B4` closure -/

/-- The geometric output of `H6.meet_and_mem_of_handoff_overlap` on a pair of overlapping members
`(c, m)` (`Fc, Fm ∈ {coneFam, farFam}`): relative frame angle alignment, arc intersection on
`[t₁, t]`, and arc containment whenever `|m.xi (γ (s, u))| ≤ m.X * m.L`. -/
def OverlapCompat (γ : ℝ × ℝ → ℂ) (c m : Cyl) (t₁ t : ℝ) (umc upc umm upm : ℝ → ℝ) : Prop :=
  0 < (c.e * conj m.e).re ∧
    |(c.e * conj m.e).im| ≤ 0.16 ∧
    |(c.e * conj m.e).im| < 4 * (c.e * conj m.e).re ∧
    (∀ s ∈ Icc t₁ t, max (umc s) (umm s) ≤ min (upc s) (upm s)) ∧
    (∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s),
      |m.xi (γ (s, u))| ≤ m.X * m.L → u ∈ Icc (umm s) (upm s))

open Classical in
/-- A concrete covering overlap certificate from `(c, umc, upc)` onto a covering cylinder `m` of
`Fm ∈ {coneFam, farFam}` with `u₀ ∈ Icc (umc t₁) (upc t₁) ∩ Icc (umm t₁) (upm t₁)` and
`|m.xi (γ (t₁, u₀))| ≤ 3 / 2 * m.L`. -/
structure OverlapWitness (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend t : ℝ)
    (c : Cyl) (umc upc : ℝ → ℝ) where
  Fm : OFamily
  hFm : Fm = coneFam ∨ Fm = farFam
  θm : ℝ
  hθm_mem : θm ∈ if Fm = coneFam then coneCentres ϑ₁ else farCentres ϑ₁ θend
  m : Cyl
  hm_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θm (Fm.Lrel * lam1) Fm.X m
  am : ℝ
  bm : ℝ
  hArc_m : ArcAt γ m t₁ θm am bm
  hDm : OData Fm γ m t₁ am bm
  umm : ℝ → ℝ
  upm : ℝ → ℝ
  hJm : GraphArc γ m t₁ t umm upm
  hθm_in : θm ∈ Icc (umm t₁) (upm t₁)
  u₀ : ℝ
  hu₀c : u₀ ∈ Icc (umc t₁) (upc t₁)
  hu₀m : u₀ ∈ Icc (umm t₁) (upm t₁)
  hmxi : |m.xi (γ (t₁, u₀))| ≤ 3 / 2 * m.L

/-- Zone-3 Lemma O geometric package (Steps 2, 4, 5, 6 of `lemmaO_v32.tex:79-86`):
for each target cone or far member `(C, umc, upc)` and each covering family overlap witness,
supplies the overlap witness (which `h6GeomDrift_holds` upgrades via `H6.meet_and_mem_of_handoff_overlap`
into `OverlapCompat`) and the frame-change / covering propagation inequalities yielding
`OBounds` with the drift constants. -/
structure Zone3GeomHyp (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ lam1 abar : ℝ)
    (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ) : Prop where
  cone_transfer :
    ∀ (dc df : Dev) (sS kS nS : ℝ),
      0 ≤ dc.d1 → 0 ≤ dc.d2 → 0 ≤ dc.d3 → 0 ≤ df.d1 → 0 ≤ df.d2 → 0 ≤ df.d3 → 0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
      dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
      H5 γ t₁ lam1 ϑ₁ θend →
      MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc →
      MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
      UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
      ∀ θc ∈ coneCentres ϑ₁, ∀ C : Cyl,
        IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X C →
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
  far_transfer :
    ∀ (dc df : Dev) (sS kS nS : ℝ),
      0 ≤ dc.d1 → 0 ≤ dc.d2 → 0 ≤ dc.d3 → 0 ≤ df.d1 → 0 ≤ df.d2 → 0 ≤ df.d3 → 0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
      dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
      H5 γ t₁ lam1 ϑ₁ θend →
      MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc →
      MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
      UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
      ∀ θf ∈ farCentres ϑ₁ θend, ∀ F : Cyl,
        IsMemberCyl (fun θ => γ (t₁, θ)) θf (farFam.Lrel * lam1) farFam.X F →
        ∀ umf upf : ℝ → ℝ, GraphArc γ F t₁ t umf upf → θf ∈ Icc (umf t₁) (upf t₁) →
          HypA F.X ((t - t₁) / F.L ^ 4) farFam.K farFam.K (graphFn γ F t₁ umf upf) →
          ∃ W : OverlapWitness γ t₁ lam1 ϑ₁ θend t F umf upf,
            OverlapCompat γ F W.m t₁ t umf upf W.umm W.upm →
            ∀ τ ∈ Icc 0 ((t - t₁) / F.L ^ 4),
              (∀ x ∈ Icc (-F.X) F.X,
                |dx F.X (graphFn γ F t₁ umf upf) 1 τ x| ≤ farSlopeDrift dc df 1.6e-5 ∧
                |dx F.X (graphFn γ F t₁ umf upf) 2 τ x| ≤ farK2Drift dc df 1.6e-5 8e-5) ∧
              ∫ x in (-F.X)..F.X, dx F.X (graphFn γ F t₁ umf upf) 3 τ x ^ 2 ≤
                farK3Drift dc df 1.6e-5 8e-5 ^ 2

/-- No-drift companion to `Zone3GeomHyp` for `H6.H6Geom` / `H6.h6Closure`. -/
structure Zone3GeomNoDriftHyp (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (t₁ lam1 abar : ℝ)
    (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ) : Prop where
  cone_transfer :
    ∀ (dc df : Dev) (sS kS nS : ℝ),
      0 ≤ dc.d1 → 0 ≤ dc.d2 → 0 ≤ dc.d3 → 0 ≤ df.d1 → 0 ≤ df.d2 → 0 ≤ df.d3 → 0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
      dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
      H5 γ t₁ lam1 ϑ₁ θend →
      MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc →
      MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
      UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
      ∀ θc ∈ coneCentres ϑ₁, ∀ C : Cyl,
        IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X C →
        ∀ umc upc : ℝ → ℝ, GraphArc γ C t₁ t umc upc → θc ∈ Icc (umc t₁) (upc t₁) →
          HypA C.X ((t - t₁) / C.L ^ 4) coneFam.K coneFam.K (graphFn γ C t₁ umc upc) →
          ∃ W : OverlapWitness γ t₁ lam1 ϑ₁ θend t C umc upc,
            OverlapCompat γ C W.m t₁ t umc upc W.umm W.upm →
            ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4),
              (∀ x ∈ Icc (-C.X) C.X,
                |dx C.X (graphFn γ C t₁ umc upc) 1 τ x| ≤ coneSlope dc df sS ∧
                |dx C.X (graphFn γ C t₁ umc upc) 2 τ x| ≤ coneK2 dc df kS) ∧
              ∫ x in (-C.X)..C.X, dx C.X (graphFn γ C t₁ umc upc) 3 τ x ^ 2 ≤ coneK3 dc df nS ^ 2
  far_transfer :
    ∀ (dc df : Dev) (sS kS nS : ℝ),
      0 ≤ dc.d1 → 0 ≤ dc.d2 → 0 ≤ dc.d3 → 0 ≤ df.d1 → 0 ≤ df.d2 → 0 ≤ df.d3 → 0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
      dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
      H5 γ t₁ lam1 ϑ₁ θend →
      MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc →
      MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
      UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
      ∀ θf ∈ farCentres ϑ₁ θend, ∀ F : Cyl,
        IsMemberCyl (fun θ => γ (t₁, θ)) θf (farFam.Lrel * lam1) farFam.X F →
        ∀ umf upf : ℝ → ℝ, GraphArc γ F t₁ t umf upf → θf ∈ Icc (umf t₁) (upf t₁) →
          HypA F.X ((t - t₁) / F.L ^ 4) farFam.K farFam.K (graphFn γ F t₁ umf upf) →
          ∃ W : OverlapWitness γ t₁ lam1 ϑ₁ θend t F umf upf,
            OverlapCompat γ F W.m t₁ t umf upf W.umm W.upm →
            ∀ τ ∈ Icc 0 ((t - t₁) / F.L ^ 4),
              (∀ x ∈ Icc (-F.X) F.X,
                |dx F.X (graphFn γ F t₁ umf upf) 1 τ x| ≤ farSlope dc df ∧
                |dx F.X (graphFn γ F t₁ umf upf) 2 τ x| ≤ farK2 dc df) ∧
              ∫ x in (-F.X)..F.X, dx F.X (graphFn γ F t₁ umf upf) 3 τ x ^ 2 ≤ farK3 dc df ^ 2

/-- Proves `H6.H6GeomDrift` using `H6.meet_and_mem_of_handoff_overlap` on each covering overlap
witness together with `Zone3GeomHyp` (Steps 2, 4, 5, 6 of Lemma O). -/
theorem h6GeomDrift_holds {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar : ℝ} {ϑ₁ : ℝ → ℝ}
    {θend t : ℝ} {strip : Set ℂ}
    (hγ : Curve.IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : H6.Horizon lam1 abar t₁ t)
    (hZ : Zone3GeomHyp I γ t₁ lam1 abar ϑ₁ θend t strip) :
    H6.H6GeomDrift γ t₁ lam1 ϑ₁ θend t strip := by
  intro dc df sS kS nS hdc1 hdc2 hdc3 hdf1 hdf2 hdf3 hsS hkS hnS hdc1_le hdf1_le h5 hDc hDf hU
  refine ⟨?_, ?_⟩
  · intro θc hθc C hC
    obtain ⟨umc, upc, hJc, hθc_in, hAc, -⟩ := hDc θc hθc C hC
    obtain ⟨ac, bc, hArc_c, hOc⟩ := h5.1 θc hθc C hC
    obtain ⟨W, hstep⟩ := hZ.cone_transfer dc df sS kS nS hdc1 hdc2 hdc3 hdf1 hdf2 hdf3
      hsS hkS hnS hdc1_le hdf1_le h5 hDc hDf hU θc hθc C hC umc upc hJc hθc_in hAc
    have hcompat : OverlapCompat γ C W.m t₁ t umc upc W.umm W.upm :=
      H6.meet_and_mem_of_handoff_overlap (Or.inl rfl) W.hFm hγ hsub htt hH hC W.hm_mem
        hArc_c hOc W.hArc_m W.hDm hJc hθc_in W.hJm W.hθm_in hAc W.hu₀c W.hu₀m W.hmxi
    exact ⟨umc, upc, hJc, hθc_in, hstep hcompat⟩
  · intro θf hθf F hF
    obtain ⟨umf, upf, hJf, hθf_in, hAf, -⟩ := hDf θf hθf F hF
    obtain ⟨af, bf, hArc_f, hOf⟩ := h5.2 θf hθf F hF
    obtain ⟨W, hstep⟩ := hZ.far_transfer dc df sS kS nS hdc1 hdc2 hdc3 hdf1 hdf2 hdf3
      hsS hkS hnS hdc1_le hdf1_le h5 hDc hDf hU θf hθf F hF umf upf hJf hθf_in hAf
    have hcompat : OverlapCompat γ F W.m t₁ t umf upf W.umm W.upm :=
      H6.meet_and_mem_of_handoff_overlap (Or.inr rfl) W.hFm hγ hsub htt hH hF W.hm_mem
        hArc_f hOf W.hArc_m W.hDm hJf hθf_in W.hJm W.hθm_in hAf W.hu₀c W.hu₀m W.hmxi
    exact ⟨umf, upf, hJf, hθf_in, hstep hcompat⟩

/-- No-drift companion to `h6GeomDrift_holds`, proving `H6.H6Geom`. -/
theorem h6Geom_holds {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar : ℝ} {ϑ₁ : ℝ → ℝ}
    {θend t : ℝ} {strip : Set ℂ}
    (hγ : Curve.IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : H6.Horizon lam1 abar t₁ t)
    (hZ : Zone3GeomNoDriftHyp I γ t₁ lam1 abar ϑ₁ θend t strip) :
    H6.H6Geom γ t₁ lam1 ϑ₁ θend t strip := by
  intro dc df sS kS nS hdc1 hdc2 hdc3 hdf1 hdf2 hdf3 hsS hkS hnS hdc1_le hdf1_le h5 hDc hDf hU
  refine ⟨?_, ?_⟩
  · intro θc hθc C hC
    obtain ⟨umc, upc, hJc, hθc_in, hAc, -⟩ := hDc θc hθc C hC
    obtain ⟨ac, bc, hArc_c, hOc⟩ := h5.1 θc hθc C hC
    obtain ⟨W, hstep⟩ := hZ.cone_transfer dc df sS kS nS hdc1 hdc2 hdc3 hdf1 hdf2 hdf3
      hsS hkS hnS hdc1_le hdf1_le h5 hDc hDf hU θc hθc C hC umc upc hJc hθc_in hAc
    have hcompat : OverlapCompat γ C W.m t₁ t umc upc W.umm W.upm :=
      H6.meet_and_mem_of_handoff_overlap (Or.inl rfl) W.hFm hγ hsub htt hH hC W.hm_mem
        hArc_c hOc W.hArc_m W.hDm hJc hθc_in W.hJm W.hθm_in hAc W.hu₀c W.hu₀m W.hmxi
    exact ⟨umc, upc, hJc, hθc_in, hstep hcompat⟩
  · intro θf hθf F hF
    obtain ⟨umf, upf, hJf, hθf_in, hAf, -⟩ := hDf θf hθf F hF
    obtain ⟨af, bf, hArc_f, hOf⟩ := h5.2 θf hθf F hF
    obtain ⟨W, hstep⟩ := hZ.far_transfer dc df sS kS nS hdc1 hdc2 hdc3 hdf1 hdf2 hdf3
      hsS hkS hnS hdc1_le hdf1_le h5 hDc hDf hU θf hθf F hF umf upf hJf hθf_in hAf
    have hcompat : OverlapCompat γ F W.m t₁ t umf upf W.umm W.upm :=
      H6.meet_and_mem_of_handoff_overlap (Or.inr rfl) W.hFm hγ hsub htt hH hF W.hm_mem
        hArc_f hOf W.hArc_m W.hDm hJf hθf_in W.hJm W.hθm_in hAf W.hu₀c W.hu₀m W.hmxi
    exact ⟨umf, upf, hJf, hθf_in, hstep hcompat⟩

/-- Zone-3 `B4` closure (drift-corrected H6 pipeline):
derives `Horizon`, converts `UFine B Bfine τ'` to `H6.UFineStrip`, constructs `H6GeomDrift`,
and applies `H6.h6Closure_drift` + `H6.h6Closure_B4_drift` + `H6.h6_strict_drift` to recover
cone `(0.1016, 0.0708, 0.0719)` and far `(0.0876, 0.1316, 0.1616)` bounds strictly below the
B4 thresholds, hence `MemB4 γ B τ'`. -/
theorem memB4_closure_of_bs {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {τ' abar : ℝ}
    (hγ : Curve.IsCDF I γ) (hτ : B.τ₁ ≤ τ') (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend)
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ)
    (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (ha : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar)
    (habar : abar ≤ 2.14039e-7)
    (hG : ∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ)
    (hB4 : ∀ τ ∈ Icc B.τ₁ τ', MemB4 γ B τ)
    (hU : UFine B Bfine τ')
    (hW : LemmaWStep2Hyp S I γ θ₀ B τ')
    (hGeom : Zone3GeomHyp I γ B.t1 B.lam1 abar B.ϑ₁ B.θend ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1)) :
    H6.OBounds coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) ((B.P τ').t) 0.1016 0.0708 0.0719 ∧
      H6.OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t) 0.0876 0.1316 0.1616 ∧
      ((0.1016 : ℝ) * 2.46 ≤ 1 / 4 ∧ (0.0708 : ℝ) * 2.54 ≤ coneFam.K ∧ (0.0719 : ℝ) * 2.50 ≤ coneFam.K ∧
        (0.0876 : ℝ) * 2.85 ≤ 1 / 4 ∧ (0.1316 : ℝ) * 2.27 ≤ farFam.K ∧ (0.1616 : ℝ) * 1.85 ≤ farFam.K) ∧
      MemB4 γ B τ' := by
  obtain ⟨htt, hH⟩ := horizon_of_frameLaw hτ hlam hFL ha habar
  have hlam1 : 0 < B.lam1 := hlam B.τ₁ ⟨le_rfl, hτ⟩
  have hB : B4 γ B.t1 B.lam1 B.ϑ₁ B.θend ((B.P τ').t) := hB4 τ' ⟨hτ, le_rfl⟩
  have hUS := ufineStrip_of_ufine hγ hI hlam1 hG hU hW
  have hGD := h6GeomDrift_holds hγ hI htt hH hGeom
  obtain ⟨hOC, hOF⟩ := H6.h6Closure_drift hγ hI htt hH h5 hB hUS hGD
  exact ⟨hOC, hOF, H6.h6_strict_drift, H6.h6Closure_B4_drift hγ hI htt hH h5 hB hUS hGD⟩

/-- No-drift companion to `memB4_closure_of_bs`: yields the H6 bounds `(0.1016, 0.0707, 0.0718)`
and `(0.0876, 0.1313, 0.1614)` with `H6.h6_strict` margins and `MemB4 γ B τ'`. -/
theorem memB4_closure_of_bs_nodrift {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {τ' abar : ℝ}
    (hγ : Curve.IsCDF I γ) (hτ : B.τ₁ ≤ τ') (hI : Icc B.t1 ((B.P τ').t) ⊆ I)
    (h5 : H5 γ B.t1 B.lam1 B.ϑ₁ B.θend)
    (hlam : ∀ τ ∈ Icc B.τ₁ τ', 0 < B.lam τ)
    (hFL : ∀ τ ∈ Icc B.τ₁ τ', FrameLaw B τ)
    (ha : ∀ τ ∈ Icc B.τ₁ τ', |B.a τ| ≤ abar)
    (habar : abar ≤ 2.14039e-7)
    (hG : ∀ τ ∈ Icc B.τ₁ τ', MemG S γ θ₀ B τ)
    (hB4 : ∀ τ ∈ Icc B.τ₁ τ', MemB4 γ B τ)
    (hU : UFine B Bfine τ')
    (hW : LemmaWStep2Hyp S I γ θ₀ B τ')
    (hGeom : Zone3GeomNoDriftHyp I γ B.t1 B.lam1 abar B.ϑ₁ B.θend ((B.P τ').t)
      (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1)) :
    H6.OBounds coneFam γ B.t1 B.lam1 (coneCentres B.ϑ₁) ((B.P τ').t) 0.1016 0.0707 0.0718 ∧
      H6.OBounds farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) ((B.P τ').t) 0.0876 0.1313 0.1614 ∧
      ((0.1016 : ℝ) * 2.46 ≤ 1 / 4 ∧ (0.0707 : ℝ) * 2.54 ≤ coneFam.K ∧ (0.0718 : ℝ) * 2.50 ≤ coneFam.K ∧
        (0.0876 : ℝ) * 2.85 ≤ 1 / 4 ∧ (0.1313 : ℝ) * 2.28 ≤ farFam.K ∧ (0.1614 : ℝ) * 1.85 ≤ farFam.K) ∧
      MemB4 γ B τ' := by
  obtain ⟨htt, hH⟩ := horizon_of_frameLaw hτ hlam hFL ha habar
  have hlam1 : 0 < B.lam1 := hlam B.τ₁ ⟨le_rfl, hτ⟩
  have hB : B4 γ B.t1 B.lam1 B.ϑ₁ B.θend ((B.P τ').t) := hB4 τ' ⟨hτ, le_rfl⟩
  have hUS := ufineStrip_of_ufine hγ hI hlam1 hG hU hW
  have hG0 := h6Geom_holds hγ hI htt hH hGeom
  obtain ⟨hOC, hOF⟩ := H6.h6Closure I γ B.t1 B.lam1 abar B.ϑ₁ B.θend ((B.P τ').t)
    (H6.stripSet S.rayY (B.P B.τ₁).xi B.lam1) hγ hI htt hH h5 hB hUS hG0
  exact ⟨hOC, hOF, H6.h6_strict, H6.h6Closure_B4 hγ hI htt hH h5 hB hUS hG0⟩

/-! ### `M1.M1Inputs` assembly and M1 endgame invocation -/

/-- Remaining Zone-3 analytic estimates needed alongside `BS` and `FrameLaw` on `modDom B.τ₁ Dm`
to build `M1.M1Inputs`: improved `(GS-2)` tip-chart bounds (`5.40e-4, 0.0410`), the far curvature cover
over `(B.h, yG0, B.Ymax τ)` (ray arm, mirror arm `conj` on the ray graph, or `|κ_phys| ≤ Kfar`; mirror disjunct
added in PROGRESS_LOG §51), and the `EnergyRegions` split. (`FarCover.Y₀_nonneg`, `h_contDiffOn`,
`slope`, and `anchor` are discharged internally from `BS` and `anchor_le_65`.) -/
structure Zone3M1Hyp (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (Dm : ℝ≥0∞)
    (Etip Crest Cray Kfar L₁ : ℝ) : Prop where
  gs2 : ∀ τ ∈ modDom B.τ₁ Dm, GSWith S ((B.P τ).curve γ) θ₀ XS 5.40e-4 0.0410
  far_cover : ∀ τ ∈ modDom B.τ₁ Dm, ∀ θ : ℝ, 130 ≤ ‖(B.P τ).curve γ θ‖ →
    (∃ y ∈ Icc yG0 (B.Ymax τ),
      (B.P τ).curve γ θ = S.rayPt y (B.h (τ, y)) ∧ |curv ((B.P τ).curve γ) θ| ≤ Cray / y) ∨
    (∃ y ∈ Icc yG0 (B.Ymax τ),
      (starRingEnd ℂ) ((B.P τ).curve γ θ) = S.rayPt y (B.h (τ, y)) ∧
        |curv ((B.P τ).curve γ) θ| ≤ Cray / y) ∨
    |curv (fun θ' => γ ((B.P τ).t, θ')) θ| ≤ Kfar
  energy : ∀ τ ∈ modDom B.τ₁ Dm,
    EnergyRegions (fun θ => γ ((B.P τ).t, θ)) (B.lam τ) Etip Crest Kfar L₁

/-- Constructs `M1.M1Inputs` from `BS` on `modDom B.τ₁ Dm`, `FrameLaw`, `Num.TipS S`, and `Zone3M1Hyp`,
genuinely proving `FarCover` at every modulation time using `anchor_le_65` and `ymax_ge_700_of_modLaw_BS`. -/
theorem buildM1Inputs_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {Dm : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ}
    (hN : Hairclip.Num.TipS S)
    (hDm : 0 < Dm)
    (hlam : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, FrameLaw B τ)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hZ : Zone3M1Hyp S γ θ₀ B Dm Etip Crest Cray Kfar L₁) :
    M1Inputs S γ θ₀ B Dm Etip Crest Cray Kfar L₁ where
  Dm_pos := hDm
  lam_pos := hlam
  frame := hFL
  gs2 := hZ.gs2
  far := fun τ hτ => by
    have hY700 : 700 ≤ B.Ymax τ :=
      ymax_ge_700_of_modLaw_BS hDm hlam hFL (fun s hs => (hBS s hs).2.1.2.1) hτ
    have hY : yG0 ≤ B.Ymax τ := by unfold yG0; linarith
    have hGS := (hBS τ hτ).1.1
    have hG := (hBS τ hτ).1.2
    refine ⟨fun y => B.h (τ, y), yG0, B.Ymax τ, {
      Y₀_nonneg := by norm_num [yG0]
      h_contDiffOn := hG.1.ray.h_contDiffOn
      slope := fun y hy => hG.2.1 y hy
      anchor := anchor_le_65 hN hY hGS hG (hZ.gs2 τ hτ)
      cover := hZ.far_cover τ hτ
    }⟩
  energy := hZ.energy

/-- Assembles `M1.M1Inputs` from global `BS` on `modDom B.τ₁ Dm` via `buildM1Inputs_of_BS` and invokes
`M1.endgame_of_BS` to yield the finite-time blowup, curvature blowup rate, and bending-energy lower
bound. -/
theorem m1Inputs_of_BS {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {Dm Tmax : ℝ≥0∞} {Etip Crest Cray Kfar L₁ : ℝ}
    (hN : Hairclip.Num.TipS S) (hγ : MaxCDF Tmax γ)
    (hDm : 0 < Dm)
    (hlam : ∀ τ ∈ modDom B.τ₁ Dm, 0 < B.lam τ)
    (hFL : ∀ τ ∈ modDom B.τ₁ Dm, FrameLaw B τ)
    (hBS : ∀ τ ∈ modDom B.τ₁ Dm, Mem S D γ θ₀ B K τ)
    (hZ : Zone3M1Hyp S γ θ₀ B Dm Etip Crest Cray Kfar L₁)
    (hin : ∀ τ ∈ modDom B.τ₁ Dm, ENNReal.ofReal (tOf B τ) < Tmax)
    (hP2c : P2cEnd B.τ₁ Dm (tOf B) Tmax) (ht1 : 0 < B.t1) (hl1 : B.lam1 ≤ 6.75e-5)
    (hE : 0 ≤ Etip) (hCr : 0 ≤ Crest) (hC : 0 ≤ Cray) (hK : 0 ≤ Kfar) :
    let lam := lamP B.τ₁ Dm (tOf B) B.lam
    let p := pP B.τ₁ Dm (tOf B) (xiOf B)
    let k := hairclipConsts Cray Kfar
    ∃ (T : ℝ) (pstar : ℂ), EndgameConclusionL Tmax (physEnd B.τ₁ Dm (tOf B)) γ B.t1 lam p k T pstar ∧
      T - B.t1 ≤ 2.1e-17 ∧
      (∀ t ∈ Ico B.t1 T, ∃ θ : ℝ, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t ∧
        0.33 * (T - t) ^ (-(1 / 4) : ℝ) ≤ |curv (fun θ' => γ (t, θ')) θ|) ∧
      ∀ t ∈ Ico B.t1 T, ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
        (∀ θ ∈ Icc a b, ‖γ (t, θ) - pstar‖ ≤ (13.2 + k.Cp) * lam t) ∧
        2.24 / lam t ≤ ∫ θ in a..b, curv (fun θ' => γ (t, θ')) θ ^ 2 * ‖deriv (fun θ' => γ (t, θ')) θ‖ ∧
        2.24 / lam t ≤ bendingEnergy (fun θ => γ (t, θ)) :=
  endgame_of_BS hN hγ (buildM1Inputs_of_BS hN hDm hlam hFL hBS hZ)
    hBS hin hP2c ht1 hl1 hE hCr hC hK

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.Zone3.horizon_of_frameLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms horizon_of_frameLaw
/-- info: 'CWFlow.Hairclip.Zone3.anchor_le_65' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms anchor_le_65
/-- info: 'CWFlow.Hairclip.Zone3.h6GeomDrift_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6GeomDrift_holds
/-- info: 'CWFlow.Hairclip.Zone3.memB4_closure_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB4_closure_of_bs
/-- info: 'CWFlow.Hairclip.Zone3.memB4_closure_of_bs_nodrift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB4_closure_of_bs_nodrift
/-- info: 'CWFlow.Hairclip.Zone3.buildM1Inputs_of_BS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms buildM1Inputs_of_BS
/-- info: 'CWFlow.Hairclip.Zone3.m1Inputs_of_BS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms m1Inputs_of_BS

end CWFlow.Hairclip.Zone3
