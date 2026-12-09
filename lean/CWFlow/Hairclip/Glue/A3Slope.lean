import CWFlow.Hairclip.Far.SlopeEqInst

/-!
# A3 (slope): `SAHypT.slope` on `s ∈ (ln 14, ln 700)` for bootstrap data on the modulation path

`Far.slopeEq_input_of_U1dV` proves the slope equation on Lemma U's moving support `(ln 28, ln(379.5λ₁/λ))`; the
argument is pointwise in `(τ, s)` and only uses `14 < e^s < Ymax(τ)`. Here the same proof is stated for every such
point (`slopeEqAt_of_U1dV`), and instantiated on `(ln 14, ln 700)` (with `700 ≤ Ymax`), which is the range of
`SAHypT.slope` (`SAD1/HypT.lean:42`). `slopeSA_bsOfMod`: the bootstrap-data instance, premises as
`Far.slopeEq_input_bsOfMod`. `cθ = −Re(S.rayDir)` as there.

No sorry/admit/axiom/native_decide; no new fixed-number premise. Records `writeup/lean_wp/TAKEOVER/A3/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.A3

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 Glue Far

/-- **The slope equation at every point `14 < e^s < Ymax(τ)`, `τ ∈ (τ₁, σ)`**, from U-1 (d) (the body of
`Far.slopeEq_input_of_U1dV`, with the `s`-range a hypothesis). -/
theorem slopeEqAt_of_U1dV {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ}
    {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData} {σ : ℝ}
    (hγ : IsCDF I γ)
    (hU : U1dVConcl S γ θtip t lam xi α B.τ₁ σ B.Ymax W Θr H)
    (hP : ∀ τ ∈ Ioo B.τ₁ σ, B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hmem : ∀ τ ∈ Ioo B.τ₁ σ, MemGS S γ θtip B τ ∧ MemG S γ θtip B τ)
    (ht : ∀ τ ∈ Ioo B.τ₁ σ, (B.P τ).t ∈ I)
    (hpos : ∀ τ ∈ Ioo B.τ₁ σ, 0 < B.lam τ)
    (hF : ∀ τ ∈ Ioo B.τ₁ σ, Step3.FrameLaw B τ) :
    ∀ τ ∈ Ioo B.τ₁ σ, ∀ s : ℝ, yG0 < Real.exp s → Real.exp s < B.Ymax τ →
      SA.SlopeEqAt (B.a τ) (B.b τ) (-(S.rayDir).re) (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s := by
  set O := regionO B.τ₁ σ yG0 B.Ymax with hOdef
  have hOo : IsOpen O := isOpen_regionO fun τ hτ => ymax_continuousAt (hF τ hτ) (hpos τ hτ)
  have hfO : ∀ p ∈ O, B.f p.1 p.2 = pθ H p := fun p hp =>
    f_eq_pθ_of_U1dV hU (Ioo_subset_Icc_self hp.1) ⟨hp.2.1.le, hp.2.2.le⟩ (hp.2.1.trans hp.2.2)
      (hP p.1 hp.1) (hmem p.1 hp.1)
  intro τ hτ s hs1 hs2
  have hl := hpos τ hτ
  have hmemO : ((τ, Real.exp s) : ℝ × ℝ) ∈ O := ⟨hτ, hs1, hs2⟩
  have hC : RayGraphChartAt S (frameCurve γ (fun σ => (B.P σ).t) B.lam (fun σ => (B.P σ).xi)) Θr H τ
      (Real.exp s) := by
    refine ⟨O, hOo, hmemO, hU.Θ_smooth.mono fun p hp => hU.region_sub (regionO_subset hp),
      hU.H_smooth.mono fun p hp => hU.region_sub (regionO_subset hp), fun p hp => ?_⟩
    have hg := hU.graph p (regionO_subset hp)
    rw [← hP p.1 hp.1] at hg
    exact hg
  have hE := slopeEqAt_of_rayGraph (t := fun σ => (B.P σ).t) (lam := B.lam) (xi := fun σ => (B.P σ).xi)
    (a := B.a) (b := B.b) hγ (ht τ hτ) hl (hF τ hτ).t_deriv (hF τ hτ).lam_deriv (hF τ hτ).xi_deriv hC
  refine slopeEqAt_congr ?_ hE
  have hcont : Continuous fun q : ℝ × ℝ => ((q.1, Real.exp q.2) : ℝ × ℝ) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  filter_upwards [hcont.continuousAt.eventually_mem (hOo.mem_nhds hmemO)] with q hq
  exact (hfO _ hq).symm

/-- **`SAHypT.slope` for bootstrap data on the modulation path** (any chart parameters, so also `bsCanon`), from the
premises of `Far.slopeEq_input_bsOfMod`. -/
theorem slopeSA_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ τ ∈ Ioo τ₁ σ, ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
      SA.SlopeEqAt ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ)
        ((bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).b τ) cθ
        (fun q : ℝ × ℝ => (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).f q.1 (Real.exp q.2)) τ s := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  rcases le_or_gt σ τ₁ with hle | hlt
  · exact ⟨-(S.rayDir).re, abs_cθ_le S, fun τ hτ => (not_lt.2 hle (hτ.1.trans hτ.2)).elim⟩
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hτ1 : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hlt.le⟩
  have hBlam : ∀ τ ∈ Icc τ₁ σ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hP τ hτ]
  have ha' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := fun τ hτ => by
    have := ha τ hτ
    simp only [hB, bsOfMod] at this
    rwa [extPath_of_le hτ.1] at this
  have hY : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ := by
    intro τ hτ
    have hl := lam_le_of_path (fun τ hτ => (hpath τ hτ).2.2.2.2.1) (fun τ hτ => (hpath τ hτ).2.2.1) ha' τ hτ
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
    · show B.lam τ ≤ B.lam τ₁
      rw [hBlam τ hτ, hBlam τ₁ hτ1]; exact hl
  have hYc : ContinuousOn B.Ymax (Icc τ₁ σ) :=
    ymax_continuousOn (fun τ hτ => ((hpath τ hτ).2.2.2.2.1).continuousWithinAt) (fun τ hτ => (hpath τ hτ).2.2.1)
      hBlam
  have hG : ∀ τ ∈ Icc τ₁ σ, ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ γ) θtip (B.Ymax τ) u θ h ϑ := by
    intro τ hτ
    have hg : GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
        (fun y => B.ϑ (τ, y)) :=
      ⟨(hreg τ hτ).2.1, fun x hx => ((hreg τ hτ).1.2.2.1 x hx).trans_lt (by norm_num),
        fun x hx => ((hreg τ hτ).1.2.2.2 x hx).trans_lt (by norm_num)⟩
    rw [hP τ hτ] at hg
    exact ⟨_, _, _, _, hg⟩
  obtain ⟨W, Θr, H, hU⟩ := U1dV_of_tipS S hN D.toSlowData I γ θtip hγ (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ B.Ymax hlt hYc
    (fun τ hτ => lt_of_lt_of_le (by norm_num) (hY τ hτ)) hpath hG
  have hE := slopeEqAt_of_U1dV (B := B) hγ hU (fun τ hτ => hP τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ => hreg τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ => by rw [hP τ (Ioo_subset_Icc_self hτ)]; exact (hpath τ (Ioo_subset_Icc_self hτ)).2.1)
    (fun τ hτ => by rw [hBlam τ (Ioo_subset_Icc_self hτ)]; exact (hpath τ (Ioo_subset_Icc_self hτ)).2.2.1)
    (fun τ hτ => frameLaw_bsOfMod_of hτ.1.le (hsol τ (Ioo_subset_Icc_self hτ)).2)
  refine ⟨-(S.rayDir).re, abs_cθ_le S, fun τ hτ s hs => hE τ hτ s ?_ ?_⟩
  · have := Real.exp_lt_exp.2 hs.1
    rwa [Real.exp_log (by norm_num)] at this
  · have h1 := Real.exp_lt_exp.2 hs.2
    rw [Real.exp_log (by norm_num)] at h1
    exact h1.trans_le (hY τ (Ioo_subset_Icc_self hτ))

/-- info: 'CWFlow.Hairclip.Glue.A3.slopeEqAt_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeEqAt_of_U1dV

/-- info: 'CWFlow.Hairclip.Glue.A3.slopeSA_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeSA_bsOfMod

end CWFlow.Hairclip.Glue.A3
