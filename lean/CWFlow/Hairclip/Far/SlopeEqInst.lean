import CWFlow.Hairclip.Far.RayGraphEq
import CWFlow.Hairclip.Glue.ChartReg

/-!
# C5: the Lemma U input `slopeEq_input` from the ray-graph slope equation (`SCOPE_REG_CONT_SLOPE.md` §3, C5)

`PROGRESS_LOG.md` §25 (what `Far/RayGraphEq.lean` proves) and §26 (this module).

* `regionO τ₁ τ' Y₀ Yt = {τ ∈ (τ₁, τ'), Y₀ < y < Yt(τ)}`: open (`isOpen_regionO`) when `Yt` is continuous on
  `(τ₁, τ')` (for `Yt = Ymax = 700λ₁/λ`: `ymax_continuousAt`, from `FrameLaw.lam_deriv` and `λ > 0`), inside
  `regionV`.
* `f_eq_pθ_of_U1dV`: at an interior point of the region, `B.f τ y = ∂_y H(τ, y)` (pointwise version of the first
  conjunct of `U1P.f_smoothV_of_U1dV`, needing members GS, G only at that `τ`).
* `slopeEq_input_of_U1dV` (general `B`): the U-1 (d) conclusion `U1dVConcl` on `[τ₁, σ]` for a path agreeing with
  `B.P` on `(τ₁, σ)`, members GS + G, `t(τ) ∈ I` with `IsCDF I γ`, `λ₁ > 0`, `λ > 0` and `FrameLaw` on `(τ₁, σ)`
  give `LemmaU.slopeEq_input B σ` with `cθ = −Re(rayDir)`. The window `s < ln(379.5λ₁/λ)` lies below
  `ln Ymax = ln(700λ₁/λ)` because `λ₁, λ > 0`; no `λ ≤ λ₁` is needed.
* `slopeEq_input_bsOfMod`: for `B = bsOfMod … P …` (any chart parameters) every premise is discharged from the
  premises of `Glue.smooth_input_bsOfMod` (the modulation solution clause on `[τ₁, σ]`, `B.a ≤ ¼`, `MemReg` on
  `[τ₁, σ]`, `Num.TipS`, `IsCDF`, `SymAbout`, `SigmaTipBox`); `U1dVConcl` via `U1P.U1dV_of_tipS` as in
  `U1P.f_smoothV_of_modulation`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Far

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 Glue

/-- The open part `{τ ∈ (ta, tb), Y₀ < y < Yt(τ)}` of `regionV`. -/
def regionO (ta tb Y₀ : ℝ) (Yt : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo ta tb ∧ Y₀ < p.2 ∧ p.2 < Yt p.1}

theorem regionO_subset {ta tb Y₀ : ℝ} {Yt : ℝ → ℝ} : regionO ta tb Y₀ Yt ⊆ regionV ta tb Y₀ Yt :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩

theorem isOpen_regionO {ta tb Y₀ : ℝ} {Yt : ℝ → ℝ} (hc : ∀ τ ∈ Ioo ta tb, ContinuousAt Yt τ) :
    IsOpen (regionO ta tb Y₀ Yt) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo ta tb :=
    continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hp.1)
  have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, Y₀ < q.2 :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ => Y₀) p).eventually_lt continuous_snd.continuousAt hp.2.1
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < Yt q.1 :=
    continuous_snd.continuousAt.eventually_lt ((hc p.1 hp.1).comp (f := Prod.fst) continuousAt_fst) hp.2.2
  filter_upwards [h1, h2, h3] with q a b c
  exact ⟨a, b, c⟩

/-- `Ymax = 700λ₁/λ` is continuous at `τ` under `FrameLaw B τ` and `λ(τ) > 0`. -/
theorem ymax_continuousAt {B : BSData} {τ : ℝ} (hF : Step3.FrameLaw B τ) (hl : 0 < B.lam τ) :
    ContinuousAt B.Ymax τ := by
  show ContinuousAt (fun σ => 700 * B.lam1 / B.lam σ) τ
  exact continuousAt_const.div hF.lam_deriv.continuousAt hl.ne'

/-- **Pointwise identification `B.f = ∂_y H`** at a point of the region with `14 < Ymax(τ)`, from the U-1 (d)
conclusion and members GS, G at that `τ` (as the first conjunct of `U1P.f_smoothV_of_U1dV`). -/
theorem f_eq_pθ_of_U1dV {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
    {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData}
    (hU : U1dVConcl S γ θtip t lam xi α τ₁ τ' B.Ymax W Θr H)
    {τ y : ℝ} (hτ : τ ∈ Icc τ₁ τ') (hy : y ∈ Icc yG0 (B.Ymax τ)) (hY : yG0 < B.Ymax τ)
    (hP : B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩) (hmem : MemGS S γ θtip B τ ∧ MemG S γ θtip B τ) :
    B.f τ y = pθ H (τ, y) := by
  have hg : GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
      (fun y => B.ϑ (τ, y)) :=
    ⟨hmem.2.1, fun x hx => (hmem.1.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hmem.1.2.2.2 x hx).trans_lt (by norm_num)⟩
  rw [hP] at hg
  have huniq := hU.unique τ hτ _ _ _ _ hg
  have hW : (τ, y) ∈ W := hU.region_sub ⟨hτ, hy⟩
  have hd : DifferentiableAt ℝ H (τ, y) :=
    (hU.H_smooth.contDiffAt (hU.W_open.mem_nhds hW)).differentiableAt (by simp)
  have h1 : HasDerivWithinAt (fun z => B.h (τ, z)) (pθ H (τ, y)) (Icc yG0 (B.Ymax τ)) y :=
    (hasDerivAt_pθ hd).hasDerivWithinAt.congr_of_mem (fun z hz => (huniq z hz).1) hy
  exact h1.derivWithin (uniqueDiffOn_Icc hY y hy)

/-- **C5: `LemmaU.slopeEq_input B σ` from U-1 (d)** (general `B`), with `cθ = −Re(S.rayDir)`.

Hypotheses and producers:
* `hγ : IsCDF I γ` — the flow (C1Main exports it on `Ioo 0 T`; on `Iend` it is G6a, `flowIend_of_gamma0`).
* `hU : U1dVConcl … B.τ₁ σ B.Ymax W Θr H` — conclusion of `U1P.U1dV_holds` / `U1P.U1dV_of_tipS`. Its premises are
  NOT all supplied by `BS`: besides (G) witnesses (from members GS, G) it needs the path ODE on `[τ₁, σ]` in an open
  `𝒪` with smooth coefficients (P2′, G4/G5), `Ymax` continuous and `> 184` on `[τ₁, σ]`. Discharged for
  `bsOfMod` in `slopeEq_input_bsOfMod`.
* `hP` — the path of `hU` is `B.P` (rfl-type identification, e.g. `extPath_of_le` for `bsOfMod`).
* `hmem` — members GS and G (`MemReg`, part of `BS σ`).
* `ht` — `t(τ)` in the flow interval (`P τ ∈ OMod`, first component; G4/G6a).
* `h1 : lam1Pos_input B` — `λ₁ > 0` (`lam1_pos_of_handOff`, G6b).
* `hpos`, `hF` — `λ > 0` and `FrameLaw` on the open interval (`lam_pos_bsOfMod`, `frameLaw_bsOfMod`; G4). -/
theorem slopeEq_input_of_U1dV {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ}
    {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData} {σ : ℝ}
    (hγ : IsCDF I γ)
    (hU : U1dVConcl S γ θtip t lam xi α B.τ₁ σ B.Ymax W Θr H)
    (hP : ∀ τ ∈ Ioo B.τ₁ σ, B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hmem : ∀ τ ∈ Ioo B.τ₁ σ, MemGS S γ θtip B τ ∧ MemG S γ θtip B τ)
    (ht : ∀ τ ∈ Ioo B.τ₁ σ, (B.P τ).t ∈ I)
    (h1 : LemmaU.lam1Pos_input B)
    (hpos : ∀ τ ∈ Ioo B.τ₁ σ, 0 < B.lam τ)
    (hF : ∀ τ ∈ Ioo B.τ₁ σ, Step3.FrameLaw B τ) :
    LemmaU.slopeEq_input B σ := by
  set O := regionO B.τ₁ σ yG0 B.Ymax with hOdef
  have hOo : IsOpen O := isOpen_regionO fun τ hτ => ymax_continuousAt (hF τ hτ) (hpos τ hτ)
  have hfO : ∀ p ∈ O, B.f p.1 p.2 = pθ H p := fun p hp =>
    f_eq_pθ_of_U1dV hU (Ioo_subset_Icc_self hp.1) ⟨hp.2.1.le, hp.2.2.le⟩ (hp.2.1.trans hp.2.2)
      (hP p.1 hp.1) (hmem p.1 hp.1)
  refine ⟨-(S.rayDir).re, abs_cθ_le S, fun τ hτ s hs => ?_⟩
  have hl := hpos τ hτ
  have h1' : (0 : ℝ) < B.lam1 := h1
  have hX : (0 : ℝ) < 379.5 * B.lam1 / B.lam τ := div_pos (mul_pos (by norm_num) h1') hl
  have hes : Real.exp s < 379.5 * B.lam1 / B.lam τ := by
    have := Real.exp_lt_exp.2 hs.2; rwa [Real.exp_log hX] at this
  have hes28 : 28 < Real.exp s := by
    have := Real.exp_lt_exp.2 hs.1; rwa [Real.exp_log (by norm_num)] at this
  have hYτ : 379.5 * B.lam1 / B.lam τ < B.Ymax τ := by
    show _ < 700 * B.lam1 / B.lam τ
    exact div_lt_div_of_pos_right (by linarith) hl
  have hmemO : ((τ, Real.exp s) : ℝ × ℝ) ∈ O :=
    ⟨hτ, show yG0 < Real.exp s by unfold yG0; linarith, show Real.exp s < B.Ymax τ from hes.trans hYτ⟩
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

/-- **C5 for bootstrap data on the modulation path**: `LemmaU.slopeEq_input` for `B = bsOfMod … P …` (any chart
parameters, so also `bsOfHandOff`, `bsCanon`), from exactly the premises of `Glue.smooth_input_bsOfMod`:
* `hN : Num.TipS S`, `htip : SigmaTipBox S` — shrinker numerics (S₁ facts);
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — the flow (G6a on `Iend`);
* `hsol` — the solution clause of `U1P.modulation_bc` on `[τ₁, σ]` (G4/G5: the path stays in `OMod`);
* `ha : B.a ≤ ¼` on `[τ₁, σ]` — from member (F2) (`Glue.a_le_quarter_of_F2`);
* `hreg : MemReg` on `[τ₁, σ]` — members GS and G (part of `BS σ`). -/
theorem slopeEq_input_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    LemmaU.slopeEq_input (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) σ := by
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
  refine slopeEq_input_of_U1dV hγ hU (fun τ hτ => hP τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ => hreg τ (Ioo_subset_Icc_self hτ)) (fun τ hτ => ?_) ?_
    (fun τ hτ => by rw [hBlam τ (Ioo_subset_Icc_self hτ)]; exact (hpath τ (Ioo_subset_Icc_self hτ)).2.2.1)
    (fun τ hτ => frameLaw_bsOfMod_of hτ.1.le (hsol τ (Ioo_subset_Icc_self hτ)).2)
  · rw [hP τ (Ioo_subset_Icc_self hτ)]; exact (hpath τ (Ioo_subset_Icc_self hτ)).2.1
  · show 0 < B.lam τ₁
    rw [hBlam τ₁ hτ1]; exact (hpath τ₁ hτ1).2.2.1

/-- info: 'CWFlow.Hairclip.Far.slopeEq_input_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeEq_input_of_U1dV

/-- info: 'CWFlow.Hairclip.Far.slopeEq_input_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slopeEq_input_bsOfMod

end CWFlow.Hairclip.Far
