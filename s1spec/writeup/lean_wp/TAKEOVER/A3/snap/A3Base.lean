import CWFlow.Hairclip.Glue.ModHypRep
import CWFlow.Hairclip.TipRay.CanonBS
import CWFlow.Hairclip.U1P.U1DGlue
import CWFlow.Hairclip.EI.SupsInterp

/-!
# A3 (base): the `SAHypT` fields of `bsCanon` that follow from `BS(σ)` at every `σ` (incl. `σ = τ₁`)

Track A3 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.5 (A5). Rule R1: every producer below works for `σ = τ₁` (no U-1
window chart is needed there; where the window chart `Traj.pathChart_bsCanon` is used, the case `σ = τ₁` is done by
hand).

* window facts under `BS(σ)`: `t(τ) ∈ I`, `λ(τ) > 0`, `700 ≤ Ymax(τ)`, `λ(τ) ≤ λ₁`, `λ₁ > 0`;
* `hrepU_bsCanon`: a **smooth** representative `ū` of `u(τ)` on `[−60, 60]` (`tipChartExt`), with `wOf D α ū` in
  `EIReg` and `E02Tip` (the smooth form of `Traj.hrep_bsCanon`, needed by the one-time chart layer of `TipRay/CanonBS`);
* `SAHypT` fields: `smooth` (`smoothSA_bsCanon`), `u_smooth` (`uSmooth_bsCanon`), `alpha_smooth`
  (`alphaSmooth_bsCanon`), `alpha_le`, `lam_peak`, `ab` (`ab_bsCanon`, from A2 `modSharp_bs_at`), `alpha_mod`
  (`alphaMod_bsCanon`, the law of the solution clause + `modSharp_bs_at`), `chart` (`chart_bsCanon`, one-time
  `TipRay.rampChartC_of_Lam` at every `τ`), `interp` (`interp_bsCanon`, `EI.interp_statement_proof`), `sigmaTip`.

No sorry/admit/axiom/native_decide; no new fixed-number premise. Records `writeup/lean_wp/TAKEOVER/A3/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.A3

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-! ### Window facts -/

/-- `B.P τ = toFP (P τ)` for `τ ≥ τ₁`. -/
theorem P_eq {τ : ℝ} (hτ : τ₁ ≤ τ) :
    (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ = toFP (P τ) := bsOfMod_P_of_le hτ

/-- `α(τ) = (P τ).α` for `τ ≥ τ₁`. -/
theorem alpha_eq {τ : ℝ} (hτ : τ₁ ≤ τ) :
    (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2 := by
  show ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).alpha = _
  rw [P_eq hτ]; rfl

/-- `λ(τ) = (P τ).λ` for `τ ≥ τ₁`. -/
theorem lam_eq {τ : ℝ} (hτ : τ₁ ≤ τ) :
    (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ = (P τ).2.1 := by
  show ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).P τ).lam = _
  rw [P_eq hτ]; rfl

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- `λ(τ) > 0` on a window. -/
theorem lam_pos_win {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    0 < (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ := by
  rw [lam_eq hτ.1]
  exact (hsol_window (D := D) hτm hsol hσ τ hτ).1.1.2.1

include hτm hsol in
/-- `λ₁ > 0`. -/
theorem lam1_pos_win {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) (hle : τ₁ ≤ σ) :
    0 < (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 :=
  lam_pos_win (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hτm hsol hσ ⟨le_rfl, hle⟩

include hτm hsol in
/-- `700 ≤ Ymax(τ)` on a window under `BS(σ)` (member (F2), `Traj.ymax_ge_700_window_bsOfMod`). -/
theorem ymax_win {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) : 700 ≤ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax τ := by
  have hsw := hsol_window (D := D) hτm hsol hσ
  exact ymax_ge_700_window_bsOfMod (fun τ' hτ' => hsw τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩)
    (fun τ' hτ' => (hBS τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩).2.1.2.1) hτ.1

include hτm hsol in
/-- `λ(τ) ≤ λ₁` on a window under `BS(σ)`. -/
theorem lam_le_win {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ) :
    (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ ≤
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 := by
  have hY := ymax_win hτm hsol hσ hBS hτ
  have hl := lam_pos_win (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hτm hsol hσ hτ
  unfold BSData.Ymax at hY
  rw [le_div_iff₀ hl] at hY
  linarith

/-! ### A smooth representative of `u(τ)` -/

/-- **A smooth representative of `u(τ)`** on `[−60, 60]` (`tipChartExt`, member GS, `P τ ∈ 𝒪`), with the regularity
of `wOf D α ū` (`eiReg_wOf_of_contDiff`). Any `τ ≥ τ₁`, in particular `τ₁`. -/
theorem hrepU_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {τ : ℝ} (hτ : τ₁ ≤ τ)
    (hO : P τ ∈ OMod S D.toSlowData I γ θtip)
    (hGS : MemGS S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ) :
    ∃ ub : ℝ → ℝ, ContDiff ℝ ∞ ub ∧
      EqOn ub ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) (Icc (-XS) XS) ∧
      EIReg D.toSlowData (BU1 S) (wOf D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ) ub) ∧
      E02Tip (wOf D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ) ub) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hG : GSOf S ((B.P τ).curve γ) θtip (1 / 2) 1 (B.uAt τ) (fun x => B.θ (τ, x)) := hGS
  have hBP : B.P τ = toFP (P τ) := bsOfMod_P_of_le hτ
  have hQ : tlx (P τ) ∈ OGS S I γ θtip := hO.1
  obtain ⟨ub, hub, heq, hev⟩ := tipChartExt S hγ hsym hQ
  have hGSo : GSoAt S γ θtip (B.P τ) :=
    ⟨_, _, hG.1, hG.2.1, fun x hx => (hG.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hG.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hU := eq_gsU hGSo hG.1 hG.2.1
  obtain ⟨hr, ht⟩ := eiReg_wOf_of_contDiff S D.toSlowData5 hub hev (B.alpha τ)
  refine ⟨ub, hub, fun x hx => ?_, hr, ht⟩
  rw [heq hx, hU x hx, hBP]

/-! ### `SAHypT.smooth`, `u_smooth`, `alpha_smooth` -/

include hτm hsol in
/-- **`SAHypT.smooth`** for `bsCanon` under `BS(σ)`, every `σ ≥ τ₁` (`Glue.smooth_input_bsOfMod` on the moving
region, restricted to `s ≤ ln 700 ≤ ln Ymax`). -/
theorem smoothSA_bsCanon (hN : Hairclip.Num.TipS S) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (htip : SigmaTipBox S) {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).f q.1 (Real.exp q.2))
      (Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ ×ˢ Icc (Real.log 14) (Real.log 700)) := by
  have hsi : LemmaU.smooth_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ :=
    smooth_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hle (hsol_window (D := D) hτm hsol hσ)
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1)
  refine hsi.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans ?_⟩
  exact Real.log_le_log (by norm_num) (ymax_win hτm hsol hσ hBS hq.1)

include hτm hsol in
/-- **`SAHypT.alpha_smooth`** for `bsCanon`, every `σ ≥ τ₁` (`U1Concl.path_smooth` via `pathChart_bsCanon` for
`τ₁ < σ`; a constant on the singleton for `σ = τ₁`). -/
theorem alphaSmooth_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ContDiffOn ℝ ∞ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha
      (Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ) := by
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨W, uC, hU, -, hαe, -⟩ := pathChart_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ)
      (θend := θend) hγ hsym htip hτm hsol hlt hσ fun τ hτ => (hBS τ hτ).1.1
    exact sa_alpha_smooth_of_U1Concl hU.toU1Concl _ rfl hαe
  · subst heq
    refine (contDiffOn_const (c := (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ₁)).congr ?_
    intro τ hτ
    rw [le_antisymm hτ.2 hτ.1]

include hτm hsol in
/-- **`SAHypT.u_smooth`** for `bsCanon`, every `σ ≥ τ₁` (`U1Concl.u_smooth` on the rectangle via
`pathChart_bsCanon` for `τ₁ < σ`; the smooth representative `hrepU_bsCanon` at `τ₁` for `σ = τ₁`). -/
theorem uSmooth_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm) {K : BSConsts}
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ContDiffOn ℝ ∞ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u
      (Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ ×ˢ Icc (-XS) XS) := by
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨W, uC, hU, hu, -, -⟩ := pathChart_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ)
      (θend := θend) hγ hsym htip hτm hsol hlt hσ fun τ hτ => (hBS τ hτ).1.1
    exact (hU.u_smooth.mono hU.rect_sub).congr fun p hp => hu p hp
  · subst heq
    have hτ : τ₁ ∈ Icc τ₁ τ₁ := ⟨le_rfl, le_rfl⟩
    obtain ⟨ub, hub, heqU, -, -⟩ := hrepU_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
      hγ hsym le_rfl (hsol_window (D := D) hτm hsol hσ τ₁ hτ).1 (hBS τ₁ hτ).1.1
    refine ((hub.comp contDiff_snd).contDiffOn).congr fun p hp => ?_
    have hp1 : p.1 = τ₁ := le_antisymm hp.1.2 hp.1.1
    have e : p = (τ₁, p.2) := Prod.ext hp1 rfl
    rw [e]
    exact (heqU hp.2).symm

/-! ### `SAHypT.alpha_le`, `lam_peak`, `ab`, `alpha_mod` -/

/-- **`SAHypT.alpha_le`** from B1(a) and `ᾱ ≤ α₁`. -/
theorem alphaLe_bsCanon {σ : ℝ} {K : BSConsts} (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1 :=
  fun τ hτ => (hBS τ hτ).2.2.2.1.trans (hAB τ hτ.1)

/-- **`SAHypT.lam_peak`** from B1(b) and the barrier peak. -/
theorem lamPeak_bsCanon {σ : ℝ} {K : BSConsts} (hLP : LbarPeakK K τ₁)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
      LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
        ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2 := by
  intro τ hτ
  have hp : SA.peak = 5.3085e-8 := rfl
  rw [hp]; exact (hBS τ hτ).2.2.2.2.trans (hLP τ hτ.1)

include hτm hsol in
/-- **`SAHypT.ab`** (= `LemmaU.modAB_input`) for `bsCanon`, every `σ` (A2 `modSharp_bs_at`). -/
theorem ab_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    LemmaU.modAB_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ := fun _ hτ =>
  (B1cPeak.modSharp_bs_at hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hLP hAB hσ hBS hτ).2

include hτm hsol in
/-- **`SAHypT.alpha_mod`** for `bsCanon`, every `σ` (the law `α′ = λ̃α + 𝒜₂(P)` of the solution clause and
`|𝒜₂(P τ)| ≤ β̄` from A2 `modSharp_bs_at`; no U-1 window chart). -/
theorem alphaMod_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∃ lt : ℝ, |lt + pExp / 4| ≤ SA.DL ∧
      ∀ τ ∈ Ioo (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        |deriv (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ
          - lt * (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ SA.betabar := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hBa : ∀ s, τ₁ ≤ s → B.alpha s = (P s).2.2.2 := fun s hs => alpha_eq hs
  have hd : ∀ τ ∈ Ioo B.τ₁ σ, HasDerivWithinAt B.alpha
      (D.toSlowData.lamt * B.alpha τ + AMod S D.toSlowData γ θtip (P τ) 2) (Ici B.τ₁) τ := by
    intro τ hτo
    have hτ : τ ∈ Icc τ₁ σ := Ioo_subset_Icc_self hτo
    have hd := (hsol_window (D := D) hτm hsol hσ τ hτ).2
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4' : HasDerivWithinAt (fun s => (P s).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Ici τ₁) τ := e4
    have hατ : B.alpha τ = (P τ).2.2.2 := hBa τ hτ.1
    rw [hατ]
    exact e4'.congr (fun s hs => hBa s hs) hατ
  have hβ : ∀ τ ∈ Ioo B.τ₁ σ, |AMod S D.toSlowData γ θtip (P τ) 2| ≤ SA.betabar := fun τ hτo =>
    (B1cPeak.modSharp_bs_at hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hLP hAB hσ hBS
      (Ioo_subset_Icc_self hτo)).1
  exact ModSharp.alphaMod_of_law (β := fun τ => AMod S D.toSlowData γ θtip (P τ) 2) hSpec.lamt hd hβ

/-! ### `SAHypT.chart` -/

include hτm hsol in
/-- **`SAHypT.chart`** for `bsCanon`, every `σ` (one-time `TipRay.rampChartC_of_Lam` at each `τ` with the smooth
representative of `hrepU_bsCanon`; no U-1 window chart). -/
theorem chart_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
      SA.D1.TR.RampChartC (-S.sigmaTip) D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ := by
  intro τ hτ
  obtain ⟨ub, hub, heqU, hr, -⟩ := hrepU_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ.1 (hsol_window (D := D) hτm hsol hσ τ hτ).1 (hBS τ hτ).1.1
  exact TipRay.rampChartC_of_Lam S hN hR hTE hW hCN hγ (TipRay.t_mem_bsCanon hτm hsol hσ τ hτ) (hBS τ hτ).1
    (ymax_win hτm hsol hσ hBS hτ) (alphaLe_bsCanon hAB hBS τ hτ) hub heqU hr (lamPeak_bsCanon hLP hBS τ hτ)

/-! ### `SAHypT.interp` -/

/-- **`SAHypT.interp`** at one state: from `EI.interp_statement_proof` at a regular representative (the norms are
square roots of `VSq`). -/
theorem interp_of_rep {S' : Shrinker} {Ds : SlowData} {Bk : Finset ℝ} {w wb : ℝ → ℝ} (hNE : NumEIW S' eiC)
    (hr : EIReg Ds Bk wb) (hlo : -2.25 ≤ S'.sigmaTip) (hhi : S'.sigmaTip ≤ -2.249)
    (heq : EqOn wb w (Icc (-XS) XS)) :
    ∀ m ∈ ({1, 3} : Finset ℕ), VSq w m ≤ √(VSq w (m - 1) * VSq w (m + 1)) + SA.c1W * VSq w (m - 1) := by
  obtain ⟨-, -, h1, h3⟩ := EI.interp_statement_proof S' Ds Bk eiC wb hNE hr hlo hhi
  have hC : eiC.C1W = SA.c1W := rfl
  have key : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      √b ≤ √(√a * (√c + SA.c1W * √a)) → b ≤ √(a * c) + SA.c1W * a := by
    intro a b c ha hb hc hle
    have hc1 : (0 : ℝ) ≤ SA.c1W := by unfold SA.c1W; norm_num
    have h0 : 0 ≤ √a * (√c + SA.c1W * √a) := by positivity
    have := (Real.sqrt_le_sqrt_iff h0).1 hle
    have e : √a * (√c + SA.c1W * √a) = √a * √c + SA.c1W * a := by
      rw [show √a * (√c + SA.c1W * √a) = √a * √c + SA.c1W * (√a * √a) by ring, Real.mul_self_sqrt ha]
    rw [Real.sqrt_mul ha]
    linarith
  have e := fun j => (VSq_congr_XS heq j)
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · simp only [normsOf, hC] at h1
    rw [e 0, e 1, e 2] at h1
    exact key _ _ _ (VSq_nonneg _ _) (VSq_nonneg _ _) (VSq_nonneg _ _) h1
  · simp only [normsOf, hC] at h3
    rw [e 2, e 3, e 4] at h3
    exact key _ _ _ (VSq_nonneg _ _) (VSq_nonneg _ _) (VSq_nonneg _ _) h3

include hτm hsol in
/-- **`SAHypT.interp`** for `bsCanon`, every `σ`. -/
theorem interp_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) {K : BSConsts} {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ, ∀ m ∈ ({1, 3} : Finset ℕ),
      VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) m ≤
        √(VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) (m - 1) *
          VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) (m + 1)) +
        SA.c1W * VSq ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) (m - 1) := by
  intro τ hτ
  obtain ⟨Bf, wb, hr, -, hEq⟩ := hrep_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ.1 (hsol_window (D := D) hτm hsol hσ τ hτ).1 (hBS τ hτ).1.1
  exact interp_of_rep hNE hr htip.1 htip.2 hEq

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.A3.lam_le_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lam_le_win

/-- info: 'CWFlow.Hairclip.Glue.A3.hrepU_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hrepU_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.smoothSA_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smoothSA_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.alphaSmooth_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alphaSmooth_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.uSmooth_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uSmooth_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.ab_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ab_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.alphaMod_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alphaMod_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.chart_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chart_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.interp_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interp_bsCanon

end CWFlow.Hairclip.Glue.A3
