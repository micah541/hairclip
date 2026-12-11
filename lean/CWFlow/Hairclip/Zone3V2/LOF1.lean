import CWFlow.Hairclip.Zone3V2.ZGlueB4
import CWFlow.Hairclip.Zone3V2.ZGlueF1
import CWFlow.Hairclip.Glue.A4Wire
import CWFlow.Hairclip.Glue.ContRay

/-!
# LO (part 1): (F1) open at `bsCanon`

Unit LO (`TAKEOVER/LO/LO_REPORT.md`). New file; nothing existing is edited.

* `gF1_contOn_of_U1dV` (generic): the (F1) window integrand `gF1 B k τ = ∫_{ln 28}^{ln 350} ε ω (∂ₛ^{k+2} v_A)²` is
  continuous in `τ` on `[τ₁, τ′]` from the U-1 (d) conclusion (same route as the energies in
  `Glue.contOn_ray_of_U1dV`: `∂ₛʲ v_A = pxk j Ĝ − c_U α pʲ e^{ps}` on `(ln 14, ln 700)`, then `U1P.contOn_param`).
* `gF1_contOn_bsOfMod`: the same for modulation-built data on `[τ₁, σ]` (`τ₁ < σ`), premises those of
  `Glue.contOn_ray_bsOfMod` (solution clause, `a ≤ ¼`, `MemReg` on the window).
* `f1Window_of_SAHypT` (generic): Theorem A (b) (true reading, `SA_theorem_holdsT`) at `σ` gives the (F1) window bound
  **without** the factor 2 for `k = 1, 2` on `[τ₁, σ]`, with `C0_k`, `C1_k` from the leaf `SA_leaf_holdsR2`
  (`k = 1`: first block; `k = 2`: second block via `N2supR2 ≤ 4 N2ref`).
* `f1Open_bsCanon`: **`ZG.F1OpenObl` at `bsCanon`**, constants `bsConsts A15 τ₁ K₀`. Proof: `ZG.memF1_eventually_of_window`
  with (i) the window bound from `SAHypT` at `σ` (`A4.saHypT_bsCanon_wired`), (ii) `a < ¼` at `σ` ((F2) in `BS σ`)
  extended by continuity of `a` to `[τ₁, ρ′]`, `ρ′ ∈ (σ, ρ]`, hence `gF1` continuous on `[τ₁, ρ′]`, so integrable there
  and bounded on `[σ, ρ′]` (compactness).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.LO

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 Glue

/-! ### 1. Continuity of the (F1) integrand from U-1 (d) -/

section generic

variable {S : Shrinker} {γ : ℝ × ℝ → ℂ} {θtip : ℝ} {t lam xi α : ℝ → ℝ} {τ₁ τ' : ℝ}
  {W : Set (ℝ × ℝ)} {Θr H : ℝ × ℝ → ℝ} {B : BSData}

/-- **`τ ↦ gF1 B k τ` is continuous on `[τ₁, τ′]`** (generic `BSData` on the U-1 (d) path). Premises as
`Glue.contOn_ray_of_U1dV`: `hU` (U-1 (d) conclusion), `hP` (path identification), `hmem` (members GS, G),
`hY` (`700 ≤ Ymax`), `hαc` (`α` continuous). -/
theorem gF1_contOn_of_U1dV (hU : U1dVConcl S γ θtip t lam xi α τ₁ τ' B.Ymax W Θr H)
    (hP : ∀ τ ∈ Icc τ₁ τ', B.P τ = ⟨t τ, lam τ, xi τ, α τ⟩)
    (hmem : ∀ τ ∈ Icc τ₁ τ', MemGS S γ θtip B τ ∧ MemG S γ θtip B τ)
    (hY : ∀ τ ∈ Icc τ₁ τ', 700 ≤ B.Ymax τ)
    (hαc : ContinuousOn B.alpha (Icc τ₁ τ')) (k : ℕ) :
    ContinuousOn (ZG.gF1 B k) (Icc τ₁ τ') := by
  by_cases hle : τ₁ ≤ τ'
  swap
  · rw [Icc_eq_empty hle]; exact continuousOn_empty _
  have hY0 : ∀ τ ∈ Icc τ₁ τ', yG0 < B.Ymax τ := fun τ hτ =>
    lt_of_lt_of_le (by norm_num [yG0]) (hY τ hτ)
  have hfeq : ∀ p ∈ regionV τ₁ τ' yG0 B.Ymax, B.f p.1 p.2 = pθ H p :=
    (f_smoothV_of_U1dV hU hP hY0 hmem).1
  have hpH : ContDiffOn ℝ ∞ (pθ H) W := contDiffOn_pθ hU.W_open hU.H_smooth
  set G : ℝ × ℝ → ℝ := fun q => pθ H (q.1, Real.exp q.2) with hGdef
  set W' : Set (ℝ × ℝ) := {q | (q.1, Real.exp q.2) ∈ W} with hW'def
  have hce : Continuous fun q : ℝ × ℝ => ((q.1, Real.exp q.2) : ℝ × ℝ) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  have hW'o : IsOpen W' := hU.W_open.preimage hce
  have hG : ContDiffOn ℝ ∞ G W' :=
    hpH.comp (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)).contDiffOn fun q hq => hq
  have hmemW : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Icc (Real.log 14) (Real.log 700), (τ, s) ∈ W' := by
    intro τ hτ s hs
    refine hU.region_sub ⟨hτ, ?_, ?_⟩
    · have := Real.exp_le_exp.2 hs.1; rw [Real.exp_log (by norm_num)] at this
      show yG0 ≤ Real.exp s; unfold yG0; exact this
    · have := Real.exp_le_exp.2 hs.2; rw [Real.exp_log (by norm_num)] at this
      exact this.trans (hY τ hτ)
  set j := k + 2 with hj
  -- the `s`-derivatives of `v_A ∘ exp` in the open interval
  have hsD : ∀ τ ∈ Icc τ₁ τ', ∀ s ∈ Ioo (Real.log 14) (Real.log 700),
      sDer j (B.vA τ) s = pxk j G (τ, s) - cU * B.alpha τ * (pExp ^ j * Real.exp (pExp * s)) := by
    intro τ hτ s hs
    have hev : (fun s' => B.vA τ (Real.exp s')) =ᶠ[𝓝 s]
        fun s' => G (τ, s') - cU * B.alpha τ * Real.exp (pExp * s') := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' => ?_
      have hy : Real.exp s' ∈ Icc yG0 (B.Ymax τ) := by
        refine ⟨?_, ?_⟩
        · have := Real.exp_lt_exp.2 hs'.1; rw [Real.exp_log (by norm_num)] at this
          unfold yG0; exact this.le
        · have := Real.exp_lt_exp.2 hs'.2; rw [Real.exp_log (by norm_num)] at this
          exact this.le.trans (hY τ hτ)
      show B.f τ (Real.exp s') - cU * B.alpha τ * Real.exp s' ^ pExp =
        pθ H (τ, Real.exp s') - cU * B.alpha τ * Real.exp (pExp * s')
      rw [hfeq (τ, Real.exp s') ⟨hτ, hy⟩, Real.rpow_def_of_pos (Real.exp_pos s'), Real.log_exp,
        mul_comm s' pExp]
    have hq : (τ, s) ∈ W' := hmemW τ hτ s (Ioo_subset_Icc_self hs)
    have hc1 : ContDiffAt ℝ j (fun s' => G (τ, s')) s :=
      (contDiffAt_slice hW'o hG hq).of_le (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℝ j (fun s' => cU * B.alpha τ * Real.exp (pExp * s')) s :=
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
    unfold sDer
    rw [hev.iteratedDeriv_eq j, iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_slice hW'o hG j τ s hq,
      iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  have h2835 : Real.log 28 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have hsub : Icc (Real.log 28) (Real.log 350) ⊆ Ioo (Real.log 14) (Real.log 700) := fun s hs =>
    ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs.1,
      lt_of_le_of_lt hs.2 (Real.log_lt_log (by norm_num) (by norm_num))⟩
  set Fc : ℝ × ℝ → ℝ := fun q => Real.exp (-(4 * q.2)) * (28 / Real.exp q.2) *
    (pxk j G q - cU * B.alpha q.1 * (pExp ^ j * Real.exp (pExp * q.2))) ^ 2 with hFc
  have hFcc : ContinuousOn Fc (Icc τ₁ τ' ×ˢ Icc (Real.log 28) (Real.log 350)) := by
    have hpx : ContinuousOn (pxk j G) (Icc τ₁ τ' ×ˢ Icc (Real.log 28) (Real.log 350)) :=
      (continuousOn_pxk hW'o hG j).mono fun q hq => hmemW q.1 hq.1 q.2 (Ioo_subset_Icc_self (hsub hq.2))
    have hα' : ContinuousOn (fun q : ℝ × ℝ => B.alpha q.1)
        (Icc τ₁ τ' ×ˢ Icc (Real.log 28) (Real.log 350)) := hαc.comp continuousOn_fst fun q hq => hq.1
    have hw : Continuous fun q : ℝ × ℝ => Real.exp (-(4 * q.2)) * (28 / Real.exp q.2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd).neg).mul
        (continuous_const.div (Real.continuous_exp.comp continuous_snd) fun q => (Real.exp_pos _).ne')
    have hex : Continuous fun q : ℝ × ℝ => pExp ^ j * Real.exp (pExp * q.2) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
    exact hw.continuousOn.mul ((hpx.sub ((continuousOn_const.mul hα').mul hex.continuousOn)).pow 2)
  refine (contOn_param hle h2835 hFcc).congr fun τ hτ => ?_
  show ZG.gF1 B k τ = ∫ s in Real.log 28..Real.log 350, Fc (τ, s)
  unfold ZG.gF1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le h2835] at hs
  simp only [hFc]
  rw [hsD τ hτ s (hsub hs)]

end generic

/-! ### 2. Along the modulation path -/

/-- **`gF1` continuous on `[τ₁, σ]`** for modulation-built data (`τ₁ < σ`). Premises exactly those of
`Glue.contOn_ray_bsOfMod`: `hN`, `htip` (shrinker numerics), `hγ`, `hsym` (flow), `hsol` (solution clause on the
window), `ha` (`a ≤ ¼` on the window), `hreg` (`MemReg` on the window). -/
theorem gF1_contOn_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hlt : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ)
    (k : ℕ) :
    ContinuousOn (ZG.gF1 (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) k) (Icc τ₁ σ) := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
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
  have hBα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = (P τ).2.2.2 := fun τ hτ => by
    show (B.P τ).alpha = _; rw [hP τ hτ]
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
  have hlc0 : ContinuousOn (fun τ => (P τ).2.1) (Icc τ₁ σ) :=
    fun τ hτ => ((hpath τ hτ).2.2.2.2.1).continuousWithinAt
  have hYc : ContinuousOn B.Ymax (Icc τ₁ σ) :=
    ymax_continuousOn hlc0 (fun τ hτ => (hpath τ hτ).2.2.1) hBlam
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
  have hαc0 : ContinuousOn (fun τ => (P τ).2.2.2) (Icc τ₁ σ) :=
    fun τ hτ => ((hpath τ hτ).2.2.2.2.2.2).continuousWithinAt
  have hαc : ContinuousOn B.alpha (Icc τ₁ σ) := hαc0.congr hBα
  exact gF1_contOn_of_U1dV hU hP (fun τ hτ => hreg τ hτ) hY hαc k

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.gF1_contOn_of_U1dV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gF1_contOn_of_U1dV

/-- info: 'CWFlow.Hairclip.Zone3V2.LO.gF1_contOn_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gF1_contOn_bsOfMod

end CWFlow.Hairclip.Zone3V2.LO
