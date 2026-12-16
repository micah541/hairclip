import CWFlow.Hairclip.Z3D.Arith
import CWFlow.Hairclip.Z3D.Member
import CWFlow.Hairclip.Z3D.T1Slope
import CWFlow.Hairclip.Z3D.Point
import CWFlow.Hairclip.Z3D.L2Piece
import CWFlow.Hairclip.Glue.LemmaNCanon

/-!
# D5A Wave 2, U7: Zone-III integral bound (`Z3D.ZoneIIICore.intIII`)

Discharges `Z3D.ZoneIIICore.intIII`:
`∀ τ ∈ [τ₁, σ], ∀ k : Fin 3, ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ LN.nIIIneed k`.

Architecture (`U0b` Route `R1` + sharp chained far bounds + 2-case clip on `[y₀, 700]`):
1. Sharp numeric lower bounds on `LN.nIIIneed k` (`0.07144`, `0.3270`, `3.0443`) and `vA_l2_of_v_l2`
   reducing `B.vA` to `B.v` on `[LN.cIII B τ, ln 700]` via `LemmaU.lemma_dU` (`+2.5e-5` in `L²`).
2. Sharp chained far pointwise bounds (`far_point_sharp`) on `[350, 700]` at sub-caps `490, 600.5, 700`.
3. Certified rational `Uprof`, `log_le_of_taylor`, and `piece_l2_k2_const` `A`-caps.
4. `intIII_of_bs`: 2-case clip (`r_lo ≤ 331.5` vs `331.5 < r_lo`) splitting `[y₀, 700]` into
   5 cells (`k = 0, 1`) or 4 cells (`k = 2`), calling `piece_l2_k0`, `piece_l2_k1`, `piece_l2_k2_const`.
-/

open Set Real Filter Topology MeasureTheory intervalIntegral
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6 Zone3V2 Zone3V2.Cone
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI)

/-! ### Lower bounds on `LN.nIIIneed k` and `vA`-to-`v` `L²` reduction -/

private lemma nIIIneed_key {r N c : ℝ} (hr : 0 ≤ r)
    {j : ℕ} (hj : j ≤ 2) (hbr : 2 * LN.BhLit j / LemmaU.wminU ≤ r ^ 2)
    (hN : c ≤ N - 2 * (r + 2e-5) ^ 2) :
    c ≤ N - LN.innerN LN.BhLit j := by
  have hw := LN.wminU_le_wExU
  have hw0 : (0 : ℝ) < LemmaU.wminU := by unfold LemmaU.wminU; norm_num
  have hb : 0 ≤ LN.BhLit j := by
    rcases j with _ | _ | _ | j
    · norm_num [LN.BhLit]
    · norm_num [LN.BhLit]
    · norm_num [LN.BhLit]
    · omega
  have h1 : 2 * LN.BhLit j / LN.wExU ≤ 2 * LN.BhLit j / LemmaU.wminU :=
    div_le_div_of_nonneg_left (by linarith) hw0 hw
  have h2 : √(2 * LN.BhLit j / LN.wExU) ≤ r := LN.sqrt_le_of_sq hr (h1.trans hbr)
  have h3 := LN.dUterm_le hj
  have h4 := (LN.dUterm_pos j).le
  have h5 := Real.sqrt_nonneg (2 * LN.BhLit j / LN.wExU)
  unfold LN.innerN
  nlinarith

theorem nIIIneed_ge_0 : (0.07144 : ℝ) ≤ LN.nIIIneed 0 := by
  unfold LN.nIIIneed
  simp only [SA.N2supR2, Fin.isValue, Matrix.cons_val_zero]
  exact nIIIneed_key (r := 0.00367) (N := SA.N2_0R2) (c := 0.07144)
    (by norm_num) (by norm_num) (by norm_num [LN.BhLit, LemmaU.wminU]) (by norm_num [SA.N2_0R2])

theorem nIIIneed_ge_1 : (0.3270 : ℝ) ≤ LN.nIIIneed 1 := by
  unfold LN.nIIIneed
  simp only [SA.N2supR2, Fin.isValue, Matrix.cons_val_one]
  exact nIIIneed_key (r := 0.03922) (N := SA.N2_1R2) (c := 0.3270)
    (by norm_num) (by norm_num) (by norm_num [LN.BhLit, LemmaU.wminU]) (by norm_num [SA.N2_1R2])

theorem nIIIneed_ge_2 : (3.0443 : ℝ) ≤ LN.nIIIneed 2 := by
  unfold LN.nIIIneed
  simp only [SA.N2supR2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact nIIIneed_key (r := 1.00452) (N := SA.N2_2R2) (c := 3.0443)
    (by norm_num) (by norm_num) (by norm_num [LN.BhLit, LemmaU.wminU]) (by norm_num [SA.N2_2R2])

private lemma intervalIntegral_congr_Ioo {a b : ℝ} {F G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, F s = G s) :
    ∫ s in a..b, F s = ∫ s in a..b, G s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

/-- Transfer `L²` bound on `sDer k (B.v τ)` to `sDer k (B.vA τ)` on `[LN.cIII B τ, ln 700]`
using `LemmaU.lemma_dU` (`|∂_s^k δU| ≤ 25e-6`, `√(ln 2) ≤ 1`). -/
theorem vA_l2_of_v_l2 {B : BSData} {σ : ℝ}
    (hFL : LemmaU.frame_input B σ) (hpos : LemmaU.lamPos_input B σ) (hab : LemmaU.modAB_input B σ)
    (hαm : LemmaU.alphaMod_input B σ) (hsm : LemmaU.smooth_input B σ)
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (k : Fin 3) (hc : LN.cIII B τ < Real.log 700)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.v τ) s ^ 2 ≤ V) :
    ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ (√V + 25 / 1000000) ^ 2 := by
  have hl1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hlτ : 0 < B.lam τ := hpos τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have h700Y : 700 ≤ B.Ymax τ := by
    unfold BSData.Ymax; rw [le_div_iff₀ hlτ]; exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
  have hc350 : Real.log 350 ≤ LN.cIII B τ := le_max_left _ _
  have hc14 : Real.log 14 < LN.cIII B τ :=
    lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hc350
  have h700Ym : Real.log 700 ≤ Real.log (B.Ymax τ) := Real.log_le_log (by norm_num) h700Y
  let Sdom := Icc (Real.log 14) (Real.log (B.Ymax τ))
  have hU_S : UniqueDiffOn ℝ Sdom := uniqueDiffOn_Icc (hc14.trans (hc.trans_le h700Ym))
  let vExp : ℝ → ℝ := fun s => B.v τ (Real.exp s)
  have hv_cd : ContDiffOn ℝ ∞ vExp Sdom :=
    ((LemmaU.fexp_contDiffOn hsm hτ).sub (LemmaU.U1exp_contDiff (α₁ := B.alpha B.τ₁) hl1 hlτ).contDiffOn).congr
      fun s _ => by simp only [vExp]; rfl
  let f_cl : ℝ → ℝ := fun s => iteratedDerivWithin k vExp Sdom s
  let g_cl : ℝ → ℝ := fun s => sDer k (LemmaU.deltaU B τ) s
  let fA_cl : ℝ → ℝ := fun s => f_cl s + g_cl s
  have hsub_S : Icc (LN.cIII B τ) (Real.log 700) ⊆ Sdom := Icc_subset_Icc hc14.le h700Ym
  have hfc : ContinuousOn f_cl (Icc (LN.cIII B τ) (Real.log 700)) :=
    (hv_cd.continuousOn_iteratedDerivWithin (m := (k : ℕ)) (WithTop.coe_le_coe.2 le_top) hU_S).mono hsub_S
  have hgc : ContinuousOn g_cl (Icc (LN.cIII B τ) (Real.log 700)) :=
    (LN.sDer_deltaU_continuous k hl1 hlτ).continuousOn
  have hAc : ContinuousOn fA_cl (Icc (LN.cIII B τ) (Real.log 700)) := hfc.add hgc
  have hmink := Zone3V2.Z4.l2_mink hc.le hAc hfc.abs hgc.abs
    (fun s _ => abs_add_le _ _) (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  have hf_eq : ∀ s ∈ Ioo (LN.cIII B τ) (Real.log 700), f_cl s ^ 2 = sDer k (B.v τ) s ^ 2 := by
    intro s hs
    have hsO : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)) :=
      ⟨hc14.trans hs.1, hs.2.trans_le h700Ym⟩
    have hv_at : ContDiffAt ℝ (k : ℕ) vExp s :=
      (hv_cd.contDiffAt (Icc_mem_nhds hsO.1 hsO.2)).of_le (WithTop.coe_le_coe.2 le_top)
    have h1 := iteratedDerivWithin_eq_iteratedDeriv hU_S hv_at (Ioo_subset_Icc_self hsO)
    show f_cl s ^ 2 = (iteratedDeriv k vExp s) ^ 2
    rw [show f_cl s = iteratedDerivWithin k vExp Sdom s from rfl, h1]
  have hf_abs_eq : (∫ s in LN.cIII B τ..Real.log 700, |f_cl s| ^ 2) =
      ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.v τ) s ^ 2 := by
    rw [intervalIntegral.integral_congr (fun s _ => sq_abs _)]
    exact intervalIntegral_congr_Ioo hc.le hf_eq
  have hf_le : √(∫ s in LN.cIII B τ..Real.log 700, |f_cl s| ^ 2) ≤ √V :=
    Real.sqrt_le_sqrt (hf_abs_eq ▸ hV)
  have hlen : Real.log 700 - LN.cIII B τ ≤ 1 := by
    have hlog2 : Real.log 700 - Real.log 350 = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith [hc350, hlog2, h2]
  have hg_pt : ∀ s ∈ Icc (LN.cIII B τ) (Real.log 700), |g_cl s| ^ 2 ≤ (25 / 1000000 : ℝ) ^ 2 := by
    intro s hs
    have hy0 : 0 < Real.exp s := Real.exp_pos s
    have hdu := LemmaU.lemma_dU hFL hpos hab hαm hτ k hy0
    rw [Real.log_exp] at hdu
    have hy700 : Real.exp s ≤ 700 := by
      rw [← Real.exp_log (show (0 : ℝ) < 700 by norm_num)]; exact Real.exp_le_exp.2 hs.2
    have hp0 : (0 : ℝ) ≤ pExp := by norm_num [pExp]
    have hyp : Real.exp s ^ pExp ≤ (700 : ℝ) ^ pExp := Real.rpow_le_rpow hy0.le hy700 hp0
    have hpk : pExp ^ (k : ℕ) ≤ pExp ^ 2 := pow_le_pow_right₀ (by norm_num [pExp]) (Nat.le_of_lt_succ k.isLt)
    have hbd : |g_cl s| ≤ 25 / 1000000 := by
      calc |g_cl s| ≤ pExp ^ (k : ℕ) * LemmaU.cdU * Real.exp s ^ pExp := hdu
        _ ≤ pExp ^ 2 * 1.46343e-8 * 861 := by
            have hcd0 : 0 ≤ LemmaU.cdU := LN.cdU_pos.le
            have h12 : pExp ^ (k : ℕ) * LemmaU.cdU ≤ pExp ^ 2 * 1.46343e-8 :=
              mul_le_mul hpk LemmaU.cdU_le hcd0 (by positivity)
            exact mul_le_mul h12 (hyp.trans LN.rpow700_le) (Real.rpow_nonneg hy0.le pExp) (by positivity)
        _ ≤ 25 / 1000000 := by norm_num [pExp]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hg_int : ∫ s in LN.cIII B τ..Real.log 700, |g_cl s| ^ 2 ≤ (25 / 1000000 : ℝ) ^ 2 := by
    have hmono : ∫ s in LN.cIII B τ..Real.log 700, |g_cl s| ^ 2 ≤
        ∫ s in LN.cIII B τ..Real.log 700, (25 / 1000000 : ℝ) ^ 2 :=
      intervalIntegral.integral_mono_on hc.le
        ((hgc.abs.pow 2).intervalIntegrable_of_Icc hc.le)
        (continuousOn_const.intervalIntegrable_of_Icc hc.le) hg_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc ∫ s in LN.cIII B τ..Real.log 700, |g_cl s| ^ 2
        ≤ (Real.log 700 - LN.cIII B τ) * (25 / 1000000 : ℝ) ^ 2 := hmono
      _ ≤ 1 * (25 / 1000000 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (25 / 1000000 : ℝ) ^ 2 := one_mul _
  have hg_le : √(∫ s in LN.cIII B τ..Real.log 700, |g_cl s| ^ 2) ≤ 25 / 1000000 :=
    sqrt_le_q (by norm_num) hg_int
  have hvA_eq : ∀ s ∈ Ioo (LN.cIII B τ) (Real.log 700), sDer k (B.vA τ) s ^ 2 = fA_cl s ^ 2 := by
    intro s hs
    have hsO : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)) :=
      ⟨hc14.trans hs.1, hs.2.trans_le h700Ym⟩
    have hv_at : ContDiffAt ℝ 3 vExp s :=
      (hv_cd.contDiffAt (Icc_mem_nhds hsO.1 hsO.2)).of_le (WithTop.coe_le_coe.2 le_top)
    have hv_atk : ContDiffAt ℝ (k : ℕ) vExp s :=
      (hv_cd.contDiffAt (Icc_mem_nhds hsO.1 hsO.2)).of_le (WithTop.coe_le_coe.2 le_top)
    have h1 := iteratedDerivWithin_eq_iteratedDeriv hU_S hv_atk (Ioo_subset_Icc_self hsO)
    rw [LN.sDer_vA_eq k.isLt.le hl1 hlτ hv_at]
    show (sDer k (B.v τ) s + g_cl s) ^ 2 = (iteratedDerivWithin k vExp Sdom s + g_cl s) ^ 2
    rw [h1]; rfl
  have hI0 : 0 ≤ ∫ s in LN.cIII B τ..Real.log 700, fA_cl s ^ 2 :=
    intervalIntegral.integral_nonneg hc.le fun _ _ => sq_nonneg _
  have htot : √(∫ s in LN.cIII B τ..Real.log 700, fA_cl s ^ 2) ≤ √V + 25 / 1000000 :=
    hmink.trans (add_le_add hf_le hg_le)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
  rw [Real.sq_sqrt hI0] at hsq
  have _ := hV0
  rwa [intervalIntegral_congr_Ioo hc.le hvA_eq]

/-! ### Sharp chained far pointwise bounds (`350 ≤ y ≤ 700`, `379.5 ≤ λ(τ)y/λ₁ ≤ b`) -/

private lemma p32_sq1_le_of {x b : ℝ} (_hb : 0 ≤ b) (hx : |x| ≤ b) :
    (1 + x ^ 2) ^ ((3 : ℝ) / 2) ≤ p32 (sq1 b) := by
  have h0 : 0 ≤ 1 + x ^ 2 := by positivity
  rw [FC.rpow32 h0]
  have hx2 : x ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  exact p32_mono h0 (by unfold sq1; linarith)

private lemma far_t1_match {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hyI : y ∈ Icc yG0 (B.Ymax τ))
    (hrlo : 379.5 ≤ B.lam τ * y / B.lam1) (hrhi : B.lam τ * y / B.lam1 ≤ 700)
    (hlt_t1 : B.t1 < (B.P τ).t) :
    ∃ (yc : ℝ) (C : Cyl) (um up : ℝ → ℝ) (ac bc u' y₁ : ℝ),
      yc ∈ Icc yG0 700 ∧
      |B.f B.τ₁ yc| ≤ AX700 ∧
      |B.lam τ * y / B.lam1 - yc| ≤ 110.5 ∧
      (600.5 < B.lam τ * y / B.lam1 → yc = 650.25) ∧
      MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) C um up ac bc ∧
      u' ∈ Icc (um B.t1) (up B.t1) ∧
      C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) ∧
      y₁ = Yh S B (γ (B.t1, u')) ∧
      |y₁ - B.lam τ * y / B.lam1| ≤ 1051 / 10000 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := hlt_t1.le
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  set yc : ℝ := if B.lam τ * y / B.lam1 ≤ 600.5 then 490 else 650.25 with hyc_def
  have hyc : yc ∈ Icc yG0 700 := by
    by_cases h600 : B.lam τ * y / B.lam1 ≤ 600.5 <;> simp [yc, h600, yG0] <;> norm_num
  have hAM : |B.f B.τ₁ yc| ≤ AX700 := by
    by_cases h600 : B.lam τ * y / B.lam1 ≤ 600.5
    · rw [hyc_def, if_pos h600]; exact (axis_490_le hax).trans (by norm_num [AX490, AX700])
    · rw [hyc_def, if_neg h600]; exact axis_65025_le hax
  have hdist_yc : |B.lam τ * y / B.lam1 - yc| ≤ 110.5 := by
    by_cases h600 : B.lam τ * y / B.lam1 ≤ 600.5
    · rw [hyc_def, if_pos h600]; exact abs_le.2 ⟨by linarith [hrlo], by linarith [h600]⟩
    · rw [hyc_def, if_neg h600]; exact abs_le.2 ⟨by linarith [le_of_not_ge h600], by linarith [hrhi]⟩
  have hyc650 : 600.5 < B.lam τ * y / B.lam1 → yc = 650.25 := fun hlt => by
    rw [hyc_def, if_neg (not_le_of_gt hlt)]
  have hcov : MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) := by
    by_cases h600 : B.lam τ * y / B.lam1 ≤ 600.5
    · rw [hyc_def, if_pos h600]
      exact cov_far490 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ hyI hrlo h600
    · rw [hyc_def, if_neg h600]
      exact cov_far65025 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hτ hyI
        (le_of_not_ge h600) hrhi
  obtain ⟨C, um, up, ac, bc, hmc⟩ := hcov
  have hCL : C.L = 113 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [farFam]
  have hCX : C.X = 2 := by rw [hmc.hC.2.2.2]; norm_num [farFam]
  have hCLp : 0 < C.L := C.L_pos
  have hτM_def : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
  have hτ0_def : (0 : ℝ) ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨le_rfl, div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le⟩
  set xM := C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) / C.L with hxM_def
  have hxM : xM ∈ Icc (-1 : ℝ) 1 := by
    rw [hxM_def]
    exact ⟨by rw [le_div_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).1],
           by rw [div_le_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).2]⟩
  have hxMX : xM ∈ Icc (-C.X) C.X := ⟨by linarith [hxM.1, hCX], by linarith [hxM.2, hCX]⟩
  obtain ⟨u', hu', _, hxi'⟩ := arc_pt hmc.hJ hτ0_def hxMX
  simp only [mul_zero, add_zero] at hu' hxi'
  set y₁ := Yh S B (γ (B.t1, u')) with hy₁_def
  obtain ⟨s, hs, hax_fn⟩ := axis_sign hγ ht1 hPD
  obtain ⟨_, _⟩ := hax_fn yc hyc hmc.hC
  set Ed := dCyl S B s hs
  have hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))) := by
    rw [hxi', hxM_def]; field_simp [hCLp.ne']
  have hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 1051 / 10000 := by
    have h1 : Yh S B (γ (B.t1, u')) - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) =
        (Ed.xi (γ (B.t1, u')) - Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y)))) / (s * B.lam1) := by
      rw [dCyl_xi hl1 hs _, dCyl_xi hl1 hs _]
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      field_simp [hl1.ne', hs0]
    have heta_p : C.eta (γ ((B.P τ).t, B.ϑ (τ, y))) =
        C.L * graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM) :=
      eta_at hmc.hJ ⟨httτ, le_rfl⟩ hmc.hu (y := xM) (by rw [hxM_def]; field_simp [hCLp.ne'])
    have heta_0 : C.eta (γ (B.t1, u')) = C.L * graphFn γ C B.t1 um up (0, xM) := by
      have := eta_at hmc.hJ ⟨le_rfl, httτ⟩ hu' (y := xM) hxi'
      rwa [sub_self, zero_div] at this
    have hdiff_xi : Ed.xi (γ (B.t1, u')) - Ed.xi (γ ((B.P τ).t, B.ϑ (τ, y))) =
        -(C.L * (graphFn γ C B.t1 um up (0, xM) -
          graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM)) * (C.e * conj Ed.e).im) := by
      have hsub := xi_sub_eq_of_cyl C Ed (γ (B.t1, u')) (γ ((B.P τ).t, B.ϑ (τ, y)))
      rw [hCxi_eq, sub_self, zero_mul, zero_sub, heta_0, heta_p] at hsub
      linear_combination hsub
    have hCn : ‖C.e * conj Ed.e‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, C.norm_e, Ed.norm_e, one_mul]
    have him_le1 : |(C.e * conj Ed.e).im| ≤ 1 :=
      (Complex.abs_im_le_norm _).trans hCn.le
    have hc0 := hmc.hC0 _ hτM_def xM hxM
    have hYh_diff : |y₁ - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))| ≤ 0.10509 := by
      rw [hy₁_def, h1, hdiff_xi, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hCLp,
        abs_mul, show |s| = 1 from by rcases hs with rfl | rfl <;> simp, one_mul, abs_of_pos hl1]
      rw [abs_sub_comm (graphFn γ C B.t1 um up (0, xM))]
      have hnum : C.L * |graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM) -
          graphFn γ C B.t1 um up (0, xM)| * |(C.e * conj Ed.e).im| ≤ C.L * 0.00093 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc0 hCLp.le) him_le1 (abs_nonneg _)
          (mul_nonneg hCLp.le (by norm_num))
      rw [div_le_iff₀ hl1]
      calc C.L * |graphFn γ C B.t1 um up (((B.P τ).t - B.t1) / C.L ^ 4, xM) -
              graphFn γ C B.t1 um up (0, xM)| * |(C.e * conj Ed.e).im|
          ≤ C.L * 0.00093 * 1 := hnum
        _ = 0.10509 * B.lam1 := by rw [hCL]; ring
    have hdrift := Yh_sub_phys hFL hlam hF2 hBS hτ hyI
    calc |y₁ - B.lam τ * y / B.lam1|
        = |(y₁ - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))) +
            (Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - B.lam τ * y / B.lam1)| := congrArg abs (by ring)
      _ ≤ |y₁ - Yh S B (γ ((B.P τ).t, B.ϑ (τ, y)))| +
            |Yh S B (γ ((B.P τ).t, B.ϑ (τ, y))) - B.lam τ * y / B.lam1| := abs_add_le _ _
      _ ≤ 0.10509 + 1 / 100000 := add_le_add hYh_diff hdrift
      _ = 1051 / 10000 := by norm_num
  exact ⟨yc, C, um, up, ac, bc, u', y₁, hyc, hAM, hdist_yc, hyc650, hmc, hu', hCxi_eq, hy₁_def, hy1_dist⟩

private lemma far_u'_is_chart {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {σ : ℝ}
    (hγ : IsCDF I γ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hPD : PathData S γ θ₀ B σ)
    {yc : ℝ} {C : Cyl} {um up : ℝ → ℝ} {ac bc τ y u' y_tgt : ℝ}
    (hτ : τ ∈ Icc B.τ₁ σ) (httτ : B.t1 ≤ (B.P τ).t)
    (hyc : yc ∈ Icc yG0 700) (hAM : |B.f B.τ₁ yc| ≤ AX700)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) C um up ac bc)
    (hu' : u' ∈ Icc (um B.t1) (up B.t1))
    (hs : ℝ) (hs_dir : hs = 1 ∨ hs = -1)
    (hq0 : 0 < (C.e * conj ((hs : ℂ) * S.rayDir)).re)
    (hq : |(C.e * conj ((hs : ℂ) * S.rayDir)).im| ≤ |B.f B.τ₁ yc| * (C.e * conj ((hs : ℂ) * S.rayDir)).re)
    (hy_t : y_tgt ∈ Icc yG0 700) (hdist : |y_tgt - yc| ≤ 111)
    (hEd_eq : (dCyl S B hs hs_dir).xi (γ (B.t1, u')) = (dCyl S B hs hs_dir).xi (γ (B.t1, B.ϑ₁ y_tgt))) :
    u' = B.ϑ₁ y_tgt ∧ B.ϑ₁ y_tgt ∈ Icc (um B.t1) (up B.t1) := by
  have hστ : B.τ₁ ≤ σ := hτ.1.trans hτ.2
  have hl1 : 0 < B.lam1 := pd_lam1 hPD
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  set Ed := dCyl S B hs hs_dir
  have hqAM : |(C.e * conj Ed.e).im| ≤ AX700 * (C.e * conj Ed.e).re :=
    hq.trans (mul_le_mul_of_nonneg_right hAM hq0.le)
  have hϑ1_mem : B.ϑ₁ y_tgt ∈ Icc (um B.t1) (up B.t1) := by
    refine chart_mem_arc hPD hs_dir hyc hy_t (by norm_num [AX700]) hmc.hC hq0 hqAM hmc.hJ ⟨le_rfl, httτ⟩ hmc.hθ ?_
    have h1 : |y_tgt - yc| * (1 + AX700 / 2) ≤ 111 * (1 + AX700 / 2) :=
      mul_le_mul_of_nonneg_right hdist (by norm_num [AX700])
    have h2 : 111 * (1 + AX700 / 2) < farFam.X * farFam.Lrel := by norm_num [farFam, AX700]
    exact h1.trans_lt h2
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
  have hpos_Ed : ∀ v ∈ Icc (um B.t1) (up B.t1), 0 < pθ (xiOf Ed γ) (B.t1, v) := by
    intro v hv
    have hv' : v ∈ Icc ac bc := by simpa [hma, hpb] using hv
    obtain ⟨hw, hws⟩ := slope_ratio_at_t1 hγ ht1 hmc.hArc.1 hmc.hOD.slope hv'
    have hws' : |(pθ γ (B.t1, v) * conj C.e).im| ≤ (pθ γ (B.t1, v) * conj C.e).re / 4 := by
      have hs0f : farFam.s0 ≤ 1 / 4 := by norm_num [farFam]
      calc |(pθ γ (B.t1, v) * conj C.e).im| ≤ farFam.s0 * (pθ γ (B.t1, v) * conj C.e).re := hws
        _ ≤ 1 / 4 * (pθ γ (B.t1, v) * conj C.e).re := mul_le_mul_of_nonneg_right hs0f hw.le
        _ = (pθ γ (B.t1, v) * conj C.e).re / 4 := by ring
    rw [Gauge.pθ_xiOf hγ ht1 v]
    have he : pθ γ (B.t1, v) * conj Ed.e = (pθ γ (B.t1, v) * conj C.e) * (C.e * conj Ed.e) := by
      calc pθ γ (B.t1, v) * conj Ed.e = pθ γ (B.t1, v) * (conj C.e * C.e) * conj Ed.e := by
            rw [conj_mul_self_unit C, mul_one]
        _ = _ := by ring
    rw [he]
    have hang : |(C.e * conj Ed.e).im| < 4 * (C.e * conj Ed.e).re :=
      lt_of_le_of_lt hqAM (mul_lt_mul_of_pos_right (by norm_num [AX700]) hq0)
    exact re_mul_pos hw hws' hang
  refine ⟨?_, hϑ1_mem⟩
  by_contra hne
  have hder_xi : ∀ v, HasDerivAt (fun θ' => Ed.xi (γ (B.t1, θ'))) (pθ (xiOf Ed γ) (B.t1, v)) v := by
    intro v
    rw [Gauge.pθ_xiOf hγ ht1 v]
    exact FarCurvRay.hasDerivAt_re_comp (((hγ.slice_contDiff ht1).differentiable (by simp) v).hasDerivAt.sub_const
      Ed.z0 |>.mul_const (conj Ed.e))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : Icc u' (B.ϑ₁ y_tgt) ⊆ Icc (um B.t1) (up B.t1) := Icc_subset_Icc hu'.1 hϑ1_mem.2
    obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope (fun θ' => Ed.xi (γ (B.t1, θ'))) _ hlt
      (fun v _ => (hder_xi v).continuousAt.continuousWithinAt) (fun v _ => hder_xi v)
    have hp := hpos_Ed c (hsub (Ioo_subset_Icc_self hcI))
    rw [hEd_eq, sub_self, zero_div] at hce
    linarith
  · have hsub : Icc (B.ϑ₁ y_tgt) u' ⊆ Icc (um B.t1) (up B.t1) := Icc_subset_Icc hϑ1_mem.1 hu'.2
    obtain ⟨c, hcI, hce⟩ := exists_hasDerivAt_eq_slope (fun θ' => Ed.xi (γ (B.t1, θ'))) _ hlt
      (fun v _ => (hder_xi v).continuousAt.continuousWithinAt) (fun v _ => hder_xi v)
    have hp := hpos_Ed c (hsub (Ioo_subset_Icc_self hcI))
    rw [hEd_eq, sub_self, zero_div] at hce
    linarith

private lemma far_over_700_df_lip {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData}
    {C : Cyl} {um up : ℝ → ℝ} {ac bc τ y yc xM x700 : ℝ}
    (hγ : IsCDF I γ) (hwinτ : Icc B.t1 (B.P τ).t ⊆ I) (httτ : B.t1 ≤ (B.P τ).t)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) C um up ac bc)
    (hma : um B.t1 = ac) (hpb : up B.t1 = bc)
    (hxM : xM ∈ Icc (-C.X) C.X) (hx700 : x700 ∈ Icc (-C.X) C.X) (hx_diff : |xM - x700| ≤ 0.001) :
    |Real.arctan (derivWithin (fun x => graphFn γ C B.t1 um up (0, x)) (Icc (-C.X) C.X) xM) -
      Real.arctan (derivWithin (fun x => graphFn γ C B.t1 um up (0, x)) (Icc (-C.X) C.X) x700)| ≤ 1 / 10000 := by
  have hCLp : 0 < C.L := C.L_pos
  have hτ0_def : (0 : ℝ) ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨le_rfl, div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le⟩
  let h0 : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (0, x)
  have hh0S : ContDiffOn ℝ ∞ h0 (Icc (-C.X) C.X) := slice_smooth_le hγ hwinτ httτ hmc.hJ hτ0_def
  have hU_C : UniqueDiffOn ℝ (Icc (-C.X) C.X) := uniqueDiffOn_Icc (by linarith [C.X_pos])
  let df : ℝ → ℝ := fun x => Real.arctan (derivWithin h0 (Icc (-C.X) C.X) x)
  have hder_cd : ContDiffOn ℝ ∞ (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) :=
    hh0S.derivWithin hU_C (by simp)
  have hder_df : DifferentiableOn ℝ (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) :=
    hder_cd.differentiableOn (by simp)
  have hdf_diff : DifferentiableOn ℝ df (Icc (-C.X) C.X) := fun x hx =>
    (Real.hasDerivAt_arctan _).differentiableAt.comp_differentiableWithinAt x (hder_df x hx)
  have hdf_bd : ∀ x ∈ Icc (-C.X) C.X, |derivWithin df (Icc (-C.X) C.X) x| ≤ 0.04 := by
    intro x hx
    have hd1 : HasDerivWithinAt (derivWithin h0 (Icc (-C.X) C.X))
        (derivWithin (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) x) (Icc (-C.X) C.X) x :=
      (hder_df x hx).hasDerivWithinAt
    have hd_comp : HasDerivWithinAt df
        (1 / (1 + derivWithin h0 (Icc (-C.X) C.X) x ^ 2) *
          derivWithin (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) x) (Icc (-C.X) C.X) x :=
      (Real.hasDerivAt_arctan _).comp_hasDerivWithinAt x hd1
    rw [hd_comp.derivWithin (hU_C x hx), abs_mul, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 1 + derivWithin h0 (Icc (-C.X) C.X) x ^ 2)]
    have h2eq : derivWithin (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) x =
        dx C.X (h0Fn γ C B.t1 ac bc) 2 0 x := by
      have h1 : derivWithin (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) x =
          dx C.X (graphFn γ C B.t1 um up) 2 0 x := by
        unfold dx; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [h1, dx_zero hma hpb 2 x]; rfl
    have hcurv0 : |derivWithin (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) x| ≤ 0.04 := by
      rw [h2eq]; exact (hmc.hOD.curv x hx).trans (by norm_num [farFam])
    calc 1 / (1 + derivWithin h0 (Icc (-C.X) C.X) x ^ 2) *
          |derivWithin (derivWithin h0 (Icc (-C.X) C.X)) (Icc (-C.X) C.X) x|
        ≤ 1 * 0.04 := mul_le_mul
            (div_le_one_of_le₀ (by linarith [sq_nonneg (derivWithin h0 (Icc (-C.X) C.X) x)]) (by positivity))
            hcurv0 (abs_nonneg _) zero_le_one
      _ = 0.04 := one_mul _
  have hm := (convex_Icc (-C.X) C.X).norm_image_sub_le_of_norm_derivWithin_le hdf_diff
    (fun x hx => by rw [Real.norm_eq_abs]; exact hdf_bd x hx) hx700 hxM
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  calc |df xM - df x700| ≤ 0.04 * |xM - x700| := hm
    _ ≤ 0.04 * 0.001 := mul_le_mul_of_nonneg_left hx_diff (by norm_num)
    _ ≤ 1 / 10000 := by norm_num

private lemma far_over_700_x_diff_le {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {σ τ y b yc : ℝ} {C : Cyl} {um up : ℝ → ℝ} {ac bc u' y₁ s : ℝ}
    (hγ : IsCDF I γ) (hwinτ : Icc B.t1 (B.P τ).t ⊆ I) (hl1 : 0 < B.lam1) (hPD : PathData S γ θ₀ B σ)
    (hs : s = 1 ∨ s = -1)
    (hq0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ |B.f B.τ₁ yc| * (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (httτ : B.t1 ≤ (B.P τ).t) (hrb : B.lam τ * y / B.lam1 ≤ b) (_hb700 : b ≤ 700)
    (hyc : yc ∈ Icc yG0 700) (hAM : |B.f B.τ₁ yc| ≤ AX700)
    (hyc650 : 600.5 < B.lam τ * y / B.lam1 → yc = 650.25)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) C um up ac bc)
    (hu' : u' ∈ Icc (um B.t1) (up B.t1))
    (hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))))
    (hy₁_def : y₁ = Yh S B (γ (B.t1, u'))) (hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 1051 / 10000)
    (hy700 : 700 < y₁) :
    B.ϑ₁ 700 ∈ Icc (um B.t1) (up B.t1) ∧
      C.xi (γ (B.t1, u')) / C.L ∈ Icc (-C.X) C.X ∧
      C.xi (γ (B.t1, B.ϑ₁ 700)) / C.L ∈ Icc (-C.X) C.X ∧
      |C.xi (γ (B.t1, u')) / C.L - C.xi (γ (B.t1, B.ϑ₁ 700)) / C.L| ≤ 0.001 ∧
      (∀ x ∈ Icc (-C.X) C.X, |derivWithin (fun x => graphFn γ C B.t1 um up (0, x)) (Icc (-C.X) C.X) x| ≤ 0.08) ∧
      um B.t1 = ac ∧ up B.t1 = bc := by
  have hCL : C.L = 113 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [farFam]
  have hCX : C.X = 2 := by rw [hmc.hC.2.2.2]; norm_num [farFam]
  have hCLp : 0 < C.L := C.L_pos
  have h12 := (abs_le.1 hy1_dist).2
  have hr600 : 600.5 < B.lam τ * y / B.lam1 := by linarith [hy700, h12]
  have hyc_val : yc = 650.25 := hyc650 hr600
  have hdist700 : |(700 : ℝ) - yc| ≤ 111 := by rw [hyc_val]; norm_num
  have h700I : (700 : ℝ) ∈ Icc yG0 700 := by unfold yG0; norm_num
  set Ed := dCyl S B s hs
  have hqAM : |(C.e * conj Ed.e).im| ≤ AX700 * (C.e * conj Ed.e).re :=
    hq.trans (mul_le_mul_of_nonneg_right hAM hq0.le)
  have hu700 : B.ϑ₁ 700 ∈ Icc (um B.t1) (up B.t1) := by
    refine chart_mem_arc hPD hs hyc h700I (by norm_num [AX700]) hmc.hC hq0 hqAM hmc.hJ ⟨le_rfl, httτ⟩ hmc.hθ ?_
    have h1 : |(700 : ℝ) - yc| * (1 + AX700 / 2) ≤ 111 * (1 + AX700 / 2) :=
      mul_le_mul_of_nonneg_right hdist700 (by norm_num [AX700])
    have h2 : 111 * (1 + AX700 / 2) < farFam.X * farFam.Lrel := by norm_num [farFam, AX700]
    exact h1.trans_lt h2
  set xM := C.xi (γ (B.t1, u')) / C.L with hxM_def
  set x700 := C.xi (γ (B.t1, B.ϑ₁ 700)) / C.L with hx700_def
  have hxM : xM ∈ Icc (-C.X) C.X := by
    have hxM1 : |xM| ≤ 1 := by
      rw [hxM_def, hCxi_eq, abs_div, abs_of_pos hCLp, div_le_one hCLp]
      exact hmc.hx1
    exact ⟨by linarith [(abs_le.1 hxM1).1, hCX], by linarith [(abs_le.1 hxM1).2, hCX]⟩
  have hpt700 := pt_on_arc hmc.hJ ⟨le_rfl, httτ⟩ hu700
  have hx700 : x700 ∈ Icc (-C.X) C.X := hpt700.2.2.1
  have hτ0_def : (0 : ℝ) ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
    ⟨le_rfl, div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le⟩
  let h0 : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (0, x)
  have hh0S : ContDiffOn ℝ ∞ h0 (Icc (-C.X) C.X) := slice_smooth_le hγ hwinτ httτ hmc.hJ hτ0_def
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
  have hh0_slope : ∀ x ∈ Icc (-C.X) C.X, |derivWithin h0 (Icc (-C.X) C.X) x| ≤ 0.08 := by
    intro x hx
    have hdx1 : derivWithin h0 (Icc (-C.X) C.X) x = dx C.X (h0Fn γ C B.t1 ac bc) 1 0 x := by
      have h1 : derivWithin h0 (Icc (-C.X) C.X) x = dx C.X (graphFn γ C B.t1 um up) 1 0 x := by
        unfold dx; rw [iteratedDerivWithin_one]
      rw [h1, dx_zero hma hpb 1 x]; rfl
    rw [hdx1]
    exact (hmc.hOD.slope x hx).trans (by norm_num [farFam])
  have hh0_lip : |h0 xM - h0 x700| ≤ 0.08 * |xM - x700| := by
    have hm := (convex_Icc (-C.X) C.X).norm_image_sub_le_of_norm_derivWithin_le
      (hh0S.differentiableOn (by simp)) (fun x hx => by rw [Real.norm_eq_abs]; exact hh0_slope x hx) hx700 hxM
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  have heta_M : C.eta (γ (B.t1, u')) = C.L * h0 xM := by
    have := eta_at hmc.hJ ⟨le_rfl, httτ⟩ hu' (y := xM) (by rw [hxM_def]; field_simp [hCLp.ne'])
    rwa [sub_self, zero_div] at this
  have heta_700 : C.eta (γ (B.t1, B.ϑ₁ 700)) = C.L * h0 x700 := by
    have := eta_at hmc.hJ ⟨le_rfl, httτ⟩ hu700 (y := x700) (by rw [hx700_def]; field_simp [hCLp.ne'])
    rwa [sub_self, zero_div] at this
  have hxi_diff : C.xi (γ (B.t1, u')) - C.xi (γ (B.t1, B.ϑ₁ 700)) = C.L * (xM - x700) := by
    rw [hxM_def, hx700_def]; field_simp [hCLp.ne']
  have hsub_xi := xi_sub_eq_of_cyl C Ed (γ (B.t1, u')) (γ (B.t1, B.ϑ₁ 700))
  rw [hxi_diff, heta_M, heta_700] at hsub_xi
  have hCn : ‖C.e * conj Ed.e‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, C.norm_e, Ed.norm_e, one_mul]
  obtain ⟨hre_lo, -, him_le⟩ := unit_bounds hCn (by norm_num [AX700]) hq0 hqAM
  have hre098 : 0.98 ≤ (C.e * conj Ed.e).re := by
    have : (1 - AX700 ^ 2 / 2 : ℝ) ≥ 0.98 := by norm_num [AX700]
    linarith
  have hEe : Ed.e = (s : ℂ) * S.rayDir := rfl
  have hx_diff_lb : 0.96 * |xM - x700| ≤ |(xM - x700) * (C.e * conj Ed.e).re - (h0 xM - h0 x700) * (C.e * conj Ed.e).im| := by
    have h1 : 0.98 * |xM - x700| ≤ |(xM - x700) * (C.e * conj Ed.e).re| := by
      rw [abs_mul, hEe, abs_of_pos hq0, ← hEe]
      linarith [mul_le_mul_of_nonneg_left hre098 (abs_nonneg (xM - x700))]
    have h2 : |(h0 xM - h0 x700) * (C.e * conj Ed.e).im| ≤ 0.02 * |xM - x700| := by
      rw [abs_mul]
      calc |h0 xM - h0 x700| * |(C.e * conj Ed.e).im|
          ≤ (0.08 * |xM - x700|) * AX700 :=
              mul_le_mul hh0_lip him_le (abs_nonneg _) (by positivity)
        _ ≤ 0.02 * |xM - x700| := by
            nlinarith [abs_nonneg (xM - x700), show (0.08 * AX700 : ℝ) ≤ 0.02 by norm_num [AX700]]
    calc 0.96 * |xM - x700| = 0.98 * |xM - x700| - 0.02 * |xM - x700| := by ring
      _ ≤ |(xM - x700) * (C.e * conj Ed.e).re| - |(h0 xM - h0 x700) * (C.e * conj Ed.e).im| := by linarith
      _ ≤ |(xM - x700) * (C.e * conj Ed.e).re - (h0 xM - h0 x700) * (C.e * conj Ed.e).im| := abs_sub_abs_le_abs_sub _ _
  have hEd_diff : |Ed.xi (γ (B.t1, u')) - Ed.xi (γ (B.t1, B.ϑ₁ 700))| ≤ 0.1051 * B.lam1 := by
    have e1 : Yh S B (γ (B.t1, u')) - Yh S B (γ (B.t1, B.ϑ₁ 700)) =
        (Ed.xi (γ (B.t1, u')) - Ed.xi (γ (B.t1, B.ϑ₁ 700))) / (s * B.lam1) := by
      rw [dCyl_xi hl1 hs _, dCyl_xi hl1 hs _]
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      field_simp [hl1.ne', hs0]
    rw [← hy₁_def, Yh_chart hPD h700I] at e1
    have hdiff_y : |y₁ - 700| ≤ 0.1051 := by
      rw [abs_of_pos (sub_pos.2 hy700)]
      linarith [hrb, _hb700, h12]
    have e2 : Ed.xi (γ (B.t1, u')) - Ed.xi (γ (B.t1, B.ϑ₁ 700)) = (s * B.lam1) * (y₁ - 700) := by
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      field_simp [hl1.ne', hs0] at e1 ⊢; linarith
    rw [e2, abs_mul, abs_mul, show |s| = 1 from by rcases hs with rfl | rfl <;> simp, one_mul, abs_of_pos hl1]
    exact (mul_le_mul_of_nonneg_left hdiff_y hl1.le).trans_eq (mul_comm _ _)
  have hx_diff : |xM - x700| ≤ 0.001 := by
    have hmul : C.L * (0.96 * |xM - x700|) ≤ 0.1051 * B.lam1 := by
      calc C.L * (0.96 * |xM - x700|)
          ≤ C.L * |(xM - x700) * (C.e * conj Ed.e).re - (h0 xM - h0 x700) * (C.e * conj Ed.e).im| :=
              mul_le_mul_of_nonneg_left hx_diff_lb hCLp.le
        _ = |Ed.xi (γ (B.t1, u')) - Ed.xi (γ (B.t1, B.ϑ₁ 700))| := by
              rw [hsub_xi]
              calc C.L * |(xM - x700) * (C.e * conj Ed.e).re - (h0 xM - h0 x700) * (C.e * conj Ed.e).im|
                  = |C.L| * |(xM - x700) * (C.e * conj Ed.e).re - (h0 xM - h0 x700) * (C.e * conj Ed.e).im| := by
                      rw [abs_of_pos hCLp]
                _ = |C.L * ((xM - x700) * (C.e * conj Ed.e).re - (h0 xM - h0 x700) * (C.e * conj Ed.e).im)| :=
                      (abs_mul _ _).symm
                _ = _ := congrArg abs (by ring)
        _ ≤ 0.1051 * B.lam1 := hEd_diff
    rw [hCL] at hmul
    have h2 : B.lam1 * (113 * 0.96 * |xM - x700|) ≤ B.lam1 * 0.1051 := by
      linarith [show 113 * B.lam1 * (0.96 * |xM - x700|) = B.lam1 * (113 * 0.96 * |xM - x700|) by ring,
                show 0.1051 * B.lam1 = B.lam1 * 0.1051 by ring]
    have h3 := le_of_mul_le_mul_left h2 hl1
    linarith
  exact ⟨hu700, hxM, hx700, hx_diff, hh0_slope, hma, hpb⟩

private lemma far_t1_angle_over_700 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y b yc : ℝ} {C : Cyl} {um up : ℝ → ℝ} {ac bc u' y₁ s : ℝ} (hs : s = 1 ∨ s = -1)
    (hq0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ |B.f B.τ₁ yc| * (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hτ : τ ∈ Icc B.τ₁ σ) (hlt_t1 : B.t1 < (B.P τ).t) (hrb : B.lam τ * y / B.lam1 ≤ b) (_hb700 : b ≤ 700)
    (hyc : yc ∈ Icc yG0 700) (hAM : |B.f B.τ₁ yc| ≤ AX700)
    (hyc650 : 600.5 < B.lam τ * y / B.lam1 → yc = 650.25)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) C um up ac bc)
    (hu' : u' ∈ Icc (um B.t1) (up B.t1))
    (hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))))
    (hy₁_def : y₁ = Yh S B (γ (B.t1, u'))) (hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 1051 / 10000)
    (hy700 : 700 < y₁) :
    |Real.arctan (tq (pθ γ (B.t1, u') * conj (dCyl S B s hs).e))| ≤
      Real.arctan (927676 / 10000000) +
        (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := hlt_t1.le
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have h12 := (abs_le.1 hy1_dist).2
  have hmin700 : min (b + 1051 / 10000) 700 = 700 := min_eq_right (by linarith [hy700, hrb, h12])
  have h700I : (700 : ℝ) ∈ Icc yG0 700 := by unfold yG0; norm_num
  set Ed := dCyl S B s hs
  have hEe : Ed.e = (s : ℂ) * S.rayDir := rfl
  have hqAM : |(C.e * conj Ed.e).im| ≤ AX700 * (C.e * conj Ed.e).re :=
    hq.trans (mul_le_mul_of_nonneg_right hAM hq0.le)
  set xM := C.xi (γ (B.t1, u')) / C.L with hxM_def
  set x700 := C.xi (γ (B.t1, B.ϑ₁ 700)) / C.L with hx700_def
  let h0 : ℝ → ℝ := fun x => graphFn γ C B.t1 um up (0, x)
  obtain ⟨hu700, hxM, hx700, hx_diff, hh0_slope, hma, hpb⟩ :=
    far_over_700_x_diff_le hγ hwinτ hl1 hPD hs hq0 hq httτ hrb _hb700 hyc hAM hyc650 hmc
      hu' hCxi_eq hy₁_def hy1_dist hy700
  let df : ℝ → ℝ := fun x => Real.arctan (derivWithin h0 (Icc (-C.X) C.X) x)
  have hdf_lip : |df xM - df x700| ≤ 1 / 10000 :=
    far_over_700_df_lip hγ hwinτ httτ hmc hma hpb hxM hx700 hx_diff
  have hu'_pos : 0 < (pθ γ (B.t1, u') * conj C.e).re := by
    rw [← Gauge.pθ_xiOf hγ ht1 _]; exact hmc.hJ.pos _ ⟨le_rfl, httτ⟩ _ hu'
  have hu700_pos : 0 < (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e).re := by
    rw [← Gauge.pθ_xiOf hγ ht1 _]; exact hmc.hJ.pos _ ⟨le_rfl, httτ⟩ _ hu700
  have hsl_M : derivWithin h0 (Icc (-C.X) C.X) xM = tq (pθ γ (B.t1, u') * conj C.e) := by
    have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨le_rfl, httτ⟩ hu'
    rw [sub_self, zero_div, ← hxM_def] at this
    simpa [dx, h0, iteratedDerivWithin_one] using this
  have hsl_700 : derivWithin h0 (Icc (-C.X) C.X) x700 = tq (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e) := by
    have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨le_rfl, httτ⟩ hu700
    rw [sub_self, zero_div, ← hx700_def] at this
    simpa [dx, h0, iteratedDerivWithin_one] using this
  have hq_tq : |tq (C.e * conj Ed.e)| ≤ AX700 := by
    have hEe : Ed.e = (s : ℂ) * S.rayDir := rfl
    rw [hEe]
    unfold tq; rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    exact hqAM
  have hprod_M : tq (pθ γ (B.t1, u') * conj C.e) * tq (C.e * conj Ed.e) < 1 := by
    have h1 : |tq (pθ γ (B.t1, u') * conj C.e)| ≤ 0.08 := by rw [← hsl_M]; exact hh0_slope xM hxM
    have h2 : |tq (pθ γ (B.t1, u') * conj C.e) * tq (C.e * conj Ed.e)| ≤ 0.08 * AX700 := by
      rw [abs_mul]; exact mul_le_mul h1 hq_tq (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (tq (pθ γ (B.t1, u') * conj C.e) * tq (C.e * conj Ed.e)),
      show (0.08 : ℝ) * AX700 < 1 by norm_num [AX700]]
  have hprod_700 : tq (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e) * tq (C.e * conj Ed.e) < 1 := by
    have h1 : |tq (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e)| ≤ 0.08 := by rw [← hsl_700]; exact hh0_slope x700 hx700
    have h2 : |tq (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e) * tq (C.e * conj Ed.e)| ≤ 0.08 * AX700 := by
      rw [abs_mul]; exact mul_le_mul h1 hq_tq (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (tq (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e) * tq (C.e * conj Ed.e)),
      show (0.08 : ℝ) * AX700 < 1 by norm_num [AX700]]
  have e_mul_u' : pθ γ (B.t1, u') * conj Ed.e = (pθ γ (B.t1, u') * conj C.e) * (C.e * conj Ed.e) := by
    calc pθ γ (B.t1, u') * conj Ed.e = pθ γ (B.t1, u') * (conj C.e * C.e) * conj Ed.e := by
          rw [conj_mul_self_unit C, mul_one]
      _ = _ := by ring
  have e_mul_700 : pθ γ (B.t1, B.ϑ₁ 700) * conj Ed.e = (pθ γ (B.t1, B.ϑ₁ 700) * conj C.e) * (C.e * conj Ed.e) := by
    calc pθ γ (B.t1, B.ϑ₁ 700) * conj Ed.e = pθ γ (B.t1, B.ϑ₁ 700) * (conj C.e * C.e) * conj Ed.e := by
          rw [conj_mul_self_unit C, mul_one]
      _ = _ := by ring
  have hang_M := (ang_mul hu'_pos hq0 hprod_M).2
  have hang_700 := (ang_mul hu700_pos hq0 hprod_700).2
  rw [← hEe] at hang_M hang_700
  have hY1 : yG0 < B.Ymax B.τ₁ := by rw [ymax_τ₁ hl1]; unfold yG0; norm_num
  have hray1 : IsRayChart S ((B.P B.τ₁).curve γ) yG0 (B.Ymax B.τ₁)
      (fun z => B.h (B.τ₁, z)) (fun z => B.ϑ (B.τ₁, z)) := by
    rw [ymax_τ₁ hl1]; exact pd_ray hPD
  have hf_700 : tq (pθ γ (B.t1, B.ϑ₁ 700) * conj Ed.e) = B.f B.τ₁ 700 := by
    have h1 := ray_tq_eq hγ ht1 hl1 hY1 hray1 (by rw [ymax_τ₁ hl1]; exact h700I) hs
    rwa [show (B.P B.τ₁).t = B.t1 from rfl, ← hPD.theta1 700 h700I] at h1
  have hsub_ang : Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e)) - Real.arctan (B.f B.τ₁ 700) = df xM - df x700 := by
    rw [← hf_700, e_mul_u', e_mul_700, hang_M, hang_700]
    simp only [df, hsl_M, hsl_700]
    ring
  have h700_far := t1_far_angle_le hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar ⟨by norm_num, le_rfl⟩
  have hF0 := F0_3796875_le
  have hF0_ang : Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) ≤ Real.arctan (927676 / 10000000) :=
    Real.arctan_strictMono.monotone hF0
  calc |Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e))|
      = |Real.arctan (B.f B.τ₁ 700) + (Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e)) - Real.arctan (B.f B.τ₁ 700))| :=
          congrArg abs (by ring)
    _ ≤ |Real.arctan (B.f B.τ₁ 700)| + |df xM - df x700| := (abs_add_le _ _).trans (by rw [hsub_ang])
    _ ≤ (Real.arctan (927676 / 10000000) + (0.04 / 113) * √(5 / 4) * (700 - 379.5)) + 1 / 10000 :=
          add_le_add (h700_far.trans (add_le_add hF0_ang le_rfl)) hdf_lip
    _ = Real.arctan (927676 / 10000000) +
          (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 := by
          rw [hmin700]

private lemma far_t1_angle_at_u' {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y b yc : ℝ} {C : Cyl} {um up : ℝ → ℝ} {ac bc u' y₁ s : ℝ} (hs : s = 1 ∨ s = -1)
    (hq0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ |B.f B.τ₁ yc| * (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hτ : τ ∈ Icc B.τ₁ σ) (hlt_t1 : B.t1 < (B.P τ).t)
    (hrlo : 379.5 ≤ B.lam τ * y / B.lam1) (hrb : B.lam τ * y / B.lam1 ≤ b) (hb700 : b ≤ 700)
    (hyc : yc ∈ Icc yG0 700) (hAM : |B.f B.τ₁ yc| ≤ AX700)
    (hdist_yc : |B.lam τ * y / B.lam1 - yc| ≤ 110.5)
    (hyc650 : 600.5 < B.lam τ * y / B.lam1 → yc = 650.25)
    (hmc : MemberCovProps γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) C um up ac bc)
    (hu' : u' ∈ Icc (um B.t1) (up B.t1))
    (hCxi_eq : C.xi (γ (B.t1, u')) = C.xi (γ ((B.P τ).t, B.ϑ (τ, y))))
    (hy₁_def : y₁ = Yh S B (γ (B.t1, u'))) (hy1_dist : |y₁ - B.lam τ * y / B.lam1| ≤ 1051 / 10000) :
    |Real.arctan (tq (pθ γ (B.t1, u') * conj (dCyl S B s hs).e))| ≤
      Real.arctan (927676 / 10000000) +
        (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := hlt_t1.le
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have h379_min : (0 : ℝ) ≤ min (b + 1051 / 10000) 700 - 379.5 :=
    sub_nonneg.2 (le_min (by linarith [hrlo, hrb]) (by norm_num))
  have hpos_m : (0 : ℝ) ≤ (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) := by positivity
  by_cases hy700 : y₁ ≤ 700
  · have hy1_I : y₁ ∈ Icc yG0 700 := by
      have := (abs_le.1 hy1_dist).1
      exact ⟨by unfold yG0; linarith [hrlo], hy700⟩
    have hy1_dist_yc : |y₁ - yc| ≤ 111 := calc
      |y₁ - yc| = |(y₁ - B.lam τ * y / B.lam1) + (B.lam τ * y / B.lam1 - yc)| := congrArg abs (by ring)
      _ ≤ |y₁ - B.lam τ * y / B.lam1| + |B.lam τ * y / B.lam1 - yc| := abs_add_le _ _
      _ ≤ 1051 / 10000 + 110.5 := add_le_add hy1_dist hdist_yc
      _ ≤ 111 := by norm_num
    have hEd_eq : (dCyl S B s hs).xi (γ (B.t1, u')) = (dCyl S B s hs).xi (γ (B.t1, B.ϑ₁ y₁)) := by
      rw [dCyl_xi hl1 hs _, dCyl_xi hl1 hs _, ← hy₁_def, Yh_chart hPD hy1_I]
    obtain ⟨hu'_eq, -⟩ := far_u'_is_chart hγ hwinσ hFL hlam hBS hPD hτ httτ hyc hAM hmc hu' s hs hq0 hq
      hy1_I hy1_dist_yc hEd_eq
    have hY1 : yG0 < B.Ymax B.τ₁ := by rw [ymax_τ₁ hl1]; unfold yG0; norm_num
    have hray1 : IsRayChart S ((B.P B.τ₁).curve γ) yG0 (B.Ymax B.τ₁)
        (fun z => B.h (B.τ₁, z)) (fun z => B.ϑ (B.τ₁, z)) := by
      rw [ymax_τ₁ hl1]; exact pd_ray hPD
    have hr_tq : tq (pθ γ (B.t1, u') * conj (dCyl S B s hs).e) = B.f B.τ₁ y₁ := by
      have h1 := ray_tq_eq hγ ht1 hl1 hY1 hray1 (by rw [ymax_τ₁ hl1]; exact hy1_I) hs
      rw [show (B.P B.τ₁).t = B.t1 from rfl, ← hPD.theta1 y₁ hy1_I] at h1
      rw [hu'_eq]; exact h1
    rw [hr_tq]
    have hF0 := F0_3796875_le
    by_cases hy379 : y₁ ≤ 379.5
    · have hy1_W : y₁ ∈ Icc ((6075 / 16 : ℝ) / (3 / 2)) (6075 / 16) := by
        have := (abs_le.1 hy1_dist).1
        exact ⟨by linarith [hrlo], by linarith [hy379]⟩
      have hf1 := (t1_H3_bounds hγ ht hid H (W := 6075 / 16) (y₁ := y₁)
        (by norm_num) (by norm_num) hy1_W).2.2.1
      have h1 : |B.f B.τ₁ y₁| ≤ 927676 / 10000000 := hf1.trans hF0
      have h2 : |Real.arctan (B.f B.τ₁ y₁)| ≤ Real.arctan (927676 / 10000000) := by
        rw [abs_arctan]; exact Real.arctan_strictMono.monotone h1
      linarith [hpos_m]
    · push Not at hy379
      have hfar1 := t1_far_angle_le hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar ⟨hy379.le, hy700⟩
      have hF0_ang : Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) ≤ Real.arctan (927676 / 10000000) :=
        Real.arctan_strictMono.monotone hF0
      have hy_diff : y₁ - 379.5 ≤ min (b + 1051 / 10000) 700 - 379.5 := by
        have := (abs_le.1 hy1_dist).2
        exact sub_le_sub_right (le_min (by linarith [hrb]) hy700) _
      have hmul : (0.04 / 113) * √(5 / 4) * (y₁ - 379.5) ≤
          (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) :=
        mul_le_mul_of_nonneg_left hy_diff (by positivity)
      linarith
  · push Not at hy700
    exact far_t1_angle_over_700 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hs hq0 hq hτ hlt_t1
      hrb hb700 hyc hAM hyc650 hmc hu' hCxi_eq hy₁_def hy1_dist hy700

private lemma curv_frame_eq {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {B : BSData} {τ θ : ℝ}
    (hγ : IsCDF I γ) (htI : (B.P τ).t ∈ I) (hlτ : 0 < B.lam τ) :
    |curv ((B.P τ).curve γ) θ| = B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) θ| := by
  have hm : ((B.lam τ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hlτ.ne')
  have haff := Gauge.curv_affine ((B.P τ).xi : ℂ) (hγ.slice_contDiff htI)
    (hγ.reg (B.P τ).t htI) hm θ
  have he_c : (B.P τ).curve γ =
      fun θ' => (γ ((B.P τ).t, θ') - ((B.P τ).xi : ℂ)) * ((B.lam τ : ℂ)⁻¹) := by
    funext θ'; unfold FramePt.curve BSData.lam; ring
  have hnm : ‖(B.lam τ : ℂ)⁻¹‖ = (B.lam τ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlτ]
  rw [he_c, haff, hnm, div_inv_eq_mul, abs_mul, abs_of_pos hlτ, mul_comm]

/-- **Sharp chained far pointwise bound (`U7`)** on `y ∈ [350, 700]` with `379.5 ≤ λ(τ)y/λ₁ ≤ b`:
gives `|B.f τ y| ≤ Fb` and `|B.fD τ y| ≤ D1`. -/
theorem far_point_sharp {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y b Fb D1 rt : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc (350 : ℝ) 700)
    (hrlo : 379.5 ≤ B.lam τ * y / B.lam1) (hrb : B.lam τ * y / B.lam1 ≤ b) (hb700 : b ≤ 700)
    (hFb0 : 0 ≤ Fb) (_hFb25 : Fb ≤ 2 / 5)
    (hD_ang : (0.04 / 113) * (1118034 / 1000000) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 + devF.d1 ≤ 1 / 2)
    (hTan : let d := (0.04 / 113) * (1118034 / 1000000) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 + devF.d1
      0 < 1 - d ^ 2 / 2 ∧ 0 < 1 - (927676 / 10000000) * (d / (1 - d ^ 2 / 2)) ∧
      ((927676 / 10000000 : ℝ) + d / (1 - d ^ 2 / 2)) / (1 - (927676 / 10000000) * (d / (1 - d ^ 2 / 2))) ≤ Fb)
    (hrt0 : 0 ≤ rt) (hrt : 1 + Fb ^ 2 ≤ rt ^ 2) (hD1 : (1 + Fb ^ 2) * rt * (b / 113) * 0.078095 ≤ D1) :
    |B.f τ y| ≤ Fb ∧ |B.fD τ y| ≤ D1 := by
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have httτ : B.t1 ≤ (B.P τ).t := (htm τ hτ).1
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have htI : (B.P τ).t ∈ I := hwinσ (htm τ hτ)
  have h700Y : 700 ≤ B.Ymax τ := by
    unfold BSData.Ymax; rw [le_div_iff₀ hlτ]; exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
  have hr_hi : B.lam τ * y / B.lam1 ≤ 700 := hrb.trans hb700
  have hs54 : √(5 / 4 : ℝ) ≤ 1118034 / 1000000 := sqrt_le_q (by norm_num) (by norm_num)
  have hmin0 : 0 ≤ min (b + 1051 / 10000) 700 - 379.5 :=
    sub_nonneg.2 (le_min (by linarith [hrlo, hrb]) (by norm_num))
  set d_ang : ℝ := (0.04 / 113) * (1118034 / 1000000) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 + devF.d1
  have hd_pos : 0 ≤ d_ang := by unfold d_ang; have := (by norm_num [devF] : (0 : ℝ) ≤ devF.d1); positivity
  have hpi : Real.arctan (927676 / 10000000) + d_ang < π / 2 :=
    arctan_add_lt_pi_div_two (by norm_num) hd_pos (hD_ang.trans (by norm_num))
      (by linarith [hTan.1]) hTan.2.1
  have htan_ub : tanAdd (927676 / 10000000) d_ang ≤ Fb :=
    (tanAdd_sharp (by norm_num) hd_pos (hD_ang.trans (by norm_num)) hTan.1 hTan.2.1).2.trans hTan.2.2
  have hp32_Fb : p32 (sq1 Fb) ≤ (1 + Fb ^ 2) * rt := by
    have h1 := p32_le (sq1_nonneg Fb) hrt0 (sqrt_le_q hrt0 (by unfold sq1; exact hrt))
    simpa [sq1] using h1
  rcases eq_or_lt_of_le httτ with he_t1 | hlt_t1
  · obtain rfl : τ = B.τ₁ := t_eq_t1_iff hFL hlam hτ he_t1.symm
    have hy1 : B.lam B.τ₁ * y / B.lam1 = y := by
      have e : B.lam B.τ₁ = B.lam1 := rfl; rw [e]; field_simp [hl1.ne']
    rw [hy1] at hrlo hrb hr_hi
    have hy_far : y ∈ Icc (379.5 : ℝ) 700 := ⟨hrlo, hr_hi⟩
    have hang := t1_far_angle_le hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hy_far
    have hF0 := F0_3796875_le
    have hF0_ang : Real.arctan (Uprof alpha1 (6075 / 16) + S0H3 (6075 / 16)) ≤ Real.arctan (927676 / 10000000) :=
      Real.arctan_strictMono.monotone hF0
    have hy_min : y - 379.5 ≤ min (b + 1051 / 10000) 700 - 379.5 :=
      sub_le_sub_right (le_min (by linarith [hrb]) hr_hi) _
    have hang_bd : |Real.arctan (B.f B.τ₁ y)| ≤ Real.arctan (927676 / 10000000) + d_ang := by
      have hm1 : (0.04 / 113) * √(5 / 4) * (y - 379.5) ≤
          (0.04 / 113) * (1118034 / 1000000) * (min (b + 1051 / 10000) 700 - 379.5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs54 (by norm_num)) hy_min (by linarith [hrlo]) (by positivity)
      have hm2 : (0 : ℝ) ≤ 1 / 10000 + devF.d1 := by norm_num [devF]
      dsimp only [d_ang]; linarith
    have hf_le : |B.f B.τ₁ y| ≤ Fb := (abs_le_tan hpi hang_bd).trans htan_ub
    have hfD1 := t1_far_fD_le hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hy_far
    have hp_mono : (1 + B.f B.τ₁ y ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + Fb ^ 2) * rt :=
      (p32_sq1_le_of hFb0 hf_le).trans hp32_Fb
    have hp32_eq : p32 (sq1 (B.f B.τ₁ y)) = (1 + B.f B.τ₁ y ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [FC.rpow32 (by positivity)]; rfl
    have hfD_le : |B.fD B.τ₁ y| ≤ D1 := by
      have hb0 : 0 ≤ b := le_trans (by norm_num) (hrlo.trans hrb)
      calc |B.fD B.τ₁ y| ≤ (0.04 / 113) * p32 (sq1 (B.f B.τ₁ y)) * y := hfD1
        _ ≤ (0.04 / 113) * ((1 + Fb ^ 2) * rt) * b :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hp32_eq ▸ hp_mono) (by norm_num))
              hrb (by linarith [hy.1]) (by positivity)
        _ ≤ (1 + Fb ^ 2) * rt * (b / 113) * 0.078095 := by
            have : (0 : ℝ) ≤ (1 + Fb ^ 2) * rt * (b / 113) := by positivity
            have : (0.04 : ℝ) ≤ 0.078095 := by norm_num
            nlinarith
        _ ≤ D1 := hD1
    exact ⟨hf_le, hfD_le⟩
  · have hpoint : ∀ z ∈ Icc (350 : ℝ) 700, 379.5 ≤ B.lam τ * z / B.lam1 → B.lam τ * z / B.lam1 ≤ b →
        |B.f τ z| ≤ Fb ∧ (z < B.Ymax τ → |B.fD τ z| ≤ D1) := by
      intro z hz hzlo hz_b
      have hzI : z ∈ Icc yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hz.1], hz.2.trans h700Y⟩
      have hz_hi : B.lam τ * z / B.lam1 ≤ 700 := hz_b.trans hb700
      obtain ⟨yc, C, um, up, ac, bc, u', y₁, hyc, hAM, hdist_yc, hyc650, hmc, hu', hCxi_eq, hy₁_def, hy1_dist⟩ :=
        far_t1_match hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hτ hzI hzlo hz_hi hlt_t1
      have hCL : C.L = 113 * B.lam1 := by rw [hmc.hC.2.2.1]; norm_num [farFam]
      have hCX : C.X = 2 := by rw [hmc.hC.2.2.2]; norm_num [farFam]
      have hCLp : 0 < C.L := C.L_pos
      have hτM_def : ((B.P τ).t - B.t1) / C.L ^ 4 ∈ Icc 0 (((B.P τ).t - B.t1) / C.L ^ 4) :=
        ⟨div_nonneg (sub_nonneg.2 httτ) (pow_pos hCLp 4).le, le_rfl⟩
      set xM := C.xi (γ ((B.P τ).t, B.ϑ (τ, z))) / C.L with hxM_def
      have hxM : xM ∈ Icc (-1 : ℝ) 1 := by
        rw [hxM_def]
        exact ⟨by rw [le_div_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).1],
               by rw [div_le_iff₀ hCLp]; linarith [(abs_le.1 hmc.hx1).2]⟩
      have hxMX : xM ∈ Icc (-C.X) C.X := ⟨by linarith [hxM.1, hCX], by linarith [hxM.2, hCX]⟩
      obtain ⟨s, hs, hax_fn⟩ := axis_sign hγ ht1 hPD
      obtain ⟨hq0, hq⟩ := hax_fn yc hyc hmc.hC
      set Ed := dCyl S B s hs
      have hEe : Ed.e = (s : ℂ) * S.rayDir := rfl
      have hrayτ := (hBS τ hτ).1.2.1.ray
      have hYτ : yG0 < B.Ymax τ := by unfold yG0; linarith
      have hu_pos : 0 < (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e).re := by
        rw [← Gauge.pθ_xiOf hγ htI _]; exact hmc.hJ.pos _ ⟨httτ, le_rfl⟩ _ hmc.hu
      have hu'_pos : 0 < (pθ γ (B.t1, u') * conj C.e).re := by
        rw [← Gauge.pθ_xiOf hγ ht1 _]; exact hmc.hJ.pos _ ⟨le_rfl, httτ⟩ _ hu'
      have hsl_τ : dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
          tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) := by
        have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨httτ, le_rfl⟩ hmc.hu
        rwa [← hxM_def] at this
      have hsl_0 : dx C.X (graphFn γ C B.t1 um up) 1 0 xM = tq (pθ γ (B.t1, u') * conj C.e) := by
        have hx' : C.xi (γ (B.t1, u')) / C.L = xM := by rw [hCxi_eq, hxM_def]
        have := slope_tq hγ hwinτ hlt_t1 hmc.hJ ⟨le_rfl, httτ⟩ hu'
        rwa [sub_self, zero_div, hx'] at this
      obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hmc.hJ ⟨le_rfl, httτ⟩) hmc.hArc.1 hmc.hθ hmc.hArc.2
      have hdx0_le : |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| ≤ 0.08 := by
        rw [dx_zero hma hpb 1 xM]; exact (hmc.hOD.slope xM hxMX).trans (by norm_num [farFam])
      have hdev := (hmc.hdev _ hτM_def).1 xM hxM
      have hdxτ_le : |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM| ≤ 1 := by
        have e : dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
            dx C.X (graphFn γ C B.t1 um up) 1 0 xM +
              (dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                dx C.X (graphFn γ C B.t1 um up) 1 0 xM) := by ring
        calc |dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM|
            ≤ |dx C.X (graphFn γ C B.t1 um up) 1 0 xM| + devF.d1 := by
                rw [e]; exact (abs_add_le _ _).trans (add_le_add le_rfl hdev.1)
          _ ≤ 0.08 + devF.d1 := add_le_add hdx0_le le_rfl
          _ ≤ 1 := by norm_num [devF]
      have hdiff_ang : |Real.arctan (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e)) -
            Real.arctan (tq (pθ γ (B.t1, u') * conj C.e))| ≤ devF.d1 := by
        rw [← hsl_τ, ← hsl_0]
        exact (arctan_lip _ _).trans hdev.1
      have hq_u'_le : |Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e))| ≤
          Real.arctan (927676 / 10000000) +
            (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000 :=
        far_t1_angle_at_u' hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hs hq0 hq hτ hlt_t1
          hzlo hz_b hb700 hyc hAM hdist_yc hyc650 hmc hu' hCxi_eq hy₁_def hy1_dist
      have hq_tq : |tq (C.e * conj Ed.e)| ≤ AX700 := by
        rw [hEe]
        unfold tq; rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
        exact hq.trans (mul_le_mul_of_nonneg_right hAM hq0.le)
      have hprod_τ : tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * tq (C.e * conj Ed.e) < 1 := by
        have h1 : |tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * tq (C.e * conj Ed.e)| ≤ 1 * AX700 := by
          rw [abs_mul]; exact mul_le_mul (hsl_τ ▸ hdxτ_le) hq_tq (abs_nonneg _) zero_le_one
        linarith [le_abs_self (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * tq (C.e * conj Ed.e)),
          show (1 : ℝ) * AX700 < 1 by norm_num [AX700]]
      have hprod_0 : tq (pθ γ (B.t1, u') * conj C.e) * tq (C.e * conj Ed.e) < 1 := by
        have h1 : |tq (pθ γ (B.t1, u') * conj C.e) * tq (C.e * conj Ed.e)| ≤ 0.08 * AX700 := by
          rw [abs_mul]; exact mul_le_mul (hsl_0 ▸ hdx0_le) hq_tq (abs_nonneg _) (by norm_num)
        linarith [le_abs_self (tq (pθ γ (B.t1, u') * conj C.e) * tq (C.e * conj Ed.e)),
          show (0.08 : ℝ) * AX700 < 1 by norm_num [AX700]]
      have e_mul_τ : pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj Ed.e =
          (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e) * (C.e * conj Ed.e) := by
        calc pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj Ed.e =
              pθ γ ((B.P τ).t, B.ϑ (τ, z)) * (conj C.e * C.e) * conj Ed.e := by
                rw [conj_mul_self_unit C, mul_one]
          _ = _ := by ring
      have e_mul_0 : pθ γ (B.t1, u') * conj Ed.e = (pθ γ (B.t1, u') * conj C.e) * (C.e * conj Ed.e) := by
        calc pθ γ (B.t1, u') * conj Ed.e = pθ γ (B.t1, u') * (conj C.e * C.e) * conj Ed.e := by
              rw [conj_mul_self_unit C, mul_one]
          _ = _ := by ring
      have hang_τ := (ang_mul hu_pos hq0 hprod_τ).2
      have hang_0 := (ang_mul hu'_pos hq0 hprod_0).2
      have hray_eq : tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj Ed.e) = B.f τ z :=
        ray_tq_eq hγ htI hlτ hYτ hrayτ hzI hs
      rw [← hEe, ← e_mul_τ, hray_eq] at hang_τ
      rw [← hEe, ← e_mul_0] at hang_0
      have hang_sub : Real.arctan (B.f τ z) - Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e)) =
          Real.arctan (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e)) -
            Real.arctan (tq (pθ γ (B.t1, u') * conj C.e)) := by
        rw [hang_τ, hang_0]; ring
      have hm_s : (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) ≤
          (0.04 / 113) * (1118034 / 1000000) * (min (b + 1051 / 10000) 700 - 379.5) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs54 (by norm_num)) hmin0
      have hang_f : |Real.arctan (B.f τ z)| ≤ Real.arctan (927676 / 10000000) + d_ang := by
        calc |Real.arctan (B.f τ z)|
            = |Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e)) +
                (Real.arctan (B.f τ z) - Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e)))| :=
                congrArg abs (by ring)
          _ ≤ |Real.arctan (tq (pθ γ (B.t1, u') * conj Ed.e))| +
                |Real.arctan (tq (pθ γ ((B.P τ).t, B.ϑ (τ, z)) * conj C.e)) -
                  Real.arctan (tq (pθ γ (B.t1, u') * conj C.e))| := by
                rw [hang_sub]; exact abs_add_le _ _
          _ ≤ (Real.arctan (927676 / 10000000) +
                (0.04 / 113) * √(5 / 4) * (min (b + 1051 / 10000) 700 - 379.5) + 1 / 10000) + devF.d1 :=
                add_le_add hq_u'_le hdiff_ang
          _ ≤ Real.arctan (927676 / 10000000) + d_ang := by unfold d_ang; linarith
      have hf_z : |B.f τ z| ≤ Fb := (abs_le_tan hpi hang_f).trans htan_ub
      refine ⟨hf_z, fun hz_lt => ?_⟩
      have hz_in : z ∈ Ioo yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hz.1], hz_lt⟩
      have hreq := abs_curv_rayChart_eq (FarCurvRay.frame_curve_contDiff hγ htI) hrayτ hz_in
      have efd : B.fD τ z = z * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) z := by
        show slopeD (B.Ymax τ) (fun w => B.h (τ, w)) z = _; unfold slopeD BSData.f; rfl
      have hcurv_rel : |curv ((B.P τ).curve γ) (B.ϑ (τ, z))| =
          B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))| :=
        curv_frame_eq hγ htI hlτ
      have hκ := abs_curv_on_arc hγ hlt_t1 hwinτ hmc.hJ (by rw [hCX]; norm_num)
        ⟨httτ, le_rfl⟩ hmc.hu hmc.hx1
      rw [← hxM_def] at hκ
      have hdx2_le : |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM| ≤ 0.078095 := by
        have h0 : |dx C.X (graphFn γ C B.t1 um up) 2 0 xM| ≤ 0.04 := by
          rw [dx_zero hma hpb 2 xM]; exact (hmc.hOD.curv xM hxMX).trans (by norm_num [farFam])
        have e : dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM =
            dx C.X (graphFn γ C B.t1 um up) 2 0 xM +
              (dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM -
                dx C.X (graphFn γ C B.t1 um up) 2 0 xM) := by ring
        calc |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM|
            ≤ |dx C.X (graphFn γ C B.t1 um up) 2 0 xM| + devF.d2 := by
                rw [e]; exact (abs_add_le _ _).trans (add_le_add le_rfl hdev.2)
          _ ≤ 0.04 + devF.d2 := add_le_add h0 le_rfl
          _ = 0.078095 := by norm_num [devF]
      have hcurv_arc : B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))| ≤ 0.078095 / 113 := by
        have h1 : |dx C.X (graphFn γ C B.t1 um up) 2 (((B.P τ).t - B.t1) / C.L ^ 4) xM| /
            (1 + dx C.X (graphFn γ C B.t1 um up) 1 (((B.P τ).t - B.t1) / C.L ^ 4) xM ^ 2) ^ ((3 : ℝ) / 2) ≤
            0.078095 :=
          (div_le_self (abs_nonneg _) (one_le_rpow32 _)).trans hdx2_le
        rw [hκ, hCL] at h1
        calc B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|
            = (113 * B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) / 113 := by ring
          _ ≤ 0.078095 / 113 := div_le_div_of_nonneg_right h1 (by norm_num)
      have hQ_le : (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) ≤ (1 + Fb ^ 2) * rt :=
        (p32_sq1_le_of hFb0 hf_z).trans hp32_Fb
      have hfeqτ : B.f τ = derivWithin (fun w => B.h (τ, w)) (Icc yG0 (B.Ymax τ)) := rfl
      have hQ0 : 0 < (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      have hz0 : 0 < z := by linarith [hz.1]
      have hdrv : |derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) z| =
          (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) := by
        rw [← hcurv_rel, ← hreq, ← hfeqτ]; field_simp [hQ0.ne']
      have hr_z : z * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) ≤ b * (0.078095 / 113) := by
        have e : z * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) =
            (B.lam τ * z / B.lam1) * (B.lam1 * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|) := by
          field_simp [hl1.ne']
        rw [e]
        exact mul_le_mul hz_b hcurv_arc (by positivity) (by linarith [hzlo])
      rw [efd, abs_mul, abs_of_pos hz0, hdrv]
      calc z * ((1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|))
          = (1 + B.f τ z ^ 2) ^ ((3 : ℝ) / 2) * (z * (B.lam τ * |curv (fun θ' => γ ((B.P τ).t, θ')) (B.ϑ (τ, z))|)) := by ring
        _ ≤ ((1 + Fb ^ 2) * rt) * (b * (0.078095 / 113)) :=
            mul_le_mul hQ_le hr_z (mul_nonneg hz0.le (mul_nonneg hlτ.le (abs_nonneg _))) (by positivity)
        _ = (1 + Fb ^ 2) * rt * (b / 113) * 0.078095 := by ring
        _ ≤ D1 := hD1
    have hyI : y ∈ Icc yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hy.1], hy.2.trans h700Y⟩
    have hmain' := hpoint y hy hrlo hrb
    refine ⟨hmain'.1, ?_⟩
    rcases lt_or_eq_of_le hyI.2 with hy_lt | hy_eq
    · exact hmain'.2 hy_lt
    · have hY700 : B.Ymax τ = 700 := le_antisymm (hy_eq ▸ hy.2) h700Y
      have hrayτ := (hBS τ hτ).1.2.1.ray
      have hbig : yG0 < B.Ymax τ := by unfold yG0; linarith
      have hf_cd : ContDiffOn ℝ 1 (B.f τ) (Icc yG0 (B.Ymax τ)) :=
        rayChart_f_contDiffOn (FarCurvRay.frame_curve_contDiff hγ htI) hbig hrayτ
      have hU : UniqueDiffOn ℝ (Icc yG0 (B.Ymax τ)) := uniqueDiffOn_Icc hbig
      have hcd2 : ContinuousOn (derivWithin (B.f τ) (Icc yG0 (B.Ymax τ))) (Icc yG0 (B.Ymax τ)) :=
        hf_cd.continuousOn_derivWithin hU le_rfl
      have hfd_c : ContinuousOn (fun z => |B.fD τ z|) (Icc yG0 (B.Ymax τ)) := by
        have e : (fun z => |B.fD τ z|) = fun z => |z * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) z| := rfl
        rw [e]; exact (continuousOn_id.mul hcd2).abs
      have ha_lt : max (350 : ℝ) (379.5 * B.lam1 / B.lam τ) < 700 := by
        rw [max_lt_iff]
        refine ⟨by norm_num, ?_⟩
        have h1 : B.lam1 = B.lam τ := by
          have e : 700 * B.lam1 / B.lam τ = 700 := hY700
          rw [div_eq_iff hlτ.ne'] at e; linarith
        rw [h1, mul_div_cancel_right₀ _ hlτ.ne']; norm_num
      have h700_mem : (700 : ℝ) ∈ Icc yG0 (B.Ymax τ) := by rw [hY700]; exact ⟨by unfold yG0; norm_num, le_rfl⟩
      have htend : Filter.Tendsto (fun z => |B.fD τ z|)
          (𝓝[Ico (max 350 (379.5 * B.lam1 / B.lam τ)) 700] 700) (𝓝 |B.fD τ 700|) :=
        (hfd_c 700 h700_mem).tendsto.mono_left (nhdsWithin_mono 700 fun z hz =>
          ⟨by unfold yG0; linarith [(le_max_left _ _).trans hz.1], by rw [hY700]; exact hz.2.le⟩)
      have : (𝓝[Ico (max (350 : ℝ) (379.5 * B.lam1 / B.lam τ)) 700] 700).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ha_lt]; infer_instance
      have hle700 : |B.fD τ 700| ≤ D1 := by
        refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun z hz => ?_)
        have hzI : z ∈ Icc (350 : ℝ) 700 := ⟨(le_max_left _ _).trans hz.1, hz.2.le⟩
        have hz_lo : 379.5 ≤ B.lam τ * z / B.lam1 := by
          have h1 : 379.5 * B.lam1 / B.lam τ ≤ z := (le_max_right _ _).trans hz.1
          rw [div_le_iff₀ hlτ] at h1
          rw [le_div_iff₀ hl1]; linarith
        have hz_b : B.lam τ * z / B.lam1 ≤ b := by
          have h1 : z ≤ y := by rw [hy_eq, hY700]; exact hz.2.le
          exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hlτ.le) hl1.le).trans hrb
        exact (hpoint z hzI hz_lo hz_b).2 (by rw [hY700]; exact hz.2)
      rwa [hy_eq, hY700]

/-! ### Certified rational `Uprof`, `log`, and `piece_l2_k2_const` `A`-caps -/

private lemma uprof_331 : Uprof alpha1 (331.5 : ℝ) ≤ 0.075 := by
  have h := Uprof_cert_rat (a := 663) (b := 2) (m := 11536) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (331.5 : ℝ) ≤ cU * alpha1 * (331.5 * (11536 / 10 ^ 4)) := by
    norm_num at h ⊢; exact h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma uprof_379 : Uprof alpha1 (379.5 : ℝ) ≤ 0.0861 := by
  have h := Uprof_cert_rat (a := 759) (b := 2) (m := 11575) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (379.5 : ℝ) ≤ cU * alpha1 * (379.5 * (11575 / 10 ^ 4)) := by
    norm_num at h ⊢; exact h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma uprof_490 : Uprof alpha1 (490 : ℝ) ≤ 0.1118 := by
  have h := Uprof_cert_rat (a := 490) (b := 1) (m := 11648) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (490 : ℝ) ≤ cU * alpha1 * (490 * (11648 / 10 ^ 4)) := by simpa using h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma uprof_600 : Uprof alpha1 (600.5 : ℝ) ≤ 0.1377 := by
  have h := Uprof_cert_rat (a := 1201) (b := 2) (m := 11706) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (600.5 : ℝ) ≤ cU * alpha1 * (600.5 * (11706 / 10 ^ 4)) := by
    norm_num at h ⊢; exact h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma uprof_700 : Uprof alpha1 (700 : ℝ) ≤ 0.1611 := by
  have h := Uprof_cert_rat (a := 700) (b := 1) (m := 11750) (k := 4) (by norm_num) (by norm_num)
    (by decide +kernel)
  have h' : Uprof alpha1 (700 : ℝ) ≤ cU * alpha1 * (700 * (11750 / 10 ^ 4)) := by simpa using h
  exact h'.trans (by norm_num [cU, alpha1])

private lemma log_253_331 : Real.log ((331.5 : ℝ) / 253) ≤ 0.2721 :=
  log_le_of_taylor (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_331_379 : Real.log ((379.5 : ℝ) / 331.5) ≤ 0.13533 :=
  log_le_of_taylor (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_379_490 : Real.log ((490 : ℝ) / 379.5) ≤ 0.25702 :=
  log_le_of_taylor (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_490_600 : Real.log ((600.5 : ℝ) / 490) ≤ 0.20391 :=
  log_le_of_taylor (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_379_600 : Real.log ((600.5 : ℝ) / 379.5) ≤ 0.46093 := by
  rw [show (600.5 : ℝ) / 379.5 = (490 / 379.5) * (600.5 / 490) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_379_490, log_490_600]

private lemma log_600_663 : Real.log ((663 : ℝ) / 600.5) ≤ 0.09904 :=
  log_le_of_taylor (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_600_700 : Real.log ((700 : ℝ) / 600.5) ≤ 0.15349 :=
  log_le_of_taylor (by norm_num) (by norm_num) 4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma sp14_cone_le : √(√(sq1 (coneFam.s0 + devC.d1))) ≤ 1.00192 := by
  have h1 : sq1 (coneFam.s0 + devC.d1) ≤ 1.00383 ^ 2 := by norm_num [sq1, coneFam, devC]
  have h2 : (1.00383 : ℝ) ≤ 1.00192 ^ 2 := by norm_num
  exact rpow14_le (by norm_num) (by norm_num) h1 h2

private lemma sp14_far_le : √(√(sq1 (farFam.s0 + devF.d1))) ≤ 1.00178 := by
  have h1 : sq1 (farFam.s0 + devF.d1) ≤ 1.00356 ^ 2 := by norm_num [sq1, farFam, devF]
  have h2 : (1.00356 : ℝ) ≤ 1.00178 ^ 2 := by norm_num
  exact rpow14_le (by norm_num) (by norm_num) h1 h2

private lemma a_cone_0_le :
    p32 ((331.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
      (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √(((331.5 : ℝ) - 253) / coneFam.Lrel)) ≤ 0.547 := by
  have hp : p32 ((331.5 : ℝ) / coneFam.Lrel) ≤ (331.5 / 50) * 2.57488 := by
    have h1 := p32_le (x := (331.5 : ℝ) / coneFam.Lrel) (y := 2.57488)
      (by norm_num [coneFam]) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num [coneFam]))
    simpa [coneFam] using h1
  have hs := sp14_cone_le
  have hln : √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤ 1.253 := sqrt_le_q (by norm_num) (by norm_num [coneFam])
  have hlin1 : (0 : ℝ) ≤ √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * √(((331.5 : ℝ) - 253) / coneFam.Lrel) := by
    unfold coneFam devC sq1; positivity
  have hlin2 : √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤
      1.00192 * (0.004 + 0.023915) + 3 * (0.10032 + (0.08 + 0.007481)) * (0.03 + 0.03956) ^ 2 * 1.253 := by
    have ha : √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) ≤ 1.00192 * (0.004 + 0.023915) := by
      have : (coneFam.n3 + devC.d3 : ℝ) = 0.004 + 0.023915 := by norm_num [coneFam, devC]
      rw [this]; exact mul_le_mul_of_nonneg_right hs (by norm_num)
    have hb : 3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √(((331.5 : ℝ) - 253) / coneFam.Lrel) ≤
        3 * (0.10032 + (0.08 + 0.007481)) * (0.03 + 0.03956) ^ 2 * 1.253 := by
      rw [show coneFam.s0 + devC.d1 = 0.08 + 0.007481 by norm_num [coneFam, devC],
        show coneFam.m2 + devC.d2 = 0.03 + 0.03956 by norm_num [coneFam, devC]]
      exact mul_le_mul_of_nonneg_left hln (by norm_num)
    linarith
  have hmul : p32 ((331.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 * _ ≤
      ((331.5 / 50) * 2.57488) * (1 + 0.10032 ^ 2) ^ 2 *
        (1.00192 * (0.004 + 0.023915) + 3 * (0.10032 + (0.08 + 0.007481)) * (0.03 + 0.03956) ^ 2 * 1.253) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) hlin2 hlin1 (by positivity)
  refine hmul.trans ?_
  norm_num [sq1]

private lemma a_cone_1_le :
    p32 ((379.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
      (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √(((379.5 : ℝ) - 331.5) / coneFam.Lrel)) ≤ 0.654 := by
  have hp : p32 ((379.5 : ℝ) / coneFam.Lrel) ≤ (379.5 / 50) * 2.754996 := by
    have h1 := p32_le (x := (379.5 : ℝ) / coneFam.Lrel) (y := 2.754996)
      (by norm_num [coneFam]) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num [coneFam]))
    simpa [coneFam] using h1
  have hs := sp14_cone_le
  have hln : √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤ 0.9798 := sqrt_le_q (by norm_num) (by norm_num [coneFam])
  have hlin1 : (0 : ℝ) ≤ √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) := by
    unfold coneFam devC sq1; positivity
  have hlin2 : √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
      3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 * √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤
      1.00192 * (0.004 + 0.023915) + 3 * (0.10032 + (0.08 + 0.007481)) * (0.03 + 0.03956) ^ 2 * 0.9798 := by
    have ha : √(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) ≤ 1.00192 * (0.004 + 0.023915) := by
      have : (coneFam.n3 + devC.d3 : ℝ) = 0.004 + 0.023915 := by norm_num [coneFam, devC]
      rw [this]; exact mul_le_mul_of_nonneg_right hs (by norm_num)
    have hb : 3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √(((379.5 : ℝ) - 331.5) / coneFam.Lrel) ≤
        3 * (0.10032 + (0.08 + 0.007481)) * (0.03 + 0.03956) ^ 2 * 0.9798 := by
      rw [show coneFam.s0 + devC.d1 = 0.08 + 0.007481 by norm_num [coneFam, devC],
        show coneFam.m2 + devC.d2 = 0.03 + 0.03956 by norm_num [coneFam, devC]]
      exact mul_le_mul_of_nonneg_left hln (by norm_num)
    linarith
  have hmul : p32 ((379.5 : ℝ) / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 * _ ≤
      ((379.5 / 50) * 2.754996) * (1 + 0.10032 ^ 2) ^ 2 *
        (1.00192 * (0.004 + 0.023915) + 3 * (0.10032 + (0.08 + 0.007481)) * (0.03 + 0.03956) ^ 2 * 0.9798) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) hlin2 hlin1 (by positivity)
  refine hmul.trans ?_
  norm_num [sq1]

private lemma a_far_2_le :
    p32 ((600.5 : ℝ) / farFam.Lrel) * sq1 (0.187 : ℝ) ^ 2 *
      (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((600.5 : ℝ) - 379.5) / farFam.Lrel)) ≤ 0.522 := by
  have hp : p32 ((600.5 : ℝ) / farFam.Lrel) ≤ (600.5 / 113) * 2.30527 := by
    have h1 := p32_le (x := (600.5 : ℝ) / farFam.Lrel) (y := 2.30527)
      (by norm_num [farFam]) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num [farFam]))
    simpa [farFam] using h1
  have hs := sp14_far_le
  have hln : √(((600.5 : ℝ) - 379.5) / farFam.Lrel) ≤ 1.3985 := sqrt_le_q (by norm_num) (by norm_num [farFam])
  have hlin1 : (0 : ℝ) ≤ √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 * √(((600.5 : ℝ) - 379.5) / farFam.Lrel) := by
    unfold farFam devF sq1; positivity
  have hlin2 : √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 * √(((600.5 : ℝ) - 379.5) / farFam.Lrel) ≤
      1.00178 * (0.004 + 0.028771) + 3 * (0.187 + (0.08 + 0.0043727)) * (0.04 + 0.038095) ^ 2 * 1.3985 := by
    have ha : √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) ≤ 1.00178 * (0.004 + 0.028771) := by
      have : (farFam.n3 + devF.d3 : ℝ) = 0.004 + 0.028771 := by norm_num [farFam, devF]
      rw [this]; exact mul_le_mul_of_nonneg_right hs (by norm_num)
    have hb : 3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((600.5 : ℝ) - 379.5) / farFam.Lrel) ≤
        3 * (0.187 + (0.08 + 0.0043727)) * (0.04 + 0.038095) ^ 2 * 1.3985 := by
      rw [show farFam.s0 + devF.d1 = 0.08 + 0.0043727 by norm_num [farFam, devF],
        show farFam.m2 + devF.d2 = 0.04 + 0.038095 by norm_num [farFam, devF]]
      exact mul_le_mul_of_nonneg_left hln (by norm_num)
    linarith
  have hmul : p32 ((600.5 : ℝ) / farFam.Lrel) * sq1 (0.187 : ℝ) ^ 2 * _ ≤
      ((600.5 / 113) * 2.30527) * (1 + 0.187 ^ 2) ^ 2 *
        (1.00178 * (0.004 + 0.028771) + 3 * (0.187 + (0.08 + 0.0043727)) * (0.04 + 0.038095) ^ 2 * 1.3985) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) hlin2 hlin1 (by positivity)
  refine hmul.trans ?_
  norm_num [sq1]

private lemma a_far_3_le :
    p32 ((700 : ℝ) / farFam.Lrel) * sq1 (0.229 : ℝ) ^ 2 *
      (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((700 : ℝ) - 600.5) / farFam.Lrel)) ≤ 0.653 := by
  have hp : p32 ((700 : ℝ) / farFam.Lrel) ≤ (700 / 113) * 2.488915 := by
    have h1 := p32_le (x := (700 : ℝ) / farFam.Lrel) (y := 2.488915)
      (by norm_num [farFam]) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num [farFam]))
    simpa [farFam] using h1
  have hs := sp14_far_le
  have hln : √(((700 : ℝ) - 600.5) / farFam.Lrel) ≤ 0.93837 := sqrt_le_q (by norm_num) (by norm_num [farFam])
  have hlin1 : (0 : ℝ) ≤ √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 * √(((700 : ℝ) - 600.5) / farFam.Lrel) := by
    unfold farFam devF sq1; positivity
  have hlin2 : √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 * √(((700 : ℝ) - 600.5) / farFam.Lrel) ≤
      1.00178 * (0.004 + 0.028771) + 3 * (0.229 + (0.08 + 0.0043727)) * (0.04 + 0.038095) ^ 2 * 0.93837 := by
    have ha : √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) ≤ 1.00178 * (0.004 + 0.028771) := by
      have : (farFam.n3 + devF.d3 : ℝ) = 0.004 + 0.028771 := by norm_num [farFam, devF]
      rw [this]; exact mul_le_mul_of_nonneg_right hs (by norm_num)
    have hb : 3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((700 : ℝ) - 600.5) / farFam.Lrel) ≤
        3 * (0.229 + (0.08 + 0.0043727)) * (0.04 + 0.038095) ^ 2 * 0.93837 := by
      rw [show farFam.s0 + devF.d1 = 0.08 + 0.0043727 by norm_num [farFam, devF],
        show farFam.m2 + devF.d2 = 0.04 + 0.038095 by norm_num [farFam, devF]]
      exact mul_le_mul_of_nonneg_left hln (by norm_num)
    linarith
  have hmul : p32 ((700 : ℝ) / farFam.Lrel) * sq1 (0.229 : ℝ) ^ 2 * _ ≤
      ((700 / 113) * 2.488915) * (1 + 0.229 ^ 2) ^ 2 *
        (1.00178 * (0.004 + 0.028771) + 3 * (0.229 + (0.08 + 0.0043727)) * (0.04 + 0.038095) ^ 2 * 0.93837) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) hlin2 hlin1 (by positivity)
  refine hmul.trans ?_
  norm_num [sq1]

/-! ### Integral splitting and `intIII_of_bs` -/

private lemma integral_split_at {g : ℝ → ℝ} {a b c : ℝ} (_hab : a ≤ b) (hac : a ≤ c) (hcb : c ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ∫ s in a..b, g s = (∫ s in a..c, g s) + (∫ s in c..b, g s) :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((hg.mono (Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc hac)
    ((hg.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hcb)).symm

private lemma log_ratio_le {B : BSData} {τ p q a b : ℝ} (hl1 : 0 < B.lam1) (hlτ : 0 < B.lam τ)
    (hpq : p < q) (hp0 : 0 < p) (ha : 0 < a) (hra : a ≤ B.lam τ * p / B.lam1) (hrb : B.lam τ * q / B.lam1 ≤ b) :
    Real.log (q / p) ≤ Real.log (b / a) := by
  refine Real.log_le_log (div_pos (hp0.trans hpq) hp0) ?_
  have e : q / p = (B.lam τ * q / B.lam1) / (B.lam τ * p / B.lam1) := by field_simp [hl1.ne', hlτ.ne']
  rw [e]
  have hq0 : 0 < q := hp0.trans hpq
  exact div_le_div₀ (le_trans (by positivity : (0 : ℝ) ≤ B.lam τ * q / B.lam1) hrb) hrb ha hra

private lemma far_point_490 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1) (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc (350 : ℝ) 700)
    (hrlo : 379.5 ≤ B.lam τ * y / B.lam1) (hrb : B.lam τ * y / B.lam1 ≤ 490) :
    |B.f τ y| ≤ 0.142 ∧ |B.fD τ y| ≤ 0.350 :=
  far_point_sharp hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hrlo hrb
    (rt := 1.011) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [devF])
    ⟨by norm_num [devF], by norm_num [devF], by norm_num [devF]⟩
    (by norm_num) (by norm_num) (by norm_num)

private lemma far_point_600 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1) (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc (350 : ℝ) 700)
    (hrlo : 379.5 ≤ B.lam τ * y / B.lam1) (hrb : B.lam τ * y / B.lam1 ≤ 600.5) :
    |B.f τ y| ≤ 0.187 ∧ |B.fD τ y| ≤ 0.438 :=
  far_point_sharp hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hrlo hrb
    (rt := 1.018) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [devF])
    ⟨by norm_num [devF], by norm_num [devF], by norm_num [devF]⟩
    (by norm_num) (by norm_num) (by norm_num)

private lemma far_point_700 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1) (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    {τ y : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (hy : y ∈ Icc (350 : ℝ) 700)
    (hrlo : 379.5 ≤ B.lam τ * y / B.lam1) (hrb : B.lam τ * y / B.lam1 ≤ 700) :
    |B.f τ y| ≤ 0.229 ∧ |B.fD τ y| ≤ 0.523 :=
  far_point_sharp hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hrlo hrb
    (rt := 1.026) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [devF])
    ⟨by norm_num [devF], by norm_num [devF], by norm_num [devF]⟩
    (by norm_num) (by norm_num) (by norm_num)

private lemma k012_A_numeric :
    (0.014306 ^ 2 * 0.2721 + 0.014306 ^ 2 * 0.13533 + (0.142 + 0.1118) ^ 2 * 0.25702 +
        (0.187 + 0.1377) ^ 2 * 0.20391 + (0.229 + 0.1611) ^ 2 * 0.09904 ≤ (0.232 : ℝ) ^ 2) ∧
    ((0.42016 + pExp * 0.075) ^ 2 * 0.2721 + (0.42016 + pExp * 0.0861) ^ 2 * 0.13533 +
        (0.350 + pExp * 0.1118) ^ 2 * 0.25702 + (0.438 + pExp * 0.1377) ^ 2 * 0.20391 +
        (0.523 + pExp * 0.1611) ^ 2 * 0.09904 ≤ 0.525 ^ 2) ∧
    ((0.547 + (0.42016 + pExp ^ 2 * 0.075) * √0.2721) ^ 2 +
        (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533) ^ 2 +
        (0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093) ^ 2 +
        (0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.09904) ^ 2 ≤ 1.725 ^ 2) := by
  refine ⟨by norm_num, by norm_num [pExp], ?_⟩
  have s0 : √(0.2721 : ℝ) ≤ 0.5217 := sqrt_le_q (by norm_num) (by norm_num)
  have s1 : √(0.13533 : ℝ) ≤ 0.3679 := sqrt_le_q (by norm_num) (by norm_num)
  have s2 : √(0.46093 : ℝ) ≤ 0.6790 := sqrt_le_q (by norm_num) (by norm_num)
  have s3 : √(0.09904 : ℝ) ≤ 0.3148 := sqrt_le_q (by norm_num) (by norm_num)
  have h1 : (0.547 + (0.42016 + pExp ^ 2 * 0.075) * √0.2721) ^ 2 ≤
      (0.547 + (0.42016 + pExp ^ 2 * 0.075) * 0.5217) ^ 2 := by
    have : (0 : ℝ) ≤ 0.547 + (0.42016 + pExp ^ 2 * 0.075) * √0.2721 := by positivity
    gcongr
  have h2 : (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533) ^ 2 ≤
      (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * 0.3679) ^ 2 := by
    have : (0 : ℝ) ≤ 0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533 := by positivity
    gcongr
  have h3 : (0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093) ^ 2 ≤
      (0.522 + (0.438 + pExp ^ 2 * 0.1377) * 0.6790) ^ 2 := by
    have : (0 : ℝ) ≤ 0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093 := by positivity
    gcongr
  have h4 : (0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.09904) ^ 2 ≤
      (0.653 + (0.523 + pExp ^ 2 * 0.1611) * 0.3148) ^ 2 := by
    have : (0 : ℝ) ≤ 0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.09904 := by positivity
    gcongr
  linarith [show (0.547 + (0.42016 + pExp ^ 2 * 0.075) * 0.5217) ^ 2 +
      (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * 0.3679) ^ 2 +
      (0.522 + (0.438 + pExp ^ 2 * 0.1377) * 0.6790) ^ 2 +
      (0.653 + (0.523 + pExp ^ 2 * 0.1611) * 0.3148) ^ 2 ≤ 1.725 ^ 2 by norm_num [pExp]]

private lemma k012_B_numeric :
    (0.014306 ^ 2 * 0.13533 + (0.142 + 0.1118) ^ 2 * 0.25702 +
        (0.187 + 0.1377) ^ 2 * 0.20391 + (0.229 + 0.1611) ^ 2 * 0.15349 ≤ (0.25 : ℝ) ^ 2) ∧
    ((0.42016 + pExp * 0.0861) ^ 2 * 0.13533 + (0.350 + pExp * 0.1118) ^ 2 * 0.25702 +
        (0.438 + pExp * 0.1377) ^ 2 * 0.20391 + (0.523 + pExp * 0.1611) ^ 2 * 0.15349 ≤ 0.49 ^ 2) ∧
    ((0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533) ^ 2 +
        (0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093) ^ 2 +
        (0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.15349) ^ 2 ≤ 1.56 ^ 2) := by
  refine ⟨by norm_num, by norm_num [pExp], ?_⟩
  have s1 : √(0.13533 : ℝ) ≤ 0.3679 := sqrt_le_q (by norm_num) (by norm_num)
  have s2 : √(0.46093 : ℝ) ≤ 0.6790 := sqrt_le_q (by norm_num) (by norm_num)
  have s3 : √(0.15349 : ℝ) ≤ 0.3918 := sqrt_le_q (by norm_num) (by norm_num)
  have h2 : (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533) ^ 2 ≤
      (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * 0.3679) ^ 2 := by
    have : (0 : ℝ) ≤ 0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533 := by positivity
    gcongr
  have h3 : (0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093) ^ 2 ≤
      (0.522 + (0.438 + pExp ^ 2 * 0.1377) * 0.6790) ^ 2 := by
    have : (0 : ℝ) ≤ 0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093 := by positivity
    gcongr
  have h4 : (0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.15349) ^ 2 ≤
      (0.653 + (0.523 + pExp ^ 2 * 0.1611) * 0.3918) ^ 2 := by
    have : (0 : ℝ) ≤ 0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.15349 := by positivity
    gcongr
  linarith [show (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * 0.3679) ^ 2 +
      (0.522 + (0.438 + pExp ^ 2 * 0.1377) * 0.6790) ^ 2 +
      (0.653 + (0.523 + pExp ^ 2 * 0.1611) * 0.3918) ^ 2 ≤ 1.56 ^ 2 by norm_num [pExp]]

private lemma uprof_663 : Uprof alpha1 (663 : ℝ) ≤ 0.1611 :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num [pExp]))
    (by unfold cU alpha1; positivity)).trans uprof_700

private lemma a_far_3_663_le :
    p32 ((663 : ℝ) / farFam.Lrel) * sq1 (0.229 : ℝ) ^ 2 *
      (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((663 : ℝ) - 600.5) / farFam.Lrel)) ≤ 0.653 := by
  have hp : p32 ((663 : ℝ) / farFam.Lrel) ≤ p32 ((700 : ℝ) / farFam.Lrel) :=
    p32_mono (by norm_num [farFam]) (by norm_num [farFam])
  have hs : √(((663 : ℝ) - 600.5) / farFam.Lrel) ≤ √(((700 : ℝ) - 600.5) / farFam.Lrel) :=
    Real.sqrt_le_sqrt (by norm_num [farFam])
  have hnn1 : 0 ≤ √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((663 : ℝ) - 600.5) / farFam.Lrel) := by unfold farFam devF sq1; positivity
  have h1 : √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((663 : ℝ) - 600.5) / farFam.Lrel) ≤
      √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((700 : ℝ) - 600.5) / farFam.Lrel) := by
    have : 0 ≤ 3 * (0.229 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 := by
      unfold farFam devF; positivity
    gcongr
  have hnn2 : 0 ≤ p32 ((700 : ℝ) / farFam.Lrel) * sq1 (0.229 : ℝ) ^ 2 :=
    mul_nonneg (p32_nonneg (by norm_num [farFam])) (sq_nonneg _)
  calc p32 ((663 : ℝ) / farFam.Lrel) * sq1 (0.229 : ℝ) ^ 2 * _
      ≤ p32 ((700 : ℝ) / farFam.Lrel) * sq1 (0.229 : ℝ) ^ 2 * _ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) h1 hnn1 hnn2
    _ ≤ 0.653 := a_far_3_le

private lemma clip_cone_k012 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hsm : LemmaU.smooth_input B σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hα1 : |B.alpha B.τ₁| ≤ alpha1) (hBox : LemmaU.zoneIIIBox_input B σ)
    {τ p q a b Ucap ac : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hpq : p ≤ q) (hp : (350 : ℝ) ≤ p) (hq : q ≤ 700) (h700Y : 700 ≤ B.Ymax τ)
    (ha0 : 0 < a) (hab : a ≤ b) (hb379 : b ≤ 379.5)
    (hpq_info : p < q → rChi ≤ B.lam τ * p / B.lam1 ∧ a ≤ B.lam τ * p / B.lam1 ∧ B.lam τ * q / B.lam1 ≤ b)
    (hsplit : b ≤ 331.5 ∨ 331.5 ≤ a)
    (hU0 : 0 ≤ Ucap) (hUcap : Uprof alpha1 b ≤ Ucap)
    (_hac0 : 0 ≤ ac)
    (hA_cap : p32 (b / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
      (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
        3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
          √((b - a) / coneFam.Lrel)) ≤ ac)
    (k : Fin 3) :
    ∫ s in Real.log p..Real.log q, sDer k (B.v τ) s ^ 2 ≤
      match k with
      | 0 => 0.014306 ^ 2 * Real.log (b / a)
      | 1 => (0.42016 + pExp * Ucap) ^ 2 * Real.log (b / a)
      | 2 => (ac + (0.42016 + pExp ^ 2 * Ucap) * √(Real.log (b / a))) ^ 2 := by
  have hlog_ba0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab)
  have hpExp0 : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · rw [intervalIntegral.integral_same]
    fin_cases k <;> dsimp <;> positivity
  obtain ⟨hrchi, ha_lo, hb_hi⟩ := hpq_info hlt
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hp0 : 0 < p := by linarith
  have hp_yG0 : yG0 ≤ p := by unfold yG0; linarith
  have hq_Ym : q ≤ B.Ymax τ := hq.trans h700Y
  have hlog_le : Real.log (q / p) ≤ Real.log (b / a) := log_ratio_le hl1 hlτ hlt hp0 ha0 ha_lo hb_hi
  have hlog_nn : 0 ≤ Real.log (q / p) := Real.log_nonneg ((one_le_div hp0).2 hlt.le)
  have hb0 : 0 ≤ b := ha0.le.trans hab
  have hU_nn : 0 ≤ Uprof alpha1 b := by
    unfold Uprof cU alpha1; exact mul_nonneg (by positivity) (Real.rpow_nonneg hb0 _)
  have hbox_on : ∀ y ∈ Icc p q, |B.f τ y| ≤ 0.10032 ∧ |B.fD τ y| ≤ 0.42016 ∧ |B.v τ y| ≤ 0.014306 := by
    intro y hy
    have hry_lo : rChi * B.lam1 ≤ B.lam τ * y := by
      have := mul_le_mul_of_nonneg_right hrchi hl1.le
      rw [div_mul_cancel₀ _ hl1.ne'] at this
      exact this.trans (mul_le_mul_of_nonneg_left hy.1 hlτ.le)
    have hry_hi : B.lam τ * y ≤ 379.5 * B.lam1 := by
      have := mul_le_mul_of_nonneg_right (hb_hi.trans hb379) hl1.le
      rw [div_mul_cancel₀ _ hl1.ne'] at this
      exact (mul_le_mul_of_nonneg_left hy.2 hlτ.le).trans this
    exact hBox τ hτ y hry_lo hry_hi
  fin_cases k
  · dsimp
    have hk0 := piece_l2_k0 hsm hτ hl1 hlτ hlt.le hp_yG0 hq_Ym (by norm_num)
      (fun y hy => (hbox_on y hy).2.2)
    exact hk0.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  · dsimp
    have hk1 := piece_l2_k1 hsm hτ hl1 hlτ hα1 hlt hp_yG0 hq_Ym hb_hi (by norm_num)
      (fun y hy => (hbox_on y hy).2.1)
    exact hk1.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
      hlog_le hlog_nn (by positivity))
  · dsimp
    have hcov_ex : ∃ yc : ℝ, yc ∈ Icc yG0 700 ∧ |B.f B.τ₁ yc| ≤ AX700 ∧
        ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ coneFam yc 0.00227 devC (B.ϑ (τ, y)) := by
      rcases hsplit with hb331 | ha331
      · refine ⟨300, ⟨by norm_num [yG0], by norm_num⟩, (axis_300_le hax).trans (by norm_num [AX300, AX700]),
          fun y hy => ?_⟩
        have hlo : 253 ≤ B.lam τ * y / B.lam1 := by
          rw [show rChi = (253 : ℝ) from rfl] at hrchi
          exact hrchi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le)
        have hhi : B.lam τ * y / B.lam1 ≤ 331.5 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans (hb_hi.trans hb331)
        exact cov_cone300 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ
          ⟨hp_yG0.trans hy.1, hy.2.trans hq_Ym⟩ hlo hhi
      · refine ⟨380, ⟨by norm_num [yG0], by norm_num⟩, (axis_380_le hax).trans (by norm_num [AXcone, AX700]),
          fun y hy => ?_⟩
        have hlo : 331.5 ≤ B.lam τ * y / B.lam1 :=
          ha331.trans (ha_lo.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le))
        have hhi : B.lam τ * y / B.lam1 ≤ 379.5 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans (hb_hi.trans hb379)
        exact cov_cone380 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ
          ⟨hp_yG0.trans hy.1, hy.2.trans hq_Ym⟩ hlo hhi
    obtain ⟨yc, hyc, hAX, hcov⟩ := hcov_ex
    have hk2 := piece_l2_k2_const hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hα1 hτ hlt hp_yG0 hq_Ym
      ha_lo hb_hi (by norm_num [coneFam]) (by norm_num [coneFam]) (by norm_num [coneFam])
      (by norm_num [coneFam, devC]) (by norm_num [coneFam]) (by norm_num [devC]) (by norm_num [devC])
      (by norm_num [coneFam]) (by norm_num [devC]) hyc hAX (by norm_num) (by norm_num)
      (fun y hy => (hbox_on y hy).1) (by norm_num) (fun y hy => (hbox_on y hy).2.1) hcov
    have hA_nn : 0 ≤ p32 (b / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
        (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
          3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
            √((b - a) / coneFam.Lrel)) := by
      have : 0 ≤ b / coneFam.Lrel := div_nonneg hb0 (by norm_num [coneFam])
      have := p32_nonneg this
      unfold coneFam devC sq1; positivity
    have hinner : p32 (b / coneFam.Lrel) * sq1 (0.10032 : ℝ) ^ 2 *
          (√(√(sq1 (coneFam.s0 + devC.d1))) * (coneFam.n3 + devC.d3) +
            3 * (0.10032 + (coneFam.s0 + devC.d1)) * (coneFam.m2 + devC.d2) ^ 2 *
              √((b - a) / coneFam.Lrel)) +
          (0.42016 + pExp ^ 2 * Uprof alpha1 b) * √(Real.log (q / p)) ≤
        ac + (0.42016 + pExp ^ 2 * Ucap) * √(Real.log (b / a)) := by
      have hs_log : √(Real.log (q / p)) ≤ √(Real.log (b / a)) := Real.sqrt_le_sqrt hlog_le
      gcongr
    exact hk2.trans (pow_le_pow_left₀ (by positivity) hinner 2)

private lemma clip_far_k012 {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hBS : Step3.BS S D γ θ₀ B K σ) (hsm : LemmaU.smooth_input B σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁)) (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    (hα1 : |B.alpha B.τ₁| ≤ alpha1)
    {τ p q a b Fb D1 Ucap ac : ℝ} (hτ : τ ∈ Icc B.τ₁ σ)
    (hpq : p ≤ q) (hp : (350 : ℝ) ≤ p) (hq : q ≤ 700) (h700Y : 700 ≤ B.Ymax τ)
    (ha0 : 0 < a) (hab : a ≤ b) (hb700 : b ≤ 700)
    (hpq_info : p < q → 379.5 ≤ B.lam τ * p / B.lam1 ∧ a ≤ B.lam τ * p / B.lam1 ∧ B.lam τ * q / B.lam1 ≤ b)
    (hsplit : b ≤ 600.5 ∨ 600.5 ≤ a)
    (hFb0 : 0 ≤ Fb) (hFb25 : Fb ≤ 2 / 5) (hD1 : 0 ≤ D1)
    (hpt : ∀ y ∈ Icc (350 : ℝ) 700, 379.5 ≤ B.lam τ * y / B.lam1 → B.lam τ * y / B.lam1 ≤ b →
      |B.f τ y| ≤ Fb ∧ |B.fD τ y| ≤ D1)
    (hU0 : 0 ≤ Ucap) (hUcap : Uprof alpha1 b ≤ Ucap)
    (_hac0 : 0 ≤ ac)
    (hA_cap : p32 (b / farFam.Lrel) * sq1 Fb ^ 2 *
      (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (Fb + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √((b - a) / farFam.Lrel)) ≤ ac)
    (k : Fin 3) :
    ∫ s in Real.log p..Real.log q, sDer k (B.v τ) s ^ 2 ≤
      match k with
      | 0 => (Fb + Ucap) ^ 2 * Real.log (b / a)
      | 1 => (D1 + pExp * Ucap) ^ 2 * Real.log (b / a)
      | 2 => (ac + (D1 + pExp ^ 2 * Ucap) * √(Real.log (b / a))) ^ 2 := by
  have hlog_ba0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab)
  have hpExp0 : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · rw [intervalIntegral.integral_same]
    fin_cases k <;> dsimp <;> positivity
  obtain ⟨hrlo, ha_lo, hb_hi⟩ := hpq_info hlt
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hp0 : 0 < p := by linarith
  have hp_yG0 : yG0 ≤ p := by unfold yG0; linarith
  have hq_Ym : q ≤ B.Ymax τ := hq.trans h700Y
  have hlog_le : Real.log (q / p) ≤ Real.log (b / a) := log_ratio_le hl1 hlτ hlt hp0 ha0 ha_lo hb_hi
  have hlog_nn : 0 ≤ Real.log (q / p) := Real.log_nonneg ((one_le_div hp0).2 hlt.le)
  have hb0 : 0 ≤ b := ha0.le.trans hab
  have hU_nn : 0 ≤ Uprof alpha1 b := by
    unfold Uprof cU alpha1; exact mul_nonneg (by positivity) (Real.rpow_nonneg hb0 _)
  have hpt_on : ∀ y ∈ Icc p q, |B.f τ y| ≤ Fb ∧ |B.fD τ y| ≤ D1 := by
    intro y hy
    have hlo_y : 379.5 ≤ B.lam τ * y / B.lam1 :=
      hrlo.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le)
    have hb_y : B.lam τ * y / B.lam1 ≤ b :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans hb_hi
    exact hpt y ⟨hp.trans hy.1, hy.2.trans hq⟩ hlo_y hb_y
  fin_cases k
  · dsimp
    have hv_on : ∀ y ∈ Icc p q, |B.v τ y| ≤ Fb + Ucap := by
      intro y hy
      have hy0 : 0 < y := hp0.trans_le hy.1
      have hU := sDer_U1At_abs_le 0 hα1 hl1 hlτ (b := b) (s := Real.log y) (by
        rw [Real.exp_log hy0]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans hb_hi)
      simp only [sDer_U1At_eq 0 hl1 hlτ, Real.exp_log hy0, pow_zero, one_mul] at hU
      have hv_eq : B.v τ y = B.f τ y - U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y := rfl
      rw [hv_eq]
      exact (abs_sub _ _).trans (add_le_add (hpt_on y hy).1 (hU.trans hUcap))
    have hk0 := piece_l2_k0 hsm hτ hl1 hlτ hlt.le hp_yG0 hq_Ym (add_nonneg hFb0 hU0) hv_on
    exact hk0.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  · dsimp
    have hk1 := piece_l2_k1 hsm hτ hl1 hlτ hα1 hlt hp_yG0 hq_Ym hb_hi hD1 (fun y hy => (hpt_on y hy).2)
    exact hk1.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
      hlog_le hlog_nn (by positivity))
  · dsimp
    have hcov_ex : ∃ yc : ℝ, yc ∈ Icc yG0 700 ∧ |B.f B.τ₁ yc| ≤ AX700 ∧
        ∀ y ∈ Icc p q, MemberCovAt γ B.t1 (B.P τ).t B.lam1 B.ϑ₁ farFam yc 0.00093 devF (B.ϑ (τ, y)) := by
      rcases hsplit with hb600 | ha600
      · refine ⟨490, ⟨by norm_num [yG0], by norm_num⟩, (axis_490_le hax).trans (by norm_num [AX490, AX700]),
          fun y hy => ?_⟩
        have hlo : 379.5 ≤ B.lam τ * y / B.lam1 :=
          hrlo.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le)
        have hhi : B.lam τ * y / B.lam1 ≤ 600.5 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans (hb_hi.trans hb600)
        exact cov_far490 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hτ
          ⟨hp_yG0.trans hy.1, hy.2.trans hq_Ym⟩ hlo hhi
      · refine ⟨650.25, ⟨by norm_num [yG0], by norm_num⟩, axis_65025_le hax, fun y hy => ?_⟩
        have hlo : 600.5 ≤ B.lam τ * y / B.lam1 :=
          ha600.trans (ha_lo.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.1 hlτ.le) hl1.le))
        have hhi : B.lam τ * y / B.lam1 ≤ 700 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hlτ.le) hl1.le).trans (hb_hi.trans hb700)
        exact cov_far65025 hγ ht hid H hστ hwinσ hFL hlam hBS hϑc hPD hax hfar hτ
          ⟨hp_yG0.trans hy.1, hy.2.trans hq_Ym⟩ hlo hhi
    obtain ⟨yc, hyc, hAX, hcov⟩ := hcov_ex
    have hk2 := piece_l2_k2_const hγ hid H hστ hwinσ hFL hlam hBS hPD hsm hα1 hτ hlt hp_yG0 hq_Ym
      ha_lo hb_hi (by norm_num [farFam]) (by norm_num [farFam]) (by norm_num [farFam])
      (by norm_num [farFam, devF]) (by norm_num [farFam]) (by norm_num [devF]) (by norm_num [devF])
      (by norm_num [farFam]) (by norm_num [devF]) hyc hAX hFb0 hFb25
      (fun y hy => (hpt_on y hy).1) hD1 (fun y hy => (hpt_on y hy).2) hcov
    have hA_nn : 0 ≤ p32 (b / farFam.Lrel) * sq1 Fb ^ 2 *
        (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
          3 * (Fb + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
            √((b - a) / farFam.Lrel)) := by
      have : 0 ≤ b / farFam.Lrel := div_nonneg hb0 (by norm_num [farFam])
      have := p32_nonneg this
      unfold farFam devF sq1; positivity
    have hinner : p32 (b / farFam.Lrel) * sq1 Fb ^ 2 *
          (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
            3 * (Fb + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
              √((b - a) / farFam.Lrel)) +
          (D1 + pExp ^ 2 * Uprof alpha1 b) * √(Real.log (q / p)) ≤
        ac + (D1 + pExp ^ 2 * Ucap) * √(Real.log (b / a)) := by
      have hs_log : √(Real.log (q / p)) ≤ √(Real.log (b / a)) := Real.sqrt_le_sqrt hlog_le
      gcongr
    exact hk2.trans (pow_le_pow_left₀ (by positivity) hinner 2)

private lemma a_far_490_le :
    p32 ((490 : ℝ) / farFam.Lrel) * sq1 (0.142 : ℝ) ^ 2 *
      (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (0.142 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((490 : ℝ) - 379.5) / farFam.Lrel)) ≤ 0.522 := by
  have hp : p32 ((490 : ℝ) / farFam.Lrel) ≤ p32 ((600.5 : ℝ) / farFam.Lrel) :=
    p32_mono (by norm_num [farFam]) (by norm_num [farFam])
  have hsq : sq1 (0.142 : ℝ) ^ 2 ≤ sq1 (0.187 : ℝ) ^ 2 := by unfold sq1; norm_num
  have hs : √(((490 : ℝ) - 379.5) / farFam.Lrel) ≤ √(((600.5 : ℝ) - 379.5) / farFam.Lrel) :=
    Real.sqrt_le_sqrt (by norm_num [farFam])
  have hnn1 : 0 ≤ √(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
      3 * (0.142 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((490 : ℝ) - 379.5) / farFam.Lrel) := by unfold farFam devF sq1; positivity
  have hterm : 3 * (0.142 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((490 : ℝ) - 379.5) / farFam.Lrel) ≤
      3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((600.5 : ℝ) - 379.5) / farFam.Lrel) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity))
      hs (by positivity) (by unfold farFam devF; positivity)
  have hnn2 : 0 ≤ p32 ((600.5 : ℝ) / farFam.Lrel) * sq1 (0.187 : ℝ) ^ 2 :=
    mul_nonneg (p32_nonneg (by norm_num [farFam])) (sq_nonneg _)
  calc p32 ((490 : ℝ) / farFam.Lrel) * sq1 (0.142 : ℝ) ^ 2 * _
      ≤ p32 ((600.5 : ℝ) / farFam.Lrel) * sq1 (0.187 : ℝ) ^ 2 * _ :=
        mul_le_mul (mul_le_mul hp hsq (sq_nonneg _) (p32_nonneg (by norm_num [farFam])))
          (add_le_add le_rfl hterm) hnn1 hnn2
    _ ≤ 0.522 := a_far_2_le

private lemma a_far_490_600_le :
    p32 ((600.5 : ℝ) / farFam.Lrel) * sq1 (0.187 : ℝ) ^ 2 *
      (√(√(sq1 (farFam.s0 + devF.d1))) * (farFam.n3 + devF.d3) +
        3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
          √(((600.5 : ℝ) - 490) / farFam.Lrel)) ≤ 0.522 := by
  have hs : √(((600.5 : ℝ) - 490) / farFam.Lrel) ≤ √(((600.5 : ℝ) - 379.5) / farFam.Lrel) :=
    Real.sqrt_le_sqrt (by norm_num [farFam])
  have hnn2 : 0 ≤ p32 ((600.5 : ℝ) / farFam.Lrel) * sq1 (0.187 : ℝ) ^ 2 :=
    mul_nonneg (p32_nonneg (by norm_num [farFam])) (sq_nonneg _)
  have hterm : 3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((600.5 : ℝ) - 490) / farFam.Lrel) ≤
      3 * (0.187 + (farFam.s0 + devF.d1)) * (farFam.m2 + devF.d2) ^ 2 *
        √(((600.5 : ℝ) - 379.5) / farFam.Lrel) :=
    mul_le_mul_of_nonneg_left hs (by unfold farFam devF; positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) hnn2).trans a_far_2_le

/-- **Zone-III integral bound (`U7`)**: `∫ s in LN.cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ LN.nIIIneed k`. -/
theorem intIII_of_bs {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ}
    {B : BSData} {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwinσ : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ' ∈ Icc B.τ₁ σ, FrameLaw B τ') (hlam : ∀ τ' ∈ Icc B.τ₁ σ, 0 < B.lam τ')
    (hlam_le : ∀ τ' ∈ Icc B.τ₁ σ, B.lam τ' ≤ B.lam1)
    (hab : LemmaU.modAB_input B σ) (hαm : LemmaU.alphaMod_input B σ)
    (hBS : Step3.BS S D γ θ₀ B K σ) (hsm : LemmaU.smooth_input B σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (U1P.regionV B.τ₁ σ yG0 B.Ymax))
    (hPD : PathData S γ θ₀ B σ) (hax : AxisAngles (B.f B.τ₁))
    (hfar : B.ϑ₁ 700 ∈ farCentres B.ϑ₁ B.θend)
    (hBox : LemmaU.zoneIIIBox_input B σ) :
    ∀ τ ∈ Icc B.τ₁ σ, ∀ k : Fin 3,
      ∫ s in LN.cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ LN.nIIIneed k := by
  intro τ hτ k
  have hc_le : LN.cIII B τ ≤ Real.log 700 := by
    unfold LN.cIII; exact max_le (Real.log_le_log (by norm_num) (by norm_num)) (min_le_left _ _)
  rcases eq_or_lt_of_le hc_le with hc_eq | hc_lt
  · rw [hc_eq, intervalIntegral.integral_same]; exact LN.nIIIneed_nonneg k
  have hl1 : 0 < B.lam1 := hid.lam1_eq ▸ H.lam_pos
  have hlτ : 0 < B.lam τ := hlam τ hτ
  have hlτ_le : B.lam τ ≤ B.lam1 := hlam_le τ hτ
  have hα1 : |B.alpha B.τ₁| ≤ alpha1 := hαm.2.1 B.τ₁ ⟨le_rfl, hστ⟩
  have h700Y : 700 ≤ B.Ymax τ := by
    unfold BSData.Ymax; rw [le_div_iff₀ hlτ]; exact mul_le_mul_of_nonneg_left hlτ_le (by norm_num)
  have hF2 : ∀ τ' ∈ Icc B.τ₁ σ, MemF2 B τ' := fun τ' hτ' => (hBS τ' hτ').2.1.2.1
  obtain ⟨htm, -, -, _⟩ := frame_bounds hστ hFL hlam hF2
  have hwinτ : Icc B.t1 (B.P τ).t ⊆ I := (Icc_subset_Icc_right (htm τ hτ).2).trans hwinσ
  have ht1 : B.t1 ∈ I := hwinσ ⟨le_rfl, (htm σ ⟨hστ, le_rfl⟩).1⟩
  have hc_lt' : LN.cIII B τ < Real.log 700 := hc_lt
  set y0 : ℝ := Real.exp (LN.cIII B τ) with hy0_def
  have hy0_350 : 350 ≤ y0 := by
    rw [hy0_def, ← Real.exp_log (show (0 : ℝ) < 350 by norm_num)]; exact Real.exp_le_exp.2 (le_max_left _ _)
  have hy0_700 : y0 < 700 := by
    rw [hy0_def, ← Real.exp_log (show (0 : ℝ) < 700 by norm_num)]; exact Real.exp_lt_exp.2 hc_lt'
  have hy0_pos : 0 < y0 := Real.exp_pos _
  have hlogy0 : Real.log y0 = LN.cIII B τ := Real.log_exp _
  have hr_lo_ge : rChi ≤ B.lam τ * y0 / B.lam1 := by
    have hmin_lt : min (Real.log 700) (Real.log (rChi * B.lam1 / B.lam τ)) < Real.log 700 := by
      unfold LN.cIII at hc_lt'; exact lt_of_le_of_lt (le_max_right _ _) hc_lt'
    have hlog_χ_le : Real.log (rChi * B.lam1 / B.lam τ) ≤ LN.cIII B τ := by
      have heq : min (Real.log 700) (Real.log (rChi * B.lam1 / B.lam τ)) = Real.log (rChi * B.lam1 / B.lam τ) := by
        rcases min_cases (Real.log 700) (Real.log (rChi * B.lam1 / B.lam τ)) with h | h
        · exact absurd (h.1 ▸ hmin_lt) (lt_irrefl _)
        · exact h.1
      rw [← heq]; unfold LN.cIII; exact le_max_right _ _
    have hrc : 0 < rChi * B.lam1 / B.lam τ := by unfold rChi; positivity
    have hy0_ge_χ : rChi * B.lam1 / B.lam τ ≤ y0 := by
      rw [hy0_def, ← Real.exp_log hrc]; exact Real.exp_le_exp.2 hlog_χ_le
    rw [le_div_iff₀ hl1]; rw [div_le_iff₀ hlτ] at hy0_ge_χ; linarith
  have hr_hi_le : B.lam τ * 700 / B.lam1 ≤ 700 := by
    rw [div_le_iff₀ hl1]
    have : 0 ≤ B.lam τ * 700 := mul_nonneg hlτ.le (by norm_num)
    nlinarith
  -- Closed-interval integrand on `[ln y0, ln 700]`
  let vExp : ℝ → ℝ := fun s => B.v τ (Real.exp s)
  let Sdom := Icc (Real.log 14) (Real.log (B.Ymax τ))
  have hc14 : Real.log 14 < Real.log y0 := by
    rw [hlogy0]; exact lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) (le_max_left _ _)
  have h700Ym : Real.log 700 ≤ Real.log (B.Ymax τ) := Real.log_le_log (by norm_num) h700Y
  have hU_S : UniqueDiffOn ℝ Sdom := uniqueDiffOn_Icc (hc14.trans (hlogy0 ▸ hc_lt' |>.trans_le h700Ym))
  have hv_cd : ContDiffOn ℝ ∞ vExp Sdom :=
    ((LemmaU.fexp_contDiffOn hsm hτ).sub (LemmaU.U1exp_contDiff (α₁ := B.alpha B.τ₁) hl1 hlτ).contDiffOn).congr
      fun s _ => by simp only [vExp]; rfl
  let g_cl : ℝ → ℝ := fun s => iteratedDerivWithin (k : ℕ) vExp Sdom s ^ 2
  have hg_c : ContinuousOn g_cl (Icc (Real.log y0) (Real.log 700)) :=
    ((hv_cd.continuousOn_iteratedDerivWithin (m := (k : ℕ)) (WithTop.coe_le_coe.2 le_top) hU_S).mono
      (Icc_subset_Icc hc14.le h700Ym)).pow 2
  have hpiece_eq : ∀ p q : ℝ, y0 ≤ p → p ≤ q → q ≤ 700 →
      (∫ s in Real.log p..Real.log q, g_cl s) = ∫ s in Real.log p..Real.log q, sDer k (B.v τ) s ^ 2 := by
    intro p q hyp hpq hq7
    have hp0 : 0 < p := hy0_pos.trans_le hyp
    have hlpq : Real.log p ≤ Real.log q := Real.log_le_log hp0 hpq
    refine intervalIntegral_congr_Ioo hlpq fun s hs => ?_
    have hsO : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ)) :=
      ⟨(hc14.trans_le (Real.log_le_log hy0_pos hyp)).trans hs.1,
       hs.2.trans_le ((Real.log_le_log (hp0.trans_le hpq) hq7).trans h700Ym)⟩
    have hv_at : ContDiffAt ℝ (k : ℕ) vExp s :=
      (hv_cd.contDiffAt (Icc_mem_nhds hsO.1 hsO.2)).of_le (WithTop.coe_le_coe.2 le_top)
    have h1 := iteratedDerivWithin_eq_iteratedDeriv hU_S hv_at (Ioo_subset_Icc_self hsO)
    show iteratedDerivWithin k vExp Sdom s ^ 2 = (iteratedDeriv k vExp s) ^ 2
    rw [h1]
  let cut : ℝ → ℝ := fun A => min 700 (max y0 (A * (B.lam1 / B.lam τ)))
  have hcut_lo : ∀ A, y0 ≤ cut A := fun A => le_min hy0_700.le (le_max_left _ _)
  have hcut_hi : ∀ A, cut A ≤ 700 := fun A => min_le_left _ _
  have hcut_mono : ∀ {A B_val : ℝ}, A ≤ B_val → cut A ≤ cut B_val := fun hAB =>
    min_le_min_left 700 (max_le_max_left y0 (mul_le_mul_of_nonneg_right hAB (div_pos hl1 hlτ).le))
  have hcut_int : ∀ {p q : ℝ}, y0 ≤ p → p ≤ q → q ≤ 700 → ContinuousOn g_cl (Icc (Real.log p) (Real.log q)) :=
    fun hyp hpq hq7 => hg_c.mono (Icc_subset_Icc (Real.log_le_log hy0_pos hyp) (Real.log_le_log (hy0_pos.trans_le (hyp.trans hpq)) hq7))
  have hcut_gt_y0 : ∀ {B_val : ℝ}, y0 < cut B_val → B.lam τ * cut B_val / B.lam1 ≤ B_val := by
    intro B_val hy0_lt
    have hlt_max : y0 < max y0 (B_val * (B.lam1 / B.lam τ)) := hy0_lt.trans_le (min_le_right _ _)
    have hlt_mul : y0 < B_val * (B.lam1 / B.lam τ) := by
      rcases lt_max_iff.1 hlt_max with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    have hle_mul : cut B_val ≤ B_val * (B.lam1 / B.lam τ) :=
      (min_le_right _ _).trans (le_of_eq (max_eq_right hlt_mul.le))
    rw [div_le_iff₀ hl1]
    calc B.lam τ * cut B_val ≤ B.lam τ * (B_val * (B.lam1 / B.lam τ)) :=
          mul_le_mul_of_nonneg_left hle_mul hlτ.le
      _ = B_val * B.lam1 := by field_simp [hlτ.ne']
  have hcut_lt : ∀ {A B_val : ℝ}, cut A < cut B_val →
      A ≤ B.lam τ * cut A / B.lam1 ∧ B.lam τ * cut B_val / B.lam1 ≤ B_val := by
    intro A B_val hlt
    have hcA_lt : cut A < 700 := hlt.trans_le (hcut_hi B_val)
    dsimp only [cut] at hcA_lt ⊢
    have hcA_ge : A * (B.lam1 / B.lam τ) ≤ min 700 (max y0 (A * (B.lam1 / B.lam τ))) := by
      rcases min_cases 700 (max y0 (A * (B.lam1 / B.lam τ))) with h | h
      · exfalso; linarith [h.1]
      · rw [h.1]; exact le_max_right _ _
    have hA : A ≤ B.lam τ * min 700 (max y0 (A * (B.lam1 / B.lam τ))) / B.lam1 := by
      rw [le_div_iff₀ hl1]
      calc A * B.lam1 = B.lam τ * (A * (B.lam1 / B.lam τ)) := by field_simp [hlτ.ne']
        _ ≤ B.lam τ * min 700 (max y0 (A * (B.lam1 / B.lam τ))) :=
            mul_le_mul_of_nonneg_left hcA_ge hlτ.le
    exact ⟨hA, hcut_gt_y0 ((hcut_lo A).trans_lt hlt)⟩
  let c1 := cut 331.5
  let c2 := cut 379.5
  let c3 := cut 490
  let c4 := cut 600.5
  have hc12 : c1 ≤ c2 := hcut_mono (by norm_num)
  have hc23 : c2 ≤ c3 := hcut_mono (by norm_num)
  have hc34 : c3 ≤ c4 := hcut_mono (by norm_num)
  have hc24 : c2 ≤ c4 := hc23.trans hc34
  have hl_int : ∀ {p q : ℝ}, y0 ≤ p → p ≤ q → q ≤ 700 →
      (∫ s in Real.log p..Real.log q, g_cl s) = ∫ s in Real.log p..Real.log q, sDer k (B.v τ) s ^ 2 :=
    fun {p q} hyp hpq hq7 => hpiece_eq p q hyp hpq hq7
  by_cases hrA : B.lam τ * y0 / B.lam1 ≤ 331.5
  · have hr_top : B.lam τ * 700 / B.lam1 ≤ 663 := by
      rw [div_le_iff₀ hl1] at hrA ⊢
      nlinarith [hy0_350]
    have hsplit5 : (∫ s in LN.cIII B τ..Real.log 700, sDer k (B.v τ) s ^ 2) =
        (∫ s in Real.log y0..Real.log c1, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c1..Real.log c2, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c2..Real.log c3, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c3..Real.log c4, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c4..Real.log 700, sDer k (B.v τ) s ^ 2) := by
      rw [← hlogy0, ← hpiece_eq y0 700 le_rfl hy0_700.le le_rfl]
      rw [integral_split_at (Real.log_le_log hy0_pos hy0_700.le)
        (Real.log_le_log hy0_pos (hcut_lo _)) (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int le_rfl hy0_700.le le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc12)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc23)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc34)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [hl_int le_rfl (hcut_lo _) (hcut_hi _),
        hl_int (hcut_lo _) hc12 (hcut_hi _),
        hl_int (hcut_lo _) hc23 (hcut_hi _),
        hl_int (hcut_lo _) hc34 (hcut_hi _),
        hl_int (hcut_lo _) (hcut_hi _) le_rfl]
      ring
    have hsplit4 : (∫ s in LN.cIII B τ..Real.log 700, sDer k (B.v τ) s ^ 2) =
        (∫ s in Real.log y0..Real.log c1, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c1..Real.log c2, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c2..Real.log c4, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c4..Real.log 700, sDer k (B.v τ) s ^ 2) := by
      rw [← hlogy0, ← hpiece_eq y0 700 le_rfl hy0_700.le le_rfl]
      rw [integral_split_at (Real.log_le_log hy0_pos hy0_700.le)
        (Real.log_le_log hy0_pos (hcut_lo _)) (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int le_rfl hy0_700.le le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc12)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc24)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [hl_int le_rfl (hcut_lo _) (hcut_hi _),
        hl_int (hcut_lo _) hc12 (hcut_hi _),
        hl_int (hcut_lo _) hc24 (hcut_hi _),
        hl_int (hcut_lo _) (hcut_hi _) le_rfl]
      ring
    have hp1 := fun k' => clip_cone_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hα1 hBox
      (p := y0) (q := c1) (a := 253) (b := 331.5) (Ucap := 0.075) (ac := 0.547)
      hτ (hcut_lo _) hy0_350 (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨hr_lo_ge, by rw [show rChi = (253 : ℝ) from rfl] at hr_lo_ge; exact hr_lo_ge, hcut_gt_y0 hlt⟩)
      (Or.inl le_rfl) (by norm_num) uprof_331 (by norm_num) a_cone_0_le k'
    have hp2 := fun k' => clip_cone_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hα1 hBox
      (p := c1) (q := c2) (a := 331.5) (b := 379.5) (Ucap := 0.0861) (ac := 0.654)
      hτ hc12 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(by have h1 : 331.5 ≤ B.lam τ * c1 / B.lam1 := (hcut_lt hlt).1; unfold rChi; linarith),
        (hcut_lt hlt).1, (hcut_lt hlt).2⟩)
      (Or.inr le_rfl) (by norm_num) uprof_379 (by norm_num) a_cone_1_le k'
    have hp3 := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c2) (q := c3) (a := 379.5) (b := 490) (Fb := 0.142) (D1 := 0.350) (Ucap := 0.1118) (ac := 0.522)
      hτ hc23 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(hcut_lt hlt).1, (hcut_lt hlt).1, (hcut_lt hlt).2⟩) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_490 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_490 (by norm_num) a_far_490_le k'
    have hp4 := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c3) (q := c4) (a := 490) (b := 600.5) (Fb := 0.187) (D1 := 0.438) (Ucap := 0.1377) (ac := 0.522)
      hτ hc34 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(by have h1 : 490 ≤ B.lam τ * c3 / B.lam1 := (hcut_lt hlt).1; linarith), (hcut_lt hlt).1, (hcut_lt hlt).2⟩) (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_600 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_600 (by norm_num) a_far_490_600_le k'
    have hp34 := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c2) (q := c4) (a := 379.5) (b := 600.5) (Fb := 0.187) (D1 := 0.438) (Ucap := 0.1377) (ac := 0.522)
      hτ hc24 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(hcut_lt hlt).1, (hcut_lt hlt).1, (hcut_lt hlt).2⟩) (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_600 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_600 (by norm_num) a_far_2_le k'
    have hp5 := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c4) (q := 700) (a := 600.5) (b := 663) (Fb := 0.229) (D1 := 0.523) (Ucap := 0.1611) (ac := 0.653)
      hτ (hcut_hi _) (hy0_350.trans (hcut_lo _)) le_rfl h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => by
        have hA600 : 600.5 ≤ B.lam τ * c4 / B.lam1 := by
          dsimp only [c4, cut] at hlt ⊢
          have hc4_ge : (600.5 : ℝ) * (B.lam1 / B.lam τ) ≤ min 700 (max y0 ((600.5 : ℝ) * (B.lam1 / B.lam τ))) := by
            rcases min_cases 700 (max y0 ((600.5 : ℝ) * (B.lam1 / B.lam τ))) with h | h
            · exfalso; linarith [h.1]
            · rw [h.1]; exact le_max_right _ _
          rw [le_div_iff₀ hl1]
          calc (600.5 : ℝ) * B.lam1 = B.lam τ * (600.5 * (B.lam1 / B.lam τ)) := by field_simp [hlτ.ne']
            _ ≤ B.lam τ * min 700 (max y0 ((600.5 : ℝ) * (B.lam1 / B.lam τ))) :=
                mul_le_mul_of_nonneg_left hc4_ge hlτ.le
        exact ⟨by linarith, hA600, hr_top⟩)
      (Or.inr le_rfl) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_700 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 (hr2.trans (by norm_num)))
      (by norm_num) uprof_663 (by norm_num) a_far_3_663_le k'
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have h1 := (hp1 0).trans (mul_le_mul_of_nonneg_left log_253_331 (by positivity))
      have h2 := (hp2 0).trans (mul_le_mul_of_nonneg_left log_331_379 (by positivity))
      have h3 := (hp3 0).trans (mul_le_mul_of_nonneg_left log_379_490 (by positivity))
      have h4 := (hp4 0).trans (mul_le_mul_of_nonneg_left log_490_600 (by positivity))
      have h5 := (hp5 0).trans (mul_le_mul_of_nonneg_left log_600_663 (by positivity))
      dsimp at h1 h2 h3 h4 h5
      have hV : ∫ s in LN.cIII B τ..Real.log 700, sDer (⟨0, hk⟩ : Fin 3) (B.v τ) s ^ 2 ≤ 0.232 ^ 2 := by
        rw [hsplit5]; exact (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans k012_A_numeric.1
      have hvA := vA_l2_of_v_l2 hFL hlam hab hαm hsm hlam_le hτ ⟨0, hk⟩ hc_lt' (by positivity) hV
      rw [Real.sqrt_sq (by norm_num)] at hvA
      exact hvA.trans ((by norm_num : (0.232 + 25 / 1000000 : ℝ) ^ 2 ≤ 0.07144).trans nIIIneed_ge_0)
    · have h1 := (hp1 1).trans (mul_le_mul_of_nonneg_left log_253_331 (by positivity))
      have h2 := (hp2 1).trans (mul_le_mul_of_nonneg_left log_331_379 (by positivity))
      have h3 := (hp3 1).trans (mul_le_mul_of_nonneg_left log_379_490 (by positivity))
      have h4 := (hp4 1).trans (mul_le_mul_of_nonneg_left log_490_600 (by positivity))
      have h5 := (hp5 1).trans (mul_le_mul_of_nonneg_left log_600_663 (by positivity))
      dsimp at h1 h2 h3 h4 h5
      have hV : ∫ s in LN.cIII B τ..Real.log 700, sDer (⟨1, hk⟩ : Fin 3) (B.v τ) s ^ 2 ≤ 0.525 ^ 2 := by
        rw [hsplit5]; exact (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5).trans k012_A_numeric.2.1
      have hvA := vA_l2_of_v_l2 hFL hlam hab hαm hsm hlam_le hτ ⟨1, hk⟩ hc_lt' (by positivity) hV
      rw [Real.sqrt_sq (by norm_num)] at hvA
      exact hvA.trans ((by norm_num : (0.525 + 25 / 1000000 : ℝ) ^ 2 ≤ 0.3270).trans nIIIneed_ge_1)
    · have h1 : _ ≤ (0.547 + (0.42016 + pExp ^ 2 * 0.075) * √0.2721) ^ 2 :=
        (hp1 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_253_331; gcongr)
      have h2 : _ ≤ (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533) ^ 2 :=
        (hp2 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_331_379; gcongr)
      have h3 : _ ≤ (0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093) ^ 2 :=
        (hp34 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_379_600; gcongr)
      have h4 : _ ≤ (0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.09904) ^ 2 :=
        (hp5 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_600_663; gcongr)
      have hV : ∫ s in LN.cIII B τ..Real.log 700, sDer (⟨2, hk⟩ : Fin 3) (B.v τ) s ^ 2 ≤ 1.725 ^ 2 := by
        rw [hsplit4]; exact (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans k012_A_numeric.2.2
      have hvA := vA_l2_of_v_l2 hFL hlam hab hαm hsm hlam_le hτ ⟨2, hk⟩ hc_lt' (by positivity) hV
      rw [Real.sqrt_sq (by norm_num)] at hvA
      exact hvA.trans ((by norm_num : (1.725 + 25 / 1000000 : ℝ) ^ 2 ≤ 3.0443).trans nIIIneed_ge_2)
    · omega
  · push Not at hrA
    have hsplit4B : (∫ s in LN.cIII B τ..Real.log 700, sDer k (B.v τ) s ^ 2) =
        (∫ s in Real.log y0..Real.log c2, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c2..Real.log c3, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c3..Real.log c4, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c4..Real.log 700, sDer k (B.v τ) s ^ 2) := by
      rw [← hlogy0, ← hpiece_eq y0 700 le_rfl hy0_700.le le_rfl]
      rw [integral_split_at (Real.log_le_log hy0_pos hy0_700.le)
        (Real.log_le_log hy0_pos (hcut_lo _)) (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int le_rfl hy0_700.le le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc23)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc34)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [hl_int le_rfl (hcut_lo _) (hcut_hi _),
        hl_int (hcut_lo _) hc23 (hcut_hi _),
        hl_int (hcut_lo _) hc34 (hcut_hi _),
        hl_int (hcut_lo _) (hcut_hi _) le_rfl]
      ring
    have hsplit3B : (∫ s in LN.cIII B τ..Real.log 700, sDer k (B.v τ) s ^ 2) =
        (∫ s in Real.log y0..Real.log c2, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c2..Real.log c4, sDer k (B.v τ) s ^ 2) +
        (∫ s in Real.log c4..Real.log 700, sDer k (B.v τ) s ^ 2) := by
      rw [← hlogy0, ← hpiece_eq y0 700 le_rfl hy0_700.le le_rfl]
      rw [integral_split_at (Real.log_le_log hy0_pos hy0_700.le)
        (Real.log_le_log hy0_pos (hcut_lo _)) (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int le_rfl hy0_700.le le_rfl)]
      rw [integral_split_at (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) hc24)
        (Real.log_le_log (hy0_pos.trans_le (hcut_lo _)) (hcut_hi _))
        (hcut_int (hcut_lo _) (hcut_hi _) le_rfl)]
      rw [hl_int le_rfl (hcut_lo _) (hcut_hi _),
        hl_int (hcut_lo _) hc24 (hcut_hi _),
        hl_int (hcut_lo _) (hcut_hi _) le_rfl]
      ring
    have hp2B := fun k' => clip_cone_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hα1 hBox
      (p := y0) (q := c2) (a := 331.5) (b := 379.5) (Ucap := 0.0861) (ac := 0.654)
      hτ (hcut_lo _) hy0_350 (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨hr_lo_ge, hrA.le, hcut_gt_y0 hlt⟩)
      (Or.inr le_rfl) (by norm_num) uprof_379 (by norm_num) a_cone_1_le k'
    have hp3B := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c2) (q := c3) (a := 379.5) (b := 490) (Fb := 0.142) (D1 := 0.350) (Ucap := 0.1118) (ac := 0.522)
      hτ hc23 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(hcut_lt hlt).1, (hcut_lt hlt).1, (hcut_lt hlt).2⟩) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_490 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_490 (by norm_num) a_far_490_le k'
    have hp4B := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c3) (q := c4) (a := 490) (b := 600.5) (Fb := 0.187) (D1 := 0.438) (Ucap := 0.1377) (ac := 0.522)
      hτ hc34 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(by have h1 : 490 ≤ B.lam τ * c3 / B.lam1 := (hcut_lt hlt).1; linarith), (hcut_lt hlt).1, (hcut_lt hlt).2⟩) (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_600 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_600 (by norm_num) a_far_490_600_le k'
    have hp34B := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c2) (q := c4) (a := 379.5) (b := 600.5) (Fb := 0.187) (D1 := 0.438) (Ucap := 0.1377) (ac := 0.522)
      hτ hc24 (hy0_350.trans (hcut_lo _)) (hcut_hi _) h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => ⟨(hcut_lt hlt).1, (hcut_lt hlt).1, (hcut_lt hlt).2⟩) (Or.inl le_rfl)
      (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_600 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_600 (by norm_num) a_far_2_le k'
    have hp5B := fun k' => clip_far_k012 hγ ht hid H hστ hwinσ hFL hlam hBS hsm hϑc hPD hax hfar hα1
      (p := c4) (q := 700) (a := 600.5) (b := 700) (Fb := 0.229) (D1 := 0.523) (Ucap := 0.1611) (ac := 0.653)
      hτ (hcut_hi _) (hy0_350.trans (hcut_lo _)) le_rfl h700Y (by norm_num) (by norm_num) (by norm_num)
      (fun hlt => by
        have hA600 : 600.5 ≤ B.lam τ * c4 / B.lam1 := by
          dsimp only [c4, cut] at hlt ⊢
          have hc4_ge : (600.5 : ℝ) * (B.lam1 / B.lam τ) ≤ min 700 (max y0 ((600.5 : ℝ) * (B.lam1 / B.lam τ))) := by
            rcases min_cases 700 (max y0 ((600.5 : ℝ) * (B.lam1 / B.lam τ))) with h | h
            · exfalso; linarith [h.1]
            · rw [h.1]; exact le_max_right _ _
          rw [le_div_iff₀ hl1]
          calc (600.5 : ℝ) * B.lam1 = B.lam τ * (600.5 * (B.lam1 / B.lam τ)) := by field_simp [hlτ.ne']
            _ ≤ B.lam τ * min 700 (max y0 ((600.5 : ℝ) * (B.lam1 / B.lam τ))) :=
                mul_le_mul_of_nonneg_left hc4_ge hlτ.le
        exact ⟨by linarith, hA600, hr_hi_le⟩)
      (Or.inr le_rfl) (by norm_num) (by norm_num) (by norm_num)
      (fun y hy hr1 hr2 => far_point_700 hγ ht hid H hστ hwinσ hFL hlam hlam_le hBS hϑc hPD hax hfar hτ hy hr1 hr2)
      (by norm_num) uprof_700 (by norm_num) a_far_3_le k'
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have h2 := (hp2B 0).trans (mul_le_mul_of_nonneg_left log_331_379 (by positivity))
      have h3 := (hp3B 0).trans (mul_le_mul_of_nonneg_left log_379_490 (by positivity))
      have h4 := (hp4B 0).trans (mul_le_mul_of_nonneg_left log_490_600 (by positivity))
      have h5 := (hp5B 0).trans (mul_le_mul_of_nonneg_left log_600_700 (by positivity))
      dsimp at h2 h3 h4 h5
      have hV : ∫ s in LN.cIII B τ..Real.log 700, sDer (⟨0, hk⟩ : Fin 3) (B.v τ) s ^ 2 ≤ 0.25 ^ 2 := by
        rw [hsplit4B]; exact (add_le_add (add_le_add (add_le_add h2 h3) h4) h5).trans k012_B_numeric.1
      have hvA := vA_l2_of_v_l2 hFL hlam hab hαm hsm hlam_le hτ ⟨0, hk⟩ hc_lt' (by positivity) hV
      rw [Real.sqrt_sq (by norm_num)] at hvA
      exact hvA.trans ((by norm_num : (0.25 + 25 / 1000000 : ℝ) ^ 2 ≤ 0.07144).trans nIIIneed_ge_0)
    · have h2 := (hp2B 1).trans (mul_le_mul_of_nonneg_left log_331_379 (by positivity))
      have h3 := (hp3B 1).trans (mul_le_mul_of_nonneg_left log_379_490 (by positivity))
      have h4 := (hp4B 1).trans (mul_le_mul_of_nonneg_left log_490_600 (by positivity))
      have h5 := (hp5B 1).trans (mul_le_mul_of_nonneg_left log_600_700 (by positivity))
      dsimp at h2 h3 h4 h5
      have hV : ∫ s in LN.cIII B τ..Real.log 700, sDer (⟨1, hk⟩ : Fin 3) (B.v τ) s ^ 2 ≤ 0.49 ^ 2 := by
        rw [hsplit4B]; exact (add_le_add (add_le_add (add_le_add h2 h3) h4) h5).trans k012_B_numeric.2.1
      have hvA := vA_l2_of_v_l2 hFL hlam hab hαm hsm hlam_le hτ ⟨1, hk⟩ hc_lt' (by positivity) hV
      rw [Real.sqrt_sq (by norm_num)] at hvA
      exact hvA.trans ((by norm_num : (0.49 + 25 / 1000000 : ℝ) ^ 2 ≤ 0.3270).trans nIIIneed_ge_1)
    · have h2 : _ ≤ (0.654 + (0.42016 + pExp ^ 2 * 0.0861) * √0.13533) ^ 2 :=
        (hp2B 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_331_379; gcongr)
      have h3 : _ ≤ (0.522 + (0.438 + pExp ^ 2 * 0.1377) * √0.46093) ^ 2 :=
        (hp34B 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_379_600; gcongr)
      have h4 : _ ≤ (0.653 + (0.523 + pExp ^ 2 * 0.1611) * √0.15349) ^ 2 :=
        (hp5B 2).trans (by dsimp; have := Real.sqrt_le_sqrt log_600_700; gcongr)
      have hV : ∫ s in LN.cIII B τ..Real.log 700, sDer (⟨2, hk⟩ : Fin 3) (B.v τ) s ^ 2 ≤ 1.56 ^ 2 := by
        rw [hsplit3B]; exact (add_le_add (add_le_add h2 h3) h4).trans k012_B_numeric.2.2
      have hvA := vA_l2_of_v_l2 hFL hlam hab hαm hsm hlam_le hτ ⟨2, hk⟩ hc_lt' (by positivity) hV
      rw [Real.sqrt_sq (by norm_num)] at hvA
      exact hvA.trans ((by norm_num : (1.56 + 25 / 1000000 : ℝ) ^ 2 ≤ 3.0443).trans nIIIneed_ge_2)
    · omega

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.nIIIneed_ge_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nIIIneed_ge_0

/-- info: 'CWFlow.Hairclip.Glue.Z3D.nIIIneed_ge_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nIIIneed_ge_1

/-- info: 'CWFlow.Hairclip.Glue.Z3D.nIIIneed_ge_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nIIIneed_ge_2

/-- info: 'CWFlow.Hairclip.Glue.Z3D.vA_l2_of_v_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vA_l2_of_v_l2

/-- info: 'CWFlow.Hairclip.Glue.Z3D.far_point_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_point_sharp

/-- info: 'CWFlow.Hairclip.Glue.Z3D.intIII_of_bs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intIII_of_bs

end CWFlow.Hairclip.Glue.Z3D
