import CWFlow.Hairclip.LemmaU.PUBaseGlob
import CWFlow.Hairclip.LemmaU.PUBaseScal
import CWFlow.Hairclip.LemmaU.PUBaseRate
import CWFlow.Hairclip.LemmaU.PUEnergyId
import CWFlow.Hairclip.LemmaU.PUGlue1
import CWFlow.Hairclip.LemmaU.UBox

/-!
# Lemma U, unit M5 (N2): `BaseSpec` from the Step 3 trajectory inputs (`PUBase`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file; nothing existing is edited.

Wires `BS(σ)` + `UInputs` + `QLink QHair` + `HairKEq` + `Launched`:
1. `globHyp_of_inputs` / `globHyp_of_launched`: discharges `BGL.GlobHyp` (`uBox`, `uBox_zone3_Z1R`, `vsl_contDiffOn`);
2. `basePtHyp_of_inputs`: discharges `BA.BasePtHyp` on `[ln 28, supTop]` (`fexp_contDiffOn`, `OC.deriv_Vsl_eq_fD`, `uBox`);
3. `qB_le_core_0/1/2`: integrates `BA.basePt_0/1/2`, splits into `BGL.glob_cs/cs4/s33`, rewrites the 37 `cB_j_i` nodes
   to `QHGhat` (`BD.cB_j_i_eq`), applies `BS.baseScal_0/1/2` (`BGL.glob_l4`, `BGL.glob_interp`), and bounds the true-sup
   DAG outputs by literals (`BD.*_true_le_lit`);
4. `baseCore_of_inputs`, `baseSpec_of_inputs_P`, `baseSpec_of_inputs`: Step 1 `BaseCore` and Step 2 `BaseSpec` (`j < 3`)
   for `puTerms P B ρ cθ` (and `puLit`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair WJ

/-! ### Discharging `GlobHyp` and `BasePtHyp` from trajectory inputs -/

section Hyps

private theorem supp_mem_Ioo {B : BSData} {σ t s : ℝ} (hpos : lamPos_input B σ) (ht : t ∈ Icc B.τ₁ σ)
    (hs1 : Real.log 28 ≤ s) (hs2 : s ≤ supTop B t) :
    s ∈ Ioo (Real.log 14) (Real.log (B.Ymax t)) := by
  have h1 := PUE.lam1_pos hpos ht
  have hl := hpos t ht
  refine ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num)) hs1, ?_⟩
  rw [PUE.logYmax_eq h1 hl]
  linarith [PUE.dTop_pos]

private theorem exp_supp_bounds {B : BSData} {t s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam t)
    (hs1 : Real.log 28 ≤ s) (hs2 : s ≤ supTop B t) :
    28 ≤ Real.exp s ∧ B.lam t * Real.exp s ≤ 379.5 * B.lam1 := by
  have h28 : 28 ≤ Real.exp s := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 28)]
    exact Real.exp_le_exp.2 hs1
  have hT : B.lam t * Real.exp s ≤ 379.5 * B.lam1 := by
    have hex := Real.exp_le_exp.2 hs2
    rw [supTop, Real.exp_log (by positivity)] at hex
    rwa [le_div_iff₀' hl] at hex
  exact ⟨h28, hT⟩

/-- **`BGL.GlobHyp`** from `BS(σ)`, `UInputs`, `K.Bh` and `56 λ(t) ≤ ρ`. -/
theorem globHyp_of_inputs {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ t : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hQ : QLink QHair) (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (ht : t ∈ Icc B.τ₁ σ) (hρ : 56 * B.lam t ≤ ρ) : BGL.GlobHyp B ρ t := by
  have hIn' := hIn
  obtain ⟨h1, -, -, -, hpos, hF, hab, -, hsm, -⟩ := hIn'
  have hl := hpos t ht
  have hle := lam_le_lam1 hF hpos hab ht
  refine ⟨h1, hl, hle, hρ, ?_, ?_, ?_⟩
  · intro s hs
    exact ((PUE.vsl_contDiffOn hpos hsm ht).contDiffAt
      (isOpen_Ioo.mem_nhds (supp_mem_Ioo hpos ht hs.1 hs.2))).of_le (WithTop.coe_le_coe.2 le_top)
  · intro s hs
    obtain ⟨h28, hT⟩ := exp_supp_bounds h1 hl hs.1.le hs.2.le
    have hbox := uBox hBS hIn hBh ht h28 hT
    have hz := hbox.z1_le
    simp only [zU, Real.log_exp] at hz ⊢
    exact hz.trans (by norm_num)
  · intro s hs
    have h28 : Real.log 28 ≤ s :=
      le_trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)) hs.1.le
    obtain ⟨-, hT⟩ := exp_supp_bounds h1 hl h28 hs.2.le
    have ho : rChi * B.lam1 ≤ B.lam t * Real.exp s := by
      have h1' : 0 < B.lam1 := h1
      have hex := Real.exp_le_exp.2 hs.1.le
      rw [outLo, Real.exp_log (div_pos (mul_pos (by norm_num) h1') hl)] at hex
      rw [div_le_iff₀ hl] at hex
      unfold rChi; linarith
    have hz := uBox_zone3_Z1R hQ hIn ht ho hT
    simp only [zU, Real.log_exp] at hz ⊢
    exact hz.trans (by norm_num)

/-- **`BGL.GlobHyp`** from `Launched B.lam1 B.lam B.τ₁ t ρ`. -/
theorem globHyp_of_launched {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ t : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hQ : QLink QHair) (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (ht : t ∈ Icc B.τ₁ σ) (hL : Launched B.lam1 B.lam B.τ₁ t ρ) : BGL.GlobHyp B ρ t := by
  have hIn' := hIn
  obtain ⟨-, -, -, -, hpos, hF, hab, -⟩ := hIn'
  have hanti : AntitoneOn B.lam (Icc B.τ₁ t) :=
    (lam_antitoneOn hF hpos hab).mono (Icc_subset_Icc_right ht.2)
  have hle := lam_le_lam1 hF hpos hab ht
  exact globHyp_of_inputs hBS hIn hQ hBh ht (rho_ge56_of_launched hL hanti hle)

/-- **`BA.BasePtHyp`** at any `s ∈ [ln 28, supTop]` from `BS(σ)` and `UInputs`. -/
theorem basePtHyp_of_inputs {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ t s : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (ht : t ∈ Icc B.τ₁ σ) (hρ : 56 * B.lam t ≤ ρ) (hs : s ∈ Icc (Real.log 28) (supTop B t)) :
    BA.BasePtHyp B ρ t s := by
  have hIn' := hIn
  obtain ⟨h1, hα, -, -, hpos, -, -, -, hsm, -⟩ := hIn'
  have hl := hpos t ht
  have hsI := supp_mem_Ioo hpos ht hs.1 hs.2
  obtain ⟨h28, hT⟩ := exp_supp_bounds h1 hl hs.1 hs.2
  have hbox := uBox hBS hIn hBh ht h28 hT
  refine ⟨h1, hl, hs.1, hρ, ⟨Ioo (Real.log 14) (Real.log (B.Ymax t)), isOpen_Ioo, hsI,
    (fexp_contDiffOn hsm ht).mono Ioo_subset_Icc_self⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show |B.f t (Real.exp s)| ≤ 3 / 20
    exact hbox.f_le.trans (by norm_num)
  · rw [OC.deriv_Vsl_eq_fD h1 hl hsm ht hsI]
    exact hbox.fD_le.trans (by norm_num)
  · exact U1s_abs_le h1 hl hα hs.2
  · show |sDer 0 (B.v t) s| ≤ 4 / 25
    rw [sDer_zero]
    exact hbox.z0_le.trans (by norm_num)
  · show |sDer 1 (B.v t) s| ≤ 267 / 500
    have hz := hbox.z1_le
    rw [Real.log_exp] at hz
    exact hz.trans (by norm_num)

end Hyps

/-! ### Integrating `rhsB_j` against `Ξ = εΨ_ρ` -/

section Integrals

variable {B : BSData} {ρ t : ℝ}

private theorem Nsq_nonneg' (H : BGL.GlobHyp B ρ t) (k : ℕ) : 0 ≤ BGL.Nsq B ρ t k :=
  intervalIntegral.integral_nonneg (BGL.g_ab H) fun _ _ =>
    mul_nonneg (BW.xi_nonneg _) (sq_nonneg _)

private theorem Xsq_nonneg' (H : BGL.GlobHyp B ρ t) : 0 ≤ BGL.Xsq B ρ t :=
  intervalIntegral.integral_nonneg (BGL.g_ab H) fun _ _ =>
    mul_nonneg (BW.xi_nonneg _) (by positivity)

private theorem Fout_nonneg' (H : BGL.GlobHyp B ρ t) : 0 ≤ BGL.Fout B ρ t := by
  refine intervalIntegral.integral_nonneg (BGL.g_ob H) fun s _ => ?_
  have h1 : 0 ≤ epsU s := (Real.exp_pos _).le
  have h2 : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
  exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)

private theorem dRamp_nonneg' (k : ℕ) : 0 ≤ dRamp B ρ k t := by
  refine intervalIntegral.integral_nonneg BGL.g_am fun s _ => ?_
  have h1 : 0 ≤ epsU s := (Real.exp_pos _).le
  have h2 : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
  exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)

private theorem Sin_nonneg' : 0 ≤ BGL.Sin B ρ t := by
  refine intervalIntegral.integral_nonneg BGL.g_am fun s _ => ?_
  have h1 : 0 ≤ epsU s := (Real.exp_pos _).le
  have h2 : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (abs_nonneg _)) (pow_nonneg (abs_nonneg _) 3)

private theorem Sout_nonneg' (H : BGL.GlobHyp B ρ t) : 0 ≤ BGL.Sout B ρ t := by
  refine intervalIntegral.integral_nonneg (BGL.g_ob H) fun s _ => ?_
  have h1 : 0 ≤ epsU s := (Real.exp_pos _).le
  have h2 : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (abs_nonneg _)) (pow_nonneg (abs_nonneg _) 3)

private theorem Rin_nonneg' (k : ℕ) : 0 ≤ BGL.Rin B ρ t k := by
  refine intervalIntegral.integral_nonneg BGL.g_am fun s _ => ?_
  have h1 : 0 ≤ epsU s := (Real.exp_pos _).le
  have h2 : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (abs_nonneg _)) (sq_nonneg _)

private theorem Rout_nonneg' (H : BGL.GlobHyp B ρ t) (k : ℕ) : 0 ≤ BGL.Rout B ρ t k := by
  refine intervalIntegral.integral_nonneg (BGL.g_ob H) fun s _ => ?_
  have h1 : 0 ≤ epsU s := (Real.exp_pos _).le
  have h2 : 0 ≤ thPhi B ρ t s := (WJ.ThPhi_pos _ _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (abs_nonneg _)) (sq_nonneg _)

private theorem ii_xi_top (H : BGL.GlobHyp B ρ t) (c : ℝ) {k : ℕ} (hk : k ≤ 4) :
    IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (zU B k t s * zU B k t s)))
      volume (Real.log 28) (supTop B t) :=
  ((BW.continuous_xi.continuousOn).mul
    (continuousOn_const.mul ((BGL.g_cz H hk).mul (BGL.g_cz H hk)))).intervalIntegrable_of_Icc (BGL.g_ab H)

private theorem int_xi_top_eq (H : BGL.GlobHyp B ρ t) (c : ℝ) (k : ℕ) :
    (∫ s in Real.log 28..supTop B t, BW.xi B.lam1 (B.lam t) ρ s * (c * (zU B k t s * zU B k t s)))
      = c * √(BGL.Nsq B ρ t k) ^ 2 := by
  rw [Real.sq_sqrt (Nsq_nonneg' H k)]
  have e : (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (zU B k t s * zU B k t s)))
      = fun s => c * (BW.xi B.lam1 (B.lam t) ρ s * zU B k t s ^ 2) := by
    funext s; ring
  rw [e, intervalIntegral.integral_const_mul]
  rfl

private theorem ii_xi_pair (H : BGL.GlobHyp B ρ t) (c : ℝ) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B a t s| * |zU B b t s|)))
      volume (Real.log 28) (supTop B t) :=
  ((BW.continuous_xi.continuousOn).mul
    (continuousOn_const.mul ((BGL.g_cz H ha).abs.mul (BGL.g_cz H hb).abs))).intervalIntegrable_of_Icc (BGL.g_ab H)

private theorem int_xi_pair_le (H : BGL.GlobHyp B ρ t) {c : ℝ} (hc : 0 ≤ c) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    (∫ s in Real.log 28..supTop B t, BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B a t s| * |zU B b t s|)))
      ≤ c * (√(BGL.Nsq B ρ t a) * √(BGL.Nsq B ρ t b)) := by
  have e : (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B a t s| * |zU B b t s|)))
      = fun s => c * (BW.xi B.lam1 (B.lam t) ρ s * (|zU B a t s| * |zU B b t s|)) := by
    funext s; ring
  rw [e, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (BGL.glob_cs H ha hb) hc

private theorem int_xi_pair_sq_le (H : BGL.GlobHyp B ρ t) {c : ℝ} (hc : 0 ≤ c) {a : ℕ} (ha : a ≤ 4) :
    (∫ s in Real.log 28..supTop B t, BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B a t s| * |zU B a t s|)))
      ≤ c * √(BGL.Nsq B ρ t a) ^ 2 := by
  rw [sq]; exact int_xi_pair_le H hc ha ha

private theorem ii_xi_l4 (H : BGL.GlobHyp B ρ t) (c : ℝ) {r : ℕ} (hr : r ≤ 4) :
    IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B 2 t s| * |zU B 2 t s| * |zU B r t s|)))
      volume (Real.log 28) (supTop B t) :=
  ((BW.continuous_xi.continuousOn).mul
    (continuousOn_const.mul ((((BGL.g_cz H (by norm_num)).abs.mul
      (BGL.g_cz H (by norm_num)).abs)).mul (BGL.g_cz H hr).abs))).intervalIntegrable_of_Icc (BGL.g_ab H)

private theorem int_xi_l4_le (H : BGL.GlobHyp B ρ t) {c : ℝ} (hc : 0 ≤ c) {r : ℕ} (hr : r ≤ 4) :
    (∫ s in Real.log 28..supTop B t,
        BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B 2 t s| * |zU B 2 t s| * |zU B r t s|)))
      ≤ c * (√(BGL.Xsq B ρ t) * √(BGL.Nsq B ρ t r)) := by
  have e : (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B 2 t s| * |zU B 2 t s| * |zU B r t s|)))
      = fun s => c * (BW.xi B.lam1 (B.lam t) ρ s * (|zU B 2 t s| * |zU B 2 t s| * |zU B r t s|)) := by
    funext s; ring
  rw [e, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (BGL.glob_cs4 H hr) hc

private theorem ii_xi_s33 (H : BGL.GlobHyp B ρ t) (c : ℝ) :
    IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B 2 t s| * |zU B 3 t s| * |zU B 3 t s|)))
      volume (Real.log 28) (supTop B t) :=
  ((BW.continuous_xi.continuousOn).mul
    (continuousOn_const.mul ((((BGL.g_cz H (by norm_num)).abs.mul
      (BGL.g_cz H (by norm_num)).abs)).mul (BGL.g_cz H (by norm_num)).abs))).intervalIntegrable_of_Icc (BGL.g_ab H)

private theorem int_xi_s33_le (H : BGL.GlobHyp B ρ t) (hQ : QLink QHair) {c : ℝ} (hc : 0 ≤ c) :
    (∫ s in Real.log 28..supTop B t,
        BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B 2 t s| * |zU B 3 t s| * |zU B 3 t s|)))
      ≤ c * (1 / 2 * √(BGL.Xsq B ρ t) * (BW.kapT * √(BGL.Nsq B ρ t 3) + √(BGL.Nsq B ρ t 4))
          + 1 / 3 * (BGL.Sin B ρ t + BGL.Sout B ρ t)) := by
  have e : (fun s => BW.xi B.lam1 (B.lam t) ρ s * (c * (|zU B 2 t s| * |zU B 3 t s| * |zU B 3 t s|)))
      = fun s => c * (BW.xi B.lam1 (B.lam t) ρ s * (|zU B 2 t s| * zU B 3 t s ^ 2)) := by
    funext s; rw [mul_assoc (|zU B 2 t s|), ← sq, sq_abs]; ring
  rw [e, intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (BGL.glob_s33 H hQ) hc

private theorem int_step {a b : ℝ} {W f g : ℝ → ℝ} {A B : ℝ}
    (hf : IntervalIntegrable (fun s => W s * f s) volume a b)
    (hg : IntervalIntegrable (fun s => W s * g s) volume a b)
    (h1 : (∫ s in a..b, W s * f s) ≤ A) (h2 : (∫ s in a..b, W s * g s) ≤ B) :
    (∫ s in a..b, W s * (f s + g s)) ≤ A + B := by
  have e : (fun s => W s * (f s + g s)) = fun s => W s * f s + W s * g s := by funext s; ring
  rw [e, intervalIntegral.integral_add hf hg]
  exact add_le_add h1 h2

private theorem ii_step {a b : ℝ} {W f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun s => W s * f s) volume a b)
    (hg : IntervalIntegrable (fun s => W s * g s) volume a b) :
    IntervalIntegrable (fun s => W s * (f s + g s)) volume a b := by
  have e : (fun s => W s * (f s + g s)) = fun s => W s * f s + W s * g s := by funext s; ring
  rw [e]; exact hf.add hg

private theorem int_rhsB_0_le (H : BGL.GlobHyp B ρ t) (hQ : QLink QHair) :
    (∫ s in Real.log 28..supTop B t,
        BW.xi B.lam1 (B.lam t) ρ s * BA.rhsB_0 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
      ≤ -(2 * (160000 / 167281 : ℝ)) * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g1982 * √(BGL.Nsq B ρ t 0) ^ 2
        + PE.eval BD.xBaseG g2016 * (√(BGL.Nsq B ρ t 0) * √(BGL.Nsq B ρ t 1))
        + PE.eval BD.xBaseG g2037 * √(BGL.Nsq B ρ t 1) ^ 2
        + PE.eval BD.xBaseG g1975 * (√(BGL.Nsq B ρ t 0) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g1977 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 2)) := by
  rw [show (fun s => BW.xi B.lam1 (B.lam t) ρ s *
      BA.rhsB_0 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
      = fun s => BW.xi B.lam1 (B.lam t) ρ s *
        (-(2 * (160000 / 167281 : ℝ)) * (zU B 2 t s * zU B 2 t s)
          + PE.eval BD.xBaseG g1982 * (|zU B 0 t s| * |zU B 0 t s|)
          + PE.eval BD.xBaseG g2016 * (|zU B 0 t s| * |zU B 1 t s|)
          + PE.eval BD.xBaseG g2037 * (|zU B 1 t s| * |zU B 1 t s|)
          + PE.eval BD.xBaseG g1975 * (|zU B 0 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g1977 * (|zU B 1 t s| * |zU B 2 t s|)) by
    funext s
    simp only [BA.rhsB_0, BD.cB_0_0_eq, BD.cB_0_1_eq, BD.cB_0_2_eq, BD.cB_0_3_eq, BD.cB_0_4_eq]]
  have i0 := ii_xi_top H (-(2 * (160000 / 167281 : ℝ))) (k := 2) (by norm_num)
  have i1 := ii_xi_pair H (PE.eval BD.xBaseG g1982) (a := 0) (b := 0) (by norm_num) (by norm_num)
  have i2 := ii_xi_pair H (PE.eval BD.xBaseG g2016) (a := 0) (b := 1) (by norm_num) (by norm_num)
  have i3 := ii_xi_pair H (PE.eval BD.xBaseG g2037) (a := 1) (b := 1) (by norm_num) (by norm_num)
  have i4 := ii_xi_pair H (PE.eval BD.xBaseG g1975) (a := 0) (b := 2) (by norm_num) (by norm_num)
  have i5 := ii_xi_pair H (PE.eval BD.xBaseG g1977) (a := 1) (b := 2) (by norm_num) (by norm_num)
  have s0 : (∫ s in Real.log 28..supTop B t,
      BW.xi B.lam1 (B.lam t) ρ s * (-(2 * (160000 / 167281 : ℝ)) * (zU B 2 t s * zU B 2 t s)))
      ≤ -(2 * (160000 / 167281 : ℝ)) * √(BGL.Nsq B ρ t 2) ^ 2 :=
    (int_xi_top_eq H _ 2).le
  have s1 := int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g1982) (a := 0) (by norm_num)
  have s2 := int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2016) (a := 0) (b := 1) (by norm_num) (by norm_num)
  have s3 := int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2037) (a := 1) (by norm_num)
  have s4 := int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g1975) (a := 0) (b := 2) (by norm_num) (by norm_num)
  have s5 := int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g1977) (a := 1) (b := 2) (by norm_num) (by norm_num)
  have h1 := int_step i0 i1 s0 s1
  have h2 := int_step (ii_step i0 i1) i2 h1 s2
  have h3 := int_step (ii_step (ii_step i0 i1) i2) i3 h2 s3
  have h4 := int_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4 h3 s4
  exact int_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5 h4 s5

private theorem int_rhsB_1_le (H : BGL.GlobHyp B ρ t) (hQ : QLink QHair) :
    (∫ s in Real.log 28..supTop B t,
        BW.xi B.lam1 (B.lam t) ρ s * BA.rhsB_1 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
      ≤ -(2 * (160000 / 167281 : ℝ)) * √(BGL.Nsq B ρ t 3) ^ 2
        + PE.eval BD.xBaseG g1982 * (√(BGL.Nsq B ρ t 0) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2113 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2133 * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g1975 * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g2066 * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g2069 * (√(BGL.Xsq B ρ t) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2067 * (√(BGL.Nsq B ρ t 2) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2078 * (√(BGL.Nsq B ρ t 0) * √(BGL.Nsq B ρ t 1))
        + PE.eval BD.xBaseG g2091 * √(BGL.Nsq B ρ t 1) ^ 2
        + PE.eval BD.xBaseG g2053 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2059 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2060 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 3)) := by
  rw [show (fun s => BW.xi B.lam1 (B.lam t) ρ s *
      BA.rhsB_1 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
      = fun s => BW.xi B.lam1 (B.lam t) ρ s *
        (-(2 * (160000 / 167281 : ℝ)) * (zU B 3 t s * zU B 3 t s)
          + PE.eval BD.xBaseG g1982 * (|zU B 0 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2113 * (|zU B 1 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2133 * (|zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g1975 * (|zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2066 * (|zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2069 * (|zU B 2 t s| * |zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2067 * (|zU B 2 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2078 * (|zU B 0 t s| * |zU B 1 t s|)
          + PE.eval BD.xBaseG g2091 * (|zU B 1 t s| * |zU B 1 t s|)
          + PE.eval BD.xBaseG g2053 * (|zU B 1 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2059 * (|zU B 1 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2060 * (|zU B 1 t s| * |zU B 3 t s|)) by
    funext s
    simp only [BA.rhsB_1, BD.cB_1_0_eq, BD.cB_1_1_eq, BD.cB_1_2_eq, BD.cB_1_3_eq, BD.cB_1_4_eq,
      BD.cB_1_5_eq, BD.cB_1_6_eq, BD.cB_1_7_eq, BD.cB_1_8_eq, BD.cB_1_9_eq, BD.cB_1_10_eq, BD.cB_1_11_eq]]
  have i0 := ii_xi_top H (-(2 * (160000 / 167281 : ℝ))) (k := 3) (by norm_num)
  have i1 := ii_xi_pair H (PE.eval BD.xBaseG g1982) (a := 0) (b := 2) (by norm_num) (by norm_num)
  have i2 := ii_xi_pair H (PE.eval BD.xBaseG g2113) (a := 1) (b := 2) (by norm_num) (by norm_num)
  have i3 := ii_xi_pair H (PE.eval BD.xBaseG g2133) (a := 2) (b := 2) (by norm_num) (by norm_num)
  have i4 := ii_xi_pair H (PE.eval BD.xBaseG g1975) (a := 2) (b := 2) (by norm_num) (by norm_num)
  have i5 := ii_xi_pair H (PE.eval BD.xBaseG g2066) (a := 2) (b := 2) (by norm_num) (by norm_num)
  have i6 := ii_xi_l4 H (PE.eval BD.xBaseG g2069) (r := 2) (by norm_num)
  have i7 := ii_xi_pair H (PE.eval BD.xBaseG g2067) (a := 2) (b := 3) (by norm_num) (by norm_num)
  have i8 := ii_xi_pair H (PE.eval BD.xBaseG g2078) (a := 0) (b := 1) (by norm_num) (by norm_num)
  have i9 := ii_xi_pair H (PE.eval BD.xBaseG g2091) (a := 1) (b := 1) (by norm_num) (by norm_num)
  have i10 := ii_xi_pair H (PE.eval BD.xBaseG g2053) (a := 1) (b := 2) (by norm_num) (by norm_num)
  have i11 := ii_xi_pair H (PE.eval BD.xBaseG g2059) (a := 1) (b := 2) (by norm_num) (by norm_num)
  have i12 := ii_xi_pair H (PE.eval BD.xBaseG g2060) (a := 1) (b := 3) (by norm_num) (by norm_num)
  have s0 : (∫ s in Real.log 28..supTop B t,
      BW.xi B.lam1 (B.lam t) ρ s * (-(2 * (160000 / 167281 : ℝ)) * (zU B 3 t s * zU B 3 t s)))
      ≤ -(2 * (160000 / 167281 : ℝ)) * √(BGL.Nsq B ρ t 3) ^ 2 :=
    (int_xi_top_eq H _ 3).le
  have h1 := int_step i0 i1 s0 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g1982) (a := 0) (b := 2) (by norm_num) (by norm_num))
  have h2 := int_step (ii_step i0 i1) i2 h1 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2113) (a := 1) (b := 2) (by norm_num) (by norm_num))
  have h3 := int_step (ii_step (ii_step i0 i1) i2) i3 h2 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2133) (a := 2) (by norm_num))
  have h4 := int_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4 h3 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g1975) (a := 2) (by norm_num))
  have h5 := int_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5 h4 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2066) (a := 2) (by norm_num))
  have h6 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6 h5 (int_xi_l4_le H (BD.eval_xBaseG_nonneg hQ g2069) (r := 2) (by norm_num))
  have h7 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7 h6 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2067) (a := 2) (b := 3) (by norm_num) (by norm_num))
  have h8 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8 h7 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2078) (a := 0) (b := 1) (by norm_num) (by norm_num))
  have h9 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9 h8 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2091) (a := 1) (by norm_num))
  have h10 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10 h9 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2053) (a := 1) (b := 2) (by norm_num) (by norm_num))
  have h11 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11 h10 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2059) (a := 1) (b := 2) (by norm_num) (by norm_num))
  exact int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12 h11 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2060) (a := 1) (b := 3) (by norm_num) (by norm_num))

private theorem int_rhsB_2_le (H : BGL.GlobHyp B ρ t) (hQ : QLink QHair) :
    (∫ s in Real.log 28..supTop B t,
        BW.xi B.lam1 (B.lam t) ρ s * BA.rhsB_2 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
      ≤ -(2 * (160000 / 167281 : ℝ)) * √(BGL.Nsq B ρ t 4) ^ 2
        + PE.eval BD.xBaseG g2248 * (√(BGL.Nsq B ρ t 0) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2268 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2315 * (√(BGL.Nsq B ρ t 2) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2350 * √(BGL.Nsq B ρ t 3) ^ 2
        + PE.eval BD.xBaseG g2172 * (√(BGL.Nsq B ρ t 2) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2188 * (√(BGL.Nsq B ρ t 2) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g1975 * √(BGL.Nsq B ρ t 3) ^ 2
        + PE.eval BD.xBaseG g2210 * (√(BGL.Xsq B ρ t) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2190 * √(BGL.Nsq B ρ t 3) ^ 2
        + PE.eval BD.xBaseG g2212 * (1 / 2 * √(BGL.Xsq B ρ t) * (BW.kapT * √(BGL.Nsq B ρ t 3) + √(BGL.Nsq B ρ t 4)) + 1 / 3 * (BGL.Sin B ρ t + BGL.Sout B ρ t))
        + PE.eval BD.xBaseG g2218 * (1 / 2 * √(BGL.Xsq B ρ t) * (BW.kapT * √(BGL.Nsq B ρ t 3) + √(BGL.Nsq B ρ t 4)) + 1 / 3 * (BGL.Sin B ρ t + BGL.Sout B ρ t))
        + PE.eval BD.xBaseG g2189 * (√(BGL.Xsq B ρ t) * √(BGL.Nsq B ρ t 3))
        + PE.eval BD.xBaseG g2067 * (√(BGL.Nsq B ρ t 3) * √(BGL.Nsq B ρ t 4))
        + PE.eval BD.xBaseG g2236 * (√(BGL.Nsq B ρ t 0) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2279 * (√(BGL.Nsq B ρ t 1) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2329 * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g2166 * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g2196 * √(BGL.Nsq B ρ t 2) ^ 2
        + PE.eval BD.xBaseG g2215 * (√(BGL.Xsq B ρ t) * √(BGL.Nsq B ρ t 2))
        + PE.eval BD.xBaseG g2197 * (√(BGL.Nsq B ρ t 2) * √(BGL.Nsq B ρ t 3)) := by
  rw [show (fun s => BW.xi B.lam1 (B.lam t) ρ s *
      BA.rhsB_2 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
      = fun s => BW.xi B.lam1 (B.lam t) ρ s *
        (-(2 * (160000 / 167281 : ℝ)) * (zU B 4 t s * zU B 4 t s)
          + PE.eval BD.xBaseG g2248 * (|zU B 0 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2268 * (|zU B 1 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2315 * (|zU B 2 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2350 * (|zU B 3 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2172 * (|zU B 2 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2188 * (|zU B 2 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g1975 * (|zU B 3 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2210 * (|zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2218 * (|zU B 2 t s| * |zU B 3 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2190 * (|zU B 3 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2212 * (|zU B 2 t s| * |zU B 3 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2189 * (|zU B 2 t s| * |zU B 2 t s| * |zU B 3 t s|)
          + PE.eval BD.xBaseG g2067 * (|zU B 3 t s| * |zU B 4 t s|)
          + PE.eval BD.xBaseG g2236 * (|zU B 0 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2279 * (|zU B 1 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2329 * (|zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2166 * (|zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2196 * (|zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2215 * (|zU B 2 t s| * |zU B 2 t s| * |zU B 2 t s|)
          + PE.eval BD.xBaseG g2197 * (|zU B 2 t s| * |zU B 3 t s|)) by
    funext s
    simp only [BA.rhsB_2, BD.cB_2_0_eq, BD.cB_2_1_eq, BD.cB_2_2_eq, BD.cB_2_3_eq, BD.cB_2_4_eq,
      BD.cB_2_5_eq, BD.cB_2_6_eq, BD.cB_2_7_eq, BD.cB_2_8_eq, BD.cB_2_9_eq, BD.cB_2_10_eq,
      BD.cB_2_11_eq, BD.cB_2_12_eq, BD.cB_2_13_eq, BD.cB_2_14_eq, BD.cB_2_15_eq, BD.cB_2_16_eq,
      BD.cB_2_17_eq, BD.cB_2_18_eq, BD.cB_2_19_eq]]
  have i0 := ii_xi_top H (-(2 * (160000 / 167281 : ℝ))) (k := 4) (by norm_num)
  have i1 := ii_xi_pair H (PE.eval BD.xBaseG g2248) (a := 0) (b := 3) (by norm_num) (by norm_num)
  have i2 := ii_xi_pair H (PE.eval BD.xBaseG g2268) (a := 1) (b := 3) (by norm_num) (by norm_num)
  have i3 := ii_xi_pair H (PE.eval BD.xBaseG g2315) (a := 2) (b := 3) (by norm_num) (by norm_num)
  have i4 := ii_xi_pair H (PE.eval BD.xBaseG g2350) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have i5 := ii_xi_pair H (PE.eval BD.xBaseG g2172) (a := 2) (b := 3) (by norm_num) (by norm_num)
  have i6 := ii_xi_pair H (PE.eval BD.xBaseG g2188) (a := 2) (b := 3) (by norm_num) (by norm_num)
  have i7 := ii_xi_pair H (PE.eval BD.xBaseG g1975) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have i8 := ii_xi_l4 H (PE.eval BD.xBaseG g2210) (r := 3) (by norm_num)
  have i9 := ii_xi_s33 H (PE.eval BD.xBaseG g2218)
  have i10 := ii_xi_pair H (PE.eval BD.xBaseG g2190) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have i11 := ii_xi_s33 H (PE.eval BD.xBaseG g2212)
  have i12 := ii_xi_l4 H (PE.eval BD.xBaseG g2189) (r := 3) (by norm_num)
  have i13 := ii_xi_pair H (PE.eval BD.xBaseG g2067) (a := 3) (b := 4) (by norm_num) (by norm_num)
  have i14 := ii_xi_pair H (PE.eval BD.xBaseG g2236) (a := 0) (b := 2) (by norm_num) (by norm_num)
  have i15 := ii_xi_pair H (PE.eval BD.xBaseG g2279) (a := 1) (b := 2) (by norm_num) (by norm_num)
  have i16 := ii_xi_pair H (PE.eval BD.xBaseG g2329) (a := 2) (b := 2) (by norm_num) (by norm_num)
  have i17 := ii_xi_pair H (PE.eval BD.xBaseG g2166) (a := 2) (b := 2) (by norm_num) (by norm_num)
  have i18 := ii_xi_pair H (PE.eval BD.xBaseG g2196) (a := 2) (b := 2) (by norm_num) (by norm_num)
  have i19 := ii_xi_l4 H (PE.eval BD.xBaseG g2215) (r := 2) (by norm_num)
  have i20 := ii_xi_pair H (PE.eval BD.xBaseG g2197) (a := 2) (b := 3) (by norm_num) (by norm_num)
  have s0 : (∫ s in Real.log 28..supTop B t,
      BW.xi B.lam1 (B.lam t) ρ s * (-(2 * (160000 / 167281 : ℝ)) * (zU B 4 t s * zU B 4 t s)))
      ≤ -(2 * (160000 / 167281 : ℝ)) * √(BGL.Nsq B ρ t 4) ^ 2 :=
    (int_xi_top_eq H _ 4).le
  have h1 := int_step i0 i1 s0 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2248) (a := 0) (b := 3) (by norm_num) (by norm_num))
  have h2 := int_step (ii_step i0 i1) i2 h1 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2268) (a := 1) (b := 3) (by norm_num) (by norm_num))
  have h3 := int_step (ii_step (ii_step i0 i1) i2) i3 h2 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2315) (a := 2) (b := 3) (by norm_num) (by norm_num))
  have h4 := int_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4 h3 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2350) (a := 3) (by norm_num))
  have h5 := int_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5 h4 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2172) (a := 2) (b := 3) (by norm_num) (by norm_num))
  have h6 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6 h5 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2188) (a := 2) (b := 3) (by norm_num) (by norm_num))
  have h7 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7 h6 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g1975) (a := 3) (by norm_num))
  have h8 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8 h7 (int_xi_l4_le H (BD.eval_xBaseG_nonneg hQ g2210) (r := 3) (by norm_num))
  have h9 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9 h8 (int_xi_s33_le H hQ (BD.eval_xBaseG_nonneg hQ g2218))
  have h10 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10 h9 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2190) (a := 3) (by norm_num))
  have h11 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11 h10 (int_xi_s33_le H hQ (BD.eval_xBaseG_nonneg hQ g2212))
  have h12 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12 h11 (int_xi_l4_le H (BD.eval_xBaseG_nonneg hQ g2189) (r := 3) (by norm_num))
  have h13 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13 h12 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2067) (a := 3) (b := 4) (by norm_num) (by norm_num))
  have h14 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14 h13 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2236) (a := 0) (b := 2) (by norm_num) (by norm_num))
  have h15 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14) i15 h14 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2279) (a := 1) (b := 2) (by norm_num) (by norm_num))
  have h16 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14) i15) i16 h15 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2329) (a := 2) (by norm_num))
  have h17 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14) i15) i16) i17 h16 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2166) (a := 2) (by norm_num))
  have h18 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14) i15) i16) i17) i18 h17 (int_xi_pair_sq_le H (BD.eval_xBaseG_nonneg hQ g2196) (a := 2) (by norm_num))
  have h19 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14) i15) i16) i17) i18) i19 h18 (int_xi_l4_le H (BD.eval_xBaseG_nonneg hQ g2215) (r := 2) (by norm_num))
  have h20 := int_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step (ii_step i0 i1) i2) i3) i4) i5) i6) i7) i8) i9) i10) i11) i12) i13) i14) i15) i16) i17) i18) i19) i20 h19 (int_xi_pair_le H (BD.eval_xBaseG_nonneg hQ g2197) (a := 2) (b := 3) (by norm_num) (by norm_num))
  exact h20.trans (le_of_eq (by ring))

private theorem qGen_XBase_integrable {B : BSData} {σ ρ t : ℝ} (hpos : lamPos_input B σ) (hF : frame_input B σ)
    (hab : modAB_input B σ) (hsm : smooth_input B σ) (ht : t ∈ Icc B.τ₁ σ) (j : ℕ) :
    IntervalIntegrable
      (fun s => czSum j (epsU s) (fun m => XBase B ρ t m s) (fun i r => aJ B t i r s) (fun k => zU B k t s))
      volume (Real.log 28) (supTop B t) := by
  have h1 := PUE.lam1_pos hpos ht
  have hl := hpos t ht
  have hle := lam_le_lam1 hF hpos hab ht
  have hlT := PUE.log28_le_supTop hpos hF hab ht
  have hO : IsOpen (PUE.IU B t) := isOpen_Ioo
  have hsub : Icc (Real.log 28) (supTop B t) ⊆ PUE.IU B t := fun s hs => supp_mem_Ioo hpos ht hs.1 hs.2
  have ce : ContinuousOn epsU (Icc (Real.log 28) (supTop B t)) := PUE.contDiff_epsU.continuous.continuousOn
  have ca : ∀ i r, ContinuousOn (fun s => aJ B t i r s) (Icc (Real.log 28) (supTop B t)) := fun i r =>
    (PUE.continuousOn_iteratedDeriv_open hO (PUE.AU_contDiffOn' hpos hsm ht i) r).mono hsub
  have cz : ∀ k, ContinuousOn (fun s => zU B k t s) (Icc (Real.log 28) (supTop B t)) := fun k =>
    (PUE.continuousOn_iteratedDeriv_open hO (PUE.vsl_contDiffOn hpos hsm ht) k).mono hsub
  exact PUE.czSum_intervalIntegrable hlT j ce ca cz fun m _ => PUE.XBase_integrableOn m _ _

private theorem rhsB_continuousOn (H : BGL.GlobHyp B ρ t) (j : ℕ) :
    ContinuousOn (fun s => BW.xi B.lam1 (B.lam t) ρ s *
        (match j with
        | 0 => BA.rhsB_0 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s)
        | 1 => BA.rhsB_1 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s)
        | _ => BA.rhsB_2 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s)))
      (Icc (Real.log 28) (supTop B t)) := by
  have z0 := BGL.g_cz H (k := 0) (by norm_num)
  have z1 := BGL.g_cz H (k := 1) (by norm_num)
  have z2 := BGL.g_cz H (k := 2) (by norm_num)
  have z3 := BGL.g_cz H (k := 3) (by norm_num)
  have z4 := BGL.g_cz H (k := 4) (by norm_num)
  have hxi : ContinuousOn (fun s => BW.xi B.lam1 (B.lam t) ρ s) (Icc (Real.log 28) (supTop B t)) :=
    BW.continuous_xi.continuousOn
  rcases j with _ | _ | j
  · refine hxi.mul ?_; simp only [BA.rhsB_0]; fun_prop
  · refine hxi.mul ?_; simp only [BA.rhsB_1]; fun_prop
  · refine hxi.mul ?_; simp only [BA.rhsB_2]; fun_prop

end Integrals

/-! ### Per-time Step-1 bound and `BaseCore` / `BaseSpec` from inputs -/

section Core

/-- Per-time Step-1 base core bound (`qB_j ≤ Σ_{k≤j} Ĝ_jk dCoup_k + rIn_j + rOut_j`) at one time `t` (`j < 3`). -/
theorem qB_le_core_pt {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ cθ t : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hQ : QLink QHair) (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (P : PUConsts) (hfw0 : 0 ≤ P.footw 0) (hfw1 : lit_footw_1 ≤ P.footw 1) (hfw2 : lit_footw_2 ≤ P.footw 2)
    (ht : t ∈ Icc B.τ₁ σ) (hρ : 56 * B.lam t ≤ ρ) {j : ℕ} (hj : j < 3) :
    (puTerms P B ρ cθ).qB j t ≤
      coreSum (fun k => GhL j k) B ρ j t + (puTerms P B ρ cθ).rIn j t + (puTerms P B ρ cθ).rOut j t := by
  have hIn' := hIn
  obtain ⟨-, -, -, -, hpos, hF, hab, -, hsm, -⟩ := hIn'
  have H := globHyp_of_inputs hBS hIn hQ hBh ht hρ
  have hpt : ∀ s ∈ Icc (Real.log 28) (supTop B t), BA.BasePtHyp B ρ t s :=
    fun s hs => basePtHyp_of_inputs hBS hIn hBh ht hρ hs
  have hII := qGen_XBase_integrable (ρ := ρ) hpos hF hab hsm ht j
  set N : ℕ → ℝ := fun k => √(BGL.Nsq B ρ t k) with hNdef
  have hN : ∀ k, 0 ≤ N k := fun k => Real.sqrt_nonneg _
  have hNsq : ∀ k, N k ^ 2 = dCoup B ρ k t := fun k => by
    rw [hNdef, Real.sq_sqrt (Nsq_nonneg' H k), BGL.dCoup_eq_Nsq H k]
  have hd : ∀ k, 0 ≤ dCoup B ρ k t := fun k => by
    rw [BGL.dCoup_eq_Nsq H k]; exact Nsq_nonneg' H k
  have hFin : 0 ≤ dRamp B ρ 2 t := dRamp_nonneg' 2
  have hFout : 0 ≤ BGL.Fout B ρ t := Fout_nonneg' H
  have hSin : 0 ≤ BGL.Sin B ρ t := Sin_nonneg'
  have hSout : 0 ≤ BGL.Sout B ρ t := Sout_nonneg' H
  have hRin : ∀ k, 0 ≤ BGL.Rin B ρ t k := fun k => Rin_nonneg' k
  have hRout : ∀ k, 0 ≤ BGL.Rout B ρ t k := fun k => Rout_nonneg' H k
  interval_cases j
  · have hRII : IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s *
        BA.rhsB_0 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
        volume (Real.log 28) (supTop B t) :=
      (rhsB_continuousOn H 0).intervalIntegrable_of_Icc (BGL.g_ab H)
    have hq0 : (puTerms P B ρ cθ).qB 0 t ≤
        ∫ s in Real.log 28..supTop B t,
          BW.xi B.lam1 (B.lam t) ρ s * BA.rhsB_0 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s) := by
      refine intervalIntegral.integral_mono_on (BGL.g_ab H) hII hRII fun s hs => ?_
      rw [BW.xi_eq_XBase]
      exact BA.basePt_0 hQ (hpt s hs)
    have hq0' := hq0.trans (int_rhsB_0_le H hQ)
    have hI0 := BGL.glob_interp H hQ (k := 0) (by norm_num)
    have hsq0 : N 1 ^ 2 ≤ N 0 * N 2 + BW.kap2T / 2 * N 0 ^ 2 + BGL.Rin B ρ t 0 + BGL.Rout B ρ t 0 := by
      simpa only [hNdef, Real.sq_sqrt (Nsq_nonneg' H _)] using hI0
    have hsc := BS.baseScal_0 hQ hq0' hsq0
    have hG0 := mul_le_mul_of_nonneg_right (BD.Ghat_00_true_le_lit hQ) (hd 0)
    have hY0 := mul_le_mul_of_nonneg_right (BD.Ynext_0_true_le_lit hQ) (add_nonneg (hRin 0) (hRout 0))
    have hfw0' : 0 ≤ P.footw 0 * dRamp B ρ 2 t := mul_nonneg hfw0 hFin
    simp only [coreSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, puTerms, rInPU, rOutPU,
      YnL, footwOutL, GhL]
    dsimp only [puTerms] at hsc
    rw [hNsq 0] at hsc
    change qGen B 0 t (XBase B ρ t) ≤ PE.eval BD.xBaseG E_Ghat_00 * dCoup B ρ 0 t
        + PE.eval BD.xBaseG E_Ynext_0 * (BGL.Rin B ρ t 0 + BGL.Rout B ρ t 0) at hsc
    change qGen B 0 t (XBase B ρ t) ≤ lit_Ghat_00 * dCoup B ρ 0 t
        + (lit_Ynext_0 * BGL.Rin B ρ t 0 + P.footw 0 * dRamp B ρ 2 t + 0)
        + (lit_Ynext_0 * BGL.Rout B ρ t 0 + 0 * BGL.Fout B ρ t + 0)
    linarith
  · have hRII : IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s *
        BA.rhsB_1 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
        volume (Real.log 28) (supTop B t) :=
      (rhsB_continuousOn H 1).intervalIntegrable_of_Icc (BGL.g_ab H)
    have hq1 : (puTerms P B ρ cθ).qB 1 t ≤
        ∫ s in Real.log 28..supTop B t,
          BW.xi B.lam1 (B.lam t) ρ s * BA.rhsB_1 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s) := by
      refine intervalIntegral.integral_mono_on (BGL.g_ab H) hII hRII fun s hs => ?_
      rw [BW.xi_eq_XBase]
      exact BA.basePt_1 hQ (hpt s hs)
    have hq1' := hq1.trans (int_rhsB_1_le H hQ)
    have hL4 := BGL.glob_l4 H hQ
    have hI1 := BGL.glob_interp H hQ (k := 1) (by norm_num)
    have hL4' : √(BGL.Xsq B ρ t) ≤ (267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2)
        + √((2 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) ^ 2 * dRamp B ρ 2 t
            + (2 * (52 / 100 : ℝ) * chipO) ^ 2 * BGL.Fout B ρ t) := by
      refine hL4.trans (le_of_eq ?_)
      simp only [hNdef, BW.etapT]; ring
    have hsq1 : N 2 ^ 2 ≤ N 1 * N 3 + BW.kap2T / 2 * N 1 ^ 2 + BGL.Rin B ρ t 1 + BGL.Rout B ρ t 1 := by
      simpa only [hNdef, Real.sq_sqrt (Nsq_nonneg' H _)] using hI1
    have hsc := BS.baseScal_1 hQ hN hFin hFout hq1' hL4' hsq1
    have hG0 := mul_le_mul_of_nonneg_right (BD.Ghat_10_true_le_lit hQ) (hd 0)
    have hG1 := mul_le_mul_of_nonneg_right (BD.Ghat_11_true_le_lit hQ) (hd 1)
    have hY1 := mul_le_mul_of_nonneg_right (BD.Ynext_1_true_le_lit hQ) (add_nonneg (hRin 1) (hRout 1))
    have hF1 := mul_le_mul_of_nonneg_right ((BD.footw_1_true_le_lit hQ).trans hfw1) hFin
    simp only [coreSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, puTerms, rInPU, rOutPU,
      YnL, footwOutL, GhL]
    dsimp only [puTerms] at hsc
    rw [hNsq 0, hNsq 1] at hsc
    change qGen B 1 t (XBase B ρ t) ≤ PE.eval BD.xBaseG E_Ghat_10 * dCoup B ρ 0 t + PE.eval BD.xBaseG E_Ghat_11 * dCoup B ρ 1 t
        + PE.eval BD.xBaseG E_Ynext_1 * (BGL.Rin B ρ t 1 + BGL.Rout B ρ t 1)
        + (PE.eval BD.xBaseG E_footw_1 * dRamp B ρ 2 t + footwOut1 * BGL.Fout B ρ t) at hsc
    change qGen B 1 t (XBase B ρ t) ≤ lit_Ghat_10 * dCoup B ρ 0 t + lit_Ghat_11 * dCoup B ρ 1 t
        + (lit_Ynext_1 * BGL.Rin B ρ t 1 + P.footw 1 * dRamp B ρ 2 t + 0)
        + (lit_Ynext_1 * BGL.Rout B ρ t 1 + footwOut1 * BGL.Fout B ρ t + 0)
    linarith
  · have hRII : IntervalIntegrable (fun s => BW.xi B.lam1 (B.lam t) ρ s *
        BA.rhsB_2 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s))
        volume (Real.log 28) (supTop B t) :=
      (rhsB_continuousOn H 2).intervalIntegrable_of_Icc (BGL.g_ab H)
    have hq2 : (puTerms P B ρ cθ).qB 2 t ≤
        ∫ s in Real.log 28..supTop B t,
          BW.xi B.lam1 (B.lam t) ρ s * BA.rhsB_2 BA.FaT BA.FbT (BA.GT 1) (BA.GT 2) (BA.GT 3) (fun k => zU B k t s) := by
      refine intervalIntegral.integral_mono_on (BGL.g_ab H) hII hRII fun s hs => ?_
      rw [BW.xi_eq_XBase]
      exact BA.basePt_2 hQ (hpt s hs)
    have hq2' := hq2.trans (int_rhsB_2_le H hQ)
    have hL4 := BGL.glob_l4 H hQ
    have hI2 := BGL.glob_interp H hQ (k := 2) (by norm_num)
    have hL4' : √(BGL.Xsq B ρ t) ≤ (267 / 500 : ℝ) * (3 * N 3 + BW.kapT * N 2)
        + √((2 * (267 / 500 : ℝ) * ((15 / 8 : ℝ) / Real.log 2)) ^ 2 * dRamp B ρ 2 t
            + (2 * (52 / 100 : ℝ) * chipO) ^ 2 * BGL.Fout B ρ t) := by
      refine hL4.trans (le_of_eq ?_)
      simp only [hNdef, BW.etapT]; ring
    have hsq2 : N 3 ^ 2 ≤ N 2 * N 4 + BW.kap2T / 2 * N 2 ^ 2 + BGL.Rin B ρ t 2 + BGL.Rout B ρ t 2 := by
      simpa only [hNdef, Real.sq_sqrt (Nsq_nonneg' H _)] using hI2
    have hsc := BS.baseScal_2 hQ hN hFin hFout hq2' hL4' hsq2
    have hW33 : W33Out ≤ lit_W33 := by
      have hw : W33Out = PE.eval BD.xBaseG E_W33 := by
        rw [show E_W33 = g2219 from rfl,
          show PE.eval BD.xBaseG g2219 = PE.eval BD.xBaseG g2212 + PE.eval BD.xBaseG g2218 by
            simp only [g2219, PE.eval],
          ← BD.cB_2_10_eq, ← BD.cB_2_8_eq, add_comm]
        exact (BA.w33_items _ _ _).symm
      rw [hw]
      exact BD.W33_true_le_lit hQ
    have hG0 := mul_le_mul_of_nonneg_right (BD.Ghat_20_true_le_lit hQ) (hd 0)
    have hG1 := mul_le_mul_of_nonneg_right (BD.Ghat_21_true_le_lit hQ) (hd 1)
    have hG2 := mul_le_mul_of_nonneg_right (BD.Ghat_22_true_le_lit hQ) (hd 2)
    have hY2 := mul_le_mul_of_nonneg_right (BD.Ynext_2_true_le_lit hQ) (add_nonneg (hRin 2) (hRout 2))
    have hF2 := mul_le_mul_of_nonneg_right ((BD.footw_2_true_le_lit hQ).trans hfw2) hFin
    have hS33 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW33 (by norm_num : (0 : ℝ) ≤ 3)) hSin
    simp only [coreSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, puTerms, rInPU, rOutPU,
      YnL, footwOutL, GhL]
    dsimp only [puTerms] at hsc
    rw [hNsq 0, hNsq 1, hNsq 2] at hsc
    change qGen B 2 t (XBase B ρ t) ≤ PE.eval BD.xBaseG E_Ghat_20 * dCoup B ρ 0 t + PE.eval BD.xBaseG E_Ghat_21 * dCoup B ρ 1 t
        + PE.eval BD.xBaseG E_Ghat_22 * dCoup B ρ 2 t
        + PE.eval BD.xBaseG E_Ynext_2 * (BGL.Rin B ρ t 2 + BGL.Rout B ρ t 2)
        + (PE.eval BD.xBaseG E_footw_2 * dRamp B ρ 2 t + footwOut2 * BGL.Fout B ρ t)
        + W33Out / 3 * (BGL.Sin B ρ t + BGL.Sout B ρ t) at hsc
    change qGen B 2 t (XBase B ρ t) ≤ lit_Ghat_20 * dCoup B ρ 0 t + lit_Ghat_21 * dCoup B ρ 1 t + lit_Ghat_22 * dCoup B ρ 2 t
        + (lit_Ynext_2 * BGL.Rin B ρ t 2 + P.footw 2 * dRamp B ρ 2 t + lit_W33 / 3 * BGL.Sin B ρ t)
        + (lit_Ynext_2 * BGL.Rout B ρ t 2 + footwOut2 * BGL.Fout B ρ t + W33Out / 3 * BGL.Sout B ρ t)
    linarith

/-- **Step 1 `BaseCore` from inputs** at any `P` with `P.footw 0 ≥ 0`, `P.footw 1 ≥ lit_footw_1`, `P.footw 2 ≥ lit_footw_2`. -/
theorem baseCore_of_inputs {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ τρ cθ : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hQ : QLink QHair) (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (P : PUConsts) (hfw0 : 0 ≤ P.footw 0) (hfw1 : lit_footw_1 ≤ P.footw 1) (hfw2 : lit_footw_2 ≤ P.footw 2)
    (hτρ : B.τ₁ ≤ τρ) (hL : ∀ t ∈ Ioo τρ σ, Launched B.lam1 B.lam B.τ₁ t ρ) {j : ℕ} (hj : j < 3) :
    BaseCore B ρ τρ σ (puTerms P B ρ cθ) j (fun k => GhL j k) := by
  intro t ht
  have htI : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans ht.1.le, ht.2.le⟩
  have hIn' := hIn
  obtain ⟨-, -, -, -, hpos, hF, hab, -⟩ := hIn'
  have hanti : AntitoneOn B.lam (Icc B.τ₁ t) :=
    (lam_antitoneOn hF hpos hab).mono (Icc_subset_Icc_right htI.2)
  have hle := lam_le_lam1 hF hpos hab htI
  have hρ := rho_ge56_of_launched (hL t ht) hanti hle
  exact qB_le_core_pt hBS hIn hQ hBh P hfw0 hfw1 hfw2 htI hρ hj

/-- **Step 2 `BaseSpec` from inputs** for any `P` satisfying the foot-weight lower bounds. -/
theorem baseSpec_of_inputs_P {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ τρ cθ : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hQ : QLink QHair) (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (P : PUConsts) (hfw0 : 0 ≤ P.footw 0) (hfw1 : lit_footw_1 ≤ P.footw 1) (hfw2 : lit_footw_2 ≤ P.footw 2)
    (hτρ : B.τ₁ ≤ τρ) (hL : ∀ t ∈ Ioo τρ σ, Launched B.lam1 B.lam B.τ₁ t ρ) {j : ℕ} (hj : j < 3) :
    BaseSpec B ρ τρ σ (puTerms P B ρ cθ) j := by
  have hreg : ∀ t ∈ Ioo τρ σ, 0 < B.lam1 ∧ 0 < B.lam t ∧ B.lam t ≤ B.lam1 ∧
      ∀ k ≤ j, ContinuousOn (zU B k t) (Icc (Real.log 28) (supTop B t)) := by
    intro t ht
    have htI : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans ht.1.le, ht.2.le⟩
    obtain ⟨h1, -, -, -, hpos, hF, hab, -, hsm, -⟩ := hIn
    have hl := hpos t htI
    have hle := lam_le_lam1 hF hpos hab htI
    refine ⟨h1, hl, hle, fun k _ => ?_⟩
    exact (PUE.continuousOn_zU hpos hsm k htI).mono fun s hs => supp_mem_Ioo hpos htI hs.1 hs.2
  exact baseSpec_of_core hj hreg (fun _ _ => le_rfl)
    (baseCore_of_inputs hBS hIn hQ hBh P hfw0 hfw1 hfw2 hτρ hL hj)

/-- **Step 2 `BaseSpec` from inputs** at the literal constants `puLit` (`j < 3`). -/
theorem baseSpec_of_inputs {S : Shrinker} {Ds : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {σ ρ τρ cθ : ℝ} (hBS : Step3.BS S Ds γ θ₀ B K σ) (hIn : UInputs B K σ)
    (hQ : QLink QHair) (hBh : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hτρ : B.τ₁ ≤ τρ) (hL : ∀ t ∈ Ioo τρ σ, Launched B.lam1 B.lam B.τ₁ t ρ) {j : ℕ} (hj : j < 3) :
    BaseSpec B ρ τρ σ (puTerms puLit B ρ cθ) j :=
  baseSpec_of_inputs_P hBS hIn hQ hBh puLit (by simp [puLit]) (by simp [puLit]) (by simp [puLit]) hτρ hL hj

end Core

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.baseCore_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseCore_of_inputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.baseSpec_of_inputs_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseSpec_of_inputs_P
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.baseSpec_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseSpec_of_inputs

end CWFlow.Hairclip.Step3.LemmaU.PU
