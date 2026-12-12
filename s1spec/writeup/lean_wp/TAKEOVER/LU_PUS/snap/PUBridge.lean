import CWFlow.Hairclip.LemmaU.PUTerms
import CWFlow.Hairclip.LemmaU.PUAssembly
import CWFlow.Hairclip.LemmaU.ForcingNorm
import CWFlow.Hairclip.LemmaU.LaunchHair

/-!
# Lemma U, PU-S fix round F-3, N-3, N-4: bridges to M2/M3/M10 and to U12

Records `TAKEOVER/LU_PUS/` (review `R_PUS/REVIEW_PUS.md` F-3, N-3, N-4). New file.

* **Forcing (F-3).** `phiPU B ρ j t = phiForc ā c′_j (9/100) D28φ28 ∫We^{−2σ} e^{0.6} (λ(t)/ρ)` (M3's explicit forcing
  norm, at the `puLit` constants). `forcPairSpec_of` gives `ForcPairSpec` for `puTerms` (from `forc_pair_le` +
  `forc_wl2_le`, `b = supTop`, `U_m = 9/100` by `U1s_abs_le`). `forcSpec_of` gives `ForcSpec` from `forc_time_le` at
  `t₀ = τρ`, `PhiForc_eq_PhiOf` (identical terms) and any `PhiOf puLit (ρ/λ(τρ)) j ≤ Φ_j` (e.g. by `PhiOf_anti` from the
  cell's left end). `phiPU_cont`, `phiPU_nonneg` discharge `UReg.phi_cont/phi_nonneg`.
* **Box (F-3).** M10's `uBox` premise from `HairKEq` (`uBoxBh_of_hairKEq`).
* **Launch (N-3).** `launch_of_canonO`: `launch_statement NumUCanonO B K` for every `K` with `HairKEq K` (U12's
  `launch_holds` at `QHair`, through `NumUCanonO → NumUHair QHair ∧ LaunchLink QHair`).
* **N-4.** `hasDerivAt_etaSqExp`: `s ↦ η(e^s)²` is differentiable everywhere (`dInfl`'s `deriv` is the classical one).
-/

open Set Real MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### Forcing -/

/-- M3's forcing norm at the literal constants: `φ_j(t) = phiForc(λ(t)/ρ)`. -/
def phiPU (B : BSData) (ρ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  phiForc SA.abar (puLit.cprime j) UmaxU D28pL puLit.intW puLit.exp06 (B.lam t / ρ)

/-- `PhiForc` (M3, `replay_v2.py:95–98`) is `PhiOf` (PU-S). -/
theorem PhiForc_eq_PhiOf (P : PUConsts) (yc : ℝ) (j : ℕ) :
    PhiForc (P.cprime j) UmaxU D28pL P.intW P.exp06 yc = PhiOf P yc j := by
  unfold PhiForc PhiOf cminU; rfl

theorem puLit_cprime_nonneg {j : ℕ} (hj : j < 3) : 0 ≤ puLit.cprime j := by
  interval_cases j <;> norm_num [puLit, QHair]

theorem puLit_intW_nonneg : 0 ≤ puLit.intW := by norm_num [puLit, QHair]
theorem puLit_exp06_nonneg : 0 ≤ puLit.exp06 := by norm_num [puLit, QHair]

/-- `Φ_j(y_c)` is antitone in `y_c > 0` (the cell's left end bounds every centre of the cell). -/
theorem PhiOf_anti (P : PUConsts) (j : ℕ) (hc : 0 ≤ P.cprime j) (hI : 0 ≤ P.intW) (hE : 0 ≤ P.exp06)
    {a yc : ℝ} (ha : 0 < a) (h : a ≤ yc) : PhiOf P yc j ≤ PhiOf P a j := by
  unfold PhiOf
  have hcm : 0 < cminU := cminU_pos
  have hyc : 0 < yc := ha.trans_le h
  apply div_le_div_of_nonneg_right _ hcm.le
  have hA : 0 ≤ SA.abar * pExp * UmaxU := by norm_num [SA.abar, pExp, UmaxU]
  have hC : 0 ≤ P.cprime j * UmaxU * P.exp06 * √D28pL / (4 * 28 ^ 4) := by
    unfold UmaxU; positivity
  have h1 : SA.abar * pExp * UmaxU / yc ≤ SA.abar * pExp * UmaxU / a := div_le_div_of_nonneg_left hA ha h
  have h2 : (28 / yc) ^ 2 ≤ (28 / a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) ha h) 2
  gcongr

section forcing

variable {B : BSData} {σ : ℝ}

theorem phiPU_cont (hF : frame_input B σ) (ρ : ℝ) (j : ℕ) {τρ : ℝ} (hτρ : B.τ₁ ≤ τρ) :
    ContinuousOn (phiPU B ρ j) (Icc τρ σ) := by
  have hc := (lam_continuousOn hF).mono (Icc_subset_Icc hτρ le_rfl)
  unfold phiPU phiForc
  exact (continuousOn_const.mul (hc.div_const ρ)).add (continuousOn_const.mul ((hc.div_const ρ).pow 2))

theorem phiPU_nonneg (hpos : lamPos_input B σ) {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ} (hj : j < 3) {τρ t : ℝ}
    (hτρ : B.τ₁ ≤ τρ) (ht : t ∈ Icc τρ σ) : 0 ≤ phiPU B ρ j t := by
  have hl := hpos t ⟨hτρ.trans ht.1, ht.2⟩
  have hc := puLit_cprime_nonneg hj
  have hI := puLit_intW_nonneg
  have hE := puLit_exp06_nonneg
  unfold phiPU phiForc UmaxU
  have : (0 : ℝ) ≤ SA.abar := by norm_num [SA.abar]
  have : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  positivity

/-- **`ForcSpec` from M3** (`forc_time_le` at `t₀ = τρ`). -/
theorem forcSpec_of (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    {U : UData} {ρ τρ : ℝ} {Sd : USide} (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ)
    (hSd : ∀ j t, Sd.phi j t = phiPU B ρ j t)
    (hPhi : ∀ j < 3, PhiOf puLit (ρ / B.lam τρ) j ≤ U.c.Phi j) : ForcSpec U τρ σ Sd := by
  intro τ hτ j hj
  have e : (fun t => Sd.phi j t) = fun t => phiPU B ρ j t := funext fun t => hSd j t
  rw [show (∫ t in τρ..τ, Sd.phi j t) = ∫ t in τρ..τ, phiPU B ρ j t by rw [e]]
  have h := forc_time_le hF hpos hab hτρ hτ.1 hτ.2 hρ (puLit_cprime_nonneg hj) (by norm_num [UmaxU])
    (by norm_num [D28pL]) puLit_intW_nonneg puLit_exp06_nonneg (cp := puLit.cprime j) (Um := UmaxU) (DP := D28pL)
  rw [PhiForc_eq_PhiOf] at h
  exact h.trans (hPhi j hj)

/-- **`ForcPairSpec` for `puTerms`** (`forc_pair_le` + `forc_wl2_le`, `b = supTop`, `U_m = 9/100`). -/
theorem forcPairSpec_of (hQ : QLink QHair) (h1 : 0 < B.lam1) (hα : |B.alpha B.τ₁| ≤ alpha1)
    (hpos : lamPos_input B σ) (hF : frame_input B σ) (hab : modAB_input B σ) (hsm : smooth_input B σ)
    {P : PUConsts} {ρ τρ cθ : ℝ} {Sd : USide} (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hcθ : |cθ| ≤ 1)
    (hSd : ∀ j t, Sd.phi j t = phiPU B ρ j t) {j : ℕ} (hj : j < 3) :
    ForcPairSpec B ρ τρ σ Sd (puTerms P B ρ cθ) j := by
  intro t ht
  have tI : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans ht.1.le, ht.2.le⟩
  have hl := hpos t tI
  have hle := lam_le_lam1 hF hpos hab tI
  have h28 : Real.log 28 ≤ supTop B t :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hl]; nlinarith)
  have hcp : PwLe (kCprime j) (Ioc 0 (1 / 10)) (puLit.cprime j) := by
    interval_cases j
    · exact hQ.cprime_0
    · exact hQ.cprime_1
    · exact hQ.cprime_2
  have hw := forc_wl2_le (B := B) (τ := t) (ρ := ρ) (cθ := cθ) (j := j) (b := supTop B t)
    (bb := SA.abar) (Um := UmaxU) (DP := D28pL) (IW := puLit.intW) (E6 := puLit.exp06) (cp := puLit.cprime j)
    h1 hl hρ h28 (hab t tI).2 hcθ hcp (puLit_cprime_nonneg hj)
    (fun s hs => U1s_abs_le h1 hl hα hs.2) (by norm_num [UmaxU]) hQ.D28phi28 hQ.int_W_integrable hQ.int_W_em2s
    hQ.exp_0p6
  set I := ∫ s in Real.log 28..supTop B t,
    PsiU B.lam1 (B.lam t) ρ s * sDer j (B.v t) s * iteratedDeriv j (Rhat B cθ t) s with hIdef
  set E := energyU B.lam1 (B.lam t) ρ (B.v t) j with hEdef
  set w := K6.wl2 (PsiU B.lam1 (B.lam t) ρ) (Real.log 28) (supTop B t) (iteratedDeriv j (Rhat B cθ t))
  have hp : |I| ≤ √E * w := forc_pair_le (ρ := ρ) (cθ := cθ) (j := j) hsm tI h1 hl hle
  show 2 * I ≤ 2 * Sd.phi j t * √E
  rw [hSd]
  have hE0 : 0 ≤ √E := Real.sqrt_nonneg _
  have hm : √E * w ≤ √E * phiPU B ρ j t := mul_le_mul_of_nonneg_left hw hE0
  have hI := le_abs_self I
  nlinarith [hp, hm, hI]

end forcing

/-! ### Box premise (F-3) and launch (N-3) -/

/-- M10's `uBox` premise from `HairKEq`. -/
theorem uBoxBh_of_hairKEq {K : BSConsts} (hK : HairKEq K) : K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787 := by
  rw [hK.2.1 1, hK.2.1 2]; norm_num [Glue.hairK]

/-- **N-3.** `launch_statement NumUCanonO B K` for `HairKEq K` (U12 `launch_holds` at `QHair`). -/
theorem launch_of_canonO (B : BSData) {K : BSConsts} (hK : HairKEq K) : launch_statement NumUCanonO B K :=
  fun h => launch_holds QHair h.1.2.launch B K (fun j hj => by rw [hK.2.1 j]; exact BhU_le_hairK j hj) h.1.1

/-! ### N-4 -/

/-- `s ↦ η(e^s)²` has the classical derivative `2η·S′((s − ln 28)/ln 2)/ln 2` everywhere (`S ∈ C²`). -/
theorem hasDerivAt_etaSqExp (s : ℝ) :
    HasDerivAt (fun s => etaU (Real.exp s) ^ 2)
      (2 * etaU (Real.exp s) * (LemmaO.sstep1 ((s - Real.log 28) / Real.log 2) * (1 / Real.log 2))) s := by
  have e : (fun s => etaU (Real.exp s) ^ 2) = fun s => LemmaO.sstep ((s - Real.log 28) / Real.log 2) ^ 2 :=
    funext fun s => by rw [WJ.etaU_exp]
  rw [e, WJ.etaU_exp]
  have ha : HasDerivAt (fun s : ℝ => (s - Real.log 28) / Real.log 2) (1 / Real.log 2) s := by
    simpa using ((hasDerivAt_id s).sub_const (Real.log 28)).div_const (Real.log 2)
  have hc := (LemmaO.hasDerivAt_sstep ((s - Real.log 28) / Real.log 2)).comp s ha
  exact (hc.pow 2).congr_deriv
    (by simp only [Function.comp_apply]; first | ring | (norm_num; ring) | norm_num)

/-! ### Axiom checks and prints -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.forcPairSpec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcPairSpec_of
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.forcSpec_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forcSpec_of
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.PhiOf_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhiOf_anti
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.launch_of_canonO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms launch_of_canonO
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.hasDerivAt_etaSqExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hasDerivAt_etaSqExp
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.uBoxBh_of_hairKEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uBoxBh_of_hairKEq

set_option pp.parens true in
#check @forcPairSpec_of
set_option pp.parens true in
#check @forcSpec_of
set_option pp.parens true in
#check @launch_of_canonO
set_option pp.parens true in
#print phiPU

end CWFlow.Hairclip.Step3.LemmaU.PU
