import CWFlow.Hairclip.LemmaU.Spec

/-!
# Lemma U, M5: the frozen profile — Prop. B′ and Lemma dU (`SCOPE_LEMMA_U.md` §2.1 item 2, §4 M5)

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`.

* **Prop. B′** (`LU:73`, "the computation `∂_τU₁ + (¼ − a) y U₁′ = 0`"): `propB'_transport` (the `τ`-derivative of
  `y ↦ U₁(yλ(τ))` at fixed `y`), `y_deriv_U1At` (`y ∂_y U₁ = p U₁`), and `propB'`.
* **Lemma dU** (`LU:77–85`): `δU := U₁(yλ(τ)) − U(α(τ), y) = v_A − v` (`deltaU`, `vA_sub_v`) satisfies
  `|∂_s^k δU| ≤ p^k c_δU y^p` (`lemma_dU`), with
  `c_δU = 1.3056 (β̄ + D_L α₁ + p ā α₁) / (p (¼ − ā))` (`cdU`) and `c_δU ≤ 1.46343e-8` (`cdU_le`, **proved by
  `norm_num`**, no certificate needed; CERT-U `launch.c_dU` gives the same value).

The premises are the Spec inputs `frame_input`, `lamPos_input`, `modAB_input`, `alphaMod_input` (all OPEN, see
`LemmaU/Spec.lean`); they are exactly the hypotheses of Lemma dU (`|α| ≤ α₁`, `|a| ≤ ā`, `α_τ = λ̃α + β`,
`|λ̃ + p/4| ≤ D_L`, `|β| ≤ β̄`). Proof as `LU:84`, without integrals: with `E(t) = (λ(t)/λ₁)^{−p}`,
`g = αE` and `Φ = K E`, `K = M/(p(¼ − ā))`, one has `|g′| ≤ Φ′`, so `|g(τ) − g(τ₁)| ≤ Φ(τ)`.

New definitions: `deltaU`, `MdU`, `cdU` (none existed in the tree; `U1`, `U1At`, `Uprof` of `Defs2Far.lean` are
reused).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip

namespace Step3

namespace LemmaU

/-! ### Definitions -/

/-- **The mismatch** `δU(τ, y) = U₁(yλ(τ)) − U(α(τ), y)` (`LU:70`). -/
def deltaU (B : BSData) (τ y : ℝ) : ℝ := U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y - Uprof (B.alpha τ) y

/-- `δU = v_A − v` (`LU:70`). -/
theorem vA_sub_v (B : BSData) (τ y : ℝ) : B.vA τ y - B.v τ y = deltaU B τ y := by
  simp only [BSData.vA, BSData.v, deltaU]; ring

/-- `M = β̄ + D_L α₁ + p ā α₁` (`LU:80`; `β̄ + D_L α₁` is CERT-U `c_dU.betabar_prime`). -/
def MdU : ℝ := SA.betabar + SA.DL * alpha1 + pExp * SA.abar * alpha1

/-- `c_δU = 1.3056 M / (p (¼ − ā))` (`LU:80`). -/
def cdU : ℝ := cU * MdU / (pExp * (1 / 4 - SA.abar))

/-- `c_δU ≤ 1.46343e-8` (`LU:80`; true value `1.4634274e-8`). -/
theorem cdU_le : cdU ≤ 1.46343e-8 := by
  norm_num [cdU, MdU, cU, pExp, SA.betabar, SA.DL, alpha1, SA.abar]

theorem MdU_nonneg : 0 ≤ MdU := by norm_num [MdU, pExp, SA.betabar, SA.DL, alpha1, SA.abar]

/-! ### Prop. B′ -/

/-- `y ∂_y U₁(yλ) = p U₁(yλ)` (restates `LemmaU.deriv_U1At_eq` of `LemmaU/Closure.lean:89`, not imported). -/
theorem y_deriv_U1At {α₁ lam1 lam y : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hy : 0 < y) :
    y * deriv (U1At α₁ lam1 lam) y = pExp * U1At α₁ lam1 lam y := by
  rw [(hasDerivAt_U1At (α₁ := α₁) h1 hl hy).deriv]
  have hb : 0 < lam * y / lam1 := by positivity
  unfold U1At U1
  rw [Real.rpow_sub_one hb.ne']
  field_simp

/-- **Prop. B′, `τ`-part**: under the frame law, `∂_τ U₁(yλ(τ)) = −(¼ − a) p U₁(yλ(τ))` at fixed `y`. -/
theorem propB'_transport {B : BSData} {τ y : ℝ} (hFL : FrameLaw B τ) (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
    (hy : 0 < y) :
    HasDerivAt (fun t => U1At (B.alpha B.τ₁) B.lam1 (B.lam t) y)
      (-(1 / 4 - B.a τ) * (pExp * U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) y)) τ := by
  have hb : 0 < B.lam τ * y / B.lam1 := by positivity
  have hd := (((hFL.lam_deriv.mul_const y).div_const B.lam1).rpow_const (p := pExp)
    (Or.inl hb.ne')).const_mul (cU * B.alpha B.τ₁)
  unfold U1At U1
  refine hd.congr_deriv ?_
  rw [Real.rpow_sub_one hb.ne']
  field_simp

/-- **Prop. B′** (`LU:73`): `∂_τ U₁ + (¼ − a) y ∂_y U₁ = 0` at `(τ, y)`. -/
theorem propB' {B : BSData} {τ y : ℝ} (hFL : FrameLaw B τ) (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hy : 0 < y) :
    deriv (fun t => U1At (B.alpha B.τ₁) B.lam1 (B.lam t) y) τ +
      (1 / 4 - B.a τ) * (y * deriv (U1At (B.alpha B.τ₁) B.lam1 (B.lam τ)) y) = 0 := by
  rw [(propB'_transport hFL h1 hl hy).deriv, y_deriv_U1At h1 hl hy]
  ring

/-! ### Lemma dU -/

section dU

variable {B : BSData} {σ : ℝ}

/-- `E(t) = (λ(t)/λ₁)^{−p}`, written with `exp`/`log`. -/
def Escale (B : BSData) (t : ℝ) : ℝ := Real.exp (-(pExp * (Real.log (B.lam t) - Real.log B.lam1)))

theorem hasDerivAt_Escale (hF : frame_input B σ) (hpos : lamPos_input B σ) {t : ℝ} (ht : t ∈ Icc B.τ₁ σ) :
    HasDerivAt (Escale B) (Escale B t * (pExp * (1 / 4 - B.a t))) t := by
  have hl := hpos t ht
  have hlog := (hF t ht).lam_deriv.log hl.ne'
  have h : HasDerivAt (fun x => Real.exp (-(pExp * (Real.log (B.lam x) - Real.log B.lam1))))
      (Real.exp (-(pExp * (Real.log (B.lam t) - Real.log B.lam1))) *
        -(pExp * (-(1 / 4 - B.a t) * B.lam t / B.lam t))) t :=
    (((hlog.sub_const (Real.log B.lam1)).const_mul pExp).neg).exp
  have e : -(1 / 4 - B.a t) * B.lam t / B.lam t = -(1 / 4 - B.a t) := by field_simp
  rw [e] at h
  unfold Escale
  convert h using 1
  ring

/-- The drift of `α λ^{−p}`: `|α(τ₁)(λ(τ)/λ₁)^p − α(τ)| ≤ M/(p(¼ − ā))` (`LU:84`). -/
theorem alpha_drift (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) :
    |B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) - B.alpha τ|
      ≤ MdU / (pExp * (1 / 4 - SA.abar)) := by
  obtain ⟨hαs, hαle, lt, hlt, hβ⟩ := hαm
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  have hc : (0 : ℝ) < 1 / 4 - SA.abar := by norm_num [SA.abar]
  set K := MdU / (pExp * (1 / 4 - SA.abar)) with hK
  have hK0 : 0 ≤ K := div_nonneg MdU_nonneg (by positivity)
  have hKM : K * (pExp * (1 / 4 - SA.abar)) = MdU := by rw [hK]; exact div_mul_cancel₀ MdU (mul_pos hp hc).ne'
  have hsub : Icc B.τ₁ τ ⊆ Icc B.τ₁ σ := Icc_subset_Icc_right hτ.2
  have hEc : ContinuousOn (Escale B) (Icc B.τ₁ τ) := fun t ht =>
    (hasDerivAt_Escale hF hpos (hsub ht)).continuousAt.continuousWithinAt
  have hαc : ContinuousOn B.alpha (Icc B.τ₁ τ) := hαs.continuousOn.mono hsub
  -- derivatives at interior points
  have hder : ∀ t ∈ Ioo B.τ₁ τ, HasDerivAt B.alpha (deriv B.alpha t) t ∧
      HasDerivAt (Escale B) (Escale B t * (pExp * (1 / 4 - B.a t))) t ∧
      |deriv B.alpha t + pExp * (1 / 4 - B.a t) * B.alpha t| ≤ MdU ∧
      MdU ≤ K * (pExp * (1 / 4 - B.a t)) ∧ 0 < Escale B t := by
    intro t ht
    have htσ : t ∈ Ioo B.τ₁ σ := ⟨ht.1, ht.2.trans_le hτ.2⟩
    have htI := Ioo_subset_Icc_self htσ
    have hda : DifferentiableAt ℝ B.alpha t :=
      (hαs.contDiffAt (Icc_mem_nhds htσ.1 htσ.2)).differentiableAt (by simp)
    refine ⟨hda.hasDerivAt, hasDerivAt_Escale hF hpos htI, ?_, ?_, Real.exp_pos _⟩
    · have e : deriv B.alpha t + pExp * (1 / 4 - B.a t) * B.alpha t =
          (deriv B.alpha t - lt * B.alpha t) + (lt + pExp / 4) * B.alpha t - pExp * B.a t * B.alpha t := by
        ring
      have h1 := hβ t htσ
      have h2 : |(lt + pExp / 4) * B.alpha t| ≤ SA.DL * alpha1 := by
        rw [abs_mul]; exact mul_le_mul hlt (hαle t htI) (abs_nonneg _) (by norm_num [SA.DL])
      have h3 : |pExp * B.a t * B.alpha t| ≤ pExp * SA.abar * alpha1 := by
        rw [abs_mul, abs_mul, abs_of_pos hp]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hab t htI).1 hp.le) (hαle t htI) (abs_nonneg _)
          (by norm_num [pExp, SA.abar])
      rw [e, MdU]
      obtain ⟨l1, u1⟩ := abs_le.1 h1
      obtain ⟨l2, u2⟩ := abs_le.1 h2
      obtain ⟨l3, u3⟩ := abs_le.1 h3
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have ha : B.a t ≤ SA.abar := (abs_le.1 (hab t htI).1).2
      rw [← hKM]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hp.le) hK0
  -- `Φ ∓ g` are nondecreasing
  have mono : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      MonotoneOn (fun t => K * Escale B t - ε * (B.alpha t * Escale B t)) (Icc B.τ₁ τ) := by
    intro ε hε
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuousOn_const.mul hEc).sub (continuousOn_const.mul (hαc.mul hEc))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨ha, hE, -, -, -⟩ := hder t ht
      exact ((hE.const_mul K).sub ((ha.mul hE).const_mul ε)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨ha, hE, hD, hMK, hE0⟩ := hder t ht
      have hd : HasDerivAt (fun t => K * Escale B t - ε * (B.alpha t * Escale B t))
          (K * (Escale B t * (pExp * (1 / 4 - B.a t))) -
            ε * (deriv B.alpha t * Escale B t + B.alpha t * (Escale B t * (pExp * (1 / 4 - B.a t))))) t :=
        (hE.const_mul K).sub ((ha.mul hE).const_mul ε)
      rw [hd.deriv]
      have hDε : ε * (deriv B.alpha t + pExp * (1 / 4 - B.a t) * B.alpha t) ≤ MdU := by
        rcases hε with rfl | rfl
        · linarith [(abs_le.1 hD).2]
        · linarith [(abs_le.1 hD).1]
      have : 0 ≤ Escale B t * (K * (pExp * (1 / 4 - B.a t)) -
          ε * (deriv B.alpha t + pExp * (1 / 4 - B.a t) * B.alpha t)) :=
        mul_nonneg hE0.le (by linarith)
      linarith [this]
  have hτ1 : B.τ₁ ∈ Icc B.τ₁ τ := ⟨le_rfl, hτ.1⟩
  have hττ : τ ∈ Icc B.τ₁ τ := ⟨hτ.1, le_rfl⟩
  have hm1 := mono 1 (Or.inl rfl) hτ1 hττ hτ.1
  have hm2 := mono (-1) (Or.inr rfl) hτ1 hττ hτ.1
  have hE1 : Escale B B.τ₁ = 1 := by simp [Escale, BSData.lam, BSData.lam1]
  simp only [hE1] at hm1 hm2
  -- `R E = 1`
  set E := Escale B τ with hEdef
  set R := Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) with hR
  have hRE : R * E = 1 := by
    rw [hR, hEdef, Escale, ← Real.exp_add]; simp
  have hR0 : 0 < R := Real.exp_pos _
  have hg : |B.alpha τ * E - B.alpha B.τ₁| ≤ K * E := abs_le.2 ⟨by linarith, by linarith⟩
  have e : B.alpha B.τ₁ * R - B.alpha τ = -(R * (B.alpha τ * E - B.alpha B.τ₁)) := by
    linear_combination (B.alpha τ) * hRE
  rw [e, abs_neg, abs_mul, abs_of_pos hR0]
  calc R * |B.alpha τ * E - B.alpha B.τ₁| ≤ R * (K * E) := mul_le_mul_of_nonneg_left hg hR0.le
    _ = K := by linear_combination K * hRE

/-- `δU(τ, eˢ) = C_τ e^{ps}`, `C_τ = 1.3056 (α(τ₁)(λ(τ)/λ₁)^p − α(τ))`. -/
theorem deltaU_exp {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (s : ℝ) :
    deltaU B τ (Real.exp s) =
      cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) - B.alpha τ) *
        Real.exp (pExp * s) := by
  unfold deltaU U1At U1 Uprof
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (Real.exp_pos s),
    Real.log_div (by positivity) h1.ne', Real.log_mul hl.ne' (Real.exp_pos s).ne', Real.log_exp]
  have : Real.exp ((Real.log (B.lam τ) + s - Real.log B.lam1) * pExp) =
      Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) * Real.exp (pExp * s) := by
    rw [← Real.exp_add]; ring_nf
  rw [this, show s * pExp = pExp * s by ring]
  ring

theorem iteratedDeriv_const_mul_exp (C p : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s => C * Real.exp (p * s)) = fun s => C * p ^ k * Real.exp (p * s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [((((hasDerivAt_id' s).const_mul p).exp).const_mul (C * p ^ k)).deriv]
    ring

/-- **Lemma dU** (`LU:77–85`): `|∂_s^k δU(τ, y)| ≤ p^k c_δU y^p` for `τ ∈ [τ₁, σ]`, `y > 0`, every `k`. -/
theorem lemma_dU (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    |sDer k (deltaU B τ) (Real.log y)| ≤ pExp ^ k * cdU * y ^ pExp := by
  have h1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hl := hpos τ hτ
  set C := cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) - B.alpha τ)
    with hC
  have hfun : (fun s => deltaU B τ (Real.exp s)) = fun s => C * Real.exp (pExp * s) :=
    funext fun s => deltaU_exp h1 hl s
  have hsd : sDer k (deltaU B τ) (Real.log y) = C * pExp ^ k * y ^ pExp := by
    unfold sDer
    rw [hfun, iteratedDeriv_const_mul_exp, Real.rpow_def_of_pos hy, mul_comm (Real.log y)]
  have hCle : |C| ≤ cdU := by
    rw [hC, abs_mul, abs_of_pos (by norm_num [cU] : (0 : ℝ) < cU), cdU, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (alpha_drift hF hpos hab hαm hτ) (by norm_num [cU])
  have hpk : 0 ≤ pExp ^ k := pow_nonneg (by norm_num [pExp]) k
  have hyp : 0 ≤ y ^ pExp := Real.rpow_nonneg hy.le _
  rw [hsd, abs_mul, abs_mul, abs_of_nonneg hpk, abs_of_nonneg hyp]
  calc |C| * pExp ^ k * y ^ pExp ≤ cdU * pExp ^ k * y ^ pExp := by gcongr
    _ = pExp ^ k * cdU * y ^ pExp := by ring

/-- **Lemma dU, numeric form**: `|∂_s^k δU| ≤ p^k · 1.46343e-8 · y^p`. -/
theorem lemma_dU_num (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) {τ : ℝ} (hτ : τ ∈ Icc B.τ₁ σ) (k : ℕ) {y : ℝ} (hy : 0 < y) :
    |sDer k (deltaU B τ) (Real.log y)| ≤ pExp ^ k * 1.46343e-8 * y ^ pExp := by
  refine (lemma_dU hF hpos hab hαm hτ k hy).trans ?_
  have hpk : 0 ≤ pExp ^ k := pow_nonneg (by norm_num [pExp]) k
  have hyp : 0 ≤ y ^ pExp := Real.rpow_nonneg hy.le _
  gcongr
  exact cdU_le

end dU

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.cdU_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cdU_le

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.propB'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms propB'

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.alpha_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alpha_drift

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.lemma_dU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemma_dU

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.lemma_dU_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemma_dU_num

end LemmaU

end Step3

end CWFlow.Hairclip
