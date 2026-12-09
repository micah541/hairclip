import CWFlow.Hairclip.Flux3.PtHyp
import CWFlow.Hairclip.EI.JoinSplit
import CWFlow.Hairclip.EI.ModCont
import CWFlow.Hairclip.EI.ModBoundsB

/-!
# W1C F5/F6, part 0: pointwise facts on `OR = [57, 60]` from `FluxShellNum` and `FluxPtHyp`

Local (`OR`-only) versions of the `E_I`-join regularity lemmas (`EIJoin.coefC`, `EIJoin.c1j_cAt`,
`EIMod.contOn_EA1x`, …), which there take `NumEIT` on `[10.25, 60]`; here the only inputs are the
`FluxShellNum` table fields on `[57, 60]` and `FluxPtHyp`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS
  CWFlow.Hairclip.Flux2 CWFlow.Hairclip.Toolkit CWFlow.Hairclip.K6.NumK6

/-- `OR` as a set. -/
abbrev IOR : Set ℝ := Icc xOR0 xOR1

theorem hOR : xOR0 ≤ xOR1 := by norm_num [xOR0, xOR1]

theorem IOR_sub_O61 {x : ℝ} (hx : x ∈ IOR) : x ∈ EI.O61 := by
  have h1 : xOR0 ≤ x := hx.1
  have h2 : x ≤ xOR1 := hx.2
  unfold xOR0 at h1; unfold xOR1 at h2
  show x ∈ Ioo (-1 : ℝ) 61
  exact ⟨by linarith, by linarith⟩

theorem IOR_sub_Ow {x : ℝ} (hx : x ∈ IOR) : x ∈ EIMod.Ow := IOR_sub_O61 hx

theorem IOR_sub_IR1 {x : ℝ} (hx : x ∈ IOR) : x ∈ Icc xIR1 xOR1 :=
  ⟨le_trans (by norm_num [xIR1, xOR0]) hx.1, hx.2⟩

theorem IOR_sub_II : IOR ⊆ Icc xIR0 xOR1 := fun x hx =>
  ⟨le_trans (by norm_num [xIR0, xOR0]) hx.1, hx.2⟩

theorem wW_nonneg_OR : ∀ x ∈ IOR, 0 ≤ wW x := fun x _ => (wW_pos x).le

theorem t_kU_lt : FSL.t_kU < 1 := fsl_facts.2.2

/-- `ContinuousOn.add` with the sum as a lambda (keeps `wl2` arguments syntactically as lambdas). -/
theorem cadd {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x + g x) s := hf.add hg

section state

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {FC : Flux2Consts} {α a b : ℝ} {w : ℝ → ℝ}

theorem bF (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    BoxF x α (w x) (deriv w x) :=
  EI.boxF_of_EIBox hP.box (IOR_sub_IR1 hx) le_rfl le_rfl

/-- `|k(u₀ + t)| ≤ kU` for `|t| ≤ |w(x)|`. -/
theorem ku_le (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) {t : ℝ}
    (ht : |t| ≤ |w x|) : |S.k x * (u0 D α x + t)| ≤ FSL.t_kU := by
  have h := hS.t_kU x hx α t 0 (EI.boxF_of_EIBox hP.box (IOR_sub_IR1 hx) ht (by simp))
  unfold atKU u0d at h
  simpa using h

theorem al_ne_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) {t : ℝ}
    (ht : |t| ≤ |w x|) : 1 - S.k x * (u0 D α x + t) ≠ 0 := by
  have h := ku_le hS hP hx ht
  have h1 := (abs_le.1 (h.trans t_kU_lt.le)).2
  have h2 := t_kU_lt
  intro h0
  have : S.k x * (u0 D α x + t) = 1 := by linarith
  rw [this] at h; norm_num at h; linarith

theorem alw_ne (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    1 - S.k x * uOf D α w x ≠ 0 := al_ne_OR hS hP hx le_rfl

theorem al0_ne_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    1 - S.k x * u0 D α x ≠ 0 := by
  have := al_ne_OR hS hP hx (t := 0) (by simp); simpa using this

theorem qc_ne (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ≠ 0 :=
  EI.Qc_ne_of_atKU (U1 := u0j D α x 1 + deriv w x) (hS.t_kU x hx α _ _ (bF hP hx)) t_kU_lt

/-- `c`, `c^a`, `c^b` along the state, bounded by the `[57,60]` tables. -/
theorem coefC_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |cQ (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)| ≤ FSL.t_c ∧
    |cA (S.k x) (S.m x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) (u0j D α x 2)| ≤ FSL.t_c_a ∧
    |cU1 (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)| ≤ FSL.t_c_b := by
  have hQ := qc_ne hS hP hx
  have c1 := hS.t_c x hx α _ _ (bF hP hx)
  have c2 := hS.t_c_a x hx α _ _ (bF hP hx)
  have c3 := hS.t_c_b x hx α _ _ (bF hP hx)
  simp only [atB, atBa, atBb, cC, EI.u0d_eq_u0j] at c1 c2 c3
  rw [EI.dtot_cC hQ] at c2; rw [EI.dU1_cC hQ] at c3
  exact ⟨c1, c2, c3⟩

theorem cAt_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |cAt S D α w x| ≤ FSL.t_c := by
  rw [K6.cAt_eq]; exact (coefC_OR hS hP hx).1

theorem hasDerivAt_cAt_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    HasDerivAt (cAt S D α w) (EIJoin.cS' S D α w x) x :=
  EI.hasDerivAt_cAt hP.reg (IOR_sub_O61 hx) (qc_ne hS hP hx)

theorem deriv_cAt_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    deriv (cAt S D α w) x = EIJoin.cS' S D α w x := (hasDerivAt_cAt_OR hS hP hx).deriv

theorem cS'_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |EIJoin.cS' S D α w x| ≤ c1F := by
  obtain ⟨-, h2, h3⟩ := coefC_OR hS hP hx
  have hb := (hP.be x hx).2
  unfold EIJoin.cS' c1F
  calc _ ≤ |cA (S.k x) (S.m x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) (u0j D α x 2)|
        + |cU1 (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)| * |iteratedDeriv 2 w x| := by
          rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ FSL.t_c_a + FSL.t_c_b * s1F :=
        add_le_add h2 (mul_le_mul h3 hb (abs_nonneg _) ((abs_nonneg _).trans h3))

theorem cont_cAt_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ContinuousOn (cAt S D α w) IOR ∧ ContinuousOn (EIJoin.cS' S D α w) IOR := by
  have hr := hP.reg
  have hQ : ∀ x ∈ IOR, Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ≠ 0 :=
    fun x hx => qc_ne hS hP hx
  have he : cAt S D α w = fun x => cQ (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) :=
    funext (K6.cAt_eq S D α w)
  have cw0 : ContinuousOn w IOR := by
    simpa using (EIJoin.cont_wd hr 0 (by norm_num)).mono IOR_sub_II
  have cw1 : ContinuousOn (deriv w) IOR := by
    simpa [iteratedDeriv_one] using (EIJoin.cont_wd hr 1 (by norm_num)).mono IOR_sub_II
  have cw2 : ContinuousOn (iteratedDeriv 2 w) IOR := (EIJoin.cont_wd hr 2 (by norm_num)).mono IOR_sub_II
  have cu0 := (K6.continuous_u0j D α 0 (by norm_num)).continuousOn (s := IOR)
  have cu1 := (K6.continuous_u0j D α 1 (by norm_num)).continuousOn (s := IOR)
  have cu2 := (K6.continuous_u0j D α 2 (by norm_num)).continuousOn (s := IOR)
  have ck := (K6.continuous_k S).continuousOn (s := IOR)
  have cm := (K6.continuous_m S).continuousOn (s := IOR)
  have cQc : ContinuousOn (fun x => Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x)) IOR := by
    unfold Qc; fun_prop
  have ci2 : ContinuousOn (fun x => (Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ^ 2)⁻¹) IOR :=
    (cQc.pow 2).inv₀ fun x hx => pow_ne_zero _ (hQ x hx)
  have ci3 : ContinuousOn (fun x => (Qc (S.k x) (u0j D α x 0 + w x) (u0j D α x 1 + deriv w x) ^ 3)⁻¹) IOR :=
    (cQc.pow 3).inv₀ fun x hx => pow_ne_zero _ (hQ x hx)
  refine ⟨?_, ?_⟩
  · rw [he]; unfold cQ; fun_prop
  · unfold EIJoin.cS' cA cK cU0 cU1; fun_prop

/-- `E_A′`, `E_B′` along the state are continuous on `OR`. -/
theorem cont_EAB_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ContinuousOn (EIMod.EA1x S D α w) IOR ∧ ContinuousOn (EIMod.EB1x S D α w) IOR := by
  have hr := hP.reg
  have hal : ∀ x ∈ IOR, 1 - S.k x * (u0 D α x + w x) ≠ 0 := fun x hx => alw_ne hS hP hx
  have hal0 : ∀ x ∈ IOR, 1 - S.k x * u0 D α x ≠ 0 := fun x hx => al0_ne_OR hS hP hx
  have cw := (EIMod.w_contOn hr).mono (fun x hx => IOR_sub_Ow hx)
  have cw1 := (EIMod.w1_contOn hr).mono (fun x hx => IOR_sub_Ow hx)
  have := continuous_k S; have := continuous_m S; have := continuous_p S; have := continuous_q S
  have := EIMod.continuous_cosTh S; have := EIMod.continuous_sinTh S
  have := EIMod.continuous_u0 D α; have := EIMod.continuous_u01 D α; have := EIMod.continuous_u02 D α
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.congr (f := fun x => EIMod.DEAc (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (S.k x)
      (S.m x) (S.p x) (S.q x) (EIMod.U0x D α w x) (EIMod.U1x D α w x) (u0 D α x)) ?_
      (fun x hx => EIMod.DEA_eq (hal x hx) (hal0 x hx))
    unfold EIMod.DEAc EIMod.U0x EIMod.U1x
    fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))
  · refine ContinuousOn.congr (f := fun x => EIMod.DEBc (deriv (u0 D α) x) (iteratedDeriv 2 (u0 D α) x) (S.k x)
      (S.m x) (cosTh S x) (sinTh S x) (EIMod.U0x D α w x) (EIMod.U1x D α w x) (u0 D α x)) ?_
      (fun x hx => EIMod.DEB_eq (hal x hx) (hal0 x hx))
    unfold EIMod.DEBc EIMod.U0x EIMod.U1x
    fun_prop (disch := (intro x hx; apply_rules [pow_ne_zero, mul_ne_zero]))

theorem deriv_EAx_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    deriv (EAx S D α w) x = EIMod.EA1x S D α w x ∧ deriv (EBx S D α w) x = EIMod.EB1x S D α w x :=
  ⟨(EIMod.hasDerivAt_EAx hP.reg (IOR_sub_Ow hx) (alw_ne hS hP hx) (al0_ne_OR hS hP hx)).deriv,
    (EIMod.hasDerivAt_EBx hP.reg (IOR_sub_Ow hx) (alw_ne hS hP hx) (al0_ne_OR hS hP hx)).deriv⟩

/-- `|aE_A′ + bE_B′| ≤ 2·10⁻⁶·EA1` on `OR`. -/
theorem EAB_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |a * deriv (EAx S D α w) x + b * deriv (EBx S D α w) x| ≤ 2 * 1e-6 * FSL.t_EA1 := by
  obtain ⟨e1, e2⟩ := deriv_EAx_OR hS hP hx
  rw [e1, e2]
  have hE := hS.t_EA1 x hx α _ _ (bF hP hx)
  rw [EIMod.atEA1_eq] at hE
  have hd := EIMod.abs_dot_le a b (EIMod.EA1x S D α w x) (EIMod.EB1x S D α w x)
  have hab : √(a ^ 2 + b ^ 2) ≤ 2 * 1e-6 := by
    have ha := hP.ab.1; have hb := hP.ab.2
    have h1 : a ^ 2 ≤ (1e-6) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have h2 : b ^ 2 ≤ (1e-6) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    calc √(a ^ 2 + b ^ 2) ≤ √((2 * 1e-6) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * 1e-6 := Real.sqrt_sq (by norm_num)
  exact hd.trans (mul_le_mul hab hE (Real.sqrt_nonneg _) (by norm_num))

/-- `|aQ_u + bC_u| ≤ mTb`. -/
theorem mT_bound (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) {x : ℝ} (hx : x ∈ IOR) :
    |a * Qu S D α w x + b * Cu S D α w x| ≤ mTb S x := by
  have hku := ku_le hS hP hx (t := w x) le_rfl
  have hk1 := t_kU_lt
  have hk0 : 0 ≤ FSL.t_kU := (abs_nonneg _).trans hku
  set al := 1 - S.k x * uOf D α w x with hal
  have hal' : 1 - FSL.t_kU ≤ |al| := by
    have : |S.k x * uOf D α w x| ≤ FSL.t_kU := by simpa [uOf] using hku
    have h1 := (abs_le.1 this).2
    rw [abs_of_pos (by rw [hal]; linarith)]; rw [hal]; linarith
  have hpos : 0 < 1 - FSL.t_kU := by linarith
  have hc := EIMod.abs_cosTh_le S x
  have ha := hP.ab.1; have hb := hP.ab.2
  unfold Qu Cu mTb
  rw [← hal]
  have e : a * (S.q x / al) + b * (cosTh S x / al) = (a * S.q x + b * cosTh S x) / al := by ring
  rw [e, abs_div]
  have hnum : |a * S.q x + b * cosTh S x| ≤ 1e-6 * (|S.q x| + 1) := by
    calc _ ≤ |a| * |S.q x| + |b| * |cosTh S x| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1e-6 * |S.q x| + 1e-6 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (mul_le_mul hb hc (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  calc |a * S.q x + b * cosTh S x| / |al| ≤ 1e-6 * (|S.q x| + 1) / |al| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg _)
    _ ≤ 1e-6 * (|S.q x| + 1) / (1 - FSL.t_kU) :=
        div_le_div_of_nonneg_left (by positivity) hpos hal'

/-- **`N_low` along the state on `OR`**: continuous, differentiable off `B`, `N_low′` interval integrable
(as `EIJoin.nlow_reg`, from the `[57,60]` tables). -/
theorem nlow_reg_OR (hS : FluxShellNum S D B) (hP : FluxPtHyp S D B FC α a b w) :
    ContinuousOn (NlowAt S D α w) IOR ∧
    (∀ x ∈ Ioo xOR0 xOR1, x ∉ B → HasDerivAt (NlowAt S D α w) (deriv (NlowAt S D α w) x) x) ∧
    IntervalIntegrable (deriv (NlowAt S D α w)) volume xOR0 xOR1 := by
  have hr := hP.reg
  rw [EIJoin.NlowAt_eq_GN]
  have cud : ∀ j ≤ 4, ContinuousOn (iteratedDeriv j (u0 D α)) IOR := fun j hj =>
    (K6.continuous_u0j D α j hj).continuousOn
  have cwd : ∀ j ≤ 4, ContinuousOn (iteratedDeriv j w) IOR := fun j hj =>
    (EIJoin.cont_wd hr j hj).mono IOR_sub_II
  have c1 : ContinuousOn (deriv (u0 D α)) IOR := by simpa [iteratedDeriv_one] using cud 1 (by norm_num)
  have cw0 : ContinuousOn w IOR := by simpa using cwd 0 (by norm_num)
  have cw1 : ContinuousOn (deriv w) IOR := by simpa [iteratedDeriv_one] using cwd 1 (by norm_num)
  have ck := (EIMod.continuous_k S).continuousOn (s := IOR)
  have cm := (EIMod.continuous_m S).continuousOn (s := IOR)
  have cp := (EIMod.continuous_p S).continuousOn (s := IOR)
  have cq := (EIMod.continuous_q S).continuousOn (s := IOR)
  have cu0 : ContinuousOn (u0 D α) IOR := by simpa using cud 0 (by norm_num)
  have u5 : ∃ M, ∀ x ∈ Ioo xOR0 xOR1, x ∉ B → |iteratedDeriv 5 (u0 D α) x| ≤ M := by
    obtain ⟨M, hM⟩ := EIJoin.u0_5_bdd (α := α) hr
    exact ⟨M, fun x hx hB => hM x ⟨lt_of_le_of_lt (by norm_num [xIR0, xOR0]) hx.1, hx.2⟩ hB⟩
  refine EIJoin.comp_reg (EIJoin.fN D S α w) (EIJoin.fN' D S α w) hOR ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [ck, cm, cp, cq, cu0, c1, cud 2 (by norm_num), cud 3 (by norm_num), cud 4 le_rfl, cw0, cw1,
      cwd 2 (by norm_num), cwd 3 (by norm_num)]
  · intro x hx
    exact EIJoin.GN_contDiffAt _ (alw_ne hS hP hx) (al0_ne_OR hS hP hx)
  · intro x hx hB i
    have hxI : x ∈ IOR := Ioo_subset_Icc_self hx
    have hxO := IOR_sub_O61 hxI
    have hxII : x ∈ Icc xIR0 xOR1 := IOR_sub_II hxI
    have d1 : HasDerivAt (deriv (u0 D α)) (iteratedDeriv 2 (u0 D α) x) x := EIMod.u01_hasDerivAt D α x
    fin_cases i
    exacts [GraphOp.Fr.hasDerivAt_k S x, GraphOp.Fr.hasDerivAt_m S x, GraphOp.Fr.hasDerivAt_p S x,
      GraphOp.Fr.hasDerivAt_q S x, EIMod.u0_hasDerivAt D α x, d1, EIJoin.hd_ud x 2 (by norm_num),
      EIJoin.hd_ud x 3 (by norm_num), EIJoin.u0_d4 hr hxII hB, EI.hasDerivAt_w hr hxO, EI.hasDerivAt_w1 hr hxO,
      EI.hasDerivAt_wj hr hxO (j := 2) (by norm_num), EI.hasDerivAt_wj hr hxO (j := 3) (by norm_num)]
  · intro i; fin_cases i
    · exact EIJoin.bdd_of_cont cm
    · exact EIJoin.bdd_of_cont (g := fun y => S.p y / 4) (by fun_prop)
    · exact EIJoin.bdd_of_cont (g := fun y => -(S.k y * S.q y)) (by fun_prop)
    · exact EIJoin.bdd_of_cont (g := fun y => 1 + S.k y * S.p y) (by fun_prop)
    · exact EIJoin.bdd_of_cont c1
    · exact EIJoin.bdd_of_cont (cud 2 (by norm_num))
    · exact EIJoin.bdd_of_cont (cud 3 (by norm_num))
    · exact EIJoin.bdd_of_cont (cud 4 le_rfl)
    · exact u5
    · exact EIJoin.bdd_of_cont cw1
    · exact EIJoin.bdd_of_cont (cwd 2 (by norm_num))
    · exact EIJoin.bdd_of_cont (cwd 3 (by norm_num))
    · exact EIJoin.bdd_of_cont (cwd 4 le_rfl)

end state

/-- info: 'CWFlow.Hairclip.Flux3.mT_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mT_bound
/-- info: 'CWFlow.Hairclip.Flux3.EAB_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EAB_bound
/-- info: 'CWFlow.Hairclip.Flux3.cont_cAt_OR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cont_cAt_OR

end CWFlow.Hairclip.Flux3
