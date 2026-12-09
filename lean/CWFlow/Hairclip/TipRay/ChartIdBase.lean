import CWFlow.Hairclip.TipRay.ChartNum
import CWFlow.Hairclip.TipRay.SDerJets
import CWFlow.Hairclip.TipRay.JetsShrinker
import CWFlow.Hairclip.SAD1.ChartTrue

/-!
# TipRay A6, unit U4 (part 1): the chart witness and the bookkeeping lemmas (`R_A5/DESIGN_A5.md` §3.2)

* `wj`, `cv`, `chartW` : remainder jets, base jet along the curve (high jets zeroed), the chart witness `SA.ChartW`;
* `LowEq v v'` : agreement on the low atoms (`Y, rY, rH, u, k_{≤4}, b₀, b₁`); `EA, EB_i, EQ, dEB22` respect it;
* `cv_lowEq` : `cv σ` and the shrinker chart system `(chartSysOf …).env σ` agree on the low atoms;
* `yp_pos` : `Y′ ≥ ½·0.99 − 0.1 > 0` on `x ∈ [15, 60]` under `ArmRampS` and the (GS) bounds;
* smoothness of `Y`, `Fx` of `chartSysOf` (J-d of the design).

Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Curve CWFlow.Hairclip Step3 Glue CE

/-- Remainder jets of the smooth representative: `w̄ = wOf D α ū` at `x = σ + cs`. -/
def wj (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) (i : ℕ) (σ : ℝ) : ℝ := iteratedDeriv i (wOf D α ub) (σ + cs)

/-- The base jet along the curve (high jets zeroed). -/
def cv (S : Shrinker) (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) (σ : ℝ) : BA → ℝ :=
  chartVal S D cs α σ (wj D cs α ub 0 σ) (wj D cs α ub 1 σ) (wj D cs α ub 2 σ)

/-- **The chart witness.** -/
def chartW (S : Shrinker) (D : SlowData) (cs α : ℝ) (ub : ℝ → ℝ) : SA.ChartW where
  Y σ := S.rayY (S.Psi (σ + cs) (ub (σ + cs)))
  dY σ := (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) - deriv ub (σ + cs) * S.rayH (S.T (σ + cs))
  χ k σ := chiAddV D (k : ℕ) α cs σ (wj D cs α ub 2 σ) (cv S D cs α ub σ)
  β22 σ := beta22V σ (cv S D cs α ub σ)
  β32 σ := beta32V σ (cv S D cs α ub σ)
  β33 σ := beta33V σ (cv S D cs α ub σ)

/-! ### Low-atom congruence -/

/-- Agreement on the low atoms `Y, rY, rH, u, k_i (i ≤ 4), b₀, b₁`. -/
structure LowEq (v v' : BA → ℝ) : Prop where
  Y : v .Y = v' .Y
  rY : v .rY = v' .rY
  rH : v .rH = v' .rH
  u : v .u = v' .u
  k : ∀ i ≤ 4, v (.k i) = v' (.k i)
  b0 : v (.b 0) = v' (.b 0)
  b1 : v (.b 1) = v' (.b 1)

theorem LowEq.Ek_setB {v v' : BA → ℝ} (h : LowEq v v') {k : ℕ} (hk : k ≤ 4) (t2 t3 t4 : ℝ) :
    Ek k (setB v t2 t3 t4) = Ek k (setB v' t2 t3 t4) := by
  refine Ek_congr hk (by simp only [setB_Y, h.Y]) (by simp only [setB_rY, h.rY]) (by simp only [setB_rH, h.rH])
    (by simp only [setB_u, h.u]) (fun i hi => by simp only [setB_k, h.k i hi]) ?_
  intro i hi
  interval_cases i
  · simp only [setB_b0, h.b0]
  · simp only [setB_b1, h.b1]
  · rfl
  · rfl
  · rfl

theorem LowEq.EA {v v' : BA → ℝ} (h : LowEq v v') {k : ℕ} (hk : k ≤ 4) : EA k v = EA k v' := by
  simp only [TipRay.EA, h.Ek_setB hk]
theorem LowEq.EB2 {v v' : BA → ℝ} (h : LowEq v v') {k : ℕ} (hk : k ≤ 4) : EB2 k v = EB2 k v' := by
  simp only [TipRay.EB2, h.Ek_setB hk]
theorem LowEq.EB3 {v v' : BA → ℝ} (h : LowEq v v') {k : ℕ} (hk : k ≤ 4) : EB3 k v = EB3 k v' := by
  simp only [TipRay.EB3, TipRay.EA, h.Ek_setB hk]
theorem LowEq.EB4 {v v' : BA → ℝ} (h : LowEq v v') {k : ℕ} (hk : k ≤ 4) : EB4 k v = EB4 k v' := by
  simp only [TipRay.EB4, TipRay.EA, h.Ek_setB hk]
theorem LowEq.EQ {v v' : BA → ℝ} (h : LowEq v v') {k : ℕ} (hk : k ≤ 4) : EQ k v = EQ k v' := by
  simp only [TipRay.EQ, TipRay.EA, h.Ek_setB hk]

theorem LowEq.dEB22 {v v' : BA → ℝ} (h : LowEq v v') : dEB22 v = dEB22 v' := by
  have k0 := h.k 0 (by norm_num); have k1 := h.k 1 (by norm_num)
  simp only [TipRay.dEB22, rr, cB, dcB, RJ_eval_1, IQ, menvOf, PJ_eval_0, PJ_eval_1, NJ_eval_0, NJ_eval_1,
    h.Y, h.rY, h.rH, h.u, k0, k1, h.b0, h.b1]

theorem LowEq.symm {v v' : BA → ℝ} (h : LowEq v v') : LowEq v' v :=
  ⟨h.Y.symm, h.rY.symm, h.rH.symm, h.u.symm, fun i hi => (h.k i hi).symm, h.b0.symm, h.b1.symm⟩

/-! ### Smoothness -/

theorem contDiff_rayY_comp {f : ℝ → ℂ} (S : Shrinker) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => S.rayY (f z)) := by
  have e : (fun z => S.rayY (f z)) = fun z => Complex.reCLM (conj S.rayDir * f z) := by
    funext z; simp [Shrinker.rayY]
  rw [e]; exact Complex.reCLM.contDiff.comp (contDiff_const.mul hf)

theorem contDiff_rayH_comp {f : ℝ → ℂ} (S : Shrinker) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => S.rayH (f z)) := by
  have e : (fun z => S.rayH (f z)) = fun z => Complex.imCLM (conj S.rayDir * f z) := by
    funext z; simp [Shrinker.rayH]
  rw [e]; exact Complex.imCLM.contDiff.comp (contDiff_const.mul hf)

/-- The tip ray coordinate along `x`, `Y(x) = rayY(Ψ(x, ū x))`, is smooth. -/
theorem contDiff_tipY (S : Shrinker) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) :
    ContDiff ℝ ∞ (fun z => S.rayY (S.Psi z (ub z))) := by
  have e : (fun z => S.rayY (S.Psi z (ub z))) = fun z => S.rayY (S.Γ z) - ub z * S.rayH (S.T z) :=
    funext fun z => rayY_Psi S z (ub z)
  rw [e]
  exact (contDiff_rayY_comp S S.smooth).sub (hub.mul (contDiff_rayH_comp S S.contDiff_T))

theorem contDiff_deriv_of_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

/-- The numerator and denominator of `Fx` along `x`. -/
theorem contDiff_tipYp (S : Shrinker) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) :
    ContDiff ℝ ∞ (fun z => (1 - S.k z * ub z) * S.rayY (S.T z) - deriv ub z * S.rayH (S.T z)) :=
  ((contDiff_const.sub ((GraphOp.Fr.contDiff_k S).mul hub)).mul (contDiff_rayY_comp S S.contDiff_T)).sub
    ((contDiff_deriv_of_smooth hub).mul (contDiff_rayH_comp S S.contDiff_T))

theorem contDiff_tipN (S : Shrinker) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) :
    ContDiff ℝ ∞ (fun z => (1 - S.k z * ub z) * S.rayH (S.T z) + deriv ub z * S.rayY (S.T z)) :=
  ((contDiff_const.sub ((GraphOp.Fr.contDiff_k S).mul hub)).mul (contDiff_rayH_comp S S.contDiff_T)).add
    ((contDiff_deriv_of_smooth hub).mul (contDiff_rayY_comp S S.contDiff_T))

/-! ### `Y′ > 0` on `[15, 60]` -/

theorem yp_pos (S : Shrinker) (hR : ArmRampS S) {ub : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (15 : ℝ) 60)
    (hk : |S.k x * ub x| ≤ 1 / 2) (hd : |deriv ub x| ≤ 1) :
    0 < (1 - S.k x * ub x) * S.rayY (S.T x) - deriv ub x * S.rayH (S.T x) := by
  obtain ⟨hrY, hrH⟩ := hR.2 x hx
  have hku := abs_le.1 hk
  have h1 : (1 / 2 : ℝ) * 0.99 ≤ (1 - S.k x * ub x) * S.rayY (S.T x) :=
    mul_le_mul (by linarith) hrY (by norm_num) (by linarith)
  have h2 : |deriv ub x * S.rayH (S.T x)| ≤ 1 * 0.1 := by
    rw [abs_mul]; exact mul_le_mul hd hrH (abs_nonneg _) (by norm_num)
  have h3 := (abs_le.1 h2).2
  linarith

/-- The open domain `x = σ + cs ∈ (15, 60)`. -/
def Odom (cs : ℝ) : Set ℝ := {s | s + cs ∈ Ioo (15 : ℝ) XS}

theorem isOpen_Odom (cs : ℝ) : IsOpen (Odom cs) :=
  isOpen_Ioo.preimage (continuous_id.add continuous_const)

theorem Odom_Icc {cs s : ℝ} (hs : s ∈ Odom cs) : s + cs ∈ Icc (15 : ℝ) 60 :=
  ⟨hs.1.le, by have := hs.2; unfold XS at this; linarith⟩

/-- The (GS) bounds of the smooth representative at interior points. -/
structure GSub (S : Shrinker) (ub : ℝ → ℝ) : Prop where
  k : ∀ x ∈ Ioo (15 : ℝ) XS, |S.k x * ub x| ≤ 1 / 2
  d : ∀ x ∈ Ioo (15 : ℝ) XS, |deriv ub x| ≤ 1

theorem gsub_of_charts (S : Shrinker) {u ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS))
    (hk : ∀ x ∈ Icc (-XS) XS, |S.k x * u x| ≤ 1 / 2)
    (hd : ∀ x ∈ Icc (-XS) XS, |derivWithin u (Icc (-XS) XS) x| ≤ 1) : GSub S ub := by
  have hI : ∀ x ∈ Ioo (15 : ℝ) XS, x ∈ Icc (-XS) XS := fun x hx =>
    ⟨by unfold XS; linarith [hx.1], hx.2.le⟩
  refine ⟨fun x hx => by rw [heq (hI x hx)]; exact hk x (hI x hx), fun x hx => ?_⟩
  rw [← derivWithin_of_ub hub heq (hI x hx) ⟨by unfold XS; linarith [hx.1], hx.2⟩]
  exact hd x (hI x hx)
where
  derivWithin_of_ub {u ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS)) {x : ℝ}
      (hxI : x ∈ Icc (-XS) XS) (hxo : x ∈ Ioo (-XS) XS) :
      derivWithin u (Icc (-XS) XS) x = deriv ub x := by
    rw [derivWithin_congr (fun y hy => (heq hy).symm) (heq hxI).symm]
    exact ((hub.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (by norm_num [XS]) x hxI)

/-- `derivWithin u [−60, 60] = ū′` at interior points. -/
theorem derivWithin_eq_deriv_ub {u ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (heq : EqOn ub u (Icc (-XS) XS)) {x : ℝ}
    (hxo : x ∈ Ioo (-XS) XS) : derivWithin u (Icc (-XS) XS) x = deriv ub x :=
  gsub_of_charts.derivWithin_of_ub hub heq (Ioo_subset_Icc_self hxo) hxo

theorem Odom_ne (S : Shrinker) (hR : ArmRampS S) {ub : ℝ → ℝ} (hg : GSub S ub) (cs : ℝ) :
    ∀ σ ∈ Odom cs, (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) -
      deriv ub (σ + cs) * S.rayH (S.T (σ + cs)) ≠ 0 :=
  fun σ hσ => (yp_pos S hR (Odom_Icc hσ) (hg.k _ hσ) (hg.d _ hσ)).ne'

theorem Odom_ne_sub (S : Shrinker) (hR : ArmRampS S) {ub : ℝ → ℝ} (hg : GSub S ub) (cs : ℝ) {O : Set ℝ}
    (hO : O ⊆ Odom cs) :
    ∀ σ ∈ O, (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) -
      deriv ub (σ + cs) * S.rayH (S.T (σ + cs)) ≠ 0 :=
  fun σ hσ => Odom_ne S hR hg cs σ (hO hσ)

/-! ### The base jet along the curve vs the chart system -/

theorem psi3_cd (D : SlowData) {n : ℕ} (hn : n ≤ 4) (x : ℝ) : ContDiffAt ℝ n D.psi3 x :=
  (D.psi3_contDiff.of_le (by exact_mod_cast hn)).contDiffAt
theorem h2_cd (D : SlowData) {n : ℕ} (hn : n ≤ 4) (x : ℝ) : ContDiffAt ℝ n D.h2 x :=
  (D.h2_contDiff.of_le (by exact_mod_cast hn)).contDiffAt
theorem ub_cd {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (n : ℕ) (x : ℝ) : ContDiffAt ℝ n ub x :=
  (hub.of_le (by exact_mod_cast le_top)).contDiffAt

/-- `w̄⁽ⁱ⁾ + (αψ̂₃ + α²ĥ₂)⁽ⁱ⁾ = ū⁽ⁱ⁾`, `i ≤ 4`. -/
theorem wj_add (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ) {i : ℕ} (hi : i ≤ 4) (σ : ℝ) :
    wj D cs α ub i σ + (α * iteratedDeriv i D.psi3 (σ + cs) + α ^ 2 * iteratedDeriv i D.h2 (σ + cs)) =
      iteratedDeriv i ub (σ + cs) := by
  simp only [wj, Glue.iteratedDeriv_wOf (ub_cd hub i _) (psi3_cd D hi _) (h2_cd D hi _)]; ring

theorem cv_lowEq (S : Shrinker) (D : SlowData) {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (cs α : ℝ) {O : Set ℝ}
    (hO : ∀ σ ∈ O, (1 - S.k (σ + cs) * ub (σ + cs)) * S.rayY (S.T (σ + cs)) -
      deriv ub (σ + cs) * S.rayH (S.T (σ + cs)) ≠ 0) (σ : ℝ) :
    LowEq (cv S D cs α ub σ) ((chartSysOf S cs hub hO).env σ) := by
  have h0 := wj_add D hub cs α (i := 0) (by norm_num) σ
  have h1 := wj_add D hub cs α (i := 1) (by norm_num) σ
  have h2 := wj_add D hub cs α (i := 2) (by norm_num) σ
  simp only [iteratedDeriv_zero] at h0
  refine ⟨?_, rfl, rfl, ?_, fun i _ => rfl, ?_, ?_⟩
  · show S.rayY (S.Γ (σ + cs)) - (wj D cs α ub 0 σ + u0 D α (σ + cs)) * S.rayH (S.T (σ + cs)) =
      S.rayY (S.Psi (σ + cs) (ub (σ + cs)))
    rw [rayY_Psi, ← h0]; simp only [u0]
  · show wj D cs α ub 0 σ + u0 D α (σ + cs) = ub (σ + cs)
    rw [← h0]; simp only [u0]
  · show wj D cs α ub 1 σ + Pj D α 0 (σ + cs) = iteratedDeriv (0 + 1) ub (σ + cs)
    rw [← h1]; simp only [Pj, zero_add]
  · show wj D cs α ub 2 σ + Pj D α 1 (σ + cs) = iteratedDeriv (1 + 1) ub (σ + cs)
    rw [← h2]; simp only [Pj]

/-- `(cv σ).Y = (chartW).Y σ`. -/
theorem chartW_Y (S : Shrinker) (D : SlowData) {cs α : ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (σ : ℝ) :
    (chartW S D cs α ub).Y σ = cv S D cs α ub σ .Y :=
  (cv_lowEq S D hub cs α (O := ∅) (fun _ h => absurd h (Set.notMem_empty _)) σ).Y.symm

/-- `(chartW).dY σ = Yp(cv σ)`. -/
theorem chartW_dY (S : Shrinker) (D : SlowData) {cs α : ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub) (σ : ℝ) :
    (chartW S D cs α ub).dY σ = (PJ 0).eval (cv S D cs α ub σ) := by
  have h := cv_lowEq S D hub cs α (O := ∅) (fun _ h => absurd h (Set.notMem_empty _)) σ
  rw [PJ_eval_0, h.rY, h.rH, h.u, h.k 0 (by norm_num), h.b0]
  simp only [chartW, ChartSys.env, chartSysOf, iteratedDeriv_zero, zero_add, iteratedDeriv_one]
  ring

theorem chartW_hasDerivAt (S : Shrinker) (D : SlowData) {cs α : ℝ} {ub : ℝ → ℝ} (hub : ContDiff ℝ ∞ ub)
    (σ : ℝ) : HasDerivAt (chartW S D cs α ub).Y ((chartW S D cs α ub).dY σ) σ :=
  (hasDerivAt_tipY S hub (σ + cs)).comp_add_const σ cs

/-- Dat with the high jets of a valuation split off. -/
theorem Dat_split {k : ℕ} (hk : k ≤ 4) (σ : ℝ) (v : BA → ℝ) :
    ChartSys.Dat k σ (fun m => v (.b m)) = ChartSys.Dat k σ (fun m => setB v 0 0 0 (.b m))
      + st2 k * σ ^ 2 * v (.b 2) + st3 k * σ ^ 3 * v (.b 3) + st4 k * σ ^ 4 * v (.b 4) := by
  interval_cases k <;> simp [ChartSys.Dat, st2, st3, st4, setB_b0, setB_b1, setB_b2, setB_b3, setB_b4] <;> ring

theorem Dat_congr {k : ℕ} (σ : ℝ) {b b' : ℕ → ℝ} (h : ∀ m ≤ 4, b m = b' m) :
    ChartSys.Dat k σ b = ChartSys.Dat k σ b' := by
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp only [ChartSys.Dat, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
      h 4 (by norm_num)]

/-- info: 'CWFlow.Hairclip.TipRay.cv_lowEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cv_lowEq

/-- info: 'CWFlow.Hairclip.TipRay.chartW_dY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chartW_dY

end CWFlow.Hairclip.TipRay
