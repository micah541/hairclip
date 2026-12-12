import CWFlow.Hairclip.LemmaU.PUBaseWt
import CWFlow.Hairclip.LemmaU.PUBaseGen

/-!
# Lemma U, unit M5 (8/n): the global identities of Step 1 on the trajectory (`PUBaseGlob`)

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M5/`. New file. At one time `t`, on the support `[ln 28, supTop]`, with
the weight `Ξ = εΨ_ρ` (`BW.xi`), `N_k² = ∫Ξz_k² (= dCoup k)`, `X² = ∫Ξz₂⁴`, `F_in = ∫_{ln28}^{ln56} εΘφ z₂² (= dRamp 2)`,
`F_out = ∫_{outLo}^{supTop} εΘφ z₂²` (`LU:296–311`, `L4_general_weight.md` §2):

* `glob_l4`: `X ≤ M₁^z(3N₃ + κ̃N₂) + √(b_in²F_in + b_out²F_out)`, `b_in = 2M₁^zη′_max`, `b_out = 2·0.52·sup|χ′|`;
* `glob_s33`: `∫Ξ|z₂|z₃² ≤ ½X(κ̃N₃ + N₄) + ⅓(∫_in εΘφ|c_η||z₂|³ + ∫_out εΘφ|c_ξ||z₂|³)`;
* `glob_interp`: `N_{k+1}² ≤ N_kN_{k+2} + ½κ̃₂N_k² + ∫_in εΘφ|ρ̂_in|z_k² + ∫_out εΘφ|ρ̂_out|z_k²` (`k ≤ 2`);
* `glob_cs`: `∫Ξ|z_a||z_b| ≤ N_aN_b`.

Here `κ̃ = BW.kapT`, `κ̃₂ = BW.kap2T` are the TRUE sups (`supOn` over `WtDom`), `η′_max = (15/8)/ln 2`,
`sup|χ′| = chipO = (15/8)/ℓ₁` (the inputs 21, 23, 24 / outer 22 of the `Ĝ` and outer DAGs).
Premises (`GlobHyp`): `0 < λ ≤ λ₁`, `56λ ≤ ρ`, `v∘exp` is `C⁴` on the support, `|z₁| ≤ 267/500` on the support and
`|z₁| ≤ 52/100` on the outer ramp (the value the outer foot uses, `LU:303`).
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU.BGL

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair CWFlow.Hairclip.Step3.LemmaU.PU WJ BW

/-! ### Order-4 regularity of `z_k` -/

section reg

variable {v : ℝ → ℝ} {x : ℝ}

theorem sDer4_contDiffAt {n k : ℕ} (hk : n + k ≤ 4) (hv : ContDiffAt ℝ 4 (fun s => v (Real.exp s)) x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun s => sDer k v s) x :=
  contDiffAt_iteratedDeriv_aux k n (fun s => v (Real.exp s)) x (hv.of_le (by exact_mod_cast hk))

theorem sDer4_continuousAt {k : ℕ} (hk : k ≤ 4) (hv : ContDiffAt ℝ 4 (fun s => v (Real.exp s)) x) :
    ContinuousAt (sDer k v) x :=
  (sDer4_contDiffAt (n := 0) (k := k) (by omega) hv).continuousAt

theorem sDer4_hasDerivAt {k : ℕ} (hk : k ≤ 3) (hv : ContDiffAt ℝ 4 (fun s => v (Real.exp s)) x) :
    HasDerivAt (sDer k v) (sDer (k + 1) v x) x := by
  have h1 : ContDiffAt ℝ 1 (sDer k v) x := by
    have := sDer4_contDiffAt (n := 1) (k := k) (by omega) hv
    simpa using this
  have hd : DifferentiableAt ℝ (sDer k v) x := h1.differentiableAt (by norm_num)
  have : sDer (k + 1) v x = deriv (sDer k v) x := congrFun iteratedDeriv_succ x
  rw [this]
  exact hd.hasDerivAt

end reg

/-! ### Premises at one time -/

/-- Premises of the global identities at time `t`. -/
structure GlobHyp (B : BSData) (ρ t : ℝ) : Prop where
  h1 : 0 < B.lam1
  hl : 0 < B.lam t
  hle : B.lam t ≤ B.lam1
  hρ : 56 * B.lam t ≤ ρ
  hv : ∀ s ∈ Icc (Real.log 28) (supTop B t), ContDiffAt ℝ 4 (fun s => B.v t (Real.exp s)) s
  hz1 : ∀ s ∈ Ioo (Real.log 28) (supTop B t), |zU B 1 t s| ≤ 267 / 500
  hz1o : ∀ s ∈ Ioo (outLo B t) (supTop B t), |zU B 1 t s| ≤ 52 / 100

section Glob

variable {B : BSData} {ρ t : ℝ}

/-- `N_k² = ∫Ξz_k²`. -/
def Nsq (B : BSData) (ρ t : ℝ) (k : ℕ) : ℝ :=
  ∫ s in Real.log 28..supTop B t, xi B.lam1 (B.lam t) ρ s * zU B k t s ^ 2
/-- `X² = ∫Ξz₂⁴`. -/
def Xsq (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in Real.log 28..supTop B t, xi B.lam1 (B.lam t) ρ s * zU B 2 t s ^ 4
/-- `F_out = ∫_out εΘφ z₂²`. -/
def Fout (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in outLo B t..supTop B t, epsU s * thPhi B ρ t s * zU B 2 t s ^ 2
/-- Inner `S33` foot integral `∫_in εΘφ|c_η||z₂|³`. -/
def Sin (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56,
    epsU s * thPhi B ρ t s * |cetaIn (sRho B ρ t - Real.log 56) gU s| * |zU B 2 t s| ^ 3
/-- Outer `S33` foot integral `∫_out εΘφ|c_ξ||z₂|³`. -/
def Sout (B : BSData) (ρ t : ℝ) : ℝ :=
  ∫ s in outLo B t..supTop B t,
    epsU s * thPhi B ρ t s * |cxiOut (Real.log (253 * B.lam1 / ρ)) gU (vSh B t) s| * |zU B 2 t s| ^ 3
/-- Inner interpolation remainder `∫_in εΘφ|ρ̂_in|z_k²`. -/
def Rin (B : BSData) (ρ t : ℝ) (k : ℕ) : ℝ :=
  ∫ s in Real.log 28..Real.log 56,
    epsU s * thPhi B ρ t s * |rhoIn (sRho B ρ t - Real.log 56) gU s| * zU B k t s ^ 2
/-- Outer interpolation remainder `∫_out εΘφ|ρ̂_out|z_k²`. -/
def Rout (B : BSData) (ρ t : ℝ) (k : ℕ) : ℝ :=
  ∫ s in outLo B t..supTop B t,
    epsU s * thPhi B ρ t s * |rhoOut (Real.log (253 * B.lam1 / ρ)) gU (vSh B t) s| * zU B k t s ^ 2

theorem x0_eq_thPhi (s : ℝ) : x0 (B.lam t) ρ s = epsU s * thPhi B ρ t s := by
  simp only [x0, thJ, smoothJ, iteratedDeriv_zero, ThPhi, thPhi]

theorem dCoup_eq_Nsq (H : GlobHyp B ρ t) (k : ℕ) : dCoup B ρ k t = Nsq B ρ t k := by
  unfold dCoup Nsq
  congr 1; funext s; rw [xi_eq_psi H.h1 H.hl]

variable (H : GlobHyp B ρ t)
include H

theorem g_ab : Real.log 28 ≤ supTop B t := log28_le_supTop H.h1 H.hl H.hle
omit H in
theorem g_am : Real.log 28 ≤ Real.log 56 := Real.log_le_log (by norm_num) (by norm_num)
theorem g_mo : Real.log 56 ≤ outLo B t := (log56_lt_253 H.h1 H.hl H.hle).le
theorem g_ob : outLo B t ≤ supTop B t :=
  Real.log_le_log (div_pos (mul_pos (by norm_num) H.h1) H.hl)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) H.h1.le) H.hl.le)

theorem g_cz {k : ℕ} (hk : k ≤ 4) : ContinuousOn (zU B k t) (Icc (Real.log 28) (supTop B t)) :=
  fun s hs => (sDer4_continuousAt hk (H.hv s hs)).continuousWithinAt

theorem g_dz {k : ℕ} (hk : k ≤ 3) : ∀ s ∈ Ioo (Real.log 28) (supTop B t), HasDerivAt (zU B k t) (zU B (k + 1) t s) s :=
  fun s hs => sDer4_hasDerivAt hk (H.hv s (Ioo_subset_Icc_self hs))

theorem g_wt {s : ℝ} (hs : Real.log 28 ≤ s) : (s, Real.log (ρ / B.lam t)) ∈ WtDom := wtDom_of_ge56 H.hl hs H.hρ

omit H in
/-- Splitting `[a, b]` at `m ≤ o` with a zero middle piece. -/
theorem int_split3 {a m o b : ℝ} {f g1 g3 : ℝ → ℝ} (ham : a ≤ m) (hmo : m ≤ o) (hob : o ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg1 : ContinuousOn g1 (Icc a m)) (hg3 : ContinuousOn g3 (Icc o b))
    (h1 : ∀ s ∈ Ioo a m, f s ≤ g1 s) (h2 : ∀ s ∈ Ioo m o, f s ≤ 0) (h3 : ∀ s ∈ Ioo o b, f s ≤ g3 s) :
    (∫ s in a..b, f s) ≤ (∫ s in a..m, g1 s) + ∫ s in o..b, g3 s := by
  have i1 : IntervalIntegrable f volume a m := (hf.mono (Icc_subset_Icc le_rfl (hmo.trans hob))).intervalIntegrable_of_Icc ham
  have i2 : IntervalIntegrable f volume m o := (hf.mono (Icc_subset_Icc ham hob)).intervalIntegrable_of_Icc hmo
  have i3 : IntervalIntegrable f volume o b := (hf.mono (Icc_subset_Icc (ham.trans hmo) le_rfl)).intervalIntegrable_of_Icc hob
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3]
  have b1 := intervalIntegral.integral_mono_on_of_le_Ioo ham i1 (hg1.intervalIntegrable_of_Icc ham) h1
  have b2 : (∫ s in m..o, f s) ≤ 0 := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo hmo i2 (intervalIntegrable_const (c := (0 : ℝ))) h2
    simpa using this
  have b3 := intervalIntegral.integral_mono_on_of_le_Ioo hob i3 (hg3.intervalIntegrable_of_Icc hob) h3
  linarith

omit H in
theorem g_xi_lo : xi B.lam1 (B.lam t) ρ (Real.log 28) = 0 := by simp [xi, ecJ_at_lo]
theorem g_xi_hi : xi B.lam1 (B.lam t) ρ (supTop B t) = 0 := by simp [xi, supTop, ecJ_at_hi H.h1 H.hl]
omit H in
theorem g_xi1_lo : xi1 B.lam1 (B.lam t) ρ (Real.log 28) = 0 := by simp [xi1, ecJ_at_lo]
theorem g_xi1_hi : xi1 B.lam1 (B.lam t) ρ (supTop B t) = 0 := by simp [xi1, supTop, ecJ_at_hi H.h1 H.hl]
omit H in
theorem g_fc_lo : fc B.lam1 (B.lam t) ρ (Real.log 28) = 0 := by simp [fc, ecJ_at_lo]
theorem g_fc_hi : fc B.lam1 (B.lam t) ρ (supTop B t) = 0 := by simp [fc, supTop, ecJ_at_hi H.h1 H.hl]

/-- **Cauchy–Schwarz** `∫Ξ|z_a||z_b| ≤ N_aN_b`. -/
theorem glob_cs {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    (∫ s in Real.log 28..supTop B t, xi B.lam1 (B.lam t) ρ s * (|zU B a t s| * |zU B b t s|))
      ≤ √(Nsq B ρ t a) * √(Nsq B ρ t b) :=
  BG.cs_w (g_ab H) continuous_xi.continuousOn xi_nonneg (g_cz H ha) (g_cz H hb)

/-- The `L⁴` class factor `∫Ξ z₂²|z_r| ≤ X N_r`. -/
theorem glob_cs4 {r : ℕ} (hr : r ≤ 4) :
    (∫ s in Real.log 28..supTop B t, xi B.lam1 (B.lam t) ρ s * (|zU B 2 t s| * |zU B 2 t s| * |zU B r t s|))
      ≤ √(Xsq B ρ t) * √(Nsq B ρ t r) := by
  have h := BG.cs_w (f := fun s => zU B 2 t s ^ 2) (g_ab H)
    (continuous_xi (lam1 := B.lam1) (lam := B.lam t) (ρ := ρ)).continuousOn
    (xi_nonneg (lam1 := B.lam1) (lam := B.lam t) (ρ := ρ))
    ((g_cz H (by norm_num)).pow 2) (g_cz H hr)
  have e1 : (fun s => xi B.lam1 (B.lam t) ρ s * (|zU B 2 t s| * |zU B 2 t s| * |zU B r t s|))
      = fun s => xi B.lam1 (B.lam t) ρ s * (|zU B 2 t s ^ 2| * |zU B r t s|) := by
    funext s; rw [abs_pow, sq]
  have e2 : (fun s => xi B.lam1 (B.lam t) ρ s * (zU B 2 t s ^ 2) ^ 2)
      = fun s => xi B.lam1 (B.lam t) ρ s * zU B 2 t s ^ 4 := by funext s; ring
  rw [e1]; unfold Xsq Nsq; rw [← e2]; exact h

omit H in
/-- The pointwise algebra of the `L⁴` premise `|Ξ′||z₁| ≤ √Ξ(k₁ + k₂)`. -/
theorem hk_alg {e0 e1 c0 c1 X0 X1 z κ M M' : ℝ} (he0 : 0 ≤ e0) (he0' : e0 ≤ 1) (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1)
    (hX0 : 0 < X0) (hX1 : |X1| ≤ κ * X0) (hz : 0 ≤ z) (hzM : z ≤ M) (hzc : |c1| * z ≤ |c1| * M') (hκ : 0 ≤ κ) :
    |(2 * (e0 * e1) * c0 ^ 2 + 2 * e0 ^ 2 * (c0 * c1)) * X0 + (e0 * c0) ^ 2 * X1| * z
      ≤ (e0 * c0) * √X0 * (κ * M * ((e0 * c0) * √X0) + 2 * √X0 * (M * |e1| + M' * |c1|)) := by
  have sX : √X0 * √X0 = X0 := Real.mul_self_sqrt hX0.le
  set P := 2 * (e0 * e1) * c0 ^ 2 + 2 * e0 ^ 2 * (c0 * c1)
  have hP : |P| ≤ 2 * e0 * c0 ^ 2 * |e1| + 2 * e0 ^ 2 * c0 * |c1| := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg he0, abs_of_nonneg hc0,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg c0), abs_of_nonneg (sq_nonneg e0)]
    ring
  have hQ : 0 ≤ (e0 * c0) ^ 2 := sq_nonneg _
  have hA : |P * X0 + (e0 * c0) ^ 2 * X1| ≤ |P| * X0 + (e0 * c0) ^ 2 * (κ * X0) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hX0, abs_of_nonneg hQ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hX1 hQ)
  have hc2 : c0 ^ 2 ≤ c0 := by nlinarith
  have he2 : e0 ^ 2 ≤ e0 := by nlinarith
  have hM : 0 ≤ M := hz.trans hzM
  have t1 : 2 * e0 * c0 ^ 2 * |e1| * X0 * z ≤ 2 * e0 * c0 * X0 * (M * |e1|) := by
    have : c0 ^ 2 * z ≤ c0 * M := mul_le_mul hc2 hzM hz hc0
    have h0 : 0 ≤ 2 * e0 * |e1| * X0 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h0]
  have t2 : 2 * e0 ^ 2 * c0 * |c1| * X0 * z ≤ 2 * e0 * c0 * X0 * (M' * |c1|) := by
    have hh : e0 ^ 2 * (|c1| * z) ≤ e0 * (|c1| * M') := by
      have h1 : 0 ≤ |c1| * z := mul_nonneg (abs_nonneg _) hz
      have h2 : 0 ≤ |c1| * M' := h1.trans hzc
      exact mul_le_mul he2 hzc h1 he0
    have h0 : 0 ≤ 2 * c0 * X0 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hh h0]
  have t3 : (e0 * c0) ^ 2 * (κ * X0) * z ≤ (e0 * c0) ^ 2 * (κ * X0) * M :=
    mul_le_mul_of_nonneg_left hzM (by positivity)
  have hR : (e0 * c0) * √X0 * (κ * M * ((e0 * c0) * √X0) + 2 * √X0 * (M * |e1| + M' * |c1|))
      = (e0 * c0) ^ 2 * (κ * X0) * M + 2 * e0 * c0 * X0 * (M * |e1|) + 2 * e0 * c0 * X0 * (M' * |c1|) := by
    have : (e0 * c0) * √X0 * (κ * M * ((e0 * c0) * √X0) + 2 * √X0 * (M * |e1| + M' * |c1|))
        = (e0 * c0) ^ 2 * (κ * (√X0 * √X0)) * M + 2 * e0 * c0 * (√X0 * √X0) * (M * |e1|)
          + 2 * e0 * c0 * (√X0 * √X0) * (M' * |c1|) := by ring
    rw [this, sX]
  rw [hR]
  calc |P * X0 + (e0 * c0) ^ 2 * X1| * z ≤ (|P| * X0 + (e0 * c0) ^ 2 * (κ * X0)) * z := mul_le_mul_of_nonneg_right hA hz
    _ ≤ ((2 * e0 * c0 ^ 2 * |e1| + 2 * e0 ^ 2 * c0 * |c1|) * X0 + (e0 * c0) ^ 2 * (κ * X0)) * z := by
        apply mul_le_mul_of_nonneg_right _ hz
        exact add_le_add (mul_le_mul_of_nonneg_right hP hX0.le) le_rfl
    _ = 2 * e0 * c0 ^ 2 * |e1| * X0 * z + 2 * e0 ^ 2 * c0 * |c1| * X0 * z + (e0 * c0) ^ 2 * (κ * X0) * z := by ring
    _ ≤ _ := by linarith

/-- The cutoff foot function `k₂ = 2√(εΘφ)(M₁^z|η′| + 0.52|χ′|)`. -/
def k2f (B : BSData) (ρ t s : ℝ) : ℝ :=
  2 * √(x0 (B.lam t) ρ s) * (267 / 500 * |etaJ 1 s| + 52 / 100 * |chiJ (vSh B t) 1 s|)

theorem g_hk (hQ : QLink QHair) {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (supTop B t)) :
    |xi1 B.lam1 (B.lam t) ρ s| * |zU B 1 t s|
      ≤ √(xi B.lam1 (B.lam t) ρ s) * (kapT * (267 / 500) * √(xi B.lam1 (B.lam t) ρ s) + k2f B ρ t s) := by
  obtain ⟨e0a, e0b⟩ := etaJ0_mem s
  obtain ⟨c0a, c0b⟩ := chiJ0_mem (vSh B t) s
  have hX0 := x0_pos (lam := B.lam t) (ρ := ρ) s
  have hX1 := abs_x1_le (lam := B.lam t) (ρ := ρ) hQ (g_wt H hs.1.le)
  have hzc : |chiJ (vSh B t) 1 s| * |zU B 1 t s| ≤ |chiJ (vSh B t) 1 s| * (52 / 100) := by
    by_cases hc : chiJ (vSh B t) 1 s = 0
    · simp [hc]
    · have ho : outLo B t < s := by
        by_contra hle'
        have hs2 : s ≤ Real.log 253 + vSh B t := by
          have := log_253_eq H.h1 H.hl; unfold outLo at hle'; unfold vSh; linarith [not_lt.1 hle']
        exact hc ((chiJ_of_le hs2).2 1 le_rfl)
      exact mul_le_mul_of_nonneg_left (H.hz1o s ⟨ho, hs.2⟩) (abs_nonneg _)
  have h := hk_alg (e1 := etaJ 1 s) e0a e0b c0a c0b hX0 hX1 (abs_nonneg _) (H.hz1 s hs) hzc kapT_nonneg
  have exi : xi B.lam1 (B.lam t) ρ s = (etaJ 0 s * chiJ (vSh B t) 0 s) ^ 2 * x0 (B.lam t) ρ s := by
    simp only [xi, ecJ0_eq, vSh]
  have hsq : √(xi B.lam1 (B.lam t) ρ s) = etaJ 0 s * chiJ (vSh B t) 0 s * √(x0 (B.lam t) ρ s) := by
    rw [exi, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg e0a c0a)]
  have exi1 : xi1 B.lam1 (B.lam t) ρ s = (2 * (etaJ 0 s * etaJ 1 s) * chiJ (vSh B t) 0 s ^ 2
      + 2 * etaJ 0 s ^ 2 * (chiJ (vSh B t) 0 s * chiJ (vSh B t) 1 s)) * x0 (B.lam t) ρ s
      + (etaJ 0 s * chiJ (vSh B t) 0 s) ^ 2 * x1 (B.lam t) ρ s := by
    simp only [xi1, ecJ1_eq, ecJ0_eq, vSh]
  rw [exi1, hsq, k2f]
  convert h using 2

theorem g_k2_sq {s : ℝ} : k2f B ρ t s ^ 2 * zU B 2 t s ^ 2
    = 4 * x0 (B.lam t) ρ s * ((267 / 500) ^ 2 * etaJ 1 s ^ 2 + (52 / 100) ^ 2 * chiJ (vSh B t) 1 s ^ 2)
      * zU B 2 t s ^ 2 := by
  have hx := (x0_pos (lam := B.lam t) (ρ := ρ) s).le
  have hc := etaJ1_chiJ1 H.h1 H.hl H.hle s
  unfold k2f
  rw [mul_pow, mul_pow, Real.sq_sqrt hx]
  have e : (267 / 500 * |etaJ 1 s| + 52 / 100 * |chiJ (vSh B t) 1 s|) ^ 2
      = (267 / 500) ^ 2 * etaJ 1 s ^ 2 + (52 / 100) ^ 2 * chiJ (vSh B t) 1 s ^ 2
        + 2 * (267 / 500) * (52 / 100) * |etaJ 1 s * chiJ (vSh B t) 1 s| := by
    rw [abs_mul]; nlinarith [sq_abs (etaJ 1 s), sq_abs (chiJ (vSh B t) 1 s)]
  unfold vSh at e ⊢
  rw [e, hc, abs_zero]; ring

/-- **The `L⁴` bound on the trajectory** (`LU:303–306`). -/
theorem glob_l4 (hQ : QLink QHair) :
    √(Xsq B ρ t) ≤ 3 * (267 / 500) * √(Nsq B ρ t 3) + kapT * (267 / 500) * √(Nsq B ρ t 2)
      + √((2 * (267 / 500) * etapT) ^ 2 * dRamp B ρ 2 t + (2 * (52 / 100) * chipO) ^ 2 * Fout B ρ t) := by
  have hab := g_ab H
  have ck2 : ContinuousOn (k2f B ρ t) (Icc (Real.log 28) (supTop B t)) := by
    unfold k2f
    exact (((continuous_const.mul (Real.continuous_sqrt.comp continuous_x0)).mul
      ((continuous_const.mul (isJ3_etaJ.c1.abs)).add (continuous_const.mul ((isJ3_chiJ _).c1.abs))))).continuousOn
  have ck1 : ContinuousOn (fun s => kapT * (267 / 500) * √(xi B.lam1 (B.lam t) ρ s)) (Icc (Real.log 28) (supTop B t)) :=
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_xi)).continuousOn
  have h := BG.l4_bnd hab (φ := xi B.lam1 (B.lam t) ρ) (φd := xi1 B.lam1 (B.lam t) ρ) (fun s _ => hasDerivAt_xi s)
    continuous_xi.continuousOn continuous_xi1.continuousOn xi_nonneg g_xi_lo (g_xi_hi H)
    (g_cz H (k := 1) (by norm_num)) (g_cz H (k := 2) (by norm_num)) (g_cz H (k := 3) (by norm_num))
    (g_dz H (k := 1) (by norm_num)) (g_dz H (k := 2) (by norm_num)) (by norm_num) H.hz1 (fun s hs => g_hk H hQ hs)
    ck1 ck2 (fun s => by have := kapT_nonneg; positivity)
    (fun s => by unfold k2f; positivity)
  -- the k₁ term
  have e1 : (∫ s in Real.log 28..supTop B t, (kapT * (267 / 500) * √(xi B.lam1 (B.lam t) ρ s)) ^ 2 * zU B 2 t s ^ 2)
      = ∫ s in Real.log 28..supTop B t, (kapT * (267 / 500)) ^ 2 * (xi B.lam1 (B.lam t) ρ s * zU B 2 t s ^ 2) := by
    congr 1; funext s; rw [mul_pow, Real.sq_sqrt (xi_nonneg s)]; ring
  rw [e1, BG.sqrt_int_const_sq (by have := kapT_nonneg; positivity)] at h
  -- the k₂ term
  have hk2 : (∫ s in Real.log 28..supTop B t, k2f B ρ t s ^ 2 * zU B 2 t s ^ 2)
      ≤ (2 * (267 / 500) * etapT) ^ 2 * dRamp B ρ 2 t + (2 * (52 / 100) * chipO) ^ 2 * Fout B ρ t := by
    have cT : Continuous fun s => epsU s * thPhi B ρ t s := by
      have : (fun s => epsU s * thPhi B ρ t s) = x0 (B.lam t) ρ := funext fun s => (x0_eq_thPhi s).symm
      rw [this]; exact continuous_x0
    have hg := int_split3 (f := fun s => k2f B ρ t s ^ 2 * zU B 2 t s ^ 2)
      (g1 := fun s => (2 * (267 / 500) * etapT) ^ 2 * (epsU s * thPhi B ρ t s * zU B 2 t s ^ 2))
      (g3 := fun s => (2 * (52 / 100) * chipO) ^ 2 * (epsU s * thPhi B ρ t s * zU B 2 t s ^ 2))
      g_am (g_mo H) (g_ob H) ((ck2.pow 2).mul ((g_cz H (k := 2) (by norm_num)).pow 2))
      (continuousOn_const.mul ((cT.continuousOn).mul (((g_cz H (k := 2) (by norm_num)).mono
        (Icc_subset_Icc le_rfl ((g_mo H).trans (g_ob H)))).pow 2)))
      (continuousOn_const.mul ((cT.continuousOn).mul (((g_cz H (k := 2) (by norm_num)).mono
        (Icc_subset_Icc (g_am.trans (g_mo H)) le_rfl)).pow 2)))
      (fun s hs => by
        have hc : chiJ (vSh B t) 1 s = 0 := (chiJ_of_le (v := vSh B t) (s := s) (by
          have := log56_lt_253 H.h1 H.hl H.hle; rw [log_253_eq H.h1 H.hl] at this; unfold vSh; linarith [hs.2])).2 1 le_rfl
        have he := abs_etaJ1_le s
        have he2 : etaJ 1 s ^ 2 ≤ etapT ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
        rw [g_k2_sq H, hc, ← x0_eq_thPhi]
        have hx := (x0_pos (lam := B.lam t) (ρ := ρ) s).le
        have hz := sq_nonneg (zU B 2 t s)
        nlinarith [mul_nonneg hx hz, mul_le_mul_of_nonneg_left he2 (mul_nonneg hx hz)])
      (fun s hs => by
        have he : etaJ 1 s = 0 := (etaJ_of_ge56 hs.1.le).2 1 le_rfl
        have hc : chiJ (vSh B t) 1 s = 0 := (chiJ_of_le (v := vSh B t) (s := s) (by
          have := hs.2; unfold outLo at this; rw [log_253_eq H.h1 H.hl] at this; unfold vSh; linarith)).2 1 le_rfl
        rw [g_k2_sq H, he, hc]; norm_num)
      (fun s hs => by
        have he : etaJ 1 s = 0 := (etaJ_of_ge56 (by linarith [g_mo H, hs.1])).2 1 le_rfl
        have hc := abs_chiJ1_le (vSh B t) s
        have hc2 : chiJ (vSh B t) 1 s ^ 2 ≤ chipO ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        rw [g_k2_sq H, he, ← x0_eq_thPhi]
        have hx := (x0_pos (lam := B.lam t) (ρ := ρ) s).le
        have hz := sq_nonneg (zU B 2 t s)
        nlinarith [mul_nonneg hx hz, mul_le_mul_of_nonneg_left hc2 (mul_nonneg hx hz)])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hg
    unfold dRamp Fout; exact hg
  have hs := Real.sqrt_le_sqrt hk2
  unfold Xsq Nsq
  linarith

/-- **The `{2,3,3}` bound on the trajectory** (`LU:296`, Step 5 feet). -/
theorem glob_s33 (hQ : QLink QHair) :
    (∫ s in Real.log 28..supTop B t, xi B.lam1 (B.lam t) ρ s * (|zU B 2 t s| * zU B 3 t s ^ 2))
      ≤ 1 / 2 * √(Xsq B ρ t) * (kapT * √(Nsq B ρ t 3) + √(Nsq B ρ t 4)) + 1 / 3 * (Sin B ρ t + Sout B ρ t) := by
  have hab := g_ab H
  have h := BG.s33_bnd hab continuous_xi continuous_xi1 (fun s => hasDerivAt_xi s) xi_nonneg g_xi_lo (g_xi_hi H)
    continuous_fc continuous_fcd (fun s => hasDerivAt_fc s) g_fc_lo (g_fc_hi H) kapT_nonneg
    (fun s hs => by
      have e : xi1 B.lam1 (B.lam t) ρ s - fc B.lam1 (B.lam t) ρ s = ecJ B.lam1 (B.lam t) 0 s * x1 (B.lam t) ρ s := by
        simp only [xi1, fc]; ring
      rw [e, abs_mul, abs_of_nonneg (ecJ0_nonneg (lam1 := B.lam1) (lam := B.lam t) s)]
      have := mul_le_mul_of_nonneg_left (abs_x1_le (lam := B.lam t) (ρ := ρ) hQ (g_wt H hs.1.le))
        (ecJ0_nonneg (lam1 := B.lam1) (lam := B.lam t) s)
      simp only [xi]; linarith)
    (g_cz H (k := 2) (by norm_num)) (g_cz H (k := 3) (by norm_num)) (g_cz H (k := 4) (by norm_num))
    (g_dz H (k := 2) (by norm_num)) (g_dz H (k := 3) (by norm_num))
  have cT : Continuous fun s => epsU s * thPhi B ρ t s := by
    have : (fun s => epsU s * thPhi B ρ t s) = x0 (B.lam t) ρ := funext fun s => (x0_eq_thPhi s).symm
    rw [this]; exact continuous_x0
  have c2 : ContinuousOn (fun s => |zU B 2 t s| ^ 3) (Icc (Real.log 28) (supTop B t)) :=
    (g_cz H (k := 2) (by norm_num)).abs.pow 3
  have hF := int_split3 (f := fun s => |fcd B.lam1 (B.lam t) ρ s| * |zU B 2 t s| ^ 3)
    (g1 := fun s => 2 * (epsU s * thPhi B ρ t s * |cetaIn (sRho B ρ t - Real.log 56) gU s| * |zU B 2 t s| ^ 3))
    (g3 := fun s => 2 * (epsU s * thPhi B ρ t s * |cxiOut (Real.log (253 * B.lam1 / ρ)) gU (vSh B t) s| * |zU B 2 t s| ^ 3))
    g_am (g_mo H) (g_ob H) ((continuous_fcd.abs.continuousOn).mul c2)
    (continuousOn_const.mul (((cT.mul (OC.continuous_cetaIn _).abs).continuousOn).mul
      (c2.mono (Icc_subset_Icc le_rfl ((g_mo H).trans (g_ob H))))))
    (continuousOn_const.mul (((cT.mul (continuous_cxiOut _ _).abs).continuousOn).mul
      (c2.mono (Icc_subset_Icc (g_am.trans (g_mo H)) le_rfl))))
    (fun s hs => by
      rw [fcd_inner H.h1 H.hl H.hle hs, x0_eq_thPhi, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (by rw [← x0_eq_thPhi]; exact x0_pos s)]
      unfold sRho; exact le_of_eq (by ring))
    (fun s hs => by
      rw [(mid_zero H.h1 H.hl (Ioo_subset_Icc_self hs)).2]; simp)
    (fun s hs => by
      rw [fcd_outer H.h1 H.hl H.hle (by nlinarith [H.hl, H.hρ] : (0 : ℝ) < ρ) hs, x0_eq_thPhi, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (by rw [← x0_eq_thPhi]; exact x0_pos s)]
      unfold vSh; exact le_of_eq (by ring))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hF
  unfold Xsq Nsq Sin Sout
  linarith

/-- **The interpolation on the trajectory** (`LU:298–299`), `k ≤ 2`. -/
theorem glob_interp (hQ : QLink QHair) {k : ℕ} (hk : k ≤ 2) :
    Nsq B ρ t (k + 1) ≤ √(Nsq B ρ t k) * √(Nsq B ρ t (k + 1 + 1)) + kap2T / 2 * Nsq B ρ t k
      + Rin B ρ t k + Rout B ρ t k := by
  have hab := g_ab H
  have hρ0 : (0 : ℝ) < ρ := by nlinarith [H.hl, H.hρ]
  have cz0 := g_cz H (k := k) (by omega)
  have h := BG.interp_bnd hab (fun s => hasDerivAt_xi (lam1 := B.lam1) (lam := B.lam t) (ρ := ρ) s)
    (fun s => hasDerivAt_xi1 s) continuous_xi2 xi_nonneg g_xi_lo (g_xi_hi H) g_xi1_lo (g_xi1_hi H)
    cz0 (g_cz H (k := k + 1) (by omega)) (g_cz H (k := k + 1 + 1) (by omega))
    (g_dz H (k := k) (by omega)) (g_dz H (k := k + 1) (by omega))
  have cT : Continuous fun s => epsU s * thPhi B ρ t s := by
    have : (fun s => epsU s * thPhi B ρ t s) = x0 (B.lam t) ρ := funext fun s => (x0_eq_thPhi s).symm
    rw [this]; exact continuous_x0
  have czz : ContinuousOn (fun s => zU B k t s ^ 2) (Icc (Real.log 28) (supTop B t)) := cz0.pow 2
  -- split Ξ″ = η²χ²x2 + (Ξ″ − η²χ²x2)
  have cA : ContinuousOn (fun s => ecJ B.lam1 (B.lam t) 0 s * x2 (B.lam t) ρ s * zU B k t s ^ 2)
      (Icc (Real.log 28) (supTop B t)) := ((((isJ3_ec _ _).c0.mul continuous_x2)).continuousOn).mul czz
  have cR : ContinuousOn (fun s => (xi2 B.lam1 (B.lam t) ρ s - ecJ B.lam1 (B.lam t) 0 s * x2 (B.lam t) ρ s)
      * zU B k t s ^ 2) (Icc (Real.log 28) (supTop B t)) :=
    ((continuous_xi2.sub ((isJ3_ec _ _).c0.mul continuous_x2)).continuousOn).mul czz
  have esplit : (∫ s in Real.log 28..supTop B t, xi2 B.lam1 (B.lam t) ρ s * zU B k t s ^ 2)
      = (∫ s in Real.log 28..supTop B t, ecJ B.lam1 (B.lam t) 0 s * x2 (B.lam t) ρ s * zU B k t s ^ 2)
        + ∫ s in Real.log 28..supTop B t, (xi2 B.lam1 (B.lam t) ρ s - ecJ B.lam1 (B.lam t) 0 s * x2 (B.lam t) ρ s)
          * zU B k t s ^ 2 := by
    rw [← intervalIntegral.integral_add (cA.intervalIntegrable_of_Icc hab) (cR.intervalIntegrable_of_Icc hab)]
    congr 1; funext s; ring
  have hA : (∫ s in Real.log 28..supTop B t, ecJ B.lam1 (B.lam t) 0 s * x2 (B.lam t) ρ s * zU B k t s ^ 2)
      ≤ kap2T * Nsq B ρ t k := by
    unfold Nsq
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (cA.intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul ((continuous_xi.continuousOn).mul czz)).intervalIntegrable_of_Icc hab) fun s hs => ?_
    have h2 := x2_le (lam := B.lam t) (ρ := ρ) hQ (g_wt H hs.1)
    have := mul_le_mul_of_nonneg_left h2 (ecJ0_nonneg (lam1 := B.lam1) (lam := B.lam t) s)
    have hz := sq_nonneg (zU B k t s)
    simp only [xi]
    nlinarith [mul_le_mul_of_nonneg_right this hz]
  have hR := int_split3 (f := fun s => (xi2 B.lam1 (B.lam t) ρ s - ecJ B.lam1 (B.lam t) 0 s * x2 (B.lam t) ρ s)
      * zU B k t s ^ 2)
    (g1 := fun s => 2 * (epsU s * thPhi B ρ t s * |rhoIn (sRho B ρ t - Real.log 56) gU s| * zU B k t s ^ 2))
    (g3 := fun s => 2 * (epsU s * thPhi B ρ t s * |rhoOut (Real.log (253 * B.lam1 / ρ)) gU (vSh B t) s|
      * zU B k t s ^ 2))
    g_am (g_mo H) (g_ob H) cR
    (continuousOn_const.mul (((cT.mul (OC.continuous_rhoIn _).abs).continuousOn).mul
      (czz.mono (Icc_subset_Icc le_rfl ((g_mo H).trans (g_ob H))))))
    (continuousOn_const.mul (((cT.mul (continuous_rhoOut _ _).abs).continuousOn).mul
      (czz.mono (Icc_subset_Icc (g_am.trans (g_mo H)) le_rfl))))
    (fun s hs => by
      rw [xi2_inner H.h1 H.hl H.hle hs, x0_eq_thPhi]
      have hp : 0 ≤ epsU s * thPhi B ρ t s := by rw [← x0_eq_thPhi]; exact (x0_pos s).le
      have := le_abs_self (rhoIn (Real.log (ρ / B.lam t) - Real.log 56) gU s)
      have hz := sq_nonneg (zU B k t s)
      unfold sRho
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hp hz)])
    (fun s hs => by rw [(mid_zero H.h1 H.hl (Ioo_subset_Icc_self hs)).1]; simp)
    (fun s hs => by
      rw [xi2_outer H.h1 H.hl H.hle hρ0 hs, x0_eq_thPhi]
      have hp : 0 ≤ epsU s * thPhi B ρ t s := by rw [← x0_eq_thPhi]; exact (x0_pos s).le
      have := le_abs_self (rhoOut (Real.log (253 * B.lam1 / ρ)) gU (Real.log (B.lam1 / B.lam t)) s)
      have hz := sq_nonneg (zU B k t s)
      unfold vSh
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hp hz)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hR
  unfold Nsq at hA ⊢; unfold Rin Rout
  rw [esplit] at h
  linarith

end Glob

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BGL.glob_cs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms glob_cs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BGL.glob_l4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms glob_l4
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BGL.glob_s33' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms glob_s33
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.BGL.glob_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms glob_interp

end CWFlow.Hairclip.Step3.LemmaU.PU.BGL
