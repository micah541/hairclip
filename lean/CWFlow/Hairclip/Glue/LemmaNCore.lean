import CWFlow.Hairclip.LemmaU.WindowSob
import CWFlow.Hairclip.LemmaU.Profile

/-!
# Lemma N (H-O derived), generic part (`lemmaU_v44.tex:392–399`, `LU:392`)

`∫_O (z^A_k)² ds ≤ N̄_k²` on the outer annulus `O = {350 ≤ y ≤ 700}` of (A) (`SA.outerL2`), from

* B3U(a) at the level `2B̂` (window energies of launched centres, `energyU … ≤ 2 Bh j`);
* Lemma dU (`|∂_s^k δU| ≤ p^k c_δU y^p`, `LemmaU.lemma_dU`, from the four Lemma dU inputs);
* the regularity of `v` on the window range (`LemmaU.regularity_of_smooth`);
* **the zone-III part** (`r ≥ r_χλ₁`, `s ≥ cIII`) as an explicit premise `hZ3` (D5a, Z2/Z3 of `LU:396`).

Proof as `LU:396`: the part `s ∈ [ln 350, cIII]` has `s`-length `≤ ln 2 < 2ℓ₁` and is covered by two launched windows
(`cover2`); on each, `z^A_k = z_k + ∂^k δU` (`sDer_vA_eq`) and
`∫ (z^A_k)² ≤ (√(2B̂_k/w) + p^k c_δU 700^p √ℓ₁)²` (`window_vA_le`, weighted AM–GM with the optimal weight instead of
Minkowski). Here `w = wExU = W(0)` is the **exact** window minimum of `W` (`WU_ge_wEx`): with `w_min = 0.73492`
(`LemmaU.wminU`) Lemma N fails at the certified literal `N2supR` (gate `TAKEOVER/LN/gate/ln_gate.py`).

Main result: `lemmaN_at`. No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/LN/`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.LN

open CWFlow.Hairclip Step3 LemmaU

/-! ### The exact window minimum -/

/-- `W(0) = W(ℓ₁) = (e^{−6/5} + 1 + e^{−6/5}·16/81)⁻¹ = 0.73492159622…`, the minimum of `W` on `[0, ℓ₁]`. -/
def wExU : ℝ := (Real.exp (-(6 / 5)) + 1 + Real.exp (-(6 / 5)) * (16 / 81))⁻¹

theorem WU_zero_eq : WU 0 = wExU := by
  rw [WU_eq]; simp [wExU]

theorem wExU_pos : 0 < wExU := by unfold wExU; positivity

theorem wminU_le_wExU : wminU ≤ wExU := WU_zero_ge.trans_eq WU_zero_eq

/-- `W ≥ W(0)` on `[0, ℓ₁]` (convexity of the denominator, as `LemmaU.WU_ge_wmin`). -/
theorem WU_ge_wEx {σ : ℝ} (hσ : σ ∈ Icc 0 ell1) : wExU ≤ WU σ := by
  have hx1 : 1 ≤ Real.exp (4 * σ) := Real.one_le_exp (by linarith [hσ.1])
  have hx2 : Real.exp (4 * σ) ≤ 81 / 16 := by
    rw [← exp_four_ell1]; exact Real.exp_le_exp.mpr (by linarith [hσ.2])
  have hc := Real.exp_pos (-(6 / 5))
  rw [WU_eq]
  unfold wExU
  set c := Real.exp (-(6 / 5))
  set x := Real.exp (4 * σ)
  have hxp : 0 < x := by linarith
  have hQ : c / x + 1 + c * (16 / 81) * x ≤ c + 1 + c * (16 / 81) := by
    have : c / x + c * (16 / 81) * x ≤ c + c * (16 / 81) := by
      rw [div_add' _ _ _ hxp.ne', div_le_iff₀ hxp]
      nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2))]
    linarith
  exact inv_anti₀ (by positivity) hQ

/-! ### Window energy with a general lower bound `w` of `W` -/

theorem PsiU_window_ge_w {lam1 lam ρ s w : ℝ} (hwW : ∀ σ ∈ Icc 0 ell1, w ≤ WU σ)
    (h1 : 0 < lam1) (hl : 0 < lam) (h56 : 56 ≤ Real.exp s) (hr : lam * Real.exp s ≤ rChi * lam1)
    (hσ : s - Real.log (ρ / lam) ∈ Icc 0 ell1) : w ≤ PsiU lam1 lam ρ s := by
  unfold PsiU
  rw [etaU_of_ge h56, chiU_of_le h1 (by positivity) hr]
  have hW := hwW _ hσ
  have hD := DU_ge_one s
  have hp := phiU_ge_one s
  calc w ≤ WU (s - Real.log (ρ / lam)) := hW
    _ = 1 ^ 2 * 1 ^ 2 * WU (s - Real.log (ρ / lam)) * 1 * 1 := by ring
    _ ≤ 1 ^ 2 * 1 ^ 2 * WU (s - Real.log (ρ / lam)) * DU s * phiU s := by
      have := (WU_pos (s - Real.log (ρ / lam))).le
      gcongr

/-- `LemmaU.window_energy_le` with a general window lower bound `w` (here `wExU`). -/
theorem window_energy_le_w {lam1 lam ρ w : ℝ} {v : ℝ → ℝ} {j : ℕ} (hwW : ∀ σ ∈ Icc 0 ell1, w ≤ WU σ)
    (hw : 0 < w) (h1 : 0 < lam1) (hl : 0 < lam)
    (hρ56 : 56 * lam ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * lam1)
    (hG : ContinuousOn (sDer j v) (Icc (Real.log (ρ / lam)) (Real.log (ρ / lam) + ell1)))
    (hint : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * lam1 / lam))) :
    (∫ s in Real.log (ρ / lam)..Real.log (ρ / lam) + ell1, sDer j v s ^ 2)
      ≤ energyU lam1 lam ρ v j / w := by
  have hρ : 0 < ρ := by linarith [mul_pos (show (0 : ℝ) < 56 by norm_num) hl]
  have hρl : 0 < ρ / lam := div_pos hρ hl
  set a := Real.log (ρ / lam) with ha
  have hexpell : Real.exp ell1 = 3 / 2 := Real.exp_log (by norm_num)
  have hexpa : Real.exp a = ρ / lam := Real.exp_log hρl
  have hexpb : Real.exp (a + ell1) = 3 / 2 * (ρ / lam) := by rw [Real.exp_add, hexpa, hexpell]; ring
  have h56 : 56 ≤ ρ / lam := by rw [le_div_iff₀ hl]; linarith
  have ha28 : Real.log 28 ≤ a := Real.log_le_log (by norm_num) (by linarith)
  have hell := ell1_pos
  have hb : a + ell1 ≤ Real.log (379.5 * lam1 / lam) := by
    rw [ha, ell1, ← Real.log_mul hρl.ne' (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
    have := rChi_mul
    nlinarith
  have hab : a ≤ a + ell1 := by linarith
  have hsub : Set.uIcc a (a + ell1) ⊆ Set.uIcc (Real.log 28) (Real.log (379.5 * lam1 / lam)) := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha28.trans (hab.trans hb))]
    exact Set.Icc_subset_Icc ha28 hb
  have hint' : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume a (a + ell1) :=
    hint.mono_set hsub
  have hG2 : IntervalIntegrable (fun s => sDer j v s ^ 2) volume a (a + ell1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact (hG.pow 2)
  have hpt : ∀ s ∈ Icc a (a + ell1), w * sDer j v s ^ 2 ≤ PsiU lam1 lam ρ s * sDer j v s ^ 2 := by
    intro s hs
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine PsiU_window_ge_w hwW h1 hl ?_ ?_ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · calc (56 : ℝ) ≤ ρ / lam := h56
        _ = Real.exp a := hexpa.symm
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
    · calc lam * Real.exp s ≤ lam * Real.exp (a + ell1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) hl.le
        _ = 3 / 2 * ρ := by rw [hexpb]; field_simp
        _ ≤ rChi * lam1 := hρχ
  have hmono : (∫ s in a..a + ell1, w * sDer j v s ^ 2)
      ≤ ∫ s in a..a + ell1, PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
    intervalIntegral.integral_mono_on hab (hG2.const_mul w) hint' hpt
  have hbig : (∫ s in a..a + ell1, PsiU lam1 lam ρ s * sDer j v s ^ 2) ≤ energyU lam1 lam ρ v j := by
    unfold energyU
    have hnn : ∀ s, 0 ≤ PsiU lam1 lam ρ s * sDer j v s ^ 2 := fun s =>
      mul_nonneg (PsiU_nonneg _ _ _ _) (sq_nonneg _)
    have hi2 : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
        (a + ell1) (Real.log (379.5 * lam1 / lam)) := hint.mono_set (by
      rw [Set.uIcc_of_le hb, Set.uIcc_of_le (ha28.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
    have hi3 : IntervalIntegrable (fun s => PsiU lam1 lam ρ s * sDer j v s ^ 2) volume
        (Real.log 28) a := hint.mono_set (by
      rw [Set.uIcc_of_le ha28, Set.uIcc_of_le (ha28.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have e1 := intervalIntegral.integral_add_adjacent_intervals hi3 hint'
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi3.trans hint') hi2
    have n1 : 0 ≤ ∫ s in Real.log 28..a, PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
      intervalIntegral.integral_nonneg ha28 fun s _ => hnn s
    have n2 : 0 ≤ ∫ s in a + ell1..Real.log (379.5 * lam1 / lam), PsiU lam1 lam ρ s * sDer j v s ^ 2 :=
      intervalIntegral.integral_nonneg hb fun s _ => hnn s
    linarith
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [le_div_iff₀ hw]
  linarith

/-! ### `z^A_k = z_k + ∂^k δU` -/

theorem deltaU_exp_contDiff {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) :
    ContDiff ℝ ∞ (fun s => deltaU B τ (Real.exp s)) := by
  rw [show (fun s => deltaU B τ (Real.exp s)) = fun s =>
      cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) - B.alpha τ) *
        Real.exp (pExp * s) from funext fun s => deltaU_exp h1 hl s]
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)

theorem sDer_vA_eq {B : BSData} {τ s : ℝ} {k : ℕ} (hk : k ≤ 3) (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
    (hv : ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s) :
    sDer k (B.vA τ) s = sDer k (B.v τ) s + sDer k (deltaU B τ) s := by
  unfold sDer
  have hfun : (fun s => B.vA τ (Real.exp s)) =
      (fun s => B.v τ (Real.exp s)) + (fun s => deltaU B τ (Real.exp s)) := by
    funext s; simp only [Pi.add_apply]; have := vA_sub_v B τ (Real.exp s); linarith
  rw [hfun]
  exact iteratedDeriv_add (hv.of_le (by exact_mod_cast hk))
    ((deltaU_exp_contDiff h1 hl).contDiffAt.of_le (by exact_mod_cast le_top))

theorem sDer_deltaU_continuous {B : BSData} {τ : ℝ} (k : ℕ) (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) :
    Continuous (sDer k (deltaU B τ)) := by
  show Continuous (iteratedDeriv k (fun s => deltaU B τ (Real.exp s)))
  exact (deltaU_exp_contDiff h1 hl).continuous_iteratedDeriv k (by exact_mod_cast le_top)

/-! ### One window -/

/-- `(x + y)² ≤ (1 + t)x² + (1 + 1/t)y²` for `t > 0`. -/
theorem sq_add_le_weighted (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
  have h : (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 - (x + y) ^ 2 = (t * x - y) ^ 2 / t := by
    field_simp; ring
  have : 0 ≤ (t * x - y) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  linarith

/-- **One window**: on `[ln(ρ/λ), ln(ρ/λ) + ℓ₁]`, `∫ (z^A_k)² ≤ (√(E/w) + M√ℓ₁)²` when `𝔈^ρ_k ≤ E`,
`|∂^k δU| ≤ M` and `v` is `C³` there. -/
theorem window_vA_le {B : BSData} {τ ρ E M : ℝ} {k : ℕ} (hk : k ≤ 2)
    (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hρ56 : 56 * B.lam τ ≤ ρ) (hρχ : 3 / 2 * ρ ≤ rChi * B.lam1)
    (hv : ∀ s ∈ Icc (Real.log (ρ / B.lam τ)) (Real.log (ρ / B.lam τ) + ell1),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer k (B.v τ) s ^ 2) volume
      (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)))
    (hE : energyU B.lam1 (B.lam τ) ρ (B.v τ) k ≤ E) (hE0 : 0 < E) (hM0 : 0 < M)
    (hM : ∀ s ∈ Icc (Real.log (ρ / B.lam τ)) (Real.log (ρ / B.lam τ) + ell1), |sDer k (deltaU B τ) s| ≤ M) :
    (∫ s in Real.log (ρ / B.lam τ)..Real.log (ρ / B.lam τ) + ell1, sDer k (B.vA τ) s ^ 2)
      ≤ (√(E / wExU) + M * √ell1) ^ 2 := by
  set a := Real.log (ρ / B.lam τ) with ha
  have hell := ell1_pos
  have hab : a ≤ a + ell1 := by linarith
  have hw := wExU_pos
  set f := sDer k (B.v τ) with hf
  set g := sDer k (deltaU B τ) with hg
  have hfc : ContinuousOn f (Icc a (a + ell1)) := fun s hs =>
    (sDer_continuousAt (k := k) (by omega) (hv s hs)).continuousWithinAt
  have hgc : Continuous g := sDer_deltaU_continuous k h1 hl
  have heq : ∀ s ∈ Icc a (a + ell1), sDer k (B.vA τ) s = f s + g s := fun s hs =>
    sDer_vA_eq (by omega) h1 hl (hv s hs)
  -- the two pieces
  have hF : (∫ s in a..a + ell1, f s ^ 2) ≤ E / wExU :=
    (window_energy_le_w (fun σ hσ => WU_ge_wEx hσ) hw h1 hl hρ56 hρχ hfc hint).trans
      (div_le_div_of_nonneg_right hE hw.le)
  have hfi : IntervalIntegrable (fun s => f s ^ 2) volume a (a + ell1) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; exact hfc.pow 2
  have hgi : IntervalIntegrable (fun s => g s ^ 2) volume a (a + ell1) :=
    (hgc.pow 2).intervalIntegrable _ _
  have hG : (∫ s in a..a + ell1, g s ^ 2) ≤ M ^ 2 * ell1 := by
    have := intervalIntegral.integral_mono_on hab hgi (intervalIntegrable_const (c := M ^ 2))
      (fun s hs => by
        have h := hM s hs
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    simpa [intervalIntegral.integral_const, mul_comm] using this
  -- weighted AM–GM with t = M√ℓ₁ / √(E/w)
  set X := √(E / wExU) with hX
  set m := M * √ell1 with hm
  have hX0 : 0 < X := Real.sqrt_pos.2 (div_pos hE0 hw)
  have hm0 : 0 < m := mul_pos hM0 (Real.sqrt_pos.2 hell)
  set t := m / X with ht
  have ht0 : 0 < t := div_pos hm0 hX0
  have hXX : X ^ 2 = E / wExU := Real.sq_sqrt (div_pos hE0 hw).le
  have hmm : m ^ 2 = M ^ 2 * ell1 := by rw [hm, mul_pow, Real.sq_sqrt hell.le]
  have hpt : ∀ s ∈ Icc a (a + ell1),
      sDer k (B.vA τ) s ^ 2 ≤ (1 + t) * f s ^ 2 + (1 + 1 / t) * g s ^ 2 := fun s hs => by
    rw [heq s hs]; exact sq_add_le_weighted _ _ ht0
  have hvAi : IntervalIntegrable (fun s => sDer k (B.vA τ) s ^ 2) volume a (a + ell1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ((hfc.add hgc.continuousOn).pow 2).congr fun s hs => by
      simp only [Pi.pow_apply, Pi.add_apply, heq s hs]
  have hmono := intervalIntegral.integral_mono_on hab hvAi
    ((hfi.const_mul (1 + t)).add (hgi.const_mul (1 + 1 / t))) hpt
  rw [intervalIntegral.integral_add (hfi.const_mul (1 + t)) (hgi.const_mul (1 + 1 / t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h1t : 0 ≤ 1 + t := by linarith
  have h1t' : 0 ≤ 1 + 1 / t := by positivity
  have hfin : (1 + t) * (E / wExU) + (1 + 1 / t) * (M ^ 2 * ell1) = (X + m) ^ 2 := by
    rw [← hXX, ← hmm, ht]; field_simp; ring
  calc (∫ s in a..a + ell1, sDer k (B.vA τ) s ^ 2)
      ≤ (1 + t) * (∫ s in a..a + ell1, f s ^ 2) + (1 + 1 / t) * ∫ s in a..a + ell1, g s ^ 2 := hmono
    _ ≤ (1 + t) * (E / wExU) + (1 + 1 / t) * (M ^ 2 * ell1) := by gcongr
    _ = (X + m) ^ 2 := hfin

/-! ### Two windows cover `[ln 350, ln Y]` -/

theorem log_add_ell1 {x : ℝ} (hx : 0 < x) : Real.log x + ell1 = Real.log (3 / 2 * x) := by
  rw [ell1, ← Real.log_mul hx.ne' (by norm_num)]; ring_nf

/-- A nonnegative function continuous on `[ln 233, ln Y]` (`350 ≤ Y ≤ 700`) whose integrals over the windows
`[a, a + ℓ₁] ⊆ [ln 233, ln Y]` are `≤ Q` has `∫_{ln 350}^{ln Y} ≤ 2Q`. -/
theorem cover2 {g : ℝ → ℝ} {Y Q : ℝ} (hg0 : ∀ s, 0 ≤ g s)
    (hgc : ContinuousOn g (Icc (Real.log 233) (Real.log Y))) (h350 : 350 ≤ Y) (h700 : Y ≤ 700)
    (hw : ∀ a, Real.log 233 ≤ a → a + ell1 ≤ Real.log Y → ∫ s in a..a + ell1, g s ≤ Q) :
    ∫ s in Real.log 350..Real.log Y, g s ≤ 2 * Q := by
  have hY0 : 0 < Y := by linarith
  have hell := ell1_pos
  set b := Real.log Y - ell1 with hb
  have hbY : b + ell1 = Real.log Y := by ring
  have hb233 : Real.log 233 ≤ b := by
    have : Real.log 233 + ell1 ≤ Real.log Y := by
      rw [log_add_ell1 (by norm_num)]; exact Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hb350 : b ≤ Real.log 350 + ell1 := by
    have : Real.log Y ≤ Real.log 350 + ell1 + ell1 := by
      rw [log_add_ell1 (by norm_num), log_add_ell1 (by norm_num)]
      exact Real.log_le_log hY0 (by linarith)
    linarith
  have h233_350 : Real.log 233 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have h350Y : Real.log 350 ≤ Real.log Y := Real.log_le_log (by norm_num) h350
  have hint : ∀ c d, Real.log 233 ≤ c → c ≤ d → d ≤ Real.log Y → IntervalIntegrable g volume c d := by
    intro c d hc hcd hd
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hcd]; exact hgc.mono (Icc_subset_Icc hc hd)
  have hQb : ∫ s in b..b + ell1, g s ≤ Q := hw b hb233 hbY.le
  have hQ0 : 0 ≤ Q := (intervalIntegral.integral_nonneg (by linarith) fun s _ => hg0 s).trans hQb
  have hae : ∀ c d, 0 ≤ᵐ[volume.restrict (Ioc c d)] g := fun c d =>
    Filter.Eventually.of_forall fun s => hg0 s
  rcases le_or_gt b (Real.log 350) with hcase | hcase
  · -- `[ln 350, ln Y] ⊆ [b, b + ℓ₁]`
    have := intervalIntegral.integral_mono_interval hcase h350Y (le_of_eq hbY.symm) (hae b (b + ell1))
      (hint b (b + ell1) hb233 (by linarith) hbY.le)
    rw [hbY] at this
    have hQb' : ∫ s in b..Real.log Y, g s ≤ Q := by rw [← hbY]; exact hQb
    linarith
  · have hs := intervalIntegral.integral_add_adjacent_intervals
      (hint (Real.log 350) b h233_350 hcase.le (by linarith)) (hint b (Real.log Y) hb233 (by linarith) le_rfl)
    have h1 : ∫ s in Real.log 350..b, g s ≤ ∫ s in Real.log 350..Real.log 350 + ell1, g s :=
      intervalIntegral.integral_mono_interval le_rfl hcase.le hb350 (hae _ _)
        (hint _ _ h233_350 (by linarith) (by linarith))
    have h2 := hw (Real.log 350) h233_350 (by linarith)
    have h3 : ∫ s in b..Real.log Y, g s ≤ Q := by rw [← hbY]; exact hQb
    linarith

/-! ### Lemma N -/

/-- The lower end of the zone-III part of `O` in `s = ln y`: `max(ln 350, min(ln 700, ln(r_χλ₁/λ)))`. -/
def cIII (B : BSData) (τ : ℝ) : ℝ :=
  max (Real.log 350) (min (Real.log 700) (Real.log (rChi * B.lam1 / B.lam τ)))

/-- The `δU` term `p^k c_δU 700^p √ℓ₁` of Lemma N (exact `c_δU`, `LemmaU.cdU`). -/
def dUterm (k : ℕ) : ℝ := pExp ^ k * cdU * (700 : ℝ) ^ pExp * √ell1

/-- **The inner part of Lemma N**: `2(√(2B̂_k/w) + p^k c_δU 700^p √ℓ₁)²`, `w = W(0)` exact. -/
def innerN (Bh : ℕ → ℝ) (k : ℕ) : ℝ := 2 * (√(2 * Bh k / wExU) + dUterm k) ^ 2

theorem cdU_pos : 0 < cdU := by
  norm_num [cdU, MdU, cU, pExp, SA.betabar, SA.DL, alpha1, SA.abar]

theorem dUterm_pos (k : ℕ) : 0 < dUterm k := by
  unfold dUterm
  have : (0 : ℝ) < pExp := by norm_num [pExp]
  have := Real.sqrt_pos.2 ell1_pos
  have : (0 : ℝ) < (700 : ℝ) ^ pExp := Real.rpow_pos_of_pos (by norm_num) _
  have := cdU_pos
  positivity

theorem innerN_nonneg (Bh : ℕ → ℝ) (k : ℕ) : 0 ≤ innerN Bh k := by unfold innerN; positivity

/-- A launched centre from the window geometry: `56λ(τ) ≤ ρ ≤ r_χλ₁`, `λ` continuous and `≤ λ₁` on `[τ₁, τ]`
(late centres by the intermediate value theorem). -/
theorem launched_of_window {B : BSData} {τ ρ : ℝ} (hτ : B.τ₁ ≤ τ) (hl : 0 < B.lam τ)
    (hlc : ContinuousOn B.lam (Icc B.τ₁ τ)) (h56 : 56 * B.lam τ ≤ ρ) (hχ : ρ ≤ rChi * B.lam1) :
    Launched B.lam1 B.lam B.τ₁ τ ρ := by
  refine ⟨by linarith, hχ, ?_⟩
  rcases le_or_gt (56 * B.lam1) ρ with h | h
  · exact Or.inl h
  · right
    have hiv := intermediate_value_Icc' hτ hlc
    have hmem : ρ / 56 ∈ Icc (B.lam τ) (B.lam B.τ₁) := by
      constructor
      · rw [le_div_iff₀ (by norm_num)]; linarith
      · show ρ / 56 ≤ B.lam1
        rw [div_le_iff₀ (by norm_num)]; linarith
    obtain ⟨τρ, hτρ, he⟩ := hiv hmem
    exact ⟨τρ, hτρ, by rw [he]; ring⟩

/-- **Lemma N at one time** (`LU:392–399`), generic data. Premises: the four Lemma dU inputs on `[τ₁, σ]`; the regularity of `v` (`LemmaU.regularity_of_smooth`); **B3U(a)** at `τ` at the level `2Bh`; and the
**zone-III part** `hZ3` (D5a) with bound `nIII`. Conclusion: `∫_O (z^A_k)² ≤ innerN Bh k + nIII`. -/
theorem lemmaN_at {B : BSData} {σ τ : ℝ} {Bh : ℕ → ℝ} {nIII : ℝ} {k : ℕ} (hk : k ≤ 2)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ) (hαm : alphaMod_input B σ)
    (hτ : τ ∈ Icc B.τ₁ σ)
    (hv : ∀ s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)),
      ContDiffAt ℝ 3 (fun s => B.v τ (Real.exp s)) s)
    (hint : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      IntervalIntegrable (fun s => PsiU B.lam1 (B.lam τ) ρ s * sDer j (B.v τ) s ^ 2) volume
        (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)))
    (hE : ∀ ρ, Launched B.lam1 B.lam B.τ₁ τ ρ → ∀ j < 3,
      energyU B.lam1 (B.lam τ) ρ (B.v τ) j ≤ 2 * Bh j)
    (hBh : 0 < Bh k)
    (hZ3 : ∫ s in cIII B τ..Real.log 700, sDer k (B.vA τ) s ^ 2 ≤ nIII)
    (hn : 0 ≤ innerN Bh k + nIII) :
    SA.outerL2 (B.vA τ) k ≤ innerN Bh k + nIII := by
  have h1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hl : 0 < B.lam τ := hpos τ hτ
  have hlc : ContinuousOn B.lam (Icc B.τ₁ τ) :=
    (lam_continuousOn hF).mono (Icc_subset_Icc_right hτ.2)
  set g : ℝ → ℝ := fun s => sDer k (B.vA τ) s ^ 2 with hgdef
  have hg0 : ∀ s, 0 ≤ g s := fun s => sq_nonneg _
  have h350 : Real.log 350 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hc1 : Real.log 350 ≤ cIII B τ := le_max_left _ _
  have hc2 : cIII B τ ≤ Real.log 700 := max_le h350 (min_le_left _ _)
  unfold SA.outerL2
  by_cases hI : IntervalIntegrable g volume (Real.log 350) (Real.log 700)
  swap
  · rw [intervalIntegral.integral_undef hI]; exact hn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI.mono_set (by rw [uIcc_of_le hc1, uIcc_of_le h350]; exact Icc_subset_Icc le_rfl hc2))
    (hI.mono_set (by rw [uIcc_of_le hc2, uIcc_of_le h350]; exact Icc_subset_Icc hc1 le_rfl))
  show (∫ s in Real.log 350..Real.log 700, g s) ≤ _
  rw [← hsplit]
  have hZ3' : ∫ s in cIII B τ..Real.log 700, g s ≤ nIII := hZ3
  suffices hin : ∫ s in Real.log 350..cIII B τ, g s ≤ innerN Bh k by linarith
  rcases eq_or_lt_of_le hc1 with heq | hlt
  · rw [← heq, intervalIntegral.integral_same]; exact innerN_nonneg Bh k
  -- the inner part: `cIII = ln Y`, `Y = min(700, r_χλ₁/λ) > 350`
  have hcm : cIII B τ = min (Real.log 700) (Real.log (rChi * B.lam1 / B.lam τ)) := by
    have hm : Real.log 350 < min (Real.log 700) (Real.log (rChi * B.lam1 / B.lam τ)) := by
      rcases lt_max_iff.1 hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    exact max_eq_right hm.le
  set Y := Real.exp (cIII B τ) with hYdef
  have hlogY : Real.log Y = cIII B τ := Real.log_exp _
  have hY0 : 0 < Y := Real.exp_pos _
  have hY350 : 350 < Y := by
    rw [← Real.exp_log (show (0 : ℝ) < 350 by norm_num)]; exact Real.exp_lt_exp.2 hlt
  have hY700 : Y ≤ 700 := by
    rw [← Real.exp_log (show (0 : ℝ) < 700 by norm_num)]; exact Real.exp_le_exp.2 hc2
  have hχpos : 0 < rChi * B.lam1 / B.lam τ := by unfold rChi; positivity
  have hYχ' : cIII B τ ≤ Real.log (rChi * B.lam1 / B.lam τ) := by rw [hcm]; exact min_le_right _ _
  have hYχ : B.lam τ * Y ≤ rChi * B.lam1 := by
    have : Y ≤ rChi * B.lam1 / B.lam τ := by
      rw [hYdef, ← Real.exp_log hχpos]; exact Real.exp_le_exp.2 hYχ'
    rw [le_div_iff₀ hl] at this; linarith
  -- regularity on `[ln 233, ln Y]`
  have hsub : ∀ s ∈ Icc (Real.log 233) (Real.log Y),
      s ∈ Icc (Real.log 56) (Real.log (rChi * B.lam1 / B.lam τ)) := fun s hs =>
    ⟨(Real.log_le_log (by norm_num) (by norm_num)).trans hs.1, hs.2.trans (hlogY ▸ hYχ')⟩
  have hgc : ContinuousOn g (Icc (Real.log 233) (Real.log Y)) := by
    have hf : ContinuousOn (fun s => (sDer k (B.v τ) s + sDer k (deltaU B τ) s) ^ 2)
        (Icc (Real.log 233) (Real.log Y)) := by
      refine ContinuousOn.pow (ContinuousOn.add (fun s hs => ?_)
        (sDer_deltaU_continuous k h1 hl).continuousOn) 2
      exact (sDer_continuousAt (k := k) (by omega) (hv s (hsub s hs))).continuousWithinAt
    exact hf.congr fun s hs => by
      show sDer k (B.vA τ) s ^ 2 = _
      rw [sDer_vA_eq (k := k) (by omega) h1 hl (hv s (hsub s hs))]
  -- the window bound
  have hp : (0 : ℝ) < pExp := by norm_num [pExp]
  have hwin : ∀ a, Real.log 233 ≤ a → a + ell1 ≤ Real.log Y →
      ∫ s in a..a + ell1, g s ≤ (√(2 * Bh k / wExU) + pExp ^ k * cdU * (700 : ℝ) ^ pExp * √ell1) ^ 2 := by
    intro a ha hb
    set ρ := B.lam τ * Real.exp a with hρ
    have hρa : Real.log (ρ / B.lam τ) = a := by
      rw [hρ, mul_div_cancel_left₀ _ hl.ne', Real.log_exp]
    have hexpa : 233 ≤ Real.exp a := by
      rw [← Real.exp_log (show (0 : ℝ) < 233 by norm_num)]; exact Real.exp_le_exp.2 ha
    have hρ56 : 56 * B.lam τ ≤ ρ := by rw [hρ]; nlinarith
    have hexpb : Real.exp (a + ell1) = 3 / 2 * Real.exp a := by
      rw [Real.exp_add, show Real.exp ell1 = 3 / 2 from Real.exp_log (by norm_num)]; ring
    have hexpY : Real.exp (a + ell1) ≤ Y := by rw [← Real.exp_log hY0]; exact Real.exp_le_exp.2 hb
    have hρχ : 3 / 2 * ρ ≤ rChi * B.lam1 := by
      have : 3 / 2 * ρ = B.lam τ * Real.exp (a + ell1) := by rw [hexpb, hρ]; ring
      rw [this]; exact (mul_le_mul_of_nonneg_left hexpY hl.le).trans hYχ
    have hL := launched_of_window hτ.1 hl hlc hρ56 (by
      have : ρ ≤ 3 / 2 * ρ := by nlinarith [mul_pos hl (Real.exp_pos a)]
      linarith)
    have hwsub : ∀ s ∈ Icc (Real.log (ρ / B.lam τ)) (Real.log (ρ / B.lam τ) + ell1),
        s ∈ Icc (Real.log 233) (Real.log Y) := fun s hs => by
      rw [hρa] at hs; exact ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hM : ∀ s ∈ Icc (Real.log (ρ / B.lam τ)) (Real.log (ρ / B.lam τ) + ell1),
        |sDer k (deltaU B τ) s| ≤ pExp ^ k * cdU * (700 : ℝ) ^ pExp := by
      intro s hs
      have hsY := (hwsub s hs).2
      have h := lemma_dU hF hpos hab hαm hτ k (Real.exp_pos s)
      rw [Real.log_exp] at h
      refine h.trans ?_
      have hes : Real.exp s ≤ 700 := by
        rw [← Real.exp_log (show (0 : ℝ) < 700 by norm_num)]
        exact Real.exp_le_exp.2 (hsY.trans (Real.log_le_log hY0 hY700))
      have : Real.exp s ^ pExp ≤ (700 : ℝ) ^ pExp := Real.rpow_le_rpow (Real.exp_pos s).le hes hp.le
      have hc : 0 ≤ pExp ^ k * cdU := mul_nonneg (pow_nonneg hp.le k) cdU_pos.le
      exact mul_le_mul_of_nonneg_left this hc
    have hM0 : 0 < pExp ^ k * cdU * (700 : ℝ) ^ pExp :=
      mul_pos (mul_pos (pow_pos hp k) cdU_pos) (Real.rpow_pos_of_pos (by norm_num) _)
    have hW := window_vA_le hk h1 hl hρ56 hρχ (fun s hs => hv s (hsub s (hwsub s hs)))
      (hint ρ hL k (by omega)) (hE ρ hL k (by omega)) (by linarith) hM0 hM
    rw [hρa] at hW
    exact hW
  have hc := cover2 hg0 hgc hY350.le hY700 hwin
  rw [hlogY] at hc
  calc (∫ s in Real.log 350..cIII B τ, g s)
      ≤ 2 * (√(2 * Bh k / wExU) + pExp ^ k * cdU * (700 : ℝ) ^ pExp * √ell1) ^ 2 := hc
    _ = innerN Bh k := by rw [innerN, dUterm]

/-- info: 'CWFlow.Hairclip.Glue.LN.WU_ge_wEx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WU_ge_wEx

/-- info: 'CWFlow.Hairclip.Glue.LN.window_vA_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms window_vA_le

/-- info: 'CWFlow.Hairclip.Glue.LN.cover2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover2

/-- info: 'CWFlow.Hairclip.Glue.LN.lemmaN_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaN_at

end CWFlow.Hairclip.Glue.LN
