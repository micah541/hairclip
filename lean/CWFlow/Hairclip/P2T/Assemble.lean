import CWFlow.Hairclip.P2T.Cert
import CWFlow.Hairclip.P2T.FlowArc
import CWFlow.Hairclip.Main.StatementPi

/-!
# P2T 9: the hand-off from the deviation bounds and the certificate (T0–T8)

`handOff_of_near`: one time, the real flow, a scale `λ`; if its arc is `Near` the base and the certificate holds, there is a frame
`P₁ = (t, λL, ξ, α)` with `HandOffFar` and `HandOffWith`. The charts, the frame and the graph arcs are conclusions.
-/

open Set Real Filter
open scoped Topology ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace CWFlow.Hairclip.P2T

open CWFlow.Curve CWFlow.Hairclip Step3 MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ### Tip part -/

/-- What the tip part gives for one frame. -/
structure TipOut (S : Shrinker) (D : SlowData) (c : ℝ → ℂ) (P : ℝ → ℝ) (φ0 : ℝ → ℝ) (r δ : ℝ → ℝ) (q : Fin 3 → ℝ) (u y : ℝ → ℝ) : Prop where
  chart : IsTipChart S (fun θ => zF q (c θ)) 60 u (fun σ => P (y σ))
  y0 : y 0 = 0
  y_cont : ContinuousOn y (Icc (-60) 60)
  y_mono : StrictMonoOn y (Icc (-60) 60)
  y60 : r 60 - 2 * δ 60 * q 1 ≤ y 60
  ku : ∀ x ∈ Icc (-60 : ℝ) 60, |S.k x * u x| ≤ 1 / 2
  du : ∀ x ∈ Icc (-60 : ℝ) 60, |derivWithin u (Icc (-60) 60) x| ≤ 1
  constr : Constraints S D (wOf D (q 2) u)
  alpha : |q 2| ≤ alpha1
  lam : LamOf S D (q 2) u ≤ sqrtLam1 ^ 2

theorem tip_part {S : Shrinker} {D : SlowData} (hf3 : Continuous D.f3) {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {Am : Matrix (Fin 3) (Fin 3) ℝ}
    {r δ η d0 d1 e wc we : ℝ → ℝ} {M : ℕ → ℝ → ℝ} (C : TipCert S D b q₀ R Am r δ η d0 d1 e wc we M)
    {c : ℝ → ℂ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c 1 P φ) (hs : ∀ q : Fin 3 → ℝ, SymArc (fun θ => zF q (c θ)) P (φ 0))
    (hn : ∀ x ∈ Icc 0 b.XB, Adm b x (c (P x)) fun j => φ j x) :
    ∃ q ∈ Metric.closedBall q₀ R, ∃ u y : ℝ → ℝ, TipOut S D c P (φ 0) r δ q u y := by
  set B := Metric.closedBall q₀ R with hB
  have hv : ∀ (L w : ℝ), w / (1 / L) = w * L := fun L w => by rw [div_div_eq_mul_div, div_one]
  have hA : ∀ q ∈ B, Arc (fun θ => zF q (c θ)) (1 / q 1) P φ := fun q hq => A.frame (C.L_pos q hq) _
  have hH : ∀ q ∈ B, HalfTube S (fun θ => zF q (c θ)) (1 / q 1) P (φ 0) 60 r δ η := fun q hq => by
    have hr := fun σ hσ => (C.r_rng σ hσ).1
    have hr' := fun σ hσ => (C.r_rng σ hσ).2 q hq
    have hw : ∀ σ ∈ Icc (0 : ℝ) 60, 0 < 2 * δ σ * q 1 := fun σ hσ => mul_pos (mul_pos two_pos (C.δ_pos σ hσ)) (C.L_pos q hq)
    refine ⟨C.r_cont, C.r_odd, C.δ_pos, fun σ hσ => ?_, fun σ hσ x hx => ?_, C.η_le, fun σ hσ => (C.ku σ hσ).trans_lt (by norm_num)⟩
    · exact C.dist σ hσ q hq _ (hn (r σ) ⟨hr σ hσ, by linarith [hr' σ hσ, hw σ hσ]⟩).pos
    · rw [hv] at hx
      have h1 := abs_le.1 hx
      have h2 := hr σ hσ
      have h3 := hr' σ hσ
      have hax : |x| ∈ Icc 0 b.XB := ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩
      have h4 := C.ang σ hσ q hq x (φ 0 |x|) hx ((hn _ hax).jet 0 (by norm_num))
      by_cases h0 : 0 ≤ x
      · rwa [if_pos h0, abs_of_nonneg h0] at h4
      · rw [if_neg h0, abs_of_neg (not_le.1 h0), (hs q).φ_odd] at h4
        rwa [show -π - (-π - φ 0 x) = φ 0 x by ring] at h4
  have hex : ∀ q ∈ B, ∃ u y : ℝ → ℝ, TubeOut S (fun θ => zF q (c θ)) (1 / q 1) P (φ 0) 60 r (fun σ => δ |σ|) u y ∧ y 0 = 0 ∧
      (∀ σ ∈ Icc (-60 : ℝ) 60, |S.k σ * u σ| ≤ |S.k σ| * (3 * δ |σ|)) ∧
      (∀ σ ∈ Icc (-60 : ℝ) 60, |derivWithin u (Icc (-60) 60) σ| ≤ (1 + |S.k σ| * (3 * δ |σ|)) * Real.tan (η |σ|)) :=
    fun q hq => lemmaT_sym (hA q hq) (hs q) (by norm_num) (hH q hq)
  choose! u y hO hy0 hku hdu using hex
  have hsub : ∀ σ ∈ Icc (0 : ℝ) 60, σ ∈ Icc (-60 : ℝ) 60 := fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩
  have h00 : (0 : ℝ) ∈ Icc (-60 : ℝ) 60 := by constructor <;> norm_num
  -- the true numbers are admissible at the foot
  have hadm : ∀ q ∈ B, ∀ σ ∈ Icc (0 : ℝ) 60, TipAdm S b r δ q σ (y q σ) (c (P (y q σ))) fun j => φ j (y q σ) := fun q hq σ hσ => by
    have h1 := (hO q hq).mem σ (hsub σ hσ)
    rw [hv] at h1; simp only [abs_of_nonneg hσ.1] at h1
    have h2 : 0 ≤ y q σ := by rw [← hy0 q hq]; exact (hO q hq).y_mono.monotoneOn h00 (hsub σ hσ) hσ.1
    have h3 := (abs_le.1 h1.le).2
    exact ⟨hn _ ⟨h2, by linarith [(C.r_rng σ hσ).2 q hq]⟩, h1.le, (hO q hq).root σ (hsub σ hσ)⟩
  have hcos : ∀ q ∈ B, ∀ σ ∈ Icc (-60 : ℝ) 60, 0 < cos (φ 0 (y q σ) - thS S σ) := fun q hq σ hσ => by
    have H := (hH q hq).tube (hs q)
    exact lt_trans (by norm_num) (cos_gt_half ((H.ang σ hσ _ ((hO q hq).mem σ hσ).le).trans (H.η_le σ hσ)))
  have hchi := C.chi_rng
  have hsubx : ∀ σ ∈ Icc 0 S.xChi1, σ ∈ Icc (0 : ℝ) 60 := fun σ hσ => ⟨hσ.1, hσ.2.trans hchi.2⟩
  have hR := C.frame.R_pos
  have hq0 : q₀ ∈ B := Metric.mem_closedBall_self hR.le
  obtain ⟨q, hq, hcon⟩ := frame_exists hf3 hchi.1 C.frame (u := u)
    (fun q hq => (hO q hq).u_smooth.continuousOn.mono fun σ hσ => hsub σ (hsubx σ hσ))
    (fun q hq q' hq' σ hσ => by
      have hσ6 := hsubx σ hσ
      set qs : ℝ → Fin 3 → ℝ := fun s i => q i + s * (q' i - q i) with hqs
      have hqB : ∀ s ∈ Icc (0 : ℝ) 1, qs s ∈ B := fun s hs => by
        have := (convex_closedBall q₀ R).add_smul_sub_mem hq hq' hs
        convert this using 1
        funext i; simp [hqs]
      have key : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => u (qs s) σ)
          (duF S σ (qs s 1) (Real.tan (φ 0 (y (qs s) σ) - thS S σ)) (zF (qs s) (c (P (y (qs s) σ)))) (q' 0 - q 0) (q' 1 - q 1)) (Icc 0 1) s := by
        intro s hs
        have h := u_path (S := S) A (σ := σ) (X := q 0) (L := q 1) (a := q' 0 - q 0) (b := q' 1 - q 1) (r := r σ) (δ := δ σ) (y := fun s => y (qs s) σ)
          (fun s hs => C.L_pos _ (hqB s hs))
          (fun s hs => by have := (hO _ (hqB s hs)).mem σ (hsub σ hσ6); rw [hv] at this; simp only [abs_of_nonneg hσ.1] at this; exact this)
          (fun s hs => (hadm _ (hqB s hs) σ hσ6).foot)
          (fun s hs x hx h0 => (hO _ (hqB s hs)).uniq σ (hsub σ hσ6) x (by rw [hv]; simp only [abs_of_nonneg hσ.1]; exact hx) h0)
          (fun s hs => (hcos _ (hqB s hs) σ (hsub σ hσ6)).ne') hs
        exact h.congr_of_mem (fun p hp => (hO _ (hqB p hp)).u_eq σ) hs
      have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖duF S σ (qs s 1) (Real.tan (φ 0 (y (qs s) σ) - thS S σ)) (zF (qs s) (c (P (y (qs s) σ)))) (q' 0 - q 0) (q' 1 - q 1)
          - 1 * ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ)‖ ≤ e σ * dist q' q := fun s hs => by
        have hs' := Ico_subset_Icc_self hs
        have h1 := C.dq σ hσ _ (hqB s hs') _ _ _ (hadm _ (hqB s hs') σ hσ6)
        rw [duF_lin, Real.norm_eq_abs, one_mul]
        set K0 := duF S σ (qs s 1) (Real.tan (φ 0 (y (qs s) σ) - thS S σ)) (zF (qs s) (c (P (y (qs s) σ)))) 1 0
        set K1 := duF S σ (qs s 1) (Real.tan (φ 0 (y (qs s) σ) - thS S σ)) (zF (qs s) (c (P (y (qs s) σ)))) 0 1
        have a0 : |q' 0 - q 0| ≤ dist q' q := by rw [← Real.dist_eq]; exact dist_le_pi_dist q' q 0
        have a1 : |q' 1 - q 1| ≤ dist q' q := by rw [← Real.dist_eq]; exact dist_le_pi_dist q' q 1
        rw [show (q' 0 - q 0) * K0 + (q' 1 - q 1) * K1 - ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ)
          = (q' 0 - q 0) * (K0 - d0 σ) + (q' 1 - q 1) * (K1 - d1 σ) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have b0 := mul_le_mul_of_nonneg_right a0 (abs_nonneg (K0 - d0 σ))
        have b1 := mul_le_mul_of_nonneg_right a1 (abs_nonneg (K1 - d1 σ))
        have b2 := mul_le_mul_of_nonneg_left h1 (dist_nonneg (x := q') (y := q))
        linarith
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun s hs => (key s hs).sub (((hasDerivAt_id s).mul_const ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ)).hasDerivWithinAt)) hb
      have e0 : qs 0 = q := by funext i; simp [hqs]
      have e1 : qs 1 = q' := by funext i; simp [hqs]
      simp only [Pi.sub_apply, e0, e1, id, zero_mul, one_mul, sub_zero, Real.norm_eq_abs] at hmv
      rw [show u q' σ - u q σ - ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ) = u q' σ - ((q' 0 - q 0) * d0 σ + (q' 1 - q 1) * d1 σ) - u q σ by ring]
      exact hmv)
    (fun σ hσ => by
      have := C.w0 σ hσ _ _ _ (hadm q₀ hq0 σ (hsubx σ hσ))
      rw [(hO q₀ hq0).u_eq σ]; exact this)
  have O := hO q hq
  have habs : ∀ σ ∈ Icc (-60 : ℝ) 60, |σ| ∈ Icc (0 : ℝ) 60 := fun σ hσ => ⟨abs_nonneg _, abs_le.2 hσ⟩
  have hkabs : ∀ σ, |S.k (|σ|)| = |S.k σ| := fun σ => by
    rcases abs_cases σ with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, S.k_neg]
  refine ⟨q, hq, u q, y q, O.chart, hy0 q hq, O.y_smooth.continuousOn, O.y_mono, ?_, fun x hx => ?_, fun x hx => ?_, hcon, C.alpha q hq, ?_⟩
  · have h6 : (60 : ℝ) ∈ Icc (-60 : ℝ) 60 := by constructor <;> norm_num
    have := O.mem 60 h6
    rw [hv] at this; simp only [abs_of_pos (show (0 : ℝ) < 60 by norm_num)] at this
    linarith [(abs_lt.1 this).1]
  · have := C.ku _ (habs x hx); rw [hkabs] at this
    exact (hku q hq x hx).trans this
  · have := C.du _ (habs x hx); rw [hkabs] at this
    exact (hdu q hq x hx).trans this
  · refine (lam_le (X := 60) (z := uJ S (1 / q 1) φ (u q) (y q)) rfl hchi.2 hchi.1 rfl
      (uJ_deriv (hA q hq) O fun σ hσ => (hcos q hq σ hσ).ne') C.iE C.iI (fun i hi σ hσ => ?_) (fun i h2 h4 σ hσ => ?_)).trans C.lam
    · have h := C.lamE i hi σ hσ q hq _ _ _ (hadm q hq σ (hsubx σ (Ioo_subset_Icc_self hσ)))
      have e : (fun j => uJ S (1 / q 1) φ (u q) (y q) j σ) = uA S (1 / q 1) σ ⟪zF q (c (P (y q σ))) - S.Γ σ, S.nu σ⟫ (fun j => φ j (y q σ)) := by
        funext j; unfold uA uJ; simp only [O.u_eq σ]
      rw [e]; exact h
    · have hσ6 : σ ∈ Icc (0 : ℝ) 60 := by
        unfold xIR0 xOR1 at hσ; exact ⟨by linarith [hσ.1], hσ.2.le⟩
      have h := C.lamI' i h2 h4 σ hσ q hq _ _ _ (hadm q hq σ hσ6)
      have e : (fun j => uJ S (1 / q 1) φ (u q) (y q) j σ) = uA S (1 / q 1) σ ⟪zF q (c (P (y q σ))) - S.Γ σ, S.nu σ⟫ (fun j => φ j (y q σ)) := by
        funext j; unfold uA uJ; simp only [O.u_eq σ]
      rw [e]; exact h

/-! ### Cylinder part -/

/-- Bounds of the reversed arc about the centre `xc`. -/
theorem hull_rev {b : Base} {q₀ : Fin 3 → ℝ} {R Lrel : ℝ} {cd : CylData} (H : HullCert b q₀ R Lrel cd) {φ : ℕ → ℝ → ℝ}
    (hn : ∀ x ∈ Icc 0 b.XB, ∀ j ≤ 3, |φ j x - b.ft j x| ≤ b.U j x) {xc : ℝ} (hxc : xc ∈ Icc cd.a cd.b)
    (hL2 : ∫ x in (xc - cd.G)..(xc + cd.G), φ 4 x ^ 2 ≤ cd.e3) :
    (∀ y, |y| ≤ cd.G → |revJ φ xc 1 y| ≤ cd.k0) ∧ (∀ y, |y| ≤ cd.G → |revJ φ xc 2 y| ≤ cd.k1) ∧ (∀ y, |y| ≤ cd.G → |revJ φ xc 3 y| ≤ cd.k2) ∧
      ∫ y in (-cd.G)..cd.G, revJ φ xc 4 y ^ 2 ≤ cd.e3 := by
  have h : ∀ y, |y| ≤ cd.G → |φ 1 (xc - y)| ≤ cd.k0 ∧ |φ 2 (xc - y)| ≤ cd.k1 ∧ |φ 3 (xc - y)| ≤ cd.k2 := fun y hy => by
    have h1 := abs_le.1 hy
    have h2 : xc - y ∈ Icc (cd.a - cd.G) (cd.b + cd.G) := ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
    exact H.hull _ h2 (fun j => φ j (xc - y)) (hn _ ⟨by linarith [H.rng.1, h2.1], h2.2.trans H.rng.2⟩)
  have e : ∀ j, 1 ≤ j → ∀ y, |revJ φ xc j y| = |φ j (xc - y)| := fun j hj y => by
    simp only [revJ, if_neg (by omega : ¬ j = 0), add_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rw [e 1 le_rfl]; exact (h y hy).1
  · rw [e 2 (by norm_num)]; exact (h y hy).2.1
  · rw [e 3 (by norm_num)]; exact (h y hy).2.2
  · refine le_of_eq_of_le ?_ hL2
    have h1 := intervalIntegral.integral_comp_sub_left (a := -cd.G) (b := cd.G) (fun x => φ 4 x ^ 2) xc
    rw [sub_neg_eq_add] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [revJ, if_neg (by norm_num : ¬ (4 : ℕ) = 0)]; ring

/-! ### Ray part -/

/-- What the ray part gives for one frame. -/
structure RayOut (S : Shrinker) (c : ℝ → ℂ) (P : ℝ → ℝ) (q : Fin 3 → ℝ) (X0 XL X1 : ℝ) (h' Xf : ℝ → ℝ) : Prop where
  chart : IsRayChart S (fun θ => zF q (c θ)) yG0 700 h' (fun y => P (Xf y))
  mono : StrictMonoOn Xf (Icc 14 700)
  rng : ∀ y ∈ Icc (14 : ℝ) 700, Xf y ∈ Icc X0 X1
  low : ∀ x ∈ Icc X0 X1, ∀ Y, S.rayY (zF q (c (P x))) ≤ Y → ∀ y ∈ Icc (14 : ℝ) 700, Y ≤ y → x ≤ Xf y
  low14 : Xf 14 ≤ XL
  h2 : ∀ j < 3, shellE (fun y => slopeOf 700 h' y - Uprof (q 2) y) j 14 60 ≤ H2thr j
  h2f : ∀ j < 3, shellE (fun y => slopeOf 700 h' y - Uprof (q 2) y) j 60 700 ≤ H2fthr j
  h3 : ∀ yw ∈ Icc yWin0 yWin1, ∀ j < 4, shellE (fun y => slopeOf 700 h' y - Uprof (q 2) y) j yw (3 / 2 * yw) ≤ H3thr j

/-- (H3), `j = 3`: `θ‴` enters by its weighted norm only. -/
theorem ray_h3 {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {r δ : ℝ → ℝ} {β X0 XL X1 : ℝ} {MR : ℕ → ℝ → ℝ} {W3 : ℝ → ℝ} {n3 : ℝ}
    (CR : RayCert S b q₀ R r δ β X0 XL X1 MR W3 n3) {c : ℝ → ℂ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c 1 P φ) {q : Fin 3 → ℝ}
    (hq : q ∈ Metric.closedBall q₀ R) (hL : 0 < q 1) (hcos : ∀ x ∈ Icc X0 X1, 0 < cos (φ 0 x - β))
    (hadm : ∀ x ∈ Icc X0 X1, Adm b x (c (P x)) fun j => φ j x) (n0 : 0 ≤ n3) (w0 : ∀ x ∈ Icc 0 b.XB, 0 ≤ W3 x)
    (wc : ContinuousOn (fun x => W3 x * (φ 3 x - b.ft 3 x) ^ 2) (Icc 0 b.XB)) (D3 : ∫ x in (0 : ℝ)..b.XB, W3 x * (φ 3 x - b.ft 3 x) ^ 2 ≤ n3 ^ 2)
    {f Xf : ℝ → ℝ} (hXm : StrictMonoOn Xf (Icc 14 700)) (hXf : ∀ y ∈ Icc (14 : ℝ) 700, Xf y ∈ Icc X0 X1 ∧ S.rayY (zF q (c (P (Xf y)))) = y)
    (hXd : ∀ y ∈ Icc (14 : ℝ) 700, HasDerivWithinAt Xf (1 / q 1 * cos (φ 0 (Xf y) - β))⁻¹ (Icc 14 700) y)
    (hsh : ∀ s ∈ Ioo (Real.log 14) (Real.log 700), sDer 3 f s = rayZ (q 2) (Real.exp s) (fun i => Hj φ (1 / q 1) β i (Xf (Real.exp s))) 3)
    {yw : ℝ} (hyw : yw ∈ Icc yWin0 yWin1) (y14 : 14 ≤ yw) (y700 : 3 / 2 * yw ≤ 700) : shellE f 3 yw (3 / 2 * yw) ≤ H3thr 3 := by
  obtain ⟨r0, rL, r1, rB⟩ := CR.rng
  have Lp : 0 < 1 / q 1 := by positivity
  obtain ⟨C, C0, hC, hfin⟩ := CR.c3 yw hyw
  refine le_trans ?_ hfin
  have p0 : 0 < yw := by linarith
  have l1 : Real.log 14 ≤ Real.log yw := Real.log_le_log (by norm_num) y14
  have l2 : Real.log (3 / 2 * yw) ≤ Real.log 700 := Real.log_le_log (by linarith) y700
  have l3 : Real.log yw ≤ Real.log (3 / 2 * yw) := Real.log_le_log p0 (by linarith)
  have hy : ∀ s ∈ Icc (Real.log yw) (Real.log (3 / 2 * yw)), Real.exp s ∈ Icc yw (3 / 2 * yw) := fun s hs =>
    ⟨(Real.log_le_iff_le_exp p0).1 hs.1, (Real.le_log_iff_exp_le (by linarith)).1 hs.2⟩
  have hy' : ∀ s ∈ Icc (Real.log yw) (Real.log (3 / 2 * yw)), Real.exp s ∈ Icc (14 : ℝ) 700 := fun s hs =>
    ⟨y14.trans (hy s hs).1, (hy s hs).2.trans y700⟩
  have cXf : ContinuousOn Xf (Icc 14 700) := fun y hy => (hXd y hy).continuousWithinAt
  have cXe : ContinuousOn (fun s => Xf (Real.exp s)) (Icc (Real.log yw) (Real.log (3 / 2 * yw))) := cXf.comp Real.continuous_exp.continuousOn hy'
  have cφ : Continuous (φ 0) := continuous_iff_continuousAt.2 fun x => (A.jet 0 x).continuousAt
  refine shell_mink (X := fun s => Xf (Real.exp s)) (X' := fun s => Real.exp s * (1 / q 1 * cos (φ 0 (Xf (Real.exp s)) - β))⁻¹) p0 (by linarith)
    ((CR.iM 3 le_rfl).mono_set ?_) C0 n0 cXe (fun s hs => ?_) ?_ (fun s hs => ?_) ?_ wc
    (fun x hx => mul_nonneg (w0 x hx) (sq_nonneg _)) D3 fun s hs => ?_
  · rw [uIcc_of_le l3, uIcc_of_le (Real.log_le_log (by norm_num) (by norm_num))]
    exact Icc_subset_Icc l1 l2
  · have h5 : Real.exp s ∈ Ioo (14 : ℝ) 700 :=
      ⟨(Real.log_lt_iff_lt_exp (by norm_num)).1 (l1.trans_lt hs.1), (Real.lt_log_iff_exp_lt (by norm_num)).1 (hs.2.trans_le l2)⟩
    exact (((hXd _ (Ioo_subset_Icc_self h5)).hasDerivAt (Icc_mem_nhds h5.1 h5.2)).comp s (Real.hasDerivAt_exp s)).congr_deriv (mul_comm _ _)
  · refine Real.continuous_exp.continuousOn.mul (ContinuousOn.inv₀ (continuousOn_const.mul
      (Real.continuous_cos.comp_continuousOn ((cφ.comp_continuousOn cXe).sub continuousOn_const))) fun s hs => ?_)
    exact (mul_pos Lp (hcos _ (hXf _ (hy' s hs)).1)).ne'
  · have := (hXf _ (hy' s hs)).1
    exact ⟨r0.trans this.1, this.2.trans rB⟩
  · exact hXm.monotoneOn (hy' _ (left_mem_Icc.2 l3)) (hy' _ (right_mem_Icc.2 l3)) (Real.exp_le_exp.2 l3)
  · have hs' := Ioo_subset_Icc_self hs
    obtain ⟨hx, hxy⟩ := hXf _ (hy' s hs')
    have hso : s ∈ Ioo (Real.log 14) (Real.log 700) := ⟨l1.trans_lt hs.1, hs.2.trans_le l2⟩
    have hA := hadm _ hx
    have hcs := hcos _ hx
    have hW := hC q hq _ hx _ _ hA (by rw [hxy]; exact hy s hs')
    rw [hxy] at hW
    have hP : 0 < Real.exp s := Real.exp_pos s
    set x := Xf (Real.exp s) with hxd
    set Y := Real.exp s with hYd
    set cs := cos (φ 0 x - β) with hcsd
    set Δ := φ 3 x - b.ft 3 x with hΔ
    set a' : ℕ → ℝ := fun j => if j = 3 then b.ft 3 x else φ j x with ha'
    have hA' : Adm b x (c (P x)) a' := ⟨hA.x_nn, hA.x_le, fun j hj => by
      by_cases h3 : j = 3
      · subst h3
        simp only [ha', if_true, sub_self, abs_zero]
        exact (abs_nonneg _).trans (hA.jet 3 le_rfl)
      · simp only [ha', if_neg h3]; exact hA.jet j hj, hA.pos⟩
    refine ⟨rayZ (q 2) Y (HjA a' (1 / q 1) β) 3, Y ^ 3 * (cs⁻¹ ^ 5 * (q 1 ^ 3 * Δ)), ?_, CR.bM3 s hso q hq x hx _ _ hA' (by simp [ha']) hxy, ?_⟩
    · rw [hsh s hso]
      simp only [rayZ, HjA, Hj, Hpoly, Kj, ha', ← hxd, ← hYd]
      norm_num
      simp only [hΔ, hcsd]
      ring
    · have hi : 1 ≤ cs⁻¹ := (one_le_inv₀ hcs).2 (Real.cos_le_one _)
      have h5 : (1 / q 1 * cs)⁻¹ = q 1 * cs⁻¹ := by rw [mul_inv, one_div, inv_inv]
      have h6 : 28 / Y * (Y ^ 3 * (cs⁻¹ ^ 5 * (q 1 ^ 3 * Δ))) ^ 2 = 28 * Y ^ 4 * cs⁻¹ ^ 10 * q 1 ^ 5 * (Y * q 1 * Δ ^ 2) := by
        field_simp
      have h7 : 0 ≤ Y * q 1 * Δ ^ 2 := by positivity
      have h8 : 0 ≤ C ^ 2 * W3 x * (Y * q 1 * Δ ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) (w0 x ⟨hA.x_nn, hA.x_le⟩)) h7
      show _ ≤ C ^ 2 * (W3 x * Δ ^ 2 * (Y * (1 / q 1 * cs)⁻¹))
      rw [h6, h5]
      calc _ ≤ C ^ 2 * W3 x * (Y * q 1 * Δ ^ 2) := mul_le_mul_of_nonneg_right hW h7
        _ ≤ C ^ 2 * W3 x * (Y * q 1 * Δ ^ 2) * cs⁻¹ := le_mul_of_one_le_right h8 hi
        _ = _ := by ring

/-- Shells of order `j ≤ 2`. -/
theorem ray_shell {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {r δ : ℝ → ℝ} {β X0 XL X1 : ℝ} {MR : ℕ → ℝ → ℝ} {W3 : ℝ → ℝ} {n3 : ℝ}
    (CR : RayCert S b q₀ R r δ β X0 XL X1 MR W3 n3) {c : ℝ → ℂ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} {q : Fin 3 → ℝ}
    (hq : q ∈ Metric.closedBall q₀ R) (hadm : ∀ x ∈ Icc X0 X1, Adm b x (c (P x)) fun j => φ j x) {f Xf : ℝ → ℝ}
    (hXf : ∀ y ∈ Icc (14 : ℝ) 700, Xf y ∈ Icc X0 X1 ∧ S.rayY (zF q (c (P (Xf y)))) = y) {j : ℕ} (hj : j ≤ 2)
    (hsh : ∀ s ∈ Ioo (Real.log 14) (Real.log 700), sDer j f s = rayZ (q 2) (Real.exp s) (fun i => Hj φ (1 / q 1) β i (Xf (Real.exp s))) j)
    (y0 y1 : ℝ) (h1 : 14 ≤ y0) (h2 : y0 ≤ y1) (h3 : y1 ≤ 700) : shellE f j y0 y1 ≤ ∫ s in Real.log y0..Real.log y1, MR j s := by
  have p0 : 0 < y0 := by linarith
  have l1 : Real.log 14 ≤ Real.log y0 := Real.log_le_log (by norm_num) h1
  have l2 : Real.log y1 ≤ Real.log 700 := Real.log_le_log (by linarith) h3
  refine shell_le p0 h2 ((CR.iM j (by omega)).mono_set ?_) fun s hs' => ?_
  · rw [uIcc_of_le (Real.log_le_log p0 h2), uIcc_of_le (Real.log_le_log (by norm_num) (by norm_num))]
    exact Icc_subset_Icc l1 l2
  · have hs : s ∈ Ioo (Real.log 14) (Real.log 700) := ⟨l1.trans_lt hs'.1, hs'.2.trans_le l2⟩
    have hy : Real.exp s ∈ Icc (14 : ℝ) 700 :=
      ⟨((Real.log_lt_iff_lt_exp (by norm_num)).1 hs.1).le, ((Real.lt_log_iff_exp_lt (by norm_num)).1 hs.2).le⟩
    have h4 := CR.bM j hj s hs q hq _ (hXf _ hy).1 _ _ (hadm _ (hXf _ hy).1) (hXf _ hy).2
    have e : (fun i => Hj φ (1 / q 1) β i (Xf (Real.exp s))) = HjA (fun j => φ j (Xf (Real.exp s))) (1 / q 1) β := by
      funext i; simp only [HjA, Hj, Kj]
    rw [hsh s hs, e]
    exact h4

theorem ray_part {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {r δ : ℝ → ℝ} {β X0 XL X1 : ℝ} {MR : ℕ → ℝ → ℝ} {W3 : ℝ → ℝ} {n3 : ℝ}
    (CR : RayCert S b q₀ R r δ β X0 XL X1 MR W3 n3) {c : ℝ → ℂ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (A : Arc c 1 P φ)
    (hN : ∀ x ∈ Icc 0 b.XB, Adm b x (c (P x)) fun j => φ j x) (n0 : 0 ≤ n3) (w0 : ∀ x ∈ Icc 0 b.XB, 0 ≤ W3 x)
    (wc : ContinuousOn (fun x => W3 x * (φ 3 x - b.ft 3 x) ^ 2) (Icc 0 b.XB)) (D3 : ∫ x in (0 : ℝ)..b.XB, W3 x * (φ 3 x - b.ft 3 x) ^ 2 ≤ n3 ^ 2)
    {q : Fin 3 → ℝ} (hq : q ∈ Metric.closedBall q₀ R) (hL : 0 < q 1) :
    ∃ h' Xf : ℝ → ℝ, RayOut S c P q X0 XL X1 h' Xf := by
  have Aq : Arc (fun θ => zF q (c θ)) (1 / q 1) P φ := A.frame hL _
  obtain ⟨r0, rL, r1, rB⟩ := CR.rng
  have hadm : ∀ x ∈ Icc X0 X1, Adm b x (c (P x)) fun j => φ j x := fun x hx => hN x ⟨r0.trans hx.1, hx.2.trans rB⟩
  have mX0 : X0 ∈ Icc X0 X1 := ⟨le_rfl, rL.trans r1⟩
  have mXL : XL ∈ Icc X0 X1 := ⟨rL, r1⟩
  have mX1 : X1 ∈ Icc X0 X1 := ⟨rL.trans r1, le_rfl⟩
  have hcos : ∀ x ∈ Icc X0 X1, 0 < cos (φ 0 x - β) := fun x hx => CR.cos_pos x hx _ ((hadm x hx).jet 0 (by norm_num))
  obtain ⟨h', Xf, hray, hXm, hXf, hXd, hsh⟩ := rayArc Aq CR.dir (rL.trans r1) hcos (CR.y0 q hq _ (hadm _ mX0).pos) (CR.y1 q hq _ (hadm _ mX1).pos)
  -- the ray coordinate increases
  have hYm : StrictMonoOn (fun x => S.rayY (zF q (c (P x)))) (Icc X0 X1) := by
    have h1 := mono_of_pos (fun x _ => Aq.xi_deriv β 0 x) fun x hx => mul_pos Aq.v_pos (hcos x hx)
    refine h1.congr fun x _ => ?_
    simp only [Shrinker.rayY, Arc.xi, sub_zero, CR.dir, mul_comm]
  have m14 : (14 : ℝ) ∈ Icc (14 : ℝ) 700 := by constructor <;> norm_num
  have hE : ∀ j ≤ 2, ∀ y0 y1 : ℝ, 14 ≤ y0 → y0 ≤ y1 → y1 ≤ 700 →
      shellE (fun y => slopeOf 700 h' y - Uprof (q 2) y) j y0 y1 ≤ ∫ s in Real.log y0..Real.log y1, MR j s := fun j hj =>
    ray_shell CR hq hadm hXf hj fun s hs => hsh (q 2) s hs j (by omega)
  refine ⟨h', Xf, hray, hXm, fun y hy => (hXf y hy).1, fun x hx Y hY y hy hYy => ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun yw hyw j hj => ?_⟩
  · refine (hYm.le_iff_le hx (hXf y hy).1).1 ?_
    show S.rayY (zF q (c (P x))) ≤ S.rayY (zF q (c (P (Xf y))))
    rw [(hXf y hy).2]; exact hY.trans hYy
  · refine (hYm.le_iff_le (hXf 14 m14).1 mXL).1 ?_
    show S.rayY (zF q (c (P (Xf 14)))) ≤ S.rayY (zF q (c (P XL)))
    rw [(hXf 14 m14).2]; exact CR.yL q hq _ (hadm _ mXL).pos
  · exact (hE j (by omega) 14 60 le_rfl (by norm_num) (by norm_num)).trans (CR.h2 j hj)
  · exact (hE j (by omega) 60 700 (by norm_num) (by norm_num) le_rfl).trans (CR.h2f j hj)
  · have e1 := yWin1_eq
    have h1 := hyw.1
    have h2 := hyw.2
    unfold yWin0 at h1
    have y14 : 14 ≤ yw := by linarith
    have y700 : 3 / 2 * yw ≤ 700 := by rw [e1] at h2; linarith
    rcases Nat.lt_or_ge j 3 with hj3 | hj3
    · exact (hE j (by omega) yw (3 / 2 * yw) y14 (by linarith) y700).trans (CR.h3 yw hyw j hj3)
    obtain rfl : j = 3 := by omega
    exact ray_h3 CR A hq hL hcos hadm n0 w0 wc D3 hXm (fun y hy => hXf y hy) hXd (fun s hs => hsh (q 2) s hs 3 le_rfl) hyw y14 y700

/-- The cylinder clauses of the hand-off. -/
theorem cyl_part {S : Shrinker} {b : Base} {q₀ : Fin 3 → ℝ} {R X0 XL X1 n3 : ℝ} {W3 : ℝ → ℝ} {cK cC cF : CylData} (CY : CylCert S b q₀ R X0 X1 cK cC cF)
    (hXs : Icc X0 X1 ⊆ Icc 0 b.XB) {γ : ℝ × ℝ → ℂ} {t l lf : ℝ} {P : ℝ → ℝ} {φ : ℕ → ℝ → ℝ} (Aγ : Arc (fun θ => γ (t, θ)) l P φ) (hl : 0 < l)
    (hneg : ∀ x, deriv P x < 0) (hPl : P lf = 0) {c : ℝ → ℂ} (hN : Near b X1 W3 n3 cK cC cF φ (fun x => c (P x)) lf) {q : Fin 3 → ℝ}
    (hq : q ∈ Metric.closedBall q₀ R) {h' Xf : ℝ → ℝ} (O : RayOut S c P q X0 XL X1 h' Xf) :
    OHandOff coneFam γ t (l * q 1) (coneCentres fun y => P (Xf y)) ∧ OHandOff farFam γ t (l * q 1) (farCentres (fun y => P (Xf y)) 0) ∧
      K4At γ t (l * q 1) (P (Xf 200)) := by
  have hPa : StrictAnti P := strictAnti_of_deriv_neg hneg
  have hPc : Continuous P := Aγ.Ps.continuous
  have m490 : (490 : ℝ) ∈ Icc (14 : ℝ) 700 := by constructor <;> norm_num
  have m2 : (200 : ℝ) ∈ Icc (14 : ℝ) 700 := by constructor <;> norm_num
  have hfar : ∀ y ∈ Icc (14 : ℝ) 700, Xf y ≤ lf := fun y hy => (O.rng y hy).2.trans hN.l_rng.1
  have hn : ∀ x ∈ Icc 0 b.XB, ∀ j ≤ 3, |φ j x - b.ft j x| ≤ b.U j x := fun x hx => (hN.adm x hx).jet
  have hrev : ∀ xc y, 0 < deriv (fun y => P (xc - y)) y := fun xc y => by
    rw [deriv_comp_const_sub]; exact neg_pos.2 (hneg _)
  have hsp : ∀ Lr : ℝ, l / (Lr * (l * q 1)) = 1 / (Lr * q 1) := fun Lr => by
    rw [show Lr * (l * q 1) = l * (Lr * q 1) by ring, ← div_div, div_self hl.ne']
  have hfam : ∀ (F : OFamily) (cd : CylData), HullCert b q₀ R F.Lrel cd →
      FamNum F cd.k0 cd.k1 cd.k2 cd.e3 cd.G cd.r0 cd.r1 cd.Q cd.κ0 cd.κ1 cd.κ2 → ∀ xc ∈ Icc cd.a cd.b,
      ∫ x in (xc - cd.G)..(xc + cd.G), φ 4 x ^ 2 ≤ cd.e3 →
      ∀ C : Gauge.Cyl, IsMemberCyl (fun θ => γ (t, θ)) (P xc) (F.Lrel * (l * q 1)) F.X C → ∃ a b : ℝ, ArcAt γ C t (P xc) a b ∧ OData F γ C t a b :=
    fun F cd H N xc hxc hL2 => by
      obtain ⟨g1, g2, g3, g4⟩ := hull_rev H hn hxc hL2
      have := oData_of_arc (lam1 := l * q 1) (Aγ.rev xc) (hrev xc) N (by rw [hsp]; exact (H.speed q hq).1) (by rw [hsp]; exact (H.speed q hq).2) g1 g2 g3 g4
      simpa only [sub_zero] using this
  refine ⟨?_, ?_, ?_⟩
  · rintro θc ⟨y, hy, rfl⟩
    unfold coneR0 coneR1 at hy
    have hy7 : y ∈ Icc (14 : ℝ) 700 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hxc : Xf y ∈ Icc cC.a cC.b :=
      ⟨O.low _ CY.inX.2.1 _ (CY.yC q hq _ (hN.adm _ (hXs CY.inX.2.1)).pos) y hy7 hy.1, (O.rng y hy7).2.trans CY.top.2⟩
    exact hfam coneFam cC CY.hC CY.nC _ hxc (hN.L2 cC (by simp) _ hxc (hfar y hy7))
  · intro θc hθc
    change θc ∈ uIcc (P (Xf 490)) 0 at hθc
    rw [uIcc_of_ge (by rw [← hPl]; exact hPa.antitone (hfar _ m490)), ← hPl] at hθc
    obtain ⟨xc, hx, rfl⟩ := intermediate_value_Icc' (hfar _ m490) hPc.continuousOn hθc
    have hxc : xc ∈ Icc cF.a cF.b :=
      ⟨(O.low _ CY.inX.2.2 _ (CY.yF q hq _ (hN.adm _ (hXs CY.inX.2.2)).pos) 490 m490 (by norm_num [farR0])).trans hx.1, hx.2.trans hN.l_rng.2⟩
    exact hfam farFam cF CY.hF CY.nF _ hxc (hN.L2 cF (by simp) _ hxc hx.2)
  · have hxc : Xf 200 ∈ Icc cK.a cK.b :=
      ⟨O.low _ CY.inX.1 _ (CY.yK q hq _ (hN.adm _ (hXs CY.inX.1)).pos) 200 m2 le_rfl, (O.rng _ m2).2.trans CY.top.1⟩
    obtain ⟨g1, g2, g3, g4⟩ := hull_rev CY.hK hn hxc (hN.L2 cK (by simp) _ hxc (hfar _ m2))
    have := k4_of_arc (lam1 := l * q 1) (Aγ.rev (Xf 200)) (hrev _) CY.nK CY.nK4 (by rw [hsp]; exact (CY.hK.speed q hq).1)
      (by rw [hsp]; exact (CY.hK.speed q hq).2) g1 g2 g3 g4
    simpa only [sub_zero] using this

/-! ### The hand-off -/

theorem handOff_of_near {S : Shrinker} {D : SlowData} (hf3 : Continuous D.f3) {b : Base} {q₀ : Fin 3 → ℝ} {R : ℝ} {Am : Matrix (Fin 3) (Fin 3) ℝ}
    {r δ η d0 d1 e wc we : ℝ → ℝ} {M : ℕ → ℝ → ℝ} (CT : TipCert S D b q₀ R Am r δ η d0 d1 e wc we M)
    {β X0 XL X1 : ℝ} {MR : ℕ → ℝ → ℝ} {W3 : ℝ → ℝ} {n3 : ℝ} (CR : RayCert S b q₀ R r δ β X0 XL X1 MR W3 n3) {cK cC cF : CylData} (CY : CylCert S b q₀ R X0 X1 cK cC cF)
    {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (h : IsCDF I γ) (hs : U1.SymAbout I γ π) {t l : ℝ} (ht : t ∈ I) (hl : 0 < l) (hT : cTan γ (t, π) = Complex.I)
    (hN : Near b X1 W3 n3 cK cC cF (armJ γ t l) (fun x => (γ (t, armP γ t l x) - γ (t, π)) / (l : ℂ)) (-P2.aLen γ π (t, 0) / l)) :
    ∃ q ∈ Metric.closedBall q₀ R, ∃ (P₁ : FramePt) (u θ h' ϑ : ℝ → ℝ), P₁.t = t ∧ P₁.lam = l * q 1 ∧
      Zone3V2.HandOffFar ϑ 0 ∧ (H6 (fun θ' => γ (P₁.t, θ')) π → HandOffWith S D γ π P₁ u θ h' ϑ 0) := by
  have Aγ := flowArc h hs ht hl hT
  have hneg := armP_neg (γ := γ) h ht hl
  have hP0 : armP γ t l 0 = π := armP_zero h ht l
  have hPl : armP γ t l (-P2.aLen γ π (t, 0) / l) = 0 := far_tip h ht hl.ne'
  have hsy := fun (Q : FramePt) (hQ : Q.t = t) => flowSym h hs ht l Q hQ
  generalize -P2.aLen γ π (t, 0) / l = lf at hN hPl
  generalize armP γ t l = P at *
  generalize armJ γ t l = φ at *
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℂ, c = fun θ => (γ (t, θ) - γ (t, π)) / (l : ℂ) := ⟨_, rfl⟩
  have A : Arc c 1 P φ := by
    have := Aγ.frame hl (γ (t, π)); rw [div_self hl.ne'] at this; rw [hc]; exact this
  have hN' : Near b X1 W3 n3 cK cC cF φ (fun x => c (P x)) lf := by rw [hc]; exact hN
  have him : (γ (t, π)).im = 0 := by
    have h1 := congrArg Complex.im (hs t ht 0)
    rw [sub_zero, add_zero, Complex.conj_im] at h1; linarith
  have hγr : γ (t, π) = (((γ (t, π)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have hcurve : ∀ q : Fin 3 → ℝ, (⟨t, l * q 1, (γ (t, π)).re + l * q 0, q 2⟩ : FramePt).curve γ = fun θ => zF q (c θ) := fun q => by
    funext θ
    have e : c θ - ((q 0 : ℝ) : ℂ) = (γ (t, θ) - (((γ (t, π)).re + l * q 0 : ℝ) : ℂ)) / (l : ℂ) := by
      rw [hc]; simp only; rw [hγr]; push_cast; rw [Complex.ofReal_re]; field_simp; ring
    show (γ (t, θ) - _) / ((l * q 1 : ℝ) : ℂ) = (c θ - _) / _
    rw [e, div_div]; push_cast; rfl
  have hsym : ∀ q : Fin 3 → ℝ, SymArc (fun θ => zF q (c θ)) P (φ 0) := fun q => by rw [← hcurve]; exact hsy _ rfl
  obtain ⟨q, hq, u, y, O⟩ := tip_part hf3 CT A hsym hN'.adm
  have hL := CT.L_pos q hq
  obtain ⟨h', Xf, W⟩ := ray_part CR A hN'.adm hN'.n3_nn hN'.W3_nn hN'.W3_cont hN'.D3 hq hL
  obtain ⟨r0, rL, r1, rB⟩ := CR.rng
  obtain ⟨hcone, hfarf, hK4⟩ := cyl_part CY (Icc_subset_Icc r0 rB) Aγ hl hneg hPl hN' hq W
  have hPa : StrictAnti P := strictAnti_of_deriv_neg hneg
  have h60 : (60 : ℝ) ∈ Icc (-60 : ℝ) 60 := by constructor <;> norm_num
  have h00 : (0 : ℝ) ∈ Icc (-60 : ℝ) 60 := by constructor <;> norm_num
  have m14 : (14 : ℝ) ∈ Icc (14 : ℝ) 700 := by constructor <;> norm_num
  have m700 : (700 : ℝ) ∈ Icc (14 : ℝ) 700 := by constructor <;> norm_num
  have m490 : (490 : ℝ) ∈ Icc (14 : ℝ) 700 := by constructor <;> norm_num
  have hθ : P (y 60) ≤ P (y 0) := hPa.antitone (O.y_mono.monotoneOn h00 h60 (by norm_num))
  have hfar : ∀ y ∈ Icc (14 : ℝ) 700, 0 ≤ P (Xf y) := fun y hy => by
    rw [← hPl]; exact hPa.antitone ((W.rng y hy).2.trans hN'.l_rng.1)
  have hfl : Zone3V2.HandOffFar (fun y => P (Xf y)) 0 := by
    show P (Xf 700) ∈ uIcc (P (Xf 490)) 0
    rw [uIcc_of_ge (hfar _ m490)]
    exact ⟨hfar _ m700, hPa.antitone (W.mono.monotoneOn m490 m700 (by norm_num))⟩
  have hjoin : ∃ x₀ ∈ Icc (0 : ℝ) 60, P (Xf 14) = P (y x₀) := by
    have h2 := intermediate_value_Icc (show (0 : ℝ) ≤ 60 by norm_num) (O.y_cont.mono (Icc_subset_Icc_left (by norm_num)))
    obtain ⟨x₀, hx₀, he⟩ := h2 (show Xf 14 ∈ Icc (y 0) (y 60) from
      ⟨by rw [O.y0]; exact r0.trans (W.rng 14 m14).1, W.low14.trans ((CR.tipL q hq).trans O.y60)⟩)
    exact ⟨x₀, hx₀, by rw [he]⟩
  have hdir : 0 ≤ (P (y 60) - P (y 0)) * (P (Xf 700) - P (Xf 14)) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hθ) (sub_nonpos.2 (hPa.antitone (W.mono.monotoneOn m14 m700 (by norm_num))))
  have hz : P (y 0) = π := by rw [O.y0, hP0]
  have hch := O.chart
  have hrc := W.chart
  rw [← hcurve] at hch hrc
  have hchs : IsCharts S ((⟨t, l * q 1, (γ (t, π)).re + l * q 0, q 2⟩ : FramePt).curve γ) π 700 u (fun σ => P (y σ)) h' (fun y => P (Xf y)) :=
    ⟨hch, hz, hrc, hjoin, hdir⟩
  refine ⟨q, hq, ⟨t, l * q 1, (γ (t, π)).re + l * q 0, q 2⟩, u, fun σ => P (y σ), h', fun y => P (Xf y), rfl, rfl, hfl, fun h6 => ?_⟩
  exact ⟨mul_pos hl hL, hchs, O.constr, O.alpha, O.lam, W.h2, W.h2f, W.h3, hK4, ⟨hcone, hfarf⟩, h6, Main.far_end_pi_zero (θ := fun σ => P (y σ)) hθ, O.ku, O.du⟩

/-- info: 'CWFlow.Hairclip.P2T.tip_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tip_part
/-- info: 'CWFlow.Hairclip.P2T.handOff_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handOff_of_near

end CWFlow.Hairclip.P2T
