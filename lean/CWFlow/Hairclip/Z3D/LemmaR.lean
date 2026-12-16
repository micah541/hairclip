import CWFlow.Hairclip.LemmaO.E3
import CWFlow.Hairclip.LemmaO.NumbersCore
import CWFlow.Hairclip.Zone3V2.ConeDev

/-!
# D5A Wave 3, U9: Formalization of Lemma R (`lemmaR.tex`) in Lean

Proves the `Lemma R` dissipation bound (`E₃'` + `2 θ a_min s² ≤ C_θ`), time-averaged fourth-derivative
difference bound (`lemmaR_g4_l2`), Minkowski space-time corollary (`lemmaR_h4_of_g4`), and the cone
`L = 50` numerical instance (`lemmaR_h4_cone`, `member_h4_cone`) using exact kernel-checked polynomial
certificates for `κ_R = K₃ + n₃ = 0.184` (`23/125`) and `R₄(1.6001e-7) ≤ 0.366035`.

Zero edits to `LemmaO/` or any module outside `Z3D/`.
-/

open Set Real MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.Z3D

open CWFlow.Hairclip.LemmaO
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)
open CWFlow.Hairclip.Step3 (coneFam ArcAt OData)
open CWFlow.Curve (IsCDF)

private lemma aMin_pos' : 0 < aMin := by unfold aMin; norm_num
private lemma CC1_nonneg' : 0 ≤ CC1 := by unfold CC1 rr; norm_num
private lemma CC2_nonneg' : 0 ≤ CC2 := by unfold CC2 rr; norm_num

private lemma sqrt_add_leR {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [show a + b = (√a) ^ 2 + (√b) ^ 2 by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]]
  calc √((√a) ^ 2 + (√b) ^ 2) ≤ √((√a + √b) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b])
    _ = √a + √b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))

private lemma am2R {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma apowR {a A : ℝ} (n : ℕ) (ha : |a| ≤ A) : |a ^ n| ≤ A ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha n

private lemma C1On_mono {α β α' β' : ℝ} {u u' : ℝ → ℝ} (h : C1On α β u u')
    (hα : α ≤ α') (hβ : β' ≤ β) : C1On α' β' u u' where
  cont := h.cont.mono (Icc_subset_Icc hα hβ)
  hasDeriv x hx := h.hasDeriv x ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩
  cont' := h.cont'.mono (Icc_subset_Icc hα hβ)

/-! ### Generalized Lemma O level-3 slice bound with free `κ_R = K` -/

/-- `ν₀` with `P.kappa` replaced by a free `K ≥ ‖g₃‖`. -/
def nu0R (P : Params) (K : ℝ) : ℝ :=
  P.M + CC1 * P.K2 * (P.lam * P.M) + 2 * CC2 * P.lam * P.M ^ 2
    + CC3 * P.K2 ^ 2 * (P.lam * P.M + K) + P.lam * CC4 * P.K2 ^ 4

/-- `fPoly` with `P.kappa` replaced by a free `K ≥ ‖g₃‖`. -/
def fPolyR (P : Params) (K u : ℝ) : ℝ :=
  fAbs P.Z P.q K (√K) (√(3 * P.Z * K)) (√(√K)) (nu0R P K) P.K2 u

/-- Algebraic step of `E3Slice.e3_algebra` generalized to free `K ≥ 0`. -/
private theorem e3_algebra_R (P : Params) {K s Y ν om : ℝ}
    (hZ : 0 ≤ P.Z) (hq : 0 ≤ P.q) (hK : 0 ≤ K) (hK2 : 0 ≤ P.K2)
    (hs : 0 ≤ s) (hY0 : 0 ≤ Y) (hν0 : 0 ≤ ν)
    (hY : Y ≤ 2 * P.Z * K + √(K * s))
    (hom : om ≤ √(K ^ 3 * (P.Z * K + Y)))
    (hν : ν ≤ nu0R P K + CC1 * P.K2 * Y + 2 * CC2 * om) :
    -aMin * s ^ 2 + (8 * P.Z * Y + P.q * K) * s + (s + 8 * P.Z * Y + P.q * K) * ν ≤
      fPolyR P K (√(√s)) := by
  set u := √(√s)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = √s := Real.sq_sqrt (Real.sqrt_nonneg s)
  have hu4 : u ^ 4 = s := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt hs]
  have hu8 : u ^ 8 = s ^ 2 := by rw [show u ^ 8 = (u ^ 4) ^ 2 by ring, hu4]
  set YbarR : ℝ := 2 * P.Z * K + √K * u ^ 2
  set omBarR : ℝ := K * √K * (√(3 * P.Z * K) + √(√K) * u)
  set nuBarR : ℝ := nu0R P K + CC1 * P.K2 * YbarR + 2 * CC2 * omBarR
  have hYb : Y ≤ YbarR := by
    dsimp only [YbarR]; rw [hu2, ← Real.sqrt_mul hK]; exact hY
  have homb : om ≤ omBarR := by
    dsimp only [omBarR]
    have h1 : P.Z * K + Y ≤ 3 * P.Z * K + √K * u ^ 2 := by dsimp only [YbarR] at hYb; linarith
    have hK3 : √(K ^ 3) = K * √K := by
      rw [show K ^ 3 = (K * √K) ^ 2 by rw [mul_pow, Real.sq_sqrt hK]; ring]
      exact Real.sqrt_sq (mul_nonneg hK (Real.sqrt_nonneg K))
    have hsq : √(√K * u ^ 2) = √(√K) * u := by
      rw [Real.sqrt_mul (Real.sqrt_nonneg K), Real.sqrt_sq hu0]
    calc om ≤ √(K ^ 3 * (P.Z * K + Y)) := hom
      _ ≤ √(K ^ 3 * (3 * P.Z * K + √K * u ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (pow_nonneg hK 3))
      _ = √(K ^ 3) * √(3 * P.Z * K + √K * u ^ 2) := Real.sqrt_mul (pow_nonneg hK 3) _
      _ ≤ √(K ^ 3) * (√(3 * P.Z * K) + √(√K * u ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact sqrt_add_leR (by positivity) (mul_nonneg (Real.sqrt_nonneg K) (sq_nonneg u))
      _ = K * √K * (√(3 * P.Z * K) + √(√K) * u) := by rw [hK3, hsq]
  have hνb : ν ≤ nuBarR := by
    dsimp only [nuBarR]
    have := mul_le_mul_of_nonneg_left hYb (mul_nonneg CC1_nonneg' hK2)
    have := mul_le_mul_of_nonneg_left homb (mul_nonneg zero_le_two CC2_nonneg')
    linarith
  have hYbar0 : 0 ≤ YbarR := hY0.trans hYb
  have h1 : 8 * P.Z * Y + P.q * K ≤ 8 * P.Z * YbarR + P.q * K := by
    have := mul_le_mul_of_nonneg_left hYb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hZ); linarith
  have h2 : (s + 8 * P.Z * Y + P.q * K) * ν ≤ (s + 8 * P.Z * YbarR + P.q * K) * nuBarR :=
    mul_le_mul (by linarith) hνb hν0 (by have := mul_nonneg hq hK; positivity)
  have h3 := mul_le_mul_of_nonneg_right h1 hs
  have hf_eq : fPolyR P K u = -aMin * s ^ 2 + (8 * P.Z * YbarR + P.q * K) * s
      + (s + 8 * P.Z * YbarR + P.q * K) * nuBarR := by
    unfold fPolyR fAbs
    dsimp only [YbarR, omBarR, nuBarR]
    rw [← hu8, ← hu4]
  rw [hf_eq]
  linarith

/-- Helper for the `ν = ‖ζ² N‖` bound inside `slice_bound_R`. -/
private theorem slice_nu_bound_R (P : Params) {K Y om : ℝ} (hX : 0 < P.X) (_hK : 0 ≤ K)
    {ζ a c1 c2 c3 c4 p1 p2 p3 p4 j3 j4 j5 : ℝ → ℝ}
    (cζ : ContinuousOn ζ (Icc (-P.X) P.X))
    (hζ0 : ∀ x ∈ Icc (-P.X) P.X, 0 ≤ ζ x) (hζ1 : ∀ x ∈ Icc (-P.X) P.X, ζ x ≤ 1)
    (ca : ContinuousOn a (Icc (-P.X) P.X)) (cc1 : ContinuousOn c1 (Icc (-P.X) P.X))
    (cc2 : ContinuousOn c2 (Icc (-P.X) P.X)) (cc3 : ContinuousOn c3 (Icc (-P.X) P.X))
    (cc4 : ContinuousOn c4 (Icc (-P.X) P.X)) (cp1 : ContinuousOn p1 (Icc (-P.X) P.X))
    (haL : ∀ x ∈ Icc (-P.X) P.X, aMin ≤ a x) (haU : ∀ x ∈ Icc (-P.X) P.X, a x ≤ 1)
    (hc1 : ∀ x ∈ Icc (-P.X) P.X, |c1 x| ≤ CC1) (hc2 : ∀ x ∈ Icc (-P.X) P.X, |c2 x| ≤ CC2)
    (hc3 : ∀ x ∈ Icc (-P.X) P.X, |c3 x| ≤ CC3) (hc4 : ∀ x ∈ Icc (-P.X) P.X, |c4 x| ≤ CC4)
    (hp1 : ∀ x ∈ Icc (-P.X) P.X, |p1 x| ≤ P.K2)
    (hp2 : C1On (-P.X) P.X p2 p3) (hp3 : C1On (-P.X) P.X p3 p4)
    (hj3 : C1On (-P.X) P.X j3 j4) (hj4 : C1On (-P.X) P.X j4 j5)
    (hj3b : ∀ x ∈ Icc (-P.X) P.X, |j3 x| ≤ P.M) (hj4b : ∀ x ∈ Icc (-P.X) P.X, |j4 x| ≤ P.M)
    (hj5b : l2 (-P.X) P.X j5 ≤ P.M)
    (hg3 : l2 (-P.X) P.X (fun x => p2 x - j3 x) ≤ K)
    (hYe : Y = l2 (-P.X) P.X (fun x => ζ x * (p3 x - j4 x)))
    (home : om = l2 (-P.X) P.X (fun x => ζ x ^ 2 * (p2 x - j3 x) ^ 2)) :
    l2 (-P.X) P.X (fun x => ζ x ^ 2 * (a x * j5 x + c1 x * p1 x * j4 x + c1 x * p1 x * (p3 x - j4 x)
        + c2 x * p2 x ^ 2 + c3 x * p1 x ^ 2 * j3 x + c3 x * p1 x ^ 2 * (p2 x - j3 x) + c4 x * p1 x ^ 4))
      ≤ nu0R P K + CC1 * P.K2 * Y + 2 * CC2 * om := by
  have hab : -P.X ≤ P.X := by linarith
  have h0I : (0 : ℝ) ∈ Icc (-P.X) P.X := ⟨by linarith, hX.le⟩
  have hlam : √(P.X - -P.X) = P.lam := by rw [show P.X - -P.X = 2 * P.X by ring]; rfl
  have hM : 0 ≤ P.M := (abs_nonneg _).trans (hj3b 0 h0I)
  have hK2 : 0 ≤ P.K2 := (abs_nonneg _).trans (hp1 0 h0I)
  have hCC1 := CC1_nonneg'
  have hCC2 := CC2_nonneg'
  have hCC3 : (0 : ℝ) ≤ CC3 := by unfold CC3; norm_num
  have hCC4 : (0 : ℝ) ≤ CC4 := by unfold CC4; norm_num
  set g3 : ℝ → ℝ := fun x => p2 x - j3 x
  set g4 : ℝ → ℝ := fun x => p3 x - j4 x
  have cp2 := hp2.cont; have cp3 := hp3.cont
  have cj3 := hj3.cont; have cj4 := hj4.cont; have cj5 := hj4.cont'
  have cg3 : ContinuousOn g3 (Icc (-P.X) P.X) := cp2.sub cj3
  have cY4 : ContinuousOn (fun x => ζ x * g4 x) (Icc (-P.X) P.X) := cζ.mul (cp3.sub cj4)
  have com3 : ContinuousOn (fun x => ζ x ^ 2 * g3 x ^ 2) (Icc (-P.X) P.X) := (cζ.pow 2).mul (cg3.pow 2)
  have hz2 : ∀ x ∈ Icc (-P.X) P.X, |ζ x ^ 2| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hζ0 x hx, hζ1 x hx]
  have hz1 : ∀ x ∈ Icc (-P.X) P.X, |ζ x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (hζ0 x hx)]; exact hζ1 x hx
  have ha1 : ∀ x ∈ Icc (-P.X) P.X, |a x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (aMin_pos'.le.trans (haL x hx))]; exact haU x hx
  set fA : ℝ → ℝ := fun x => ζ x ^ 2 * (a x * j5 x)
  set fB : ℝ → ℝ := fun x => ζ x ^ 2 * (c1 x * p1 x * j4 x)
  set fC : ℝ → ℝ := fun x => ζ x ^ 2 * (c1 x * p1 x * g4 x)
  set fD : ℝ → ℝ := fun x => ζ x ^ 2 * (c2 x * p2 x ^ 2)
  set fE : ℝ → ℝ := fun x => ζ x ^ 2 * (c3 x * p1 x ^ 2 * j3 x)
  set fF : ℝ → ℝ := fun x => ζ x ^ 2 * (c3 x * p1 x ^ 2 * g3 x)
  set fG : ℝ → ℝ := fun x => ζ x ^ 2 * (c4 x * p1 x ^ 4)
  have cA : ContinuousOn fA (Icc (-P.X) P.X) := by fun_prop
  have cB : ContinuousOn fB (Icc (-P.X) P.X) := by fun_prop
  have cC : ContinuousOn fC (Icc (-P.X) P.X) := by fun_prop
  have cD : ContinuousOn fD (Icc (-P.X) P.X) := by fun_prop
  have cE : ContinuousOn fE (Icc (-P.X) P.X) := by fun_prop
  have cF : ContinuousOn fF (Icc (-P.X) P.X) := by fun_prop
  have cG : ContinuousOn fG (Icc (-P.X) P.X) := by fun_prop
  have esum : (fun x => ζ x ^ 2 * (a x * j5 x + c1 x * p1 x * j4 x + c1 x * p1 x * g4 x
      + c2 x * p2 x ^ 2 + c3 x * p1 x ^ 2 * j3 x + c3 x * p1 x ^ 2 * g3 x + c4 x * p1 x ^ 4))
      = fA + fB + fC + fD + fE + fF + fG := by
    funext x; simp only [Pi.add_apply, fA, fB, fC, fD, fE, fF, fG]; ring
  have tri : l2 (-P.X) P.X (fA + fB + fC + fD + fE + fF + fG) ≤
      l2 (-P.X) P.X fA + l2 (-P.X) P.X fB + l2 (-P.X) P.X fC + l2 (-P.X) P.X fD
        + l2 (-P.X) P.X fE + l2 (-P.X) P.X fF + l2 (-P.X) P.X fG := by
    have t6 := l2_add_le hab (((((cA.add cB).add cC).add cD).add cE).add cF) cG
    have t5 := l2_add_le hab ((((cA.add cB).add cC).add cD).add cE) cF
    have t4 := l2_add_le hab (((cA.add cB).add cC).add cD) cE
    have t3 := l2_add_le hab ((cA.add cB).add cC) cD
    have t2 := l2_add_le hab (cA.add cB) cC
    have t1 := l2_add_le hab cA cB
    linarith only [t1, t2, t3, t4, t5, t6]
  have lA : l2 (-P.X) P.X fA ≤ P.M := by
    refine (l2_le_of_abs_le hab zero_le_one cA cj5 fun x hx => ?_).trans (by linarith only [hj5b])
    have := am2R (hz2 x hx) (am2R (ha1 x hx) (le_refl |j5 x|)); simpa [fA] using this
  have lB : l2 (-P.X) P.X fB ≤ CC1 * P.K2 * P.M * P.lam := by
    refine (l2_le_const (C := CC1 * P.K2 * P.M) hab (by positivity) cB fun x hx => ?_).trans_eq (by rw [hlam])
    have := am2R (hz2 x hx) (am2R (am2R (hc1 x hx) (hp1 x hx)) (hj4b x hx)); simpa [fB] using this
  have lC : l2 (-P.X) P.X fC ≤ CC1 * P.K2 * Y := by
    rw [hYe]
    refine l2_le_of_abs_le (g := fun x => ζ x * g4 x) hab (by positivity) cC cY4 fun x hx => ?_
    have := am2R (am2R (hz1 x hx) (am2R (hc1 x hx) (hp1 x hx))) (le_refl |ζ x * g4 x|)
    calc |fC x| = |ζ x * (c1 x * p1 x) * (ζ x * g4 x)| := by simp only [fC]; ring_nf
      _ ≤ 1 * (CC1 * P.K2) * |ζ x * g4 x| := this
      _ = CC1 * P.K2 * |ζ x * g4 x| := by ring
  have lD : l2 (-P.X) P.X fD ≤ CC2 * (2 * (P.M ^ 2 * P.lam) + 2 * om) := by
    have cJ : ContinuousOn (fun x => 2 * (ζ x ^ 2 * j3 x ^ 2)) (Icc (-P.X) P.X) := by fun_prop
    have cW : ContinuousOn (fun x => 2 * (ζ x ^ 2 * g3 x ^ 2)) (Icc (-P.X) P.X) := by fun_prop
    have d1 : l2 (-P.X) P.X fD ≤ CC2 * l2 (-P.X) P.X
        ((fun x => 2 * (ζ x ^ 2 * j3 x ^ 2)) + (fun x => 2 * (ζ x ^ 2 * g3 x ^ 2))) := by
      refine l2_le_of_abs_le hab hCC2 cD (cJ.add cW) fun x hx => ?_
      have z := sq_nonneg (ζ x)
      have hpj : p2 x ^ 2 ≤ 2 * j3 x ^ 2 + 2 * g3 x ^ 2 := by
        dsimp only [g3]; nlinarith [sq_nonneg (p2 x - 2 * j3 x)]
      have h2 := hc2 x hx
      simp only [fD, Pi.add_apply]
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (ζ x ^ 2 * j3 x ^ 2) + 2 * (ζ x ^ 2 * g3 x ^ 2)),
        abs_mul, abs_of_nonneg z, abs_mul, abs_of_nonneg (sq_nonneg (p2 x))]
      calc ζ x ^ 2 * (|c2 x| * p2 x ^ 2) ≤ ζ x ^ 2 * (CC2 * (2 * j3 x ^ 2 + 2 * g3 x ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ z
            exact mul_le_mul h2 hpj (sq_nonneg _) hCC2
        _ = CC2 * (2 * (ζ x ^ 2 * j3 x ^ 2) + 2 * (ζ x ^ 2 * g3 x ^ 2)) := by ring
    have d2 := l2_add_le hab cJ cW
    have d3 : l2 (-P.X) P.X (fun x => 2 * (ζ x ^ 2 * j3 x ^ 2)) ≤ 2 * P.M ^ 2 * P.lam := by
      refine (l2_le_const (C := 2 * P.M ^ 2) hab (by positivity) cJ fun x hx => ?_).trans_eq (by rw [hlam])
      have := am2R (le_refl |(2 : ℝ)|) (am2R (hz2 x hx) (apowR 2 (hj3b x hx)))
      rw [abs_two] at this; linarith only [this]
    have d4 : l2 (-P.X) P.X (fun x => 2 * (ζ x ^ 2 * g3 x ^ 2)) ≤ 2 * om := by
      rw [home]
      exact l2_le_of_abs_le (g := fun x => ζ x ^ 2 * g3 x ^ 2) hab zero_le_two cW com3 fun x _ => by
        rw [abs_mul, abs_two]
    have := mul_le_mul_of_nonneg_left (d2.trans (add_le_add d3 d4)) hCC2
    linarith only [d1, this]
  have lE : l2 (-P.X) P.X fE ≤ CC3 * P.K2 ^ 2 * P.M * P.lam := by
    refine (l2_le_const (C := CC3 * P.K2 ^ 2 * P.M) hab (by positivity) cE fun x hx => ?_).trans_eq (by rw [hlam])
    have := am2R (hz2 x hx) (am2R (am2R (hc3 x hx) (apowR 2 (hp1 x hx))) (hj3b x hx)); simpa [fE] using this
  have lF : l2 (-P.X) P.X fF ≤ CC3 * P.K2 ^ 2 * K := by
    refine (l2_le_of_abs_le (C := CC3 * P.K2 ^ 2) hab (by positivity) cF cg3 fun x hx => ?_).trans
      (mul_le_mul_of_nonneg_left hg3 (by positivity))
    have := am2R (am2R (hz2 x hx) (am2R (hc3 x hx) (apowR 2 (hp1 x hx)))) (le_refl |g3 x|)
    calc |fF x| = |ζ x ^ 2 * (c3 x * p1 x ^ 2) * g3 x| := by simp only [fF]; ring_nf
      _ ≤ 1 * (CC3 * P.K2 ^ 2) * |g3 x| := this
      _ = CC3 * P.K2 ^ 2 * |g3 x| := by ring
  have lG : l2 (-P.X) P.X fG ≤ CC4 * P.K2 ^ 4 * P.lam := by
    refine (l2_le_const (C := CC4 * P.K2 ^ 4) hab (by positivity) cG fun x hx => ?_).trans_eq (by rw [hlam])
    have := am2R (hz2 x hx) (am2R (hc4 x hx) (apowR 4 (hp1 x hx))); simpa [fG] using this
  rw [esum]; unfold nu0R
  linarith only [tri, lA, lB, lC, lD, lE, lF, lG]

/-- Generalized `E3Slice.slice_bound` with free `K` and output `fPolyR P K (√(√s))`. -/
private theorem slice_bound_R (P : Params) {K : ℝ} (hX : 0 < P.X) (hZ : 0 ≤ P.Z) (hZ2 : 0 ≤ P.Z2) (hK : 0 ≤ K)
    {ζ ζ1 ζ2 a c1 c2 c3 c4 p1 p2 p3 p4 j3 j4 j5 : ℝ → ℝ}
    (hζ : C1On (-P.X) P.X ζ ζ1) (cζ2 : ContinuousOn ζ2 (Icc (-P.X) P.X))
    (hζa : ζ (-P.X) = 0) (hζb : ζ P.X = 0)
    (hζ0 : ∀ x ∈ Icc (-P.X) P.X, 0 ≤ ζ x) (hζ1 : ∀ x ∈ Icc (-P.X) P.X, ζ x ≤ 1)
    (hZb : ∀ x ∈ Icc (-P.X) P.X, |ζ1 x| ≤ P.Z) (hZ2b : ∀ x ∈ Icc (-P.X) P.X, |ζ2 x| ≤ P.Z2)
    (ca : ContinuousOn a (Icc (-P.X) P.X)) (cc1 : ContinuousOn c1 (Icc (-P.X) P.X))
    (cc2 : ContinuousOn c2 (Icc (-P.X) P.X)) (cc3 : ContinuousOn c3 (Icc (-P.X) P.X))
    (cc4 : ContinuousOn c4 (Icc (-P.X) P.X)) (cp1 : ContinuousOn p1 (Icc (-P.X) P.X))
    (haL : ∀ x ∈ Icc (-P.X) P.X, aMin ≤ a x) (haU : ∀ x ∈ Icc (-P.X) P.X, a x ≤ 1)
    (hc1 : ∀ x ∈ Icc (-P.X) P.X, |c1 x| ≤ CC1) (hc2 : ∀ x ∈ Icc (-P.X) P.X, |c2 x| ≤ CC2)
    (hc3 : ∀ x ∈ Icc (-P.X) P.X, |c3 x| ≤ CC3) (hc4 : ∀ x ∈ Icc (-P.X) P.X, |c4 x| ≤ CC4)
    (hp1 : ∀ x ∈ Icc (-P.X) P.X, |p1 x| ≤ P.K2)
    (hp2 : C1On (-P.X) P.X p2 p3) (hp3 : C1On (-P.X) P.X p3 p4)
    (hj3 : C1On (-P.X) P.X j3 j4) (hj4 : C1On (-P.X) P.X j4 j5)
    (hj3b : ∀ x ∈ Icc (-P.X) P.X, |j3 x| ≤ P.M) (hj4b : ∀ x ∈ Icc (-P.X) P.X, |j4 x| ≤ P.M)
    (hj5b : l2 (-P.X) P.X j5 ≤ P.M)
    (hg3 : l2 (-P.X) P.X (fun x => p2 x - j3 x) ≤ K) :
    -(∫ x in (-P.X)..P.X,
        (ζ x ^ 4 * (p4 x - j5 x) + 8 * ζ x ^ 3 * ζ1 x * (p3 x - j4 x)
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * (p2 x - j3 x)) *
        (a x * p4 x + c1 x * p1 x * p3 x + c2 x * p2 x ^ 2 + c3 x * p1 x ^ 2 * p2 x + c4 x * p1 x ^ 4))
      ≤ fPolyR P K (√(√(l2 (-P.X) P.X (fun x => ζ x ^ 2 * (p4 x - j5 x))))) := by
  have hab : -P.X ≤ P.X := by linarith
  have h0I : (0 : ℝ) ∈ Icc (-P.X) P.X := ⟨by linarith, hX.le⟩
  have hK2 : 0 ≤ P.K2 := (abs_nonneg _).trans (hp1 0 h0I)
  have hq : 0 ≤ P.q := by unfold Params.q; positivity
  set g3 : ℝ → ℝ := fun x => p2 x - j3 x with hg3e
  set g4 : ℝ → ℝ := fun x => p3 x - j4 x with hg4e
  set g5 : ℝ → ℝ := fun x => p4 x - j5 x with hg5e
  have dg3 : C1On (-P.X) P.X g3 g4 := hp2.sub hj3
  have dg4 : C1On (-P.X) P.X g4 g5 := hp3.sub hj4
  have cζ := hζ.cont; have cζ1 := hζ.cont'
  have cg3 := dg3.cont; have cg4 := dg4.cont; have cg5 := dg4.cont'
  set Q : ℝ → ℝ := fun x => 12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x with hQe
  set N : ℝ → ℝ := fun x => a x * j5 x + c1 x * p1 x * j4 x + c1 x * p1 x * g4 x + c2 x * p2 x ^ 2
    + c3 x * p1 x ^ 2 * j3 x + c3 x * p1 x ^ 2 * g3 x + c4 x * p1 x ^ 4 with hNe
  have hz1 : ∀ x ∈ Icc (-P.X) P.X, |ζ x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (hζ0 x hx)]; exact hζ1 x hx
  have ha1 : ∀ x ∈ Icc (-P.X) P.X, |a x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (aMin_pos'.le.trans (haL x hx))]; exact haU x hx
  have hQ : ∀ x ∈ Icc (-P.X) P.X, |Q x| ≤ P.q * ζ x ^ 2 := by
    intro x hx
    have z0 := hζ0 x hx; have z1 := hζ1 x hx
    have e1 : ζ1 x ^ 2 ≤ P.Z ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hZb x hx) 2
    have e3 : ζ x ^ 3 ≤ ζ x ^ 2 := by
      have := mul_le_mul_of_nonneg_left z1 (sq_nonneg (ζ x)); rw [pow_succ]; linarith
    have e4 : |ζ x ^ 3 * ζ2 x| ≤ ζ x ^ 2 * P.Z2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg z0 3)]
      exact mul_le_mul e3 (hZ2b x hx) (abs_nonneg _) (sq_nonneg _)
    obtain ⟨e5a, e5b⟩ := abs_le.1 e4
    have e6 : 12 * ζ x ^ 2 * ζ1 x ^ 2 ≤ 12 * ζ x ^ 2 * P.Z ^ 2 := mul_le_mul_of_nonneg_left e1 (by positivity)
    have e7 : 0 ≤ 12 * ζ x ^ 2 * ζ1 x ^ 2 := by positivity
    have e8 : 0 ≤ ζ x ^ 2 * P.Z ^ 2 := by positivity
    have hqe : P.q * ζ x ^ 2 = 12 * ζ x ^ 2 * P.Z ^ 2 + 4 * (ζ x ^ 2 * P.Z2) := by unfold Params.q; ring
    simp only [hQe]
    rw [abs_le]; constructor <;> linarith only [e5a, e5b, e6, e7, e8, hqe]
  have cs5 : ContinuousOn (fun x => ζ x ^ 2 * g5 x) (Icc (-P.X) P.X) := by fun_prop
  have cY4 : ContinuousOn (fun x => ζ x * g4 x) (Icc (-P.X) P.X) := by fun_prop
  have cνN : ContinuousOn (fun x => ζ x ^ 2 * N x) (Icc (-P.X) P.X) := by
    rw [hNe]; have := hp2.cont; have := hp3.cont; have := hj3.cont; have := hj4.cont; have := hj4.cont'; fun_prop
  have com3 : ContinuousOn (fun x => ζ x ^ 2 * g3 x ^ 2) (Icc (-P.X) P.X) := by fun_prop
  set s := l2 (-P.X) P.X (fun x => ζ x ^ 2 * g5 x) with hs
  set Y := l2 (-P.X) P.X (fun x => ζ x * g4 x) with hY
  set ν := l2 (-P.X) P.X (fun x => ζ x ^ 2 * N x) with hν
  set om := l2 (-P.X) P.X (fun x => ζ x ^ 2 * g3 x ^ 2) with hom
  set Kg := l2 (-P.X) P.X g3 with hKg
  have hs0 : 0 ≤ s := l2_nonneg _
  have hY0 : 0 ≤ Y := l2_nonneg _
  have hν0 : 0 ≤ ν := l2_nonneg _
  have bY : Y ≤ 2 * P.Z * K + √(K * s) := by
    have h := l2_mul_le_ibp hab hζ dg3 dg4 hζa hζb hZb
    have h1 : 2 * P.Z * Kg ≤ 2 * P.Z * K := mul_le_mul_of_nonneg_left hg3 (by positivity)
    have h2 : √(Kg * s) ≤ √(K * s) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hg3 hs0)
    exact h.trans (by linarith only [h1, h2])
  have bom : om ≤ √(K ^ 3 * (P.Z * K + Y)) := by
    have du : C1On (-P.X) P.X (fun x => ζ x * g3 x) (fun x => ζ1 x * g3 x + ζ x * g4 x) := hζ.mul dg3
    have h4 := integral_pow_four_le hab du (by simp [hζa]) (by simp [hζb])
    have hu : l2 (-P.X) P.X (fun x => ζ x * g3 x) ≤ K :=
      (l2_mul_le hab cζ cg3 hz1).trans hg3
    have hu' : l2 (-P.X) P.X (fun x => ζ1 x * g3 x + ζ x * g4 x) ≤ P.Z * K + Y := by
      have t1 := l2_add_le hab (by fun_prop : ContinuousOn (fun x => ζ1 x * g3 x) (Icc (-P.X) P.X))
        (by fun_prop : ContinuousOn (fun x => ζ x * g4 x) (Icc (-P.X) P.X))
      have t2 : l2 (-P.X) P.X (fun x => ζ1 x * g3 x) ≤ P.Z * Kg := by
        refine l2_le_of_abs_le (g := g3) hab hZ (by fun_prop) cg3 (fun x hx => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hZb x hx) (abs_nonneg _)
      have t3 : P.Z * Kg ≤ P.Z * K := mul_le_mul_of_nonneg_left hg3 hZ
      exact (t1 : l2 _ _ (fun x => ζ1 x * g3 x + ζ x * g4 x) ≤ _).trans (by linarith only [t2, t3])
    have e : om = √(∫ x in (-P.X)..P.X, (ζ x * g3 x) ^ 4) := by
      rw [hom]; unfold l2; congr 1; congr 1; funext x; ring
    rw [e]; apply Real.sqrt_le_sqrt
    exact h4.trans (mul_le_mul (pow_le_pow_left₀ (l2_nonneg _) hu 3) hu' (l2_nonneg _) (pow_nonneg hK 3))
  have bν : ν ≤ nu0R P K + CC1 * P.K2 * Y + 2 * CC2 * om := by
    rw [hν, hNe]
    exact slice_nu_bound_R P hX hK cζ hζ0 hζ1 ca cc1 cc2 cc3 cc4 cp1 haL haU hc1 hc2 hc3 hc4 hp1
      hp2 hp3 hj3 hj4 hj3b hj4b hj5b hg3 hY hom
  set F1 : ℝ → ℝ := fun x => a x * (ζ x ^ 2 * g5 x) ^ 2 with hF1
  set F2 : ℝ → ℝ := fun x => (ζ x ^ 2 * g5 x) * (ζ x ^ 2 * N x) with hF2
  set F3 : ℝ → ℝ := fun x => 8 * ζ1 x * a x * ((ζ x * g4 x) * (ζ x ^ 2 * g5 x)) with hF3
  set F4 : ℝ → ℝ := fun x => 8 * ζ1 x * ((ζ x * g4 x) * (ζ x ^ 2 * N x)) with hF4
  set F5 : ℝ → ℝ := fun x => Q x * a x * (g3 x * g5 x) with hF5
  set F6 : ℝ → ℝ := fun x => Q x * (g3 x * N x) with hF6
  have cQ : ContinuousOn Q (Icc (-P.X) P.X) := by rw [hQe]; fun_prop
  have cN : ContinuousOn N (Icc (-P.X) P.X) := by
    rw [hNe]; have := hp2.cont; have := hp3.cont; have := hj3.cont; have := hj4.cont; have := hj4.cont'; fun_prop
  have c1' : ContinuousOn F1 (Icc (-P.X) P.X) := by rw [hF1]; fun_prop
  have c2' : ContinuousOn F2 (Icc (-P.X) P.X) := by rw [hF2]; fun_prop
  have c3' : ContinuousOn F3 (Icc (-P.X) P.X) := by rw [hF3]; fun_prop
  have c4' : ContinuousOn F4 (Icc (-P.X) P.X) := by rw [hF4]; fun_prop
  have c5' : ContinuousOn F5 (Icc (-P.X) P.X) := by rw [hF5]; fun_prop
  have c6' : ContinuousOn F6 (Icc (-P.X) P.X) := by rw [hF6]; fun_prop
  clear_value F1 F2 F3 F4 F5 F6
  have hc2' : ContinuousOn (fun x => F1 x + F2 x) (Icc (-P.X) P.X) := c1'.add c2'
  have hc3' : ContinuousOn (fun x => F1 x + F2 x + F3 x) (Icc (-P.X) P.X) := hc2'.add c3'
  have hc4' : ContinuousOn (fun x => F1 x + F2 x + F3 x + F4 x) (Icc (-P.X) P.X) := hc3'.add c4'
  have hc5' : ContinuousOn (fun x => F1 x + F2 x + F3 x + F4 x + F5 x) (Icc (-P.X) P.X) := hc4'.add c5'
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-P.X) P.X) → IntervalIntegrable f volume (-P.X) P.X :=
    fun hf => hf.intervalIntegrable_of_Icc hab
  have hsplit : (∫ x in (-P.X)..P.X,
        (ζ x ^ 4 * (p4 x - j5 x) + 8 * ζ x ^ 3 * ζ1 x * (p3 x - j4 x)
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * (p2 x - j3 x)) *
        (a x * p4 x + c1 x * p1 x * p3 x + c2 x * p2 x ^ 2 + c3 x * p1 x ^ 2 * p2 x + c4 x * p1 x ^ 4)) =
      (∫ x in (-P.X)..P.X, F1 x) + (∫ x in (-P.X)..P.X, F2 x) + (∫ x in (-P.X)..P.X, F3 x)
        + (∫ x in (-P.X)..P.X, F4 x) + (∫ x in (-P.X)..P.X, F5 x) + (∫ x in (-P.X)..P.X, F6 x) := by
    rw [intervalIntegral.integral_congr (g := fun x => F1 x + F2 x + F3 x + F4 x + F5 x + F6 x) (fun x _ => by
        simp only [hF1, hF2, hF3, hF4, hF5, hF6, hQe, hNe, hg3e, hg4e, hg5e]; ring)]
    rw [intervalIntegral.integral_add (ii hc5') (ii c6'), intervalIntegral.integral_add (ii hc4') (ii c5'),
      intervalIntegral.integral_add (ii hc3') (ii c4'), intervalIntegral.integral_add (ii hc2') (ii c3'),
      intervalIntegral.integral_add (ii c1') (ii c2')]
  have b1 : aMin * s ^ 2 ≤ ∫ x in (-P.X)..P.X, F1 x := by
    rw [hF1]; exact integral_mul_sq_ge (f := fun x => ζ x ^ 2 * g5 x) hab ca cs5 haL
  have b2 : |∫ x in (-P.X)..P.X, F2 x| ≤ 1 * (s * ν) :=
    abs_integral_le_of_abs_le (f := fun x => ζ x ^ 2 * g5 x) (g := fun x => ζ x ^ 2 * N x)
      hab zero_le_one c2' cs5 cνN fun x _ => by rw [hF2, one_mul]
  have b3 : |∫ x in (-P.X)..P.X, F3 x| ≤ (8 * P.Z) * (Y * s) :=
    abs_integral_le_of_abs_le (f := fun x => ζ x * g4 x) (g := fun x => ζ x ^ 2 * g5 x)
      hab (by positivity) c3' cY4 cs5 fun x hx => by
      have := am2R (am2R (le_refl |(8 : ℝ)|) (hZb x hx)) (ha1 x hx)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this
      rw [hF3, abs_mul]
      exact (mul_le_mul_of_nonneg_right this (abs_nonneg ((ζ x * g4 x) * (ζ x ^ 2 * g5 x)))).trans_eq (by ring)
  have b4 : |∫ x in (-P.X)..P.X, F4 x| ≤ (8 * P.Z) * (Y * ν) :=
    abs_integral_le_of_abs_le (f := fun x => ζ x * g4 x) (g := fun x => ζ x ^ 2 * N x)
      hab (by positivity) c4' cY4 cνN fun x hx => by
      have := am2R (le_refl |(8 : ℝ)|) (hZb x hx)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)] at this
      rw [hF4, abs_mul]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have b5 : |∫ x in (-P.X)..P.X, F5 x| ≤ P.q * (Kg * s) :=
    abs_integral_le_of_abs_le (f := g3) (g := fun x => ζ x ^ 2 * g5 x) hab hq c5' cg3 cs5 fun x hx => by
      have h1 := am2R (hQ x hx) (ha1 x hx)
      rw [hF5, abs_mul, show g3 x * (ζ x ^ 2 * g5 x) = ζ x ^ 2 * (g3 x * g5 x) by ring, abs_mul (ζ x ^ 2),
        abs_of_nonneg (sq_nonneg (ζ x))]
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg (g3 x * g5 x))).trans_eq (by ring)
  have b6 : |∫ x in (-P.X)..P.X, F6 x| ≤ P.q * (Kg * ν) :=
    abs_integral_le_of_abs_le (f := g3) (g := fun x => ζ x ^ 2 * N x) hab hq c6' cg3 cνN fun x hx => by
      rw [hF6, abs_mul, show g3 x * (ζ x ^ 2 * N x) = ζ x ^ 2 * (g3 x * N x) by ring, abs_mul (ζ x ^ 2),
        abs_of_nonneg (sq_nonneg (ζ x))]
      exact (mul_le_mul_of_nonneg_right (hQ x hx) (abs_nonneg (g3 x * N x))).trans_eq (by ring)
  have hKs : Kg * s ≤ K * s := mul_le_mul_of_nonneg_right hg3 hs0
  have hKν : Kg * ν ≤ K * ν := mul_le_mul_of_nonneg_right hg3 hν0
  have alg := e3_algebra_R P hZ hq hK hK2 hs0 hY0 hν0 bY bom bν
  rw [hsplit]
  have n2 := neg_abs_le (∫ x in (-P.X)..P.X, F2 x)
  have n3 := neg_abs_le (∫ x in (-P.X)..P.X, F3 x)
  have n4 := neg_abs_le (∫ x in (-P.X)..P.X, F4 x)
  have n5 := neg_abs_le (∫ x in (-P.X)..P.X, F5 x)
  have n6 := neg_abs_le (∫ x in (-P.X)..P.X, F6 x)
  have m1 := mul_le_mul_of_nonneg_left hKs hq
  have m2 := mul_le_mul_of_nonneg_left hKν hq
  linarith only [b1, b2, b3, b4, b5, b6, n2, n3, n4, n5, n6, m1, m2, alg]

/-! ### Lemma R time-integrated dissipation & energy (`E₃` and `D₅`) -/

/-- Lemma R (`eq:D5` and `eq:E3`): for any `K ≥ sup_t ‖g₃‖`, `C_*`, `C_θ`, and `θ > 0`,
`E₃(t) ≤ C_* t` and `∫₀ᵗ ∫ ζ_E⁴ g₅² ≤ (C_θ / (2 θ a_min)) t`. -/
theorem lemmaR_E3_and_D5 (P : Params) {t₁ K Cs Cθ θ : ℝ} {h : ℝ × ℝ → ℝ}
    (hO : OHyp P t₁ h) (hK0 : 0 ≤ K) (hθ0 : 0 < θ)
    (hn3 : ∀ s ∈ Icc 0 t₁, l2 (-P.X) P.X (fun x => dx P.X h 3 s x - dx P.X h 3 0 x) ≤ K)
    (hCs : ∀ u : ℝ, 0 ≤ u → fPolyR P K u ≤ Cs / 2)
    (hCθ : ∀ u : ℝ, 0 ≤ u → fPolyR P K u + θ * aMin * u ^ 8 ≤ Cθ / 2)
    {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    (∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 4 * (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 ≤ Cs * t) ∧
    (∫ s in (0 : ℝ)..t, ∫ x in (-P.X)..P.X,
        zetaE P.X P.w x ^ 4 * (dx P.X h 5 s x - dx P.X h 5 0 x) ^ 2 ≤
      (Cθ / (2 * θ * aMin)) * t) := by
  obtain ⟨⟨hX1, hw, hwX, hK3⟩, hcdf, hA, hI⟩ := hO
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with h0 | ht1
  · have ht0 : t = 0 := by linarith [ht.1, ht.2]
    subst ht0; simp
  have hX : 0 < P.X := by linarith
  have hab : -P.X < P.X := by linarith
  have habl : -P.X ≤ P.X := hab.le
  have hwE : 0 < wE P.X P.w := by unfold wE; linarith
  have hρ : 0 < 1 + 2 * P.w := by linarith
  have hu : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := hcdf.smooth
  have h0t : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht1.le⟩
  have h0X : (0 : ℝ) ∈ Icc (-P.X) P.X := ⟨by linarith, hX.le⟩
  set D : ℕ → ℝ × ℝ → ℝ := fun k => (pdx t₁ (-P.X) P.X)^[k] h with hDe
  have hD : ∀ k, ContDiffOn ℝ ∞ (D k) (rect t₁ (-P.X) P.X) := contDiffOn_pdx_iterate hu ht1 hab
  have hdx : ∀ k (s x : ℝ), s ∈ Icc 0 t₁ → x ∈ Icc (-P.X) P.X → dx P.X h k s x = D k (s, x) :=
    fun k s x hs hx => iteratedDerivWithin_eq_pdx_iterate hu ht1 hab hs k x hx
  have hsl : ∀ s ∈ Icc 0 t₁, ContDiffOn ℝ ∞ (fun y => h (s, y)) (Icc (-P.X) P.X) := fun s hs =>
    hu.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hs, hy⟩)
  have hsD : ∀ k, ∀ s ∈ Icc 0 t₁, ContDiffOn ℝ ∞ (dx P.X h k s) (Icc (-P.X) P.X) := fun k s hs =>
    ((hD k).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hs, hy⟩)).congr
      fun y hy => hdx k s y hs hy
  have chain : ∀ k, ∀ s ∈ Icc 0 t₁, C1On (-P.X) P.X (dx P.X h k s) (dx P.X h (k + 1) s) :=
    fun k s hs => c1On_iteratedDerivWithin hab (hsl s hs) k
  have hdxd : ∀ k, ∀ s ∈ Icc 0 t₁, ∀ y ∈ Icc (-P.X) P.X,
      HasDerivWithinAt (dx P.X h k s) (dx P.X h (k + 1) s y) (Icc (-P.X) P.X) y :=
    fun k s hs y hy => hasDerivWithinAt_iteratedDerivWithin hab (hsl s hs) k hy
  set ζ : ℝ → ℝ := zetaE P.X P.w
  set ζ1 : ℝ → ℝ := cutoff1 (1 + 2 * P.w) (wE P.X P.w)
  set ζ2 : ℝ → ℝ := cutoff2 (1 + 2 * P.w) (wE P.X P.w)
  have dζ : C1On (-P.X) P.X ζ ζ1 := c1On_cutoff hρ hwE
  have dζ1 : C1On (-P.X) P.X ζ1 ζ2 := c1On_cutoff1 hρ hwE
  have hζa : ζ (-P.X) = 0 := zetaE_eq_zero hwX (by rw [abs_neg, abs_of_pos hX])
  have hζb : ζ P.X = 0 := zetaE_eq_zero hwX (by rw [abs_of_pos hX])
  have hM : 0 ≤ P.M := (abs_nonneg _).trans (hI.jets 1 le_rfl (by norm_num) 0 h0X)
  have hZ : 0 ≤ P.Z := by unfold Params.Z S1; positivity
  have hZ2 : 0 ≤ P.Z2 := by unfold Params.Z2 S2; positivity
  set u : ℝ × ℝ → ℝ := fun q => D 3 q - D 3 (0, q.2) with hue
  set v : ℝ × ℝ → ℝ := pdt t₁ (-P.X) P.X (D 3) with hve
  set u5 : ℝ × ℝ → ℝ := fun q => D 5 q - D 5 (0, q.2) with hu5e
  have cu : ContinuousOn u (Icc 0 t₁ ×ˢ Icc (-P.X) P.X) :=
    (hD 3).continuousOn.sub ((hD 3).continuousOn.comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2))
      (by fun_prop) fun q hq => ⟨h0t, hq.2⟩)
  have cu5 : ContinuousOn u5 (Icc 0 t₁ ×ˢ Icc (-P.X) P.X) :=
    (hD 5).continuousOn.sub ((hD 5).continuousOn.comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2))
      (by fun_prop) fun q hq => ⟨h0t, hq.2⟩)
  have cv : ContinuousOn v (Icc 0 t₁ ×ˢ Icc (-P.X) P.X) := (contDiffOn_pdt (hD 3) ht1 hab).continuousOn
  have hdu : ∀ s ∈ Ioo 0 t₁, ∀ x ∈ Icc (-P.X) P.X, HasDerivAt (fun r => u (r, x)) (v (s, x)) s :=
    fun s hs x hx => (hasDerivAt_pdt (hD 3) hs hx).sub_const (D 3 (0, x))
  have cφ : ContinuousOn (fun x => ζ x ^ 4) (Icc (-P.X) P.X) := (dζ.cont).pow 4
  -- Core interior-time bound relating `E₃'(s)` to `2 * fPolyR(√(√‖ζ² g₅‖))`
  have h_rate : ∀ s ∈ Ioo 0 t₁,
      ∫ x in (-P.X)..P.X, ζ x ^ 4 * (2 * u (s, x) * v (s, x)) ≤
        2 * fPolyR P K (√(√(l2 (-P.X) P.X (fun x => ζ x ^ 2 * (dx P.X h 5 s x - dx P.X h 5 0 x))))) := by
    intro s hs
    have hsI : s ∈ Icc 0 t₁ := ⟨hs.1.le, hs.2.le⟩
    set Gs : ℝ → ℝ := fun y => Gop P.X h s y
    have hGs : ContDiffOn ℝ ∞ Gs (Icc (-P.X) P.X) := by
      have h1 := hsD 1 s hsI; have h2 := hsD 2 s hsI; have h3 := hsD 3 s hsI
      exact ((contDiff_coefA.comp_contDiffOn h1).mul h3).add ((contDiff_coefB.comp_contDiffOn h1).mul (h2.pow 2))
    set G : ℕ → ℝ → ℝ := fun k => iteratedDerivWithin k Gs (Icc (-P.X) P.X)
    have hG1 : ∀ y ∈ Icc (-P.X) P.X, G 1 y = coefA (dx P.X h 1 s y) * dx P.X h 4 s y
        + coefC2 (dx P.X h 1 s y) * dx P.X h 2 s y * dx P.X h 3 s y
        + coefB1 (dx P.X h 1 s y) * dx P.X h 2 s y ^ 3 := by
      intro y hy; simp only [G, iteratedDerivWithin_one]
      exact (hasDerivWithinAt_G (hdxd 1 s hsI y hy) (hdxd 2 s hsI y hy) (hdxd 3 s hsI y hy)).derivWithin
        (uniqueDiffOn_Icc hab y hy)
    have hG2 : ∀ y ∈ Icc (-P.X) P.X, G 2 y = coefA (dx P.X h 1 s y) * dx P.X h 5 s y
        + coefC1 (dx P.X h 1 s y) * dx P.X h 2 s y * dx P.X h 4 s y + coefC2 (dx P.X h 1 s y) * dx P.X h 3 s y ^ 2
        + coefC3 (dx P.X h 1 s y) * dx P.X h 2 s y ^ 2 * dx P.X h 3 s y
        + coefC4 (dx P.X h 1 s y) * dx P.X h 2 s y ^ 4 := by
      intro y hy
      have e : G 2 y = derivWithin (G 1) (Icc (-P.X) P.X) y := by
        simp only [G]; show iteratedDerivWithin (1 + 1) Gs (Icc (-P.X) P.X) y = _; rw [iteratedDerivWithin_succ]
      rw [e, derivWithin_congr (fun z hz => hG1 z hz) (hG1 y hy)]
      exact (hasDerivWithinAt_Gx (hdxd 1 s hsI y hy) (hdxd 2 s hsI y hy) (hdxd 3 s hsI y hy)
        (hdxd 4 s hsI y hy)).derivWithin (uniqueDiffOn_Icc hab y hy)
    have hv : ∀ x ∈ Icc (-P.X) P.X, v (s, x) = -G 4 x := by
      intro x hx
      have hq : (s, x) ∈ rect t₁ (-P.X) P.X := ⟨hsI, hx⟩
      have hut := contDiffOn_pdt hu ht1 hab
      have e1 : v (s, x) = iteratedDerivWithin 3 (fun y => pdt t₁ (-P.X) P.X h (s, y)) (Icc (-P.X) P.X) x := by
        rw [hve]; simp only [hDe]
        rw [pdt_pdx_iterate hu ht1 hab 3 _ hq]
        exact (iteratedDerivWithin_eq_pdx_iterate hut ht1 hab hsI 3 x hx).symm
      have e2 : Set.EqOn (fun y => pdt t₁ (-P.X) P.X h (s, y)) (-(derivWithin Gs (Icc (-P.X) P.X)))
          (Icc (-P.X) P.X) := by
        intro y hy
        show pdt t₁ (-P.X) P.X h (s, y) = -(derivWithin Gs (Icc (-P.X) P.X) y)
        rw [← derivWithin_eq_pdt hu ht1 ⟨hsI, hy⟩]
        exact hcdf.eqn s hsI y hy
      rw [e1, iteratedDerivWithin_congr e2 hx, iteratedDerivWithin_neg, ← iteratedDerivWithin_succ']
    set g3 : ℝ → ℝ := fun x => dx P.X h 3 s x - dx P.X h 3 0 x with hg3e
    set g4 : ℝ → ℝ := fun x => dx P.X h 4 s x - dx P.X h 4 0 x with hg4e
    set g5 : ℝ → ℝ := fun x => dx P.X h 5 s x - dx P.X h 5 0 x with hg5e
    have dg3 : C1On (-P.X) P.X g3 g4 := (chain 3 s hsI).sub (chain 3 0 h0t)
    have dg4 : C1On (-P.X) P.X g4 g5 := (chain 4 s hsI).sub (chain 4 0 h0t)
    have dφ : C1On (-P.X) P.X (fun x => ζ x ^ 4 * g3 x)
        (fun x => 4 * ζ x ^ 3 * ζ1 x * g3 x + ζ x ^ 4 * g4 x) :=
      { cont := (dζ.cont.pow 4).mul dg3.cont
        hasDeriv := fun x hx =>
          (((dζ.hasDeriv x hx).pow 4).mul (dg3.hasDeriv x hx)).congr_deriv
            (by simp only [Pi.pow_apply]; push_cast; ring)
        cont' := by have := dζ.cont; have := dζ.cont'; have := dg3.cont; have := dg3.cont'; fun_prop }
    have dφ1 : C1On (-P.X) P.X (fun x => 4 * ζ x ^ 3 * ζ1 x * g3 x + ζ x ^ 4 * g4 x)
        (fun x => ζ x ^ 4 * g5 x + 8 * ζ x ^ 3 * ζ1 x * g4 x
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * g3 x) :=
      { cont := by have := dζ.cont; have := dζ.cont'; have := dg3.cont; have := dg3.cont'; fun_prop
        hasDeriv := fun x hx => by
          have h1 := dζ.hasDeriv x hx; have h2 := dζ1.hasDeriv x hx
          have h3 := dg3.hasDeriv x hx; have h4 := dg4.hasDeriv x hx
          exact ((((h1.pow 3).const_mul 4).mul h2).mul h3 |>.add ((h1.pow 4).mul h4)).congr_deriv
            (by simp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring)
        cont' := by
          have := dζ.cont; have := dζ.cont'; have := dζ1.cont'; have := dg3.cont; have := dg4.cont
          have := dg4.cont'; fun_prop }
    have hGc : ∀ k, C1On (-P.X) P.X (G k) (G (k + 1)) := fun k => c1On_iteratedDerivWithin hab hGs k
    have ibp := integral_ibp2 habl dφ dφ1 (hGc 2) (hGc 3) (by simp [hζa]) (by simp [hζb])
      (by simp [hζa]) (by simp [hζb])
    have e1 : ∫ x in (-P.X)..P.X, ζ x ^ 4 * (2 * u (s, x) * v (s, x)) =
        -2 * ∫ x in (-P.X)..P.X, ζ x ^ 4 * g3 x * G 4 x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le habl] at hx; simp only [hue, hg3e]
      rw [hv x hx, hdx 3 s x hsI hx, hdx 3 0 x h0t hx]; ring
    have e2 : ∫ x in (-P.X)..P.X, (ζ x ^ 4 * g5 x + 8 * ζ x ^ 3 * ζ1 x * g4 x
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * g3 x) * G 2 x =
        ∫ x in (-P.X)..P.X, (ζ x ^ 4 * (dx P.X h 5 s x - dx P.X h 5 0 x)
          + 8 * ζ x ^ 3 * ζ1 x * (dx P.X h 4 s x - dx P.X h 4 0 x)
          + (12 * ζ x ^ 2 * ζ1 x ^ 2 + 4 * ζ x ^ 3 * ζ2 x) * (dx P.X h 3 s x - dx P.X h 3 0 x)) *
          (coefA (dx P.X h 1 s x) * dx P.X h 5 s x
            + coefC1 (dx P.X h 1 s x) * dx P.X h 2 s x * dx P.X h 4 s x
            + coefC2 (dx P.X h 1 s x) * dx P.X h 3 s x ^ 2
            + coefC3 (dx P.X h 1 s x) * dx P.X h 2 s x ^ 2 * dx P.X h 3 s x
            + coefC4 (dx P.X h 1 s x) * dx P.X h 2 s x ^ 4) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le habl] at hx; simp only [hg3e, hg4e, hg5e]; rw [hG2 x hx]
    have hsl1 : ∀ x ∈ Icc (-P.X) P.X, |dx P.X h 1 s x| ≤ 1 / 4 := hA.slope s hsI
    have c1s := (chain 1 s hsI).cont
    have hj5 : l2 (-P.X) P.X (dx P.X h 5 0) ≤ P.M := by
      unfold l2; exact (Real.sqrt_le_sqrt hI.fifth).trans_eq (Real.sqrt_sq hM)
    have hsb := slice_bound_R P hX hZ hZ2 hK0 (ζ := ζ) (ζ1 := ζ1) (ζ2 := ζ2)
      (a := fun x => coefA (dx P.X h 1 s x)) (c1 := fun x => coefC1 (dx P.X h 1 s x))
      (c2 := fun x => coefC2 (dx P.X h 1 s x)) (c3 := fun x => coefC3 (dx P.X h 1 s x))
      (c4 := fun x => coefC4 (dx P.X h 1 s x))
      dζ dζ1.cont' hζa hζb (fun x _ => cutoff_nonneg x) (fun x _ => cutoff_le_one x)
      (fun x _ => abs_cutoff1_le hwE x) (fun x _ => abs_cutoff2_le hwE x)
      (continuous_coefA.comp_continuousOn c1s) (continuous_coefC1.comp_continuousOn c1s)
      (continuous_coefC2.comp_continuousOn c1s) (continuous_coefC3.comp_continuousOn c1s)
      (continuous_coefC4.comp_continuousOn c1s) (chain 2 s hsI).cont
      (fun x hx => aMin_le_coefA (hsl1 x hx)) (fun x _ => coefA_le_one)
      (fun x hx => abs_coefC1_le (hsl1 x hx)) (fun x hx => abs_coefC2_le (hsl1 x hx))
      (fun x hx => abs_coefC3_le (hsl1 x hx)) (fun x hx => abs_coefC4_le (hsl1 x hx))
      (hA.curv s hsI) (chain 3 s hsI) (chain 4 s hsI) (chain 3 0 h0t) (chain 4 0 h0t)
      (fun x hx => hI.jets 3 (by norm_num) (by norm_num) x hx)
      (fun x hx => hI.jets 4 (by norm_num) (by norm_num) x hx) hj5 (hn3 s hsI)
    rw [e1, ibp, e2]
    linarith only [hsb]
  -- (a) `E₃(t) ≤ Cs * t`
  have hL_E3 : ∀ s ∈ Ioo 0 t₁, ∫ x in (-P.X)..P.X, ζ x ^ 4 * (2 * u (s, x) * v (s, x)) ≤ Cs := by
    intro s hs
    have hfb := hCs (√(√(l2 (-P.X) P.X (fun x => ζ x ^ 2 * (dx P.X h 5 s x - dx P.X h 5 0 x)))))
      (Real.sqrt_nonneg _)
    exact (h_rate s hs).trans (by linarith only [hfb])
  have hE3_u := cutoffEnergy_le habl cφ cu cv hdu hL_E3 t ht
  have e0 : ∫ x in (-P.X)..P.X, ζ x ^ 4 * u (0, x) ^ 2 = 0 := by simp [hue]
  have et : ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 =
      ∫ x in (-P.X)..P.X, ζ x ^ 4 * u (t, x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le habl] at hx; simp only [hue]; rw [hdx 3 t x ht hx, hdx 3 0 x h0t hx]
  have resE3 : ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 3 t x - dx P.X h 3 0 x) ^ 2 ≤ Cs * t := by
    rw [et]; linarith only [hE3_u, e0]
  -- (b) `∫₀ᵗ ∫ ζ_E⁴ g₅² ≤ (Cθ / (2 θ aMin)) * t`
  -- Extend `u5` smoothly to `ℝ × ℝ` via `ext2` so `s_sq_ext` is continuous everywhere on `ℝ`
  set φ' : ℝ → ℝ := fun x => ζ (CutoffEnergy.clampI (-P.X) P.X x) ^ 4
  set u5' := CutoffEnergy.ext2 t₁ (-P.X) P.X u5
  have hφ'c : Continuous φ' := ((dζ.cont.comp_continuous (CutoffEnergy.continuous_clampI (-P.X) P.X)
    (CutoffEnergy.clampI_mem habl)).pow 4)
  have hu5'c : Continuous u5' := CutoffEnergy.continuous_ext2 ht1.le habl cu5
  set s_sq_ext : ℝ → ℝ := fun r => ∫ x in (-P.X)..P.X, φ' x * u5' (r, x) ^ 2
  have hs_sq_ext_cont : Continuous s_sq_ext :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r x => φ' x * u5' (r, x) ^ 2) (by
        show Continuous fun q : ℝ × ℝ => φ' q.2 * u5' (q.1, q.2) ^ 2
        exact (hφ'c.comp continuous_snd).mul ((hu5'c.comp (continuous_fst.prodMk continuous_snd)).pow 2)) (-P.X) P.X
  have hs_sq_eq : ∀ r ∈ Icc 0 t₁,
      s_sq_ext r = ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 5 r x - dx P.X h 5 0 x) ^ 2 := by
    intro r hr
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le habl] at hx
    simp only [φ', CutoffEnergy.clampI_of_mem hx, u5', CutoffEnergy.ext2_eq hr hx, hu5e,
      hdx 5 r x hr hx, hdx 5 0 x h0t hx]
  set E3fn : ℝ → ℝ := fun r => ∫ x in (-P.X)..P.X, ζ x ^ 4 * u (r, x) ^ 2
  set Sfn : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, s_sq_ext s
  have hS_deriv : ∀ r : ℝ, HasDerivAt Sfn (s_sq_ext r) r := fun r =>
    (hs_sq_ext_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hS_cont : Continuous Sfn := continuous_iff_continuousAt.2 fun r => (hS_deriv r).continuousAt
  set F : ℝ → ℝ := fun r => E3fn r + (2 * θ * aMin) * Sfn r - Cθ * r
  have hF_cont : ContinuousOn F (Icc 0 t₁) :=
    ((cutoffEnergy_continuousOn habl cφ cu).add (continuous_const.mul hS_cont).continuousOn).sub
      (continuousOn_const.mul continuousOn_id)
  have hF_anti : AntitoneOn F (Icc 0 t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hF_cont
    · rw [interior_Icc]; intro r hr
      exact (((cutoffEnergy_hasDerivAt habl cφ cu cv hdu hr).add
        ((hS_deriv r).const_mul (2 * θ * aMin))).sub ((hasDerivAt_id' r).const_mul Cθ)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro r hr
      have hrI : r ∈ Icc 0 t₁ := ⟨hr.1.le, hr.2.le⟩
      have hD := ((cutoffEnergy_hasDerivAt habl cφ cu cv hdu hr).add
        ((hS_deriv r).const_mul (2 * θ * aMin))).sub ((hasDerivAt_id' r).const_mul Cθ)
      rw [show deriv F r = deriv (((fun s => ∫ x in (-P.X)..P.X, ζ x ^ 4 * u (s, x) ^ 2) +
          fun y => 2 * θ * aMin * Sfn y) - fun y => Cθ * y) r from rfl, hD.deriv]
      set g5r : ℝ → ℝ := fun x => ζ x ^ 2 * (dx P.X h 5 r x - dx P.X h 5 0 x)
      set sr : ℝ := l2 (-P.X) P.X g5r
      have hsr_nn : 0 ≤ sr := l2_nonneg _
      have hs_sq_val : s_sq_ext r = sr ^ 2 := by
        rw [hs_sq_eq r hrI, l2_sq habl]
        refine intervalIntegral.integral_congr fun x _ => ?_; dsimp only [g5r]; ring
      have hu_pow8 : √(√sr) ^ 8 = sr ^ 2 := by
        have h1 : √(√sr) ^ 2 = √sr := Real.sq_sqrt (Real.sqrt_nonneg _)
        rw [show √(√sr) ^ 8 = ((√(√sr) ^ 2) ^ 2) ^ 2 by ring, h1, Real.sq_sqrt hsr_nn]
      have h1 := h_rate r hr
      have h2 := hCθ (√(√sr)) (Real.sqrt_nonneg _)
      rw [hs_sq_val, ← hu_pow8]
      linarith
  have hF_le := hF_anti h0t ht ht.1
  have hF0 : F 0 = 0 := by simp [F, E3fn, Sfn, e0]
  have hE3t_nn : 0 ≤ E3fn t :=
    intervalIntegral.integral_nonneg habl fun x _ => mul_nonneg (pow_nonneg (cutoff_nonneg x) 4) (sq_nonneg _)
  have hSint : Sfn t = ∫ s in (0 : ℝ)..t, ∫ x in (-P.X)..P.X,
      ζ x ^ 4 * (dx P.X h 5 s x - dx P.X h 5 0 x) ^ 2 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    exact hs_sq_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have h2θa : 0 < 2 * θ * aMin := by have := aMin_pos'; positivity
  have hbound : (2 * θ * aMin) * Sfn t ≤ Cθ * t := by linarith only [hF_le, hF0, hE3t_nn]
  have resD5 : ∫ s in (0 : ℝ)..t, ∫ x in (-P.X)..P.X,
      ζ x ^ 4 * (dx P.X h 5 s x - dx P.X h 5 0 x) ^ 2 ≤ (Cθ / (2 * θ * aMin)) * t := by
    rw [← hSint, div_mul_eq_mul_div, le_div_iff₀ h2θa]
    linarith [hbound]
  exact ⟨resE3, resD5⟩

/-! ### Fixed-time `Y_q` IBP and time Cauchy-Schwarz (`lemmaR_g4_l2`) -/

/-- Fixed-time Lemma R IBP on `[-rE, rE]` (`rE = 1 + 2w`):
`(1 - δ) ∫_{-1}^1 g₄² ≤ ‖ζ_E² g₃‖ ‖ζ_E² g₅‖ + (Z_q² / δ) ‖ζ_E² g₃‖²`. -/
private theorem yq_ibp_bound (P : Params) (hadm : P.Admissible) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g3 g4 g5 : ℝ → ℝ} (dg3 : C1On (-P.X) P.X g3 g4) (dg4 : C1On (-P.X) P.X g4 g5) :
    (1 - δ) * ∫ x in (-1 : ℝ)..1, g4 x ^ 2 ≤
      l2 (-P.X) P.X (fun x => zetaE P.X P.w x ^ 2 * g3 x) *
          l2 (-P.X) P.X (fun x => zetaE P.X P.w x ^ 2 * g5 x) +
        (P.Zq ^ 2 / δ) * ∫ x in (-P.X)..P.X, zetaE P.X P.w x ^ 4 * g3 x ^ 2 := by
  obtain ⟨hX1, hw, hwX, _⟩ := hadm
  set rE : ℝ := 1 + 2 * P.w
  have hrE1 : 1 ≤ rE := by dsimp only [rE]; linarith
  have hrEX : rE < P.X := by dsimp only [rE]; linarith
  have hrE0 : 0 < rE := by linarith
  have habl : -rE ≤ rE := by linarith
  have hPX : -P.X ≤ P.X := by linarith
  have hsubE : Icc (-rE) rE ⊆ Icc (-P.X) P.X := Icc_subset_Icc (by linarith) hrEX.le
  have hwE : 0 < wE P.X P.w := by unfold wE; linarith
  have hρ : 0 < 1 + 2 * P.w := by linarith
  set ζ := zetaE P.X P.w
  have cζ : ContinuousOn ζ (Icc (-P.X) P.X) := (c1On_cutoff hρ hwE).cont
  set ζq := zetaQ P.w
  set ζq1 := cutoff1 (1 + P.w) P.w
  have dζq : C1On (-rE) rE ζq ζq1 := c1On_cutoff (by linarith) hw
  have hζqa : ζq (-rE) = 0 := zetaQ_eq_zero hw (by rw [abs_neg, abs_of_pos hrE0])
  have hζqb : ζq rE = 0 := zetaQ_eq_zero hw (by rw [abs_of_pos hrE0])
  have dg3' : C1On (-rE) rE g3 g4 := C1On_mono dg3 (by linarith) hrEX.le
  have dg4' : C1On (-rE) rE g4 g5 := C1On_mono dg4 (by linarith) hrEX.le
  have cζq := dζq.cont; have cζq1 := dζq.cont'
  have cg3 := dg3'.cont; have cg4 := dg4'.cont; have cg5 := dg4'.cont'
  -- IBP on `[-rE, rE]`: `∫ (ζq² g4) * g4 = - ∫ (2 ζq ζq' g4 + ζq² g5) * g3`
  have hU : ∀ x ∈ Ioo (min (-rE) rE) (max (-rE) rE),
      HasDerivAt (fun x => ζq x ^ 2 * g4 x) (2 * ζq x * ζq1 x * g4 x + ζq x ^ 2 * g5 x) x := by
    intro x hx; rw [min_eq_left habl, max_eq_right habl] at hx
    exact (((dζq.hasDeriv x hx).pow 2).mul (dg4'.hasDeriv x hx)).congr_deriv
      (by simp only [Pi.pow_apply]; push_cast; ring)
  have hV : ∀ x ∈ Ioo (min (-rE) rE) (max (-rE) rE), HasDerivAt g3 (g4 x) x := by
    intro x hx; rw [min_eq_left habl, max_eq_right habl] at hx; exact dg3'.hasDeriv x hx
  have cU : ContinuousOn (fun x => ζq x ^ 2 * g4 x) (uIcc (-rE) rE) := by
    rw [uIcc_of_le habl]; exact (cζq.pow 2).mul cg4
  have cg3u : ContinuousOn g3 (uIcc (-rE) rE) := by rw [uIcc_of_le habl]; exact cg3
  have cUp : ContinuousOn (fun x => 2 * ζq x * ζq1 x * g4 x + ζq x ^ 2 * g5 x) (uIcc (-rE) rE) := by
    rw [uIcc_of_le habl]; fun_prop
  have cg4u : ContinuousOn g4 (uIcc (-rE) rE) := by rw [uIcc_of_le habl]; exact cg4
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt cU cg3u hU hV
    cUp.intervalIntegrable cg4u.intervalIntegrable
  rw [hζqa, hζqb] at ibp
  set Yq := l2 (-rE) rE (fun x => ζq x * g4 x)
  set X3 := l2 (-rE) rE g3
  set Sq := l2 (-rE) rE (fun x => ζq x ^ 2 * g5 x)
  have hYq_nn : 0 ≤ Yq := l2_nonneg _
  have hX3_nn : 0 ≤ X3 := l2_nonneg _
  have hSq_nn : 0 ≤ Sq := l2_nonneg _
  have hYq_sq : Yq ^ 2 = -(∫ x in (-rE)..rE, 2 * (ζq1 x * g3 x * (ζq x * g4 x))) -
      ∫ x in (-rE)..rE, g3 x * (ζq x ^ 2 * g5 x) := by
    rw [l2_sq habl]
    have e1 : ∫ x in (-rE)..rE, (ζq x * g4 x) ^ 2 = ∫ x in (-rE)..rE, ζq x ^ 2 * g4 x * g4 x := by
      refine intervalIntegral.integral_congr fun x _ => ?_; ring
    have i1 : IntervalIntegrable (fun x => 2 * (ζq1 x * g3 x * (ζq x * g4 x))) volume (-rE) rE :=
      (by fun_prop : ContinuousOn _ (Icc (-rE) rE)).intervalIntegrable_of_Icc habl
    have i2 : IntervalIntegrable (fun x => g3 x * (ζq x ^ 2 * g5 x)) volume (-rE) rE :=
      (by fun_prop : ContinuousOn _ (Icc (-rE) rE)).intervalIntegrable_of_Icc habl
    have e2 : ∫ x in (-rE)..rE, (2 * ζq x * ζq1 x * g4 x + ζq x ^ 2 * g5 x) * g3 x =
        (∫ x in (-rE)..rE, 2 * (ζq1 x * g3 x * (ζq x * g4 x))) +
          ∫ x in (-rE)..rE, g3 x * (ζq x ^ 2 * g5 x) := by
      rw [← intervalIntegral.integral_add i1 i2]
      refine intervalIntegral.integral_congr fun x _ => ?_; ring
    rw [e1, ibp, e2]; ring
  have hZq : ∀ x, |ζq1 x| ≤ P.Zq := fun x => abs_cutoff1_le hw x
  have b1 : |∫ x in (-rE)..rE, 2 * (ζq1 x * g3 x * (ζq x * g4 x))| ≤ 2 * P.Zq * (X3 * Yq) := by
    refine (intervalIntegral.abs_integral_le_integral_abs habl).trans ?_
    have hCS : ∫ x in (-rE)..rE, |g3 x * (ζq x * g4 x)| ≤ X3 * Yq :=
      integral_abs_mul_le_l2 habl cg3 (cζq.mul cg4)
    calc ∫ x in (-rE)..rE, |2 * (ζq1 x * g3 x * (ζq x * g4 x))|
        ≤ ∫ x in (-rE)..rE, 2 * P.Zq * |g3 x * (ζq x * g4 x)| := by
          apply intervalIntegral.integral_mono_on habl
            ((by fun_prop : ContinuousOn _ (Icc (-rE) rE)).intervalIntegrable_of_Icc habl)
            ((by fun_prop : ContinuousOn _ (Icc (-rE) rE)).intervalIntegrable_of_Icc habl)
          intro x _
          rw [show 2 * (ζq1 x * g3 x * (ζq x * g4 x)) = 2 * ζq1 x * (g3 x * (ζq x * g4 x)) by ring,
            abs_mul, abs_mul, abs_two]
          have := mul_le_mul_of_nonneg_right (hZq x) (abs_nonneg (g3 x * (ζq x * g4 x)))
          linarith
      _ = 2 * P.Zq * ∫ x in (-rE)..rE, |g3 x * (ζq x * g4 x)| := intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * P.Zq * (X3 * Yq) :=
          mul_le_mul_of_nonneg_left hCS (by have hZq0 : 0 ≤ P.Zq := (abs_nonneg _).trans (hZq 0); linarith)
  have b2 : |∫ x in (-rE)..rE, g3 x * (ζq x ^ 2 * g5 x)| ≤ X3 * Sq :=
    (intervalIntegral.abs_integral_le_integral_abs habl).trans
      (integral_abs_mul_le_l2 habl cg3 ((cζq.pow 2).mul cg5))
  have hq : Yq ^ 2 ≤ X3 * Sq + 2 * P.Zq * X3 * Yq := by
    rw [hYq_sq]
    have := neg_abs_le (∫ x in (-rE)..rE, 2 * (ζq1 x * g3 x * (ζq x * g4 x)))
    have := neg_abs_le (∫ x in (-rE)..rE, g3 x * (ζq x ^ 2 * g5 x))
    linarith
  -- Young: `(1 - δ) Yq² ≤ X3 Sq + (Zq² / δ) X3²`
  have hYq_young : (1 - δ) * Yq ^ 2 ≤ X3 * Sq + (P.Zq ^ 2 / δ) * X3 ^ 2 := by
    have hsq : 0 ≤ (δ * Yq - P.Zq * X3) ^ 2 := sq_nonneg _
    have hmul : (1 - δ) * Yq ^ 2 * δ ≤ (X3 * Sq + (P.Zq ^ 2 / δ) * X3 ^ 2) * δ := by
      have hed : (P.Zq ^ 2 / δ) * X3 ^ 2 * δ = P.Zq ^ 2 * X3 ^ 2 := by field_simp [hδ0.ne']
      nlinarith
    exact le_of_mul_le_mul_right hmul hδ0
  -- Compare `Sq ≤ ‖ζ^2 g5‖` and `X3^2 ≤ ∫ ζ^4 g3^2` using `ζ = 1` on `[-rE, rE]`
  have hSq_le : Sq ≤ l2 (-P.X) P.X (fun x => ζ x ^ 2 * g5 x) := by
    unfold l2; apply Real.sqrt_le_sqrt
    have hpt : ∫ x in (-rE)..rE, (ζq x ^ 2 * g5 x) ^ 2 ≤ ∫ x in (-rE)..rE, (ζ x ^ 2 * g5 x) ^ 2 := by
      apply intervalIntegral.integral_mono_on habl
        (((cζq.pow 2).mul cg5 : ContinuousOn (fun x => ζq x ^ 2 * g5 x) (Icc (-rE) rE)).pow 2 |>.intervalIntegrable_of_Icc habl)
        ((((cζ.mono hsubE).pow 2).mul cg5 : ContinuousOn (fun x => ζ x ^ 2 * g5 x) (Icc (-rE) rE)).pow 2 |>.intervalIntegrable_of_Icc habl)
      intro x hx
      have hζ1' : ζ x = 1 := zetaE_eq_one hwX (abs_le.2 hx)
      have hζq0 : 0 ≤ ζq x := cutoff_nonneg x
      have hζq1 : ζq x ≤ 1 := cutoff_le_one x
      have hq4 : ζq x ^ 4 ≤ 1 := pow_le_one₀ hζq0 hζq1
      simp only [Pi.pow_apply, Pi.mul_apply]
      rw [hζ1', one_pow, one_mul, mul_pow]
      rw [show (ζq x ^ 2) ^ 2 = ζq x ^ 4 by ring]
      exact (mul_le_mul_of_nonneg_right hq4 (sq_nonneg _)).trans_eq (one_mul _)
    have hint : ∫ x in (-rE)..rE, (ζ x ^ 2 * g5 x) ^ 2 ≤ ∫ x in (-P.X)..P.X, (ζ x ^ 2 * g5 x) ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) habl hrEX.le
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((((cζ.pow 2).mul dg4.cont' : ContinuousOn (fun x => ζ x ^ 2 * g5 x) (Icc (-P.X) P.X))).pow 2 |>.intervalIntegrable_of_Icc hPX)
    exact hpt.trans hint
  have hX3_sq_le : X3 ^ 2 ≤ ∫ x in (-P.X)..P.X, ζ x ^ 4 * g3 x ^ 2 := by
    rw [l2_sq habl]
    have e : ∫ x in (-rE)..rE, g3 x ^ 2 = ∫ x in (-rE)..rE, (ζ x ^ 2 * g3 x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le habl] at hx
      have hζ1' : ζ x = 1 := zetaE_eq_one hwX (abs_le.2 hx)
      rw [hζ1', one_pow, one_mul]
    have e' : ∫ x in (-P.X)..P.X, (ζ x ^ 2 * g3 x) ^ 2 = ∫ x in (-P.X)..P.X, ζ x ^ 4 * g3 x ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ => ?_; ring
    rw [e, ← e']
    exact intervalIntegral.integral_mono_interval (by linarith) habl hrEX.le
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((((cζ.pow 2).mul dg3.cont : ContinuousOn (fun x => ζ x ^ 2 * g3 x) (Icc (-P.X) P.X))).pow 2 |>.intervalIntegrable_of_Icc hPX)
  have hX3_le : X3 ≤ l2 (-P.X) P.X (fun x => ζ x ^ 2 * g3 x) := by
    unfold l2; apply Real.sqrt_le_sqrt
    have e' : (fun x => ζ x ^ 4 * g3 x ^ 2) = (fun x => (ζ x ^ 2 * g3 x) ^ 2) := by funext x; ring
    rwa [l2_sq habl, e'] at hX3_sq_le
  have hg4_le : ∫ x in (-1 : ℝ)..1, g4 x ^ 2 ≤ Yq ^ 2 := by
    rw [l2_sq habl]
    have e : ∫ x in (-1 : ℝ)..1, g4 x ^ 2 = ∫ x in (-1 : ℝ)..1, (ζq x * g4 x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      have hζq1' : ζq x = 1 := zetaQ_eq_one hw (abs_le.2 ⟨by linarith only [hx.1, hw], by linarith only [hx.2, hw]⟩)
      rw [hζq1', one_mul]
    rw [e]
    exact intervalIntegral.integral_mono_interval (by linarith) (by norm_num) hrE1
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((cζq.mul cg4 : ContinuousOn (fun x => ζq x * g4 x) (Icc (-rE) rE)).pow 2 |>.intervalIntegrable_of_Icc habl)
  have h1δ : 0 ≤ 1 - δ := by linarith
  have hLHS : (1 - δ) * ∫ x in (-1 : ℝ)..1, g4 x ^ 2 ≤ (1 - δ) * Yq ^ 2 :=
    mul_le_mul_of_nonneg_left hg4_le h1δ
  have hprod : X3 * Sq ≤ l2 (-P.X) P.X (fun x => ζ x ^ 2 * g3 x) *
      l2 (-P.X) P.X (fun x => ζ x ^ 2 * g5 x) :=
    mul_le_mul hX3_le hSq_le hSq_nn (l2_nonneg _)
  have hsqt : (P.Zq ^ 2 / δ) * X3 ^ 2 ≤
      (P.Zq ^ 2 / δ) * ∫ x in (-P.X)..P.X, ζ x ^ 4 * g3 x ^ 2 :=
    mul_le_mul_of_nonneg_left hX3_sq_le (by positivity)
  linarith only [hLHS, hYq_young, hprod, hsqt]

/-- Lemma R (`eq:R4`): time-averaged `L²` bound on `[-1, 1]` for `g₄ = dx 4 h s - dx 4 h 0`. -/
theorem lemmaR_g4_l2 (P : Params) {t₁ K Cs Cθ θ δ : ℝ} {h : ℝ × ℝ → ℝ}
    (hO : OHyp P t₁ h) (hK0 : 0 ≤ K) (hθ0 : 0 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hCs0 : 0 ≤ Cs) (hCθ0 : 0 ≤ Cθ)
    (hn3 : ∀ s ∈ Icc 0 t₁, l2 (-P.X) P.X (fun x => dx P.X h 3 s x - dx P.X h 3 0 x) ≤ K)
    (hCs : ∀ u : ℝ, 0 ≤ u → fPolyR P K u ≤ Cs / 2)
    (hCθ : ∀ u : ℝ, 0 ≤ u → fPolyR P K u + θ * aMin * u ^ 8 ≤ Cθ / 2)
    {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, (dx P.X h 4 s x - dx P.X h 4 0 x) ^ 2 ≤
      ((1 - δ)⁻¹ * (√(Cs * Cθ / (4 * θ * aMin)) * √t + (P.Zq ^ 2 * Cs / (2 * δ)) * t)) * t := by
  rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
  · rw [← h0]; simp
  have ht1 : 0 < t₁ := ht_pos.trans_le ht.2
  have hadm := hO.adm
  have hX1 := hadm.1
  have hX : 0 < P.X := by linarith
  have hab : -P.X < P.X := by linarith
  have hu : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := hO.cdf.smooth
  have h0t : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht1.le⟩
  set D : ℕ → ℝ × ℝ → ℝ := fun k => (pdx t₁ (-P.X) P.X)^[k] h
  have hD : ∀ k, ContDiffOn ℝ ∞ (D k) (rect t₁ (-P.X) P.X) := contDiffOn_pdx_iterate hu ht1 hab
  have hdx : ∀ k (s x : ℝ), s ∈ Icc 0 t₁ → x ∈ Icc (-P.X) P.X → dx P.X h k s x = D k (s, x) :=
    fun k s x hs hx => iteratedDerivWithin_eq_pdx_iterate hu ht1 hab hs k x hx
  have hsl : ∀ s ∈ Icc 0 t₁, ContDiffOn ℝ ∞ (fun y => h (s, y)) (Icc (-P.X) P.X) := fun s hs =>
    hu.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hs, hy⟩)
  have chain : ∀ k, ∀ s ∈ Icc 0 t₁, C1On (-P.X) P.X (dx P.X h k s) (dx P.X h (k + 1) s) :=
    fun k s hs => c1On_iteratedDerivWithin hab (hsl s hs) k
  set ζ := zetaE P.X P.w
  set g4_int : ℝ → ℝ := fun s => ∫ x in (-1 : ℝ)..1, (dx P.X h 4 s x - dx P.X h 4 0 x) ^ 2
  set g5_int : ℝ → ℝ := fun s => ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 5 s x - dx P.X h 5 0 x) ^ 2
  -- Continuous surrogate for `g4_int` on `[0, t₁]`
  set u4 : ℝ × ℝ → ℝ := fun q => D 4 q - D 4 (0, q.2)
  have cu4 : ContinuousOn u4 (Icc 0 t₁ ×ˢ Icc (-1 : ℝ) 1) :=
    ((hD 4).continuousOn.mono (Set.prod_mono_right (Icc_subset_Icc (by linarith) hX1.le))).sub
      (((hD 4).continuousOn.comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (by fun_prop)
        fun q hq => ⟨h0t, (by linarith [hq.2.1] : -P.X ≤ q.2), hq.2.2.trans hX1.le⟩))
  have hg4c_base : ContinuousOn (fun s => ∫ x in (-1 : ℝ)..1, (1 : ℝ) * u4 (s, x) ^ 2) (Icc 0 t₁) :=
    cutoffEnergy_continuousOn (by norm_num) continuousOn_const cu4
  have hg4_eq : ∀ s ∈ Icc 0 t₁, g4_int s = ∫ x in (-1 : ℝ)..1, (1 : ℝ) * u4 (s, x) ^ 2 := by
    intro s hs
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hxX : x ∈ Icc (-P.X) P.X := ⟨by linarith [hx.1], hx.2.trans hX1.le⟩
    simp only [u4, one_mul, hdx 4 s x hs hxX, hdx 4 0 x h0t hxX]
  have hg4c : ContinuousOn g4_int (Icc 0 t₁) := hg4c_base.congr hg4_eq
  -- Continuous surrogate for `g5_int` on `[0, t₁]`
  set u5 : ℝ × ℝ → ℝ := fun q => D 5 q - D 5 (0, q.2)
  have cu5 : ContinuousOn u5 (Icc 0 t₁ ×ˢ Icc (-P.X) P.X) :=
    (hD 5).continuousOn.sub ((hD 5).continuousOn.comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2))
      (by fun_prop) fun q hq => ⟨h0t, hq.2⟩)
  have cζ4 : ContinuousOn (fun x => ζ x ^ 4) (Icc (-P.X) P.X) :=
    (c1On_cutoff (by linarith [hadm.2.1]) (by unfold wE; linarith [hadm.2.2.1])).cont.pow 4
  have hg5c_base : ContinuousOn (fun s => ∫ x in (-P.X)..P.X, ζ x ^ 4 * u5 (s, x) ^ 2) (Icc 0 t₁) :=
    cutoffEnergy_continuousOn hab.le cζ4 cu5
  have hg5_eq : ∀ s ∈ Icc 0 t₁, g5_int s = ∫ x in (-P.X)..P.X, ζ x ^ 4 * u5 (s, x) ^ 2 := by
    intro s hs
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab.le] at hx
    simp only [u5, hdx 5 s x hs hx, hdx 5 0 x h0t hx]
  have hg5c : ContinuousOn g5_int (Icc 0 t₁) := hg5c_base.congr hg5_eq
  have hED := fun (s : ℝ) (hs : s ∈ Icc 0 t₁) => lemmaR_E3_and_D5 P hO hK0 hθ0 hn3 hCs hCθ hs
  -- Pointwise bound at every `s ∈ [0, t]`
  have hpt : ∀ s ∈ Icc 0 t,
      (1 - δ) * g4_int s ≤ √(Cs * s) * √(g5_int s) + (P.Zq ^ 2 / δ) * (Cs * s) := by
    intro s hs
    have hsI : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans ht.2⟩
    have hibp := yq_ibp_bound P hadm hδ0 hδ1 ((chain 3 s hsI).sub (chain 3 0 h0t))
      ((chain 4 s hsI).sub (chain 4 0 h0t))
    have hE3 := (hED s hsI).1
    have hE3_eq : ∫ x in (-P.X)..P.X, (ζ x ^ 2 * (dx P.X h 3 s x - dx P.X h 3 0 x)) ^ 2 =
        ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 3 s x - dx P.X h 3 0 x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ => ?_; ring
    have hX3_le : l2 (-P.X) P.X (fun x => ζ x ^ 2 * (dx P.X h 3 s x - dx P.X h 3 0 x)) ≤ √(Cs * s) := by
      unfold l2; rw [hE3_eq]; exact Real.sqrt_le_sqrt hE3
    have hSq_le : l2 (-P.X) P.X (fun x => ζ x ^ 2 * (dx P.X h 5 s x - dx P.X h 5 0 x)) = √(g5_int s) := by
      unfold l2; congr 1; refine intervalIntegral.integral_congr fun x _ => ?_; ring
    have h1 : l2 (-P.X) P.X (fun x => ζ x ^ 2 * (dx P.X h 3 s x - dx P.X h 3 0 x)) *
          l2 (-P.X) P.X (fun x => ζ x ^ 2 * (dx P.X h 5 s x - dx P.X h 5 0 x)) ≤ √(Cs * s) * √(g5_int s) := by
      rw [hSq_le]; exact mul_le_mul_of_nonneg_right hX3_le (Real.sqrt_nonneg _)
    have h2 : (P.Zq ^ 2 / δ) * ∫ x in (-P.X)..P.X, ζ x ^ 4 * (dx P.X h 3 s x - dx P.X h 3 0 x) ^ 2 ≤
        (P.Zq ^ 2 / δ) * (Cs * s) := mul_le_mul_of_nonneg_left hE3 (by positivity)
    linarith only [hibp, h1, h2]
  have hsub_t : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
  have cg4t : ContinuousOn g4_int (Icc 0 t) := hg4c.mono hsub_t
  have cg5t : ContinuousOn g5_int (Icc 0 t) := hg5c.mono hsub_t
  have cs1c : ContinuousOn (fun s => √(Cs * s)) (Icc 0 t) := (continuous_const.mul continuous_id).sqrt.continuousOn
  have cs2c : ContinuousOn (fun s => √(g5_int s)) (Icc 0 t) := cg5t.sqrt
  have crhs : ContinuousOn (fun s => √(Cs * s) * √(g5_int s) + (P.Zq ^ 2 / δ) * (Cs * s)) (Icc 0 t) :=
    (cs1c.mul cs2c).add (continuousOn_const.mul (continuousOn_const.mul continuousOn_id))
  have hint := intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((continuousOn_const.mul cg4t).intervalIntegrable_of_Icc ht.1 :
      IntervalIntegrable (fun s => (1 - δ) * g4_int s) volume 0 t)
    (crhs.intervalIntegrable_of_Icc ht.1) hpt
  rw [intervalIntegral.integral_const_mul] at hint
  have iA : IntervalIntegrable (fun s => √(Cs * s) * √(g5_int s)) volume 0 t :=
    (cs1c.mul cs2c).intervalIntegrable_of_Icc ht.1
  have iB : IntervalIntegrable (fun s => (P.Zq ^ 2 / δ) * (Cs * s)) volume 0 t :=
    (continuousOn_const.mul (continuousOn_const.mul continuousOn_id)).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_add iA iB] at hint
  -- Bound the first time integral by Cauchy-Schwarz + `lemmaR_E3_and_D5`
  have hbA : ∫ s in (0 : ℝ)..t, √(Cs * s) * √(g5_int s) ≤ √(Cs * Cθ / (4 * θ * aMin)) * (t * √t) := by
    have hCS := integral_abs_mul_le_l2 ht.1 cs1c cs2c
    have hle : ∫ s in (0 : ℝ)..t, √(Cs * s) * √(g5_int s) ≤
        l2 0 t (fun s => √(Cs * s)) * l2 0 t (fun s => √(g5_int s)) := by
      calc ∫ s in (0 : ℝ)..t, √(Cs * s) * √(g5_int s)
          ≤ ∫ s in (0 : ℝ)..t, |√(Cs * s) * √(g5_int s)| :=
            intervalIntegral.integral_mono_on (μ := volume) ht.1 iA
              ((cs1c.mul cs2c).abs.intervalIntegrable_of_Icc ht.1) (fun _ _ => le_abs_self _)
        _ ≤ _ := hCS
    have hl1 : l2 0 t (fun s => √(Cs * s)) = √(Cs * t ^ 2 / 2) := by
      unfold l2; congr 1
      have e : ∫ s in (0 : ℝ)..t, √(Cs * s) ^ 2 = ∫ s in (0 : ℝ)..t, Cs * s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        exact Real.sq_sqrt (mul_nonneg hCs0 hs.1)
      rw [e, intervalIntegral.integral_const_mul, integral_id]
      ring
    have hl2 : l2 0 t (fun s => √(g5_int s)) ≤ √((Cθ / (2 * θ * aMin)) * t) := by
      unfold l2; apply Real.sqrt_le_sqrt
      have hg5_nn : ∀ s ∈ Icc 0 t, 0 ≤ g5_int s := fun s _ =>
        intervalIntegral.integral_nonneg hab.le fun x _ => mul_nonneg (pow_nonneg (cutoff_nonneg x) 4) (sq_nonneg _)
      have e : ∫ s in (0 : ℝ)..t, √(g5_int s) ^ 2 = ∫ s in (0 : ℝ)..t, g5_int s := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        exact Real.sq_sqrt (hg5_nn s hs)
      rw [e]; exact (hED t ht).2
    have hmul : l2 0 t (fun s => √(Cs * s)) * l2 0 t (fun s => √(g5_int s)) ≤
        √(Cs * t ^ 2 / 2) * √((Cθ / (2 * θ * aMin)) * t) := by
      rw [hl1]; exact mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)
    have heq : √(Cs * t ^ 2 / 2) * √((Cθ / (2 * θ * aMin)) * t) = √(Cs * Cθ / (4 * θ * aMin)) * (t * √t) := by
      have ha' := aMin_pos'
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Cs * t ^ 2 / 2)]
      rw [show Cs * t ^ 2 / 2 * (Cθ / (2 * θ * aMin) * t) = (Cs * Cθ / (4 * θ * aMin)) * (t ^ 2 * t) by ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
    exact hle.trans (hmul.trans_eq heq)
  -- Compute the second time integral exactly
  have hbB : ∫ s in (0 : ℝ)..t, (P.Zq ^ 2 / δ) * (Cs * s) = ((P.Zq ^ 2 * Cs / (2 * δ)) * t) * t := by
    have e : ∫ s in (0 : ℝ)..t, (P.Zq ^ 2 / δ) * (Cs * s) =
        ((P.Zq ^ 2 / δ) * Cs) * ∫ s in (0 : ℝ)..t, s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_; ring
    rw [e, integral_id]; field_simp; ring
  have hsum : (1 - δ) * ∫ s in (0 : ℝ)..t, g4_int s ≤
      (√(Cs * Cθ / (4 * θ * aMin)) * √t + (P.Zq ^ 2 * Cs / (2 * δ)) * t) * t := by
    linarith only [hint, hbA, hbB]
  have h1δ_pos : 0 < 1 - δ := by linarith
  calc ∫ s in (0 : ℝ)..t, g4_int s
      = (1 - δ)⁻¹ * ((1 - δ) * ∫ s in (0 : ℝ)..t, g4_int s) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1δ_pos.ne', one_mul]
    _ ≤ (1 - δ)⁻¹ * ((√(Cs * Cθ / (4 * θ * aMin)) * √t + (P.Zq ^ 2 * Cs / (2 * δ)) * t) * t) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 h1δ_pos.le)
    _ = ((1 - δ)⁻¹ * (√(Cs * Cθ / (4 * θ * aMin)) * √t + (P.Zq ^ 2 * Cs / (2 * δ)) * t)) * t := by ring

/-! ### Minkowski space-time corollary (`lemmaR_h4_of_g4`) -/

/-- Minkowski in `L²((0, t) × (-1, 1))`: `h_xxxx = h₀^{(4)} + g₄`, `|h₀^{(4)}| ≤ M` on `[-1, 1]`. -/
theorem lemmaR_h4_of_g4 (P : Params) {t₁ t R4 : ℝ} {h : ℝ × ℝ → ℝ}
    (hO : OHyp P t₁ h) (ht : t ∈ Icc 0 t₁) (hR4 : 0 ≤ R4)
    (hg4 : ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, (dx P.X h 4 s x - dx P.X h 4 0 x) ^ 2 ≤ R4 * t) :
    ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, dx P.X h 4 s x ^ 2 ≤ (√2 * P.M + √R4) ^ 2 * t := by
  rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
  · rw [← h0]; simp
  have ht1 : 0 < t₁ := ht_pos.trans_le ht.2
  have hX1 : 1 < P.X := hO.adm.1
  have hab : -P.X < P.X := by linarith
  have hu : ContDiffOn ℝ ∞ h (rect t₁ (-P.X) P.X) := hO.cdf.smooth
  have h0t : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht1.le⟩
  have hM : 0 ≤ P.M := (abs_nonneg _).trans (hO.hI.jets 1 le_rfl (by norm_num) 0 ⟨by linarith, by linarith⟩)
  set D : ℕ → ℝ × ℝ → ℝ := fun k => (pdx t₁ (-P.X) P.X)^[k] h
  have hD := contDiffOn_pdx_iterate hu ht1 hab
  have hdx : ∀ k (s x : ℝ), s ∈ Icc 0 t₁ → x ∈ Icc (-P.X) P.X → dx P.X h k s x = D k (s, x) :=
    fun k s x hs hx => iteratedDerivWithin_eq_pdx_iterate hu ht1 hab hs k x hx
  have hsl : ∀ s ∈ Icc 0 t₁, ContDiffOn ℝ ∞ (fun y => h (s, y)) (Icc (-P.X) P.X) := fun s hs =>
    hu.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hs, hy⟩)
  have c4 : ∀ s ∈ Icc 0 t₁, ContinuousOn (dx P.X h 4 s) (Icc (-1 : ℝ) 1) := fun s hs =>
    ((c1On_iteratedDerivWithin hab (hsl s hs) 4).cont).mono (Icc_subset_Icc (by linarith) hX1.le)
  set h4_int : ℝ → ℝ := fun s => ∫ x in (-1 : ℝ)..1, dx P.X h 4 s x ^ 2
  set g4_int : ℝ → ℝ := fun s => ∫ x in (-1 : ℝ)..1, (dx P.X h 4 s x - dx P.X h 4 0 x) ^ 2
  set G : ℝ → ℝ := fun s => l2 (-1) 1 (fun x => dx P.X h 4 s x - dx P.X h 4 0 x)
  -- Continuity of `h4_int` and `g4_int` on `[0, t₁]`
  have ch4 : ContinuousOn h4_int (Icc 0 t₁) := by
    have cD4 : ContinuousOn (D 4) (Icc 0 t₁ ×ˢ Icc (-1 : ℝ) 1) :=
      (hD 4).continuousOn.mono (Set.prod_mono_right (Icc_subset_Icc (by linarith) hX1.le))
    refine (cutoffEnergy_continuousOn (by norm_num)
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1)) cD4).congr fun s hs => ?_
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [one_mul, hdx 4 s x hs ⟨by linarith [hx.1], hx.2.trans hX1.le⟩]
  have cg4 : ContinuousOn g4_int (Icc 0 t₁) := by
    have cu4 : ContinuousOn (fun q : ℝ × ℝ => D 4 q - D 4 (0, q.2)) (Icc 0 t₁ ×ˢ Icc (-1 : ℝ) 1) :=
      ((hD 4).continuousOn.mono (Set.prod_mono_right (Icc_subset_Icc (by linarith) hX1.le))).sub
        ((hD 4).continuousOn.comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (by fun_prop)
          fun q hq => ⟨h0t, by linarith [hq.2.1], hq.2.2.trans hX1.le⟩)
    refine (cutoffEnergy_continuousOn (by norm_num)
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1)) cu4).congr fun s hs => ?_
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hxX : x ∈ Icc (-P.X) P.X := ⟨by linarith [hx.1], hx.2.trans hX1.le⟩
    simp only [one_mul, hdx 4 s x hs hxX, hdx 4 0 x h0t hxX]
  have hsub_t : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
  have ch4t := ch4.mono hsub_t
  have cg4t := cg4.mono hsub_t
  have cGt : ContinuousOn G (Icc 0 t) := by
    have hGe : ∀ s ∈ Icc 0 t, G s = √(g4_int s) := fun s _ => rfl
    exact cg4t.sqrt.congr hGe
  -- Pointwise spatial triangle inequality at each `s ∈ [0, t]`
  have hpt : ∀ s ∈ Icc 0 t, h4_int s ≤ g4_int s + 2 * (√2 * P.M) * G s + 2 * P.M ^ 2 := by
    intro s hs
    have hsI : s ∈ Icc 0 t₁ := hsub_t hs
    have cg4s : ContinuousOn (fun x => dx P.X h 4 s x - dx P.X h 4 0 x) (Icc (-1 : ℝ) 1) :=
      (c4 s hsI).sub (c4 0 h0t)
    have cj4s : ContinuousOn (dx P.X h 4 0) (Icc (-1 : ℝ) 1) := c4 0 h0t
    have hadd : l2 (-1) 1 (dx P.X h 4 s) ≤ G s + l2 (-1) 1 (dx P.X h 4 0) := by
      have heq : dx P.X h 4 s = (fun x => dx P.X h 4 s x - dx P.X h 4 0 x) + dx P.X h 4 0 := by
        funext x; simp
      rw [heq]; exact l2_add_le (by norm_num) cg4s cj4s
    have hj4_le : l2 (-1) 1 (dx P.X h 4 0) ≤ √2 * P.M := by
      refine (l2_le_const (by norm_num) hM cj4s fun x hx =>
        hO.hI.jets 4 (by norm_num) (by norm_num) x ⟨by linarith [hx.1], hx.2.trans hX1.le⟩).trans_eq ?_
      rw [show (1 : ℝ) - (-1 : ℝ) = 2 by ring, mul_comm]
    have hL2 : l2 (-1) 1 (dx P.X h 4 s) ≤ G s + √2 * P.M := hadd.trans (by linarith)
    have hsq := pow_le_pow_left₀ (l2_nonneg _) hL2 2
    rw [l2_sq (by norm_num)] at hsq
    have hGsq : G s ^ 2 = g4_int s := l2_sq (by norm_num) _
    have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, hGsq, hs2]
  have i_rhs : IntervalIntegrable (fun s => g4_int s + 2 * (√2 * P.M) * G s + 2 * P.M ^ 2) volume 0 t :=
    ((cg4t.add (continuousOn_const.mul cGt)).add continuousOn_const).intervalIntegrable_of_Icc ht.1
  have hint := intervalIntegral.integral_mono_on (μ := volume) ht.1 (ch4t.intervalIntegrable_of_Icc ht.1) i_rhs hpt
  have ig1 : IntervalIntegrable g4_int volume 0 t := cg4t.intervalIntegrable_of_Icc ht.1
  have ig2 : IntervalIntegrable (fun s => 2 * (√2 * P.M) * G s) volume 0 t :=
    (continuousOn_const.mul cGt).intervalIntegrable_of_Icc ht.1
  have ig3 : IntervalIntegrable (fun _ : ℝ => 2 * P.M ^ 2) volume 0 t := intervalIntegrable_const
  rw [intervalIntegral.integral_add (ig1.add ig2) ig3, intervalIntegral.integral_add ig1 ig2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  -- Time Cauchy-Schwarz on `∫₀ᵗ G s`
  have hG_int : ∫ s in (0 : ℝ)..t, G s ≤ √R4 * t := by
    have hCS := integral_abs_mul_le_l2 ht.1 (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 t)) cGt
    have hG_eq : ∫ s in (0 : ℝ)..t, G s = ∫ s in (0 : ℝ)..t, |(1 : ℝ) * G s| := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [one_mul, abs_of_nonneg (l2_nonneg _)]
    have hl1 : l2 0 t (fun _ : ℝ => (1 : ℝ)) = √t := by
      unfold l2; rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun _ _ => one_pow 2),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hlG : l2 0 t G ≤ √(R4 * t) := by
      unfold l2; apply Real.sqrt_le_sqrt
      have eG : ∫ s in (0 : ℝ)..t, G s ^ 2 = ∫ s in (0 : ℝ)..t, g4_int s :=
        intervalIntegral.integral_congr fun s _ => l2_sq (by norm_num) _
      rwa [eG]
    rw [hG_eq]
    calc ∫ s in (0 : ℝ)..t, |(1 : ℝ) * G s|
        ≤ l2 0 t (fun _ => (1 : ℝ)) * l2 0 t G := hCS
      _ ≤ √t * √(R4 * t) := by rw [hl1]; exact mul_le_mul_of_nonneg_left hlG (Real.sqrt_nonneg _)
      _ = √R4 * t := by
          rw [Real.sqrt_mul hR4, ← mul_assoc, mul_comm (√t) (√R4), mul_assoc, Real.mul_self_sqrt ht.1, mul_comm]
  have hC_nn : 0 ≤ 2 * (√2 * P.M) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hG_int hC_nn
  have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsR : √R4 ^ 2 = R4 := Real.sq_sqrt hR4
  have h1 : intervalIntegral h4_int 0 t volume ≤ R4 * t + 2 * (√2 * P.M) * (√R4 * t) + 2 * P.M ^ 2 * t := by
    have hg4' : ∫ s in (0 : ℝ)..t, g4_int s ≤ R4 * t := hg4
    change ∫ s in (0 : ℝ)..t, h4_int s ≤ _
    linarith only [hint, hg4', hmul]
  calc intervalIntegral h4_int 0 t volume
      ≤ R4 * t + 2 * (√2 * P.M) * (√R4 * t) + 2 * P.M ^ 2 * t := h1
    _ = (√2 * P.M + √R4) ^ 2 * t := by rw [add_sq, mul_pow, hs2, hsR]; ring

/-! ### Cone `L = 50` numerical instantiation (`w = 3/25`, `n₃ = 1/250`, `κ_R = 23/125`) -/

def coneRP : Params := ⟨(3 : ℝ), (3 / 25 : ℝ), (9 / 50 : ℝ), (9 / 50 : ℝ), (3 / 25 : ℝ)⟩
def coneR_K : ℝ := 23 / 125
def coneR_Cs : ℝ := 468673 / 1000
def coneR_Cθ : ℝ := 1034383 / 1000
def coneR_R4 : ℝ := 366035 / 1000000

lemma coneR_adm : coneRP.Admissible := by unfold Params.Admissible coneRP; norm_num
lemma coneR_wE : wE coneRP.X coneRP.w = (44 / 25 : ℝ) := by norm_num [coneRP, wE]
lemma coneR_Z : coneRP.Z = (375 / 352 : ℝ) := by unfold Params.Z S1; rw [coneR_wE]; norm_num
lemma coneR_Zq : coneRP.Zq = (125 / 8 : ℝ) := by unfold Params.Zq S1 coneRP; norm_num

lemma coneR_lam_le : coneRP.lam ≤ (12247449 / 5000000 : ℝ) := by
  unfold Params.lam; exact sqrt_le_of_sq (by norm_num) (by norm_num [coneRP])

lemma coneR_Z2 : coneRP.Z2 ≤ (18638633 / 10000000 : ℝ) := by
  unfold Params.Z2 S2; rw [coneR_wE]
  have h : (4330127 / 2500000 : ℝ) ≤ √3 := le_sqrt_of_sq (by norm_num) (by norm_num)
  have h2 : 10 / √3 / (44 / 25 : ℝ) ^ 2 ≤ 10 / (4330127 / 2500000 : ℝ) / (44 / 25 : ℝ) ^ 2 := by gcongr
  exact h2.trans (by norm_num)

lemma coneR_q : coneRP.q ≤ (210748683 / 10000000 : ℝ) := by
  have h := coneR_Z2; unfold Params.q; rw [coneR_Z]; norm_num; linarith

lemma coneR_sk : √coneR_K ≤ (4289523 / 10000000 : ℝ) :=
  sqrt_le_of_sq (by norm_num) (by norm_num [coneR_K])

lemma coneR_s3 : √(3 * coneRP.Z * coneR_K) ≤ (7668561 / 10000000 : ℝ) := by
  rw [coneR_Z]; exact sqrt_le_of_sq (by norm_num) (by norm_num [coneR_K])

lemma coneR_s4 : √(√coneR_K) ≤ (3274723 / 5000000 : ℝ) :=
  sqrt_le_of_sq (by norm_num) (coneR_sk.trans (by norm_num))

lemma coneR_nu0 : nu0R coneRP coneR_K ≤ (7503549 / 10000000 : ℝ) := by
  have h := coneR_lam_le; unfold nu0R
  generalize coneRP.lam = l at h ⊢
  simp only [coneRP, coneR_K, CC1, CC2, CC3, CC4, rr]
  norm_num; linarith

lemma coneR_Cstar_poly (u : ℝ) (_hu : 0 ≤ u) :
    fAbs (375 / 352 : ℝ) (210748683 / 10000000 : ℝ) (23 / 125 : ℝ) (4289523 / 10000000 : ℝ)
      (7668561 / 10000000 : ℝ) (3274723 / 5000000 : ℝ) (7503549 / 10000000 : ℝ) (9 / 50 : ℝ) u
      ≤ coneR_Cs / 2 := by
  have key : coneR_Cs / 2 - fAbs (375 / 352 : ℝ) (210748683 / 10000000 : ℝ) (23 / 125 : ℝ) (4289523 / 10000000 : ℝ)
      (7668561 / 10000000 : ℝ) (3274723 / 5000000 : ℝ) (7503549 / 10000000 : ℝ) (9 / 50 : ℝ) u =
      (u - (214680769 / 100000000 : ℝ)) ^ 2 * ((20668299878023903338422414403243708900339501744542333 / 422210937500000000000000000000000000000000000000000 : ℝ) * u ^ 0 + (65698895525694562563380865281563238944493913 / 1451350097656250000000000000000000000000000 : ℝ) * u ^ 1 + (2808763586487704610496173936946935469 / 92886406250000000000000000000000000 : ℝ) * u ^ 2 + (3837459121864221504568797907 / 211105468750000000000000000 : ℝ) * u ^ 3 + (35323932561572721417 / 4222109375000000000 : ℝ) * u ^ 4 + (429361538 / 112890625 : ℝ) * u ^ 5 + (256 / 289 : ℝ) * u ^ 6) + ((21405178535495572592858246754889368420553438796721704208084069227 / 510875234375000000000000000000000000000000000000000000000000000000000 : ℝ) + (2870997395559450787766905600012155869789972148771545359 / 232216015625000000000000000000000000000000000000000000000000 : ℝ) * u) := by
    unfold coneR_Cs fAbs aMin CC1 CC2 rr; ring
  have hpos : 0 ≤ (u - (214680769 / 100000000 : ℝ)) ^ 2 * ((20668299878023903338422414403243708900339501744542333 / 422210937500000000000000000000000000000000000000000 : ℝ) * u ^ 0 + (65698895525694562563380865281563238944493913 / 1451350097656250000000000000000000000000000 : ℝ) * u ^ 1 + (2808763586487704610496173936946935469 / 92886406250000000000000000000000000 : ℝ) * u ^ 2 + (3837459121864221504568797907 / 211105468750000000000000000 : ℝ) * u ^ 3 + (35323932561572721417 / 4222109375000000000 : ℝ) * u ^ 4 + (429361538 / 112890625 : ℝ) * u ^ 5 + (256 / 289 : ℝ) * u ^ 6) + ((21405178535495572592858246754889368420553438796721704208084069227 / 510875234375000000000000000000000000000000000000000000000000000000000 : ℝ) + (2870997395559450787766905600012155869789972148771545359 / 232216015625000000000000000000000000000000000000000000000000 : ℝ) * u) := by
    positivity
  linarith

lemma coneR_Ctheta_poly (u : ℝ) (_hu : 0 ≤ u) :
    fAbs (375 / 352 : ℝ) (210748683 / 10000000 : ℝ) (23 / 125 : ℝ) (4289523 / 10000000 : ℝ)
      (7668561 / 10000000 : ℝ) (3274723 / 5000000 : ℝ) (7503549 / 10000000 : ℝ) (9 / 50 : ℝ) u
      + (7 / 20 : ℝ) * aMin * u ^ 8 ≤ coneR_Cθ / 2 := by
  have key : coneR_Cθ / 2 - (fAbs (375 / 352 : ℝ) (210748683 / 10000000 : ℝ) (23 / 125 : ℝ) (4289523 / 10000000 : ℝ)
      (7668561 / 10000000 : ℝ) (3274723 / 5000000 : ℝ) (7503549 / 10000000 : ℝ) (9 / 50 : ℝ) u + (7 / 20 : ℝ) * aMin * u ^ 8) =
      (u - (254621671 / 100000000 : ℝ)) ^ 2 * ((3642452667732019774145351395724762323479414980213781677 / 46443203125000000000000000000000000000000000000000000 : ℝ) * u ^ 0 + (838213753588002039847760354781681866891656869 / 13659765625000000000000000000000000000000000 : ℝ) * u ^ 1 + (32668548774721387971147467916336896771 / 928864062500000000000000000000000000 : ℝ) * u ^ 2 + (9520394246205790813997222783 / 527763671875000000000000000 : ℝ) * u ^ 3 + (308955044721002877363 / 42221093750000000000 : ℝ) * u ^ 4 + (3310081723 / 1128906250 : ℝ) * u ^ 5 + (832 / 1445 : ℝ) * u ^ 6) + ((271343148197063852407486515003854045432626486305530123089482870273 / 5108752343750000000000000000000000000000000000000000000000000000000000 : ℝ) + (3014555688432915099081790238335220069655395503293796987 / 1161080078125000000000000000000000000000000000000000000000000 : ℝ) * u) := by
    unfold coneR_Cθ fAbs aMin CC1 CC2 rr; ring
  have hpos : 0 ≤ (u - (254621671 / 100000000 : ℝ)) ^ 2 * ((3642452667732019774145351395724762323479414980213781677 / 46443203125000000000000000000000000000000000000000000 : ℝ) * u ^ 0 + (838213753588002039847760354781681866891656869 / 13659765625000000000000000000000000000000000 : ℝ) * u ^ 1 + (32668548774721387971147467916336896771 / 928864062500000000000000000000000000 : ℝ) * u ^ 2 + (9520394246205790813997222783 / 527763671875000000000000000 : ℝ) * u ^ 3 + (308955044721002877363 / 42221093750000000000 : ℝ) * u ^ 4 + (3310081723 / 1128906250 : ℝ) * u ^ 5 + (832 / 1445 : ℝ) * u ^ 6) + ((271343148197063852407486515003854045432626486305530123089482870273 / 5108752343750000000000000000000000000000000000000000000000000000000000 : ℝ) + (3014555688432915099081790238335220069655395503293796987 / 1161080078125000000000000000000000000000000000000000000000000 : ℝ) * u) := by
    positivity
  linarith

private lemma coneR_fPolyR_mono (u : ℝ) (hu : 0 ≤ u) :
    fPolyR coneRP coneR_K u ≤
      fAbs (375 / 352 : ℝ) (210748683 / 10000000 : ℝ) (23 / 125 : ℝ) (4289523 / 10000000 : ℝ)
        (7668561 / 10000000 : ℝ) (3274723 / 5000000 : ℝ) (7503549 / 10000000 : ℝ) (9 / 50 : ℝ) u := by
  have hZ := Z_nonneg coneRP coneR_adm
  have hq := q_nonneg coneRP coneR_adm
  have hK : 0 ≤ coneR_K := by norm_num [coneR_K]
  have hK2 : 0 ≤ coneRP.K2 := by norm_num [coneRP]
  have hnu : 0 ≤ nu0R coneRP coneR_K := by
    have := CC1_nonneg'; have := CC2_nonneg'; have : 0 ≤ coneRP.lam := Real.sqrt_nonneg _
    unfold nu0R CC3 CC4 coneRP; positivity
  unfold fPolyR
  exact fAbs_mono hu hZ hq hK (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hK2 hnu
    coneR_Z.le coneR_q (by norm_num [coneR_K]) coneR_sk coneR_s3 coneR_s4 coneR_nu0 (by norm_num [coneRP])

lemma coneR_Cstar_le (u : ℝ) (hu : 0 ≤ u) : fPolyR coneRP coneR_K u ≤ coneR_Cs / 2 :=
  (coneR_fPolyR_mono u hu).trans (coneR_Cstar_poly u hu)

lemma coneR_Ctheta_le (u : ℝ) (hu : 0 ≤ u) :
    fPolyR coneRP coneR_K u + (7 / 20 : ℝ) * aMin * u ^ 8 ≤ coneR_Cθ / 2 :=
  (add_le_add (coneR_fPolyR_mono u hu) le_rfl).trans (coneR_Ctheta_poly u hu)

lemma coneR_R4_le {t : ℝ} (_ht0 : 0 ≤ t) (ht : t ≤ 16001 / 100000000000) :
    (1 - (3 / 20 : ℝ))⁻¹ * (√(coneR_Cs * coneR_Cθ / (4 * (7 / 20) * aMin)) * √t +
        (coneRP.Zq ^ 2 * coneR_Cs / (2 * (3 / 20))) * t) ≤ coneR_R4 := by
  have hterm1 : √(coneR_Cs * coneR_Cθ / (4 * (7 / 20) * aMin)) * √t ≤ (2501002571 / 10000000000 : ℝ) := by
    rw [← Real.sqrt_mul (by have := aMin_pos'; unfold coneR_Cs coneR_Cθ; positivity)]
    apply sqrt_le_of_sq (by norm_num)
    have ha : (0 : ℝ) ≤ coneR_Cs * coneR_Cθ / (4 * (7 / 20) * aMin) := by
      have := aMin_pos'; unfold coneR_Cs coneR_Cθ; positivity
    have h1 := mul_le_mul_of_nonneg_left ht ha
    refine h1.trans ?_
    unfold coneR_Cs coneR_Cθ aMin; norm_num
  have hterm2 : (coneRP.Zq ^ 2 * coneR_Cs / (2 * (3 / 20))) * t ≤
      (125 / 8 : ℝ) ^ 2 * coneR_Cs / (2 * (3 / 20)) * (16001 / 100000000000 : ℝ) := by
    rw [coneR_Zq]; exact mul_le_mul_of_nonneg_left ht (by unfold coneR_Cs; positivity)
  have hinv : (0 : ℝ) ≤ (1 - (3 / 20 : ℝ))⁻¹ := by norm_num
  calc (1 - (3 / 20 : ℝ))⁻¹ * (√(coneR_Cs * coneR_Cθ / (4 * (7 / 20) * aMin)) * √t +
          (coneRP.Zq ^ 2 * coneR_Cs / (2 * (3 / 20))) * t)
      ≤ (1 - (3 / 20 : ℝ))⁻¹ * ((2501002571 / 10000000000 : ℝ) +
          (125 / 8 : ℝ) ^ 2 * coneR_Cs / (2 * (3 / 20)) * (16001 / 100000000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hinv
    _ ≤ coneR_R4 := by unfold coneR_Cs coneR_R4; norm_num

/-- **Lemma R cone `L = 50` headline** (`cor:h4` in `lemmaR.tex`):
under `OHyp coneRP t₁ h` and `‖h₀‴‖_{L²(-3,3)} ≤ 0.004`, for `0 ≤ t ≤ min t₁ 1.6001e-7`,
`∫₀ᵗ ∫_{-1}^1 h_{xxxx}² ≤ (√2 · 0.12 + √0.366035)² t`. -/
theorem lemmaR_h4_cone {t₁ t : ℝ} {h : ℝ × ℝ → ℝ}
    (hO : OHyp coneRP t₁ h)
    (hn3 : ∫ x in (-3 : ℝ)..3, dx 3 h 3 0 x ^ 2 ≤ (1 / 250 : ℝ) ^ 2)
    (ht : t ∈ Icc 0 t₁) (ht_hor : t ≤ 16001 / 100000000000) :
    ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, dx 3 h 4 s x ^ 2 ≤
      (√2 * (3 / 25 : ℝ) + √coneR_R4) ^ 2 * t := by
  have ht1 : 0 ≤ t₁ := ht.1.trans ht.2
  have hn3_K : ∀ s ∈ Icc 0 t₁,
      l2 (-coneRP.X) coneRP.X (fun x => dx coneRP.X h 3 s x - dx coneRP.X h 3 0 x) ≤ coneR_K := by
    intro s hs
    have hX : -coneRP.X < coneRP.X := by norm_num [coneRP]
    have hu := hO.cdf.smooth
    have hs1 : ContDiffOn ℝ ∞ (fun y => h (s, y)) (Icc (-coneRP.X) coneRP.X) :=
      hu.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hs, hy⟩
    have h01 : ContDiffOn ℝ ∞ (fun y => h (0, y)) (Icc (-coneRP.X) coneRP.X) :=
      hu.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨⟨le_rfl, ht1⟩, hy⟩
    have cs : ContinuousOn (dx coneRP.X h 3 s) (Icc (-coneRP.X) coneRP.X) :=
      (c1On_iteratedDerivWithin hX hs1 3).cont
    have c0 : ContinuousOn (dx coneRP.X h 3 0) (Icc (-coneRP.X) coneRP.X) :=
      (c1On_iteratedDerivWithin hX h01 3).cont
    have hadd := l2_add_le hX.le cs c0.neg
    have hA_s : l2 (-coneRP.X) coneRP.X (dx coneRP.X h 3 s) ≤ (9 / 50 : ℝ) := by
      unfold l2; exact (Real.sqrt_le_sqrt (hO.hA.l2 s hs)).trans_eq (Real.sqrt_sq (by norm_num [coneRP]))
    have h0_n : l2 (-coneRP.X) coneRP.X (-dx coneRP.X h 3 0) ≤
        l2 (-coneRP.X) coneRP.X (dx coneRP.X h 3 0) :=
      l2_le_l2 hX.le c0.neg c0 fun _ _ => by simp
    have h0_le : l2 (-coneRP.X) coneRP.X (dx coneRP.X h 3 0) ≤ (1 / 250 : ℝ) := by
      unfold l2 coneRP; exact (Real.sqrt_le_sqrt hn3).trans_eq (Real.sqrt_sq (by norm_num))
    have e : (fun x => dx coneRP.X h 3 s x - dx coneRP.X h 3 0 x) =
        dx coneRP.X h 3 s + -dx coneRP.X h 3 0 := by funext x; simp [sub_eq_add_neg]
    rw [e]
    have hK_eq : (9 / 50 : ℝ) + (1 / 250 : ℝ) = coneR_K := by norm_num [coneR_K]
    have h0_n' : l2 (-coneRP.X) coneRP.X (-dx coneRP.X h 3 0) ≤ (1 / 250 : ℝ) := h0_n.trans h0_le
    exact (hadd.trans (add_le_add hA_s h0_n')).trans_eq hK_eq
  have hg4 := lemmaR_g4_l2 coneRP hO (K := coneR_K) (Cs := coneR_Cs) (Cθ := coneR_Cθ)
    (θ := (7 / 20 : ℝ)) (δ := (3 / 20 : ℝ)) (by norm_num [coneR_K]) (by norm_num) (by norm_num) (by norm_num)
    (by unfold coneR_Cs; norm_num) (by unfold coneR_Cθ; norm_num) hn3_K coneR_Cstar_le coneR_Ctheta_le ht
  have hg4_R4 : ∫ s in (0 : ℝ)..t, ∫ x in (-1 : ℝ)..1, (dx coneRP.X h 4 s x - dx coneRP.X h 4 0 x) ^ 2 ≤
      coneR_R4 * t :=
    hg4.trans (mul_le_mul_of_nonneg_right (coneR_R4_le ht.1 ht_hor) ht.1)
  have res := lemmaR_h4_of_g4 coneRP hO ht (by unfold coneR_R4; norm_num) hg4_R4
  simpa [coneRP] using res

/-- Cylinder bridge: `member_h4_cone` transfers `lemmaR_h4_cone` directly to any `coneFam` B4 graph arc. -/
theorem member_h4_cone {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ t : ℝ} {c : Cyl} {θc ac bc : ℝ}
    {umc upc : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hX : c.X = 3)
    (hArc : ArcAt γ c t₁ θc ac bc) (hOD : OData coneFam γ c t₁ ac bc)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hAc : HypA c.X ((t - t₁) / c.L ^ 4) coneFam.K coneFam.K (graphFn γ c t₁ umc upc))
    (hT : (t - t₁) / c.L ^ 4 ≤ 16001 / 100000000000) :
    ∫ s in (0 : ℝ)..((t - t₁) / c.L ^ 4), ∫ x in (-1 : ℝ)..1,
        dx 3 (graphFn γ c t₁ umc upc) 4 s x ^ 2 ≤
      (√2 * (3 / 25 : ℝ) + √coneR_R4) ^ 2 * ((t - t₁) / c.L ^ 4) := by
  have hL4 : 0 < c.L ^ 4 := pow_pos c.L_pos 4
  rcases eq_or_lt_of_le htt with hteq | hlt
  · have hz : (t - t₁) / c.L ^ 4 = 0 := by rw [← hteq, sub_self, zero_div]
    rw [hz]; simp
  have htau_pos : 0 < (t - t₁) / c.L ^ 4 := div_pos (sub_pos.2 hlt) hL4
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hma, hpb⟩ := H6.arcAt_unique (H6.graphArc_slice hJc hht1) hArc.1 hθc hArc.2
  have hI0 := H6.hypI_cast hOD.hI hX (by norm_num [coneFam, coneRP] : coneFam.M = coneRP.M)
  have hI : HypI coneRP.X coneRP.M (graphFn γ c t₁ umc upc) :=
    ⟨fun j h1j hj4 z hz => (H6.dx_zero hma hpb j z).symm ▸ hI0.jets j h1j hj4 z hz,
      by simp only [H6.dx_zero hma hpb]; exact hI0.fifth⟩
  have hA' : HypA coneRP.X ((t - t₁) / c.L ^ 4) coneRP.K2 coneRP.K3 (graphFn γ c t₁ umc upc) := by
    have hK3 : coneRP.K3 = coneRP.K2 := by norm_num [coneRP]
    rw [hK3]
    exact H6.hypA_cast hAc (by norm_num [hX, coneRP] : c.X = coneRP.X)
      (by norm_num [coneFam, coneRP] : coneFam.K = coneRP.K2)
  have hcdf := Gauge.graphGauge I γ c t₁ t umc upc hγ hsub hlt hJc
  have hX' : c.X = coneRP.X := by rw [hX]; rfl
  rw [hX'] at hcdf
  have hO : OHyp coneRP ((t - t₁) / c.L ^ 4) (graphFn γ c t₁ umc upc) := ⟨coneR_adm, hcdf, hA', hI⟩
  have hn3 : ∫ x in (-3 : ℝ)..3, dx 3 (graphFn γ c t₁ umc upc) 3 0 x ^ 2 ≤ (1 / 250 : ℝ) ^ 2 := by
    have hl2 := hOD.l2
    rw [hX] at hl2
    have e1 : ∫ x in (-3 : ℝ)..3, dx 3 (graphFn γ c t₁ umc upc) 3 0 x ^ 2 =
        ∫ x in (-3 : ℝ)..3, dx 3 (Step3.h0Fn γ c t₁ ac bc) 3 0 x ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [H6.dx_zero hma hpb 3 x]; rfl
    rw [e1]; exact hl2.trans (by norm_num [coneFam] : coneFam.n3 ^ 2 ≤ (1 / 250 : ℝ) ^ 2)
  exact lemmaR_h4_cone hO hn3 ⟨htau_pos.le, le_rfl⟩ hT

/-! ### Axiom audit -/

/-- info: 'CWFlow.Hairclip.Glue.Z3D.lemmaR_E3_and_D5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaR_E3_and_D5

/-- info: 'CWFlow.Hairclip.Glue.Z3D.lemmaR_g4_l2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaR_g4_l2

/-- info: 'CWFlow.Hairclip.Glue.Z3D.lemmaR_h4_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaR_h4_cone

/-- info: 'CWFlow.Hairclip.Glue.Z3D.member_h4_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms member_h4_cone

end CWFlow.Hairclip.Glue.Z3D
