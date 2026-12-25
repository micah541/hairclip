import CWFlow.Hairclip.Redux.Multi
import CWFlow.Hairclip.Redux.Fields

/-!
# REDUX, review R_LEAN23 F-2: the cubic remainder fields `NumE0T.c3s` and `NumE0T.cf` from bounds of partial derivatives

`G(h) = T_c^X(u₀ + h; h)/ρ` at a fixed `(α, x)`. Then `R3(h) = G(h) − φ′(0) − φ″(0)/2`, `φ(t) = G(th)`. `G` is quadratic in
`h₂`, with coefficients `g₀ = G|_{h₂=0}`, `g₁ = ∂₂G|_{h₂=0}`, `g₂ = ½∂₂²G|_{h₂=0}` (functions of `h₀, h₁`).

* `c3s_of_partials`: bounds of the third partial derivatives of `G` on the box `|hᵢ| ≤ 0.02`;
* `cf_of_partials`: bounds of the partial derivatives of `g_l` of order `< 3` at `h = 0`, and of the third ones along the
  segment in the form `T₀ + t T₁`; one polynomial inequality against `cfSum`.
These are the quantities of `S1LINK/scripts/e02.py c3s, cf` (`dcoef`).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.E02S.NlJ

variable (S : Shrinker)

/-- `T_c^X(U + h; h)/ρ` as a function of `h`. -/
def Gc (X X1 X2 x U0 U1 U2 : ℝ) (h : Fin 3 → ℝ) : ℝ := TcXat S X X1 X2 x (U0 + h 0) (U1 + h 1) (U2 + h 2) (h 0) (h 1) (h 2)

/-- The domain `al ≠ 0`. -/
def Ual (x U0 : ℝ) : Set (Fin 3 → ℝ) := {h | NlJ.al (S.k x) (U0 + h 0) ≠ 0}

theorem isOpen_Ual (x U0 : ℝ) : IsOpen (Ual S x U0) := by
  have hc : Continuous fun h : Fin 3 → ℝ => NlJ.al (S.k x) (U0 + h 0) := by unfold NlJ.al; fun_prop
  exact isOpen_ne_fun hc continuous_const

/-- The `j`-th coefficient as a function of `h`. -/
def Tj (X X1 X2 x U0 U1 U2 : ℝ) (j : Fin 3) (h : Fin 3 → ℝ) : ℝ := TcCat S X X1 X2 x (U0 + h 0) (U1 + h 1) (U2 + h 2) j

theorem Gc_sum (X X1 X2 x U0 U1 U2 : ℝ) (h : Fin 3 → ℝ) :
    Gc S X X1 X2 x U0 U1 U2 h = ∑ j, Tj S X X1 X2 x U0 U1 U2 j h * h j := by
  simp [Gc, Tj, TcCat, TcXat, Fin.sum_univ_three]

theorem Tj_jet (X X1 X2 x U0 U1 U2 : ℝ) {h : Fin 3 → ℝ} (hh : h ∈ Ual S x U0) (j : Fin 3) :
    Tj S X X1 X2 x U0 U1 U2 j h
      = if j = 0 then -(HdC0 (dphi x) (dphi2 x) (S.k x) (S.m x) (S.p x) X X1 X2 (U0 + h 0) (U1 + h 1) (U2 + h 2)
            * kap (S.k x) (S.m x) (U0 + h 0) (U1 + h 1) (U2 + h 2))
        else if j = 1 then -(HdC1 (dphi x) (S.k x) (S.m x) X X1 (U0 + h 0) (U1 + h 1) (U2 + h 2)
            * kap (S.k x) (S.m x) (U0 + h 0) (U1 + h 1) (U2 + h 2))
        else -(HdC2 (S.k x) X (U0 + h 0) (U1 + h 1) * kap (S.k x) (S.m x) (U0 + h 0) (U1 + h 1) (U2 + h 2)) := by
  unfold Tj
  rw [TcCat_eq, tc0_jet _ _ _ _ _ _ _ _ _ _ _ hh, tc1_jet _ _ _ _ _ _ _ _ _ _ _ hh, tc2_jet _ _ _ _ _ _ _ _ _ _ _ hh]

theorem cdT (X X1 X2 x U0 U1 U2 : ℝ) {n : ℕ∞} (j : Fin 3) : ContDiffOn ℝ n (Tj S X X1 X2 x U0 U1 U2 j) (Ual S x U0) := by
  intro h hh
  refine (ContDiffAt.congr_of_eventuallyEq ?_ (Filter.mem_of_superset ((isOpen_Ual S x U0).mem_nhds hh)
    fun y hy => Tj_jet S X X1 X2 x U0 U1 U2 hy j)).contDiffWithinAt
  set k := S.k x
  have ha : ContDiffAt ℝ n (fun h : Fin 3 → ℝ => NlJ.al k (U0 + h 0)) h := by unfold NlJ.al; fun_prop
  have hal : NlJ.al k (U0 + h 0) ≠ 0 := hh
  have hs0 : sJ k (U0 + h 0) (U1 + h 1) ≠ 0 := (sJ_pos hal).ne'
  have hs : ContDiffAt ℝ n (fun h : Fin 3 → ℝ => sJ k (U0 + h 0) (U1 + h 1)) h := by
    unfold sJ at hs0 ⊢
    refine ContDiffAt.sqrt ?_ (fun e => hs0 (by rw [e, Real.sqrt_zero]))
    unfold EJ NlJ.al; fun_prop
  generalize hsd : (fun h : Fin 3 → ℝ => sJ k (U0 + h 0) (U1 + h 1)) = s at hs
  generalize hAd : (fun h : Fin 3 → ℝ => NlJ.al k (U0 + h 0)) = A at ha
  have es : ∀ h : Fin 3 → ℝ, sJ k (U0 + h 0) (U1 + h 1) = s h := fun h => congrFun hsd h
  have eA : ∀ h : Fin 3 → ℝ, NlJ.al k (U0 + h 0) = A h := fun h => congrFun hAd h
  rw [es] at hs0
  rw [eA] at hal
  have hal2 : A h ^ 2 ≠ 0 := pow_ne_zero _ hal
  have hal3 : A h ^ 3 ≠ 0 := pow_ne_zero _ hal
  have hs2 : s h ^ 2 ≠ 0 := pow_ne_zero _ hs0
  have hs3 : s h ^ 3 ≠ 0 := pow_ne_zero _ hs0
  by_cases j0 : j = 0
  · simp only [if_pos j0, HdC0, kap, J1, Phi1, Phi2, al1, al2, EJ, es, eA]
    fun_prop (disch := assumption)
  by_cases j1 : j = 1
  · simp only [if_neg j0, if_pos j1, HdC1, kap, J1, Phi, Phi1, al1, EJ, es, eA]
    fun_prop (disch := assumption)
  · simp only [if_neg j0, if_neg j1, HdC2, kap, Phi, EJ, es, eA]
    fun_prop (disch := assumption)

theorem cdG (X X1 X2 x U0 U1 U2 : ℝ) {n : ℕ∞} : ContDiffOn ℝ n (Gc S X X1 X2 x U0 U1 U2) (Ual S x U0) := by
  have e : Gc S X X1 X2 x U0 U1 U2 = fun h => ∑ j, Tj S X X1 X2 x U0 U1 U2 j h * h j := funext (Gc_sum S X X1 X2 x U0 U1 U2)
  rw [e]
  exact ContDiffOn.sum fun j _ => (cdT S X X1 X2 x U0 U1 U2 j).mul (contDiff_apply ℝ ℝ j).contDiffOn

/-- `G` is quadratic in `h₂`. -/
theorem Gc_quad (X X1 X2 x U0 U1 U2 : ℝ) {h : Fin 3 → ℝ} (hh : h ∈ Ual S x U0) (t : ℝ) :
    Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 t)
      = Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 0)
        + (Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 1) - Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 (-1))) / 2 * t
        + ((Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 1) + Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 (-1))) / 2
            - Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 0)) * t ^ 2 := by
  have m : ∀ t, Function.update h 2 t ∈ Ual S x U0 := fun t => by simpa [Ual] using hh
  have e0 : ∀ t, Function.update h 2 t 0 = h 0 := fun t => by simp
  have e1 : ∀ t, Function.update h 2 t 1 = h 1 := fun t => by simp
  have e2 : ∀ t, Function.update h 2 t 2 = t := fun t => by simp
  simp only [Gc_sum, Fin.sum_univ_three, Tj_jet S X X1 X2 x U0 U1 U2 (m _), e0, e1, e2, if_true,
    show ((1 : Fin 3) = 0) = False by simp, show ((2 : Fin 3) = 0) = False by simp, show ((2 : Fin 3) = 1) = False by simp, if_false]
  simp only [HdC0, HdC1, HdC2, kap, J1, Phi, Phi1, Phi2]
  generalize sJ (S.k x) (U0 + h 0) (U1 + h 1) = s
  generalize NlJ.al (S.k x) (U0 + h 0) = A
  generalize EJ (S.k x) (U0 + h 0) (U1 + h 1) = E
  generalize al1 (S.k x) (S.m x) (U0 + h 0) (U1 + h 1) = A1
  simp only [al2]
  ring

/-! ### `R3` along the segment -/

variable (D : SlowData)

/-- `G` at the background `u₀(α)`. -/
def Gu (X X1 X2 α x : ℝ) : (Fin 3 → ℝ) → ℝ := Gc S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2)

/-- `(eF)′(0) = F(0)`, `(eF)″(0) = 2F′(0)`. -/
theorem deriv_id_mul {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0) :
    deriv (fun e => e * F e) 0 = F 0 ∧ deriv (deriv fun e => e * F e) 0 = 2 * deriv F 0 := by
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), DifferentiableAt ℝ F e :=
    (hF.eventually (by simp)).mono fun e he => he.differentiableAt (by norm_num)
  have h2 : ∀ᶠ e in 𝓝 (0 : ℝ), deriv (fun e => e * F e) e = F e + e * deriv F e := h1.mono fun e he => by
    have := (hasDerivAt_id' e).mul he.hasDerivAt
    exact this.deriv.trans (by ring)
  have h3 : DifferentiableAt ℝ (deriv F) 0 := by
    have h := (hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y => (fderiv_apply_one_eq_deriv).symm)).differentiableAt (by norm_num)
  refine ⟨by simpa using h2.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq h2]
  have h4 := (h1.self_of_nhds.hasDerivAt).add ((hasDerivAt_id' (0 : ℝ)).mul h3.hasDerivAt)
  exact h4.deriv.trans (by ring)

theorem seg_ev {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (h0 : (0 : Fin 3 → ℝ) ∈ U) (h : Fin 3 → ℝ) : ∀ᶠ t : ℝ in 𝓝 0, t • h ∈ U := by
  have : ContinuousAt (fun t : ℝ => t • h) 0 := by fun_prop
  exact this (hU.mem_nhds (by simpa using h0))

/-- `R3 = G(h) − φ′(0) − φ″(0)/2`, `φ(t) = G(th)`. -/
theorem R3_eq (X X1 X2 α x : ℝ) (h : Fin 3 → ℝ) (h0 : (0 : Fin 3 → ℝ) ∈ Ual S x (u0d D α x 0)) :
    R3 S D X X1 X2 α x (h 0) (h 1) (h 2) = Gu S D X X1 X2 α x h - deriv (fun t : ℝ => Gu S D X X1 X2 α x (t • h)) 0
      - deriv (deriv fun t : ℝ => Gu S D X X1 X2 α x (t • h)) 0 / 2 := by
  set U0 := u0d D α x 0 with hU0; set U1 := u0d D α x 1 with hU1; set U2 := u0d D α x 2 with hU2
  set F : ℝ → ℝ := fun e => TcXat S X X1 X2 x (U0 + e * h 0) (U1 + e * h 1) (U2 + e * h 2) (h 0) (h 1) (h 2) with hF
  have eF : F = fun e : ℝ => ∑ j, Tj S X X1 X2 x U0 U1 U2 j (e • h) * h j := by
    funext e; simp [hF, Tj, TcCat, TcXat, Fin.sum_univ_three]
  have cF : ContDiffAt ℝ 2 F 0 := by
    rw [eF]
    refine ContDiffAt.sum fun j _ => ContDiffAt.mul ?_ contDiffAt_const
    have hT := (cdT S X X1 X2 x U0 U1 U2 (n := 2) j).contDiffAt ((isOpen_Ual S x U0).mem_nhds h0)
    have hl : ContDiffAt ℝ 2 (fun e : ℝ => e • h) 0 := by fun_prop
    exact ContDiffAt.comp (0 : ℝ) (by simpa using hT) hl
  have eφ : (fun t : ℝ => Gu S D X X1 X2 α x (t • h)) = fun e => e * F e := by
    funext e; simp only [Gu, Gc, hF, TcXat, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨a, b⟩ := deriv_id_mul cF
  rw [eφ, a, b]
  unfold R3 Gu Gc
  simp only [hF, zero_mul, add_zero]
  ring

/-- The line derivatives at `0`. -/
theorem line_deriv0 {G : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (h0 : (0 : Fin 3 → ℝ) ∈ U)
    (hG : ContDiffOn ℝ 2 G U) (h : Fin 3 → ℝ) :
    deriv (fun t : ℝ => G (t • h)) 0 = ∑ i, h i * pdv i G 0 ∧
      deriv (deriv fun t : ℝ => G (t • h)) 0 = ∑ i, h i * ∑ j, h j * pdv j (pdv i G) 0 := by
  have d : ∀ {F : (Fin 3 → ℝ) → ℝ}, ContDiffOn ℝ 1 F U → ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ => F (s • h)) (∑ i, h i * pdv i F (t • h)) t := fun hF =>
    (seg_ev hU h0 h).mono fun t ht => hasDerivAt_line ((hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num))
  have g1 : ∀ i, ContDiffOn ℝ 1 (pdv i G) U := fun i => cd_pdv (n := 1) hU hG i
  have e1 := d (hG.of_le (by norm_num))
  refine ⟨by simpa using e1.self_of_nhds.deriv, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq (e1.mono fun t ht => ht.deriv)]
  have := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => ((d (g1 i)).self_of_nhds).const_mul (h i)
  simpa using this.deriv

/-- `∂₂³G = 0`. -/
theorem pdv222 (X X1 X2 x U0 U1 U2 : ℝ) {h : Fin 3 → ℝ} (hh : h ∈ Ual S x U0) :
    pdv 2 (Gc S X X1 X2 x U0 U1 U2) (Function.update h 2 0)
        = (Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 1) - Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 (-1))) / 2 ∧
      pdv 2 (pdv 2 (Gc S X X1 X2 x U0 U1 U2)) (Function.update h 2 0)
        = 2 * ((Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 1) + Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 (-1))) / 2
            - Gc S X X1 X2 x U0 U1 U2 (Function.update h 2 0)) ∧
      pdv 2 (pdv 2 (pdv 2 (Gc S X X1 X2 x U0 U1 U2))) h = 0 := by
  set G := Gc S X X1 X2 x U0 U1 U2
  set b := (G (Function.update h 2 1) - G (Function.update h 2 (-1))) / 2
  set c := (G (Function.update h 2 1) + G (Function.update h 2 (-1))) / 2 - G (Function.update h 2 0)
  have p1 : ∀ s, pdv 2 G (Function.update h 2 s) = b + 2 * c * s := by
    intro s
    have e : (fun t => G (Function.update (Function.update h 2 s) 2 t)) = fun t => G (Function.update h 2 0) + b * t + c * t ^ 2 := by
      funext t; rw [Function.update_idem]; exact Gc_quad S X X1 X2 x U0 U1 U2 hh t
    unfold pdv
    rw [e]
    have := (((hasDerivAt_id' (Function.update h 2 s 2)).const_mul b).const_add (G (Function.update h 2 0))).add
      ((hasDerivAt_pow 2 (Function.update h 2 s 2)).const_mul c)
    exact this.deriv.trans (by simp; ring)
  have p2 : ∀ s, pdv 2 (pdv 2 G) (Function.update h 2 s) = 2 * c := by
    intro s
    have e : (fun t => pdv 2 G (Function.update (Function.update h 2 s) 2 t)) = fun t => b + 2 * c * t := by
      funext t; rw [Function.update_idem]; exact p1 t
    rw [pdv, e]
    have := ((hasDerivAt_id' (Function.update h 2 s 2)).const_mul (2 * c)).const_add b
    rw [this.deriv]; ring
  refine ⟨by rw [p1]; ring, p2 0, ?_⟩
  have e : (fun t => pdv 2 (pdv 2 G) (Function.update h 2 t)) = fun _ => 2 * c := funext p2
  rw [pdv, e, deriv_const]

/-- The domain contains the box where `|k|(|U0| + r) < 1`. -/
theorem mem_Ual {x U0 r : ℝ} (hk : |S.k x| * (|U0| + r) < 1) {h : Fin 3 → ℝ} (hh : |h 0| ≤ r) : h ∈ Ual S x U0 := by
  have h1 : S.k x * (U0 + h 0) ≤ |S.k x| * (|U0| + r) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _))
  show NlJ.al _ _ ≠ 0
  unfold NlJ.al; intro e; linarith

/-- **`NumE0T.c3s` from the third partial derivatives of `G`** on the box `|hᵢ| ≤ 0.02`: `Tᵢⱼₗ ≥ |∂ₗ∂ⱼ∂ᵢG|`
(`∂₂³G = 0` is proved), and the coefficients `C3S` majorise `Σ Tᵢⱼₗ|hᵢhⱼhₗ|/6`. -/
theorem c3s_of_partials {C : E02C} {T : Fin 3 → Fin 3 → Fin 3 → ℝ} (hT0 : T 2 2 2 = 0)
    (hk : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 → |S.k x| * (|u0d D α x 0| + 0.02) < 1)
    (hb : ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α : ℝ, |α| ≤ 2.5e-4 → ∀ y : Fin 3 → ℝ, (∀ i, |y i| ≤ 0.02) → ∀ i j l,
      ¬(i = 2 ∧ j = 2 ∧ l = 2) →
      |pdv l (pdv j (pdv i (Gu S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x))) y| ≤ T i j l)
    (hC : ∀ a0 a1 a2 : ℝ, 0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 →
      ∑ i, ![a0, a1, a2] i * ∑ j, ![a0, a1, a2] j * ∑ l, ![a0, a1, a2] l * (T i j l / 6)
        ≤ C.C3S_012 * a1 * a2 ^ 2 + C.C3S_021 * a1 ^ 2 * a2 + C.C3S_030 * a1 ^ 3 + C.C3S_102 * a0 * a2 ^ 2
          + C.C3S_111 * a0 * a1 * a2 + C.C3S_120 * a0 * a1 ^ 2 + C.C3S_201 * a0 ^ 2 * a2
          + C.C3S_210 * a0 ^ 2 * a1 + C.C3S_300 * a0 ^ 3) :
    ∀ x ∈ Icc S.xChi0 S.xChi1, ∀ α h0 h1 h2 : ℝ, |α| ≤ 2.5e-4 → |h0| ≤ 0.02 → |h1| ≤ 0.02 → |h2| ≤ 0.02 →
      |R3 S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h0 h1 h2|
        ≤ C.C3S_012 * |h1| * h2 ^ 2 + C.C3S_021 * h1 ^ 2 * |h2| + C.C3S_030 * |h1| ^ 3 + C.C3S_102 * |h0| * h2 ^ 2
          + C.C3S_111 * |h0| * |h1| * |h2| + C.C3S_120 * |h0| * h1 ^ 2 + C.C3S_201 * h0 ^ 2 * |h2|
          + C.C3S_210 * h0 ^ 2 * |h1| + C.C3S_300 * |h0| ^ 3 := by
  intro x hx α h0 h1 h2 hα b0 b1 b2
  set h : Fin 3 → ℝ := ![h0, h1, h2] with hh
  have hbox : ∀ i, |h i| ≤ 0.02 := by intro i; fin_cases i; exacts [b0, b1, b2]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |(t • h) i| ≤ 0.02 := fun t ht i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hbox i)
  set U := Ual S x (u0d D α x 0)
  have hmem : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.02 → y ∈ U := fun y hy => mem_Ual S (hk x hx α hα) hy
  have hU : IsOpen U := isOpen_Ual S x _
  have h00 : (0 : Fin 3 → ℝ) ∈ U := hmem 0 (by norm_num)
  set G := Gu S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x with hG
  have cG : ContDiffOn ℝ 3 G U := cdG S _ _ _ x _ _ _ (n := 3)
  have key := taylor3_line (T0 := T) (T1 := fun _ _ _ => 0) hU cG (fun t ht => hmem _ (hseg t ht 0)) (fun t ht i j l => by
    rw [zero_mul, add_zero]
    by_cases q : i = 2 ∧ j = 2 ∧ l = 2
    · obtain ⟨rfl, rfl, rfl⟩ := q
      rw [show pdv 2 (pdv 2 (pdv 2 G)) (t • h) = 0 from (pdv222 S _ _ _ x _ _ _ (hmem _ (hseg t ht 0))).2.2, abs_zero]
      exact hT0.ge
    · exact hb x hx α hα _ (hseg t ht) i j l q)
  have e := R3_eq S D (chiSq S 0 x) (chiSq S 1 x) (chiSq S 2 x) α x h h00
  obtain ⟨d1, d2⟩ := line_deriv0 hU h00 (cG.of_le (by norm_num)) h
  rw [← hG, d1, d2] at e
  have g0 : G 0 = 0 := by simp [hG, Gu, Gc, TcXat]
  rw [g0, sub_zero, ← e] at key
  refine key.trans ?_
  have hC' := hC |h0| |h1| |h2| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  simp only [sq_abs] at hC'
  refine le_trans (le_of_eq ?_) hC'
  simp [hh, Fin.sum_univ_three]

/-- info: 'CWFlow.Hairclip.Redux.c3s_of_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c3s_of_partials

end CWFlow.Hairclip.Redux
