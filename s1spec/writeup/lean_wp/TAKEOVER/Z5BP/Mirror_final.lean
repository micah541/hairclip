import CWFlow.Hairclip.Zone3V2.Statements
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Zone III v2, unit Z5b: mirror members ((A4), `mirror_statement`)

Review `R_ZS/REVIEW_ZS.md` §1.3 and Q5. Under a reflection symmetry `γ(s, 2c − φ) = conj γ(s, φ)` of the flow (for
`s ∈ I`), with `D` the member cylinder at `θ'` and `(Cyl.mirror D)` (`Cyl.mirror`) the member cylinder at `2c − θ'`:

* `ξ_{(Cyl.mirror D)}(conj z) = −ξ_D(z)`, `η_{(Cyl.mirror D)}(conj z) = η_D(z)` (`xi_mirror_conj`, `eta_mirror_conj`);
* a graph arc `[um, up]` over `D` gives the graph arc `[2c − up, 2c − um]` over `(Cyl.mirror D)` (`graphArc_mirror`), with
  graph function `h(τ, −x)` on the closed cylinder (`graphFn_mirror`);
* hence `∂ₓᵏ h_mirror(τ, x) = (−1)ᵏ ∂ₓᵏ h(τ, −x)` for `k ≥ 1` and every `x` (`negRel_mirror`; outside the base both
  sides are `0`), and every bound of `OData`, `HypA`, `MemberDev` (absolute values, squares, over symmetric intervals)
  transfers.

`mirror_holds : mirror_statement`. The Q5 corollaries: `refl_of_symAbout` (`c = θ₀`) and `refl_of_symAbout_end`
(`c = θend = θ₀ ± π`, by `2π`-periodicity), with `mirror_symAbout`, `mirror_end`.
-/

open Set Real CWFlow.Curve
open scoped ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Zone3V2

open Step3 H6
open Gauge (Cyl GraphArc graphFn xiOf)
open LemmaO (dx HypA HypI)

/-! ### The mirror cylinder -/

@[simp] theorem Cyl.mirror_X (D : Cyl) : (Cyl.mirror D).X = D.X := rfl
@[simp] theorem Cyl.mirror_L (D : Cyl) : (Cyl.mirror D).L = D.L := rfl
@[simp] theorem Cyl.mirror_z0 (D : Cyl) : (Cyl.mirror D).z0 = conj D.z0 := rfl
@[simp] theorem Cyl.mirror_e (D : Cyl) : (Cyl.mirror D).e = -conj D.e := rfl

theorem Cyl.mirror_mirror (D : Cyl) : Cyl.mirror (Cyl.mirror D) = D := by
  cases D
  simp only [Cyl.mirror, map_neg, Complex.conj_conj, neg_neg]

theorem xi_mirror_conj (D : Cyl) (z : ℂ) : (Cyl.mirror D).xi (conj z) = -D.xi z := by
  simp only [Cyl.xi, Cyl.mirror_z0, Cyl.mirror_e, map_neg, Complex.conj_conj, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

theorem eta_mirror_conj (D : Cyl) (z : ℂ) : (Cyl.mirror D).eta (conj z) = D.eta z := by
  simp only [Cyl.eta, Cyl.mirror_z0, Cyl.mirror_e, map_neg, Complex.conj_conj, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-! ### Reflection symmetry of the flow -/

/-- The reflection symmetry about the parameter `c` on `I`. -/
def ReflAbout (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (c : ℝ) : Prop :=
  ∀ s ∈ I, ∀ φ, γ (s, 2 * c - φ) = conj (γ (s, φ))

section Refl

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c : ℝ}

theorem ReflAbout.inv (hR : ReflAbout I γ c) {s : ℝ} (hs : s ∈ I) (φ : ℝ) :
    γ (s, φ) = conj (γ (s, 2 * c - φ)) := by
  have := hR s hs (2 * c - φ)
  rw [sub_sub_cancel] at this
  exact this

theorem xiOf_mirror (hR : ReflAbout I γ c) (D : Cyl) {s : ℝ} (hs : s ∈ I) (u : ℝ) :
    xiOf (Cyl.mirror D) γ (s, u) = -xiOf D γ (s, 2 * c - u) := by
  show (Cyl.mirror D).xi (γ (s, u)) = -D.xi (γ (s, 2 * c - u))
  rw [hR.inv hs u, xi_mirror_conj]

theorem eta_mirror (hR : ReflAbout I γ c) (D : Cyl) {s : ℝ} (hs : s ∈ I) (u : ℝ) :
    (Cyl.mirror D).eta (γ (s, u)) = D.eta (γ (s, 2 * c - u)) := by
  rw [hR.inv hs u, eta_mirror_conj]

/-- The derivative of the reflected curve: `c′(2c − θ) = −conj c′(θ)`. -/
theorem deriv_refl (hR : ReflAbout I γ c) {t₁ : ℝ} (ht : t₁ ∈ I) (θ : ℝ) :
    deriv (fun φ => γ (t₁, φ)) (2 * c - θ) = -conj (deriv (fun φ => γ (t₁, φ)) θ) := by
  set g : ℝ → ℂ := fun φ => γ (t₁, φ)
  have h1 : deriv (fun φ => g (2 * c - φ)) θ = -deriv g (2 * c - θ) := deriv_comp_const_sub g (2 * c) θ
  have h2 : (fun φ => g (2 * c - φ)) = fun φ => star (g φ) := by
    funext φ
    show γ (t₁, 2 * c - φ) = star (γ (t₁, φ))
    rw [hR t₁ ht φ, starRingEnd_apply]
  have h3 : deriv (fun φ => star (g φ)) θ = star (deriv g θ) := deriv.star
  rw [h2, h3] at h1
  rw [← starRingEnd_apply] at h1
  linear_combination h1

/-- The member cylinder at `2c − θ'` is the mirror of the one at `θ'`. -/
theorem isMemberCyl_mirror (hR : ReflAbout I γ c) {t₁ : ℝ} (ht : t₁ ∈ I) {θ' L X : ℝ} {D : Cyl}
    (hD : IsMemberCyl (fun θ => γ (t₁, θ)) (2 * c - θ') L X (Cyl.mirror D)) :
    IsMemberCyl (fun θ => γ (t₁, θ)) θ' L X D := by
  obtain ⟨hz, he, hL, hX⟩ := hD
  refine ⟨?_, ?_, hL, hX⟩
  · have hz' : conj D.z0 = conj (γ (t₁, θ')) := by rw [← hR t₁ ht θ']; exact hz
    simpa using congrArg conj hz'
  · rw [deriv_refl hR ht, norm_neg, Complex.norm_conj] at he
    have he' : conj D.e = conj (deriv (fun φ => γ (t₁, φ)) θ') / (‖deriv (fun φ => γ (t₁, φ)) θ'‖ : ℂ) := by
      have := congrArg (fun z => -z) he
      simp only [Cyl.mirror_e, neg_neg] at this
      rw [this, neg_div, neg_neg]
    have := congrArg conj he'
    simpa [map_div₀, Complex.conj_ofReal] using this

/-! ### Graph arcs and graph functions -/

theorem graphArc_mirror (hR : ReflAbout I γ c) {D : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hsub : Icc ta tb ⊆ I) (hJ : GraphArc γ D ta tb um up) :
    GraphArc γ (Cyl.mirror D) ta tb (fun s => 2 * c - up s) (fun s => 2 * c - um s) := by
  refine ⟨continuousOn_const.sub hJ.cont_p, continuousOn_const.sub hJ.cont_m,
    fun s hs => by linarith [hJ.le s hs], fun s hs u hu => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hfun : (fun θ => xiOf (Cyl.mirror D) γ (s, θ)) = fun θ => -(fun v => xiOf D γ (s, v)) (2 * c - θ) := by
      funext θ
      exact xiOf_mirror hR D (hsub hs) θ
    show 0 < deriv (fun θ => xiOf (Cyl.mirror D) γ (s, θ)) u
    rw [hfun, deriv.fun_neg, deriv_comp_const_sub (fun v => xiOf D γ (s, v)) (2 * c) u, neg_neg]
    exact hJ.pos s hs (2 * c - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · rw [xiOf_mirror hR D (hsub hs), sub_sub_cancel, hJ.right s hs]
    rfl
  · rw [xiOf_mirror hR D (hsub hs), sub_sub_cancel, hJ.left s hs, neg_neg]
    rfl

theorem graphFn_mirror (hR : ReflAbout I γ c) {D : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hsub : Icc ta tb ⊆ I) (hJ : GraphArc γ D ta tb um up) {τ x : ℝ}
    (hτ : τ ∈ Icc 0 ((tb - ta) / D.L ^ 4)) (hx : x ∈ Icc (-D.X) D.X) :
    graphFn γ (Cyl.mirror D) ta (fun s => 2 * c - up s) (fun s => 2 * c - um s) (τ, x) =
      graphFn γ D ta um up (τ, -x) := by
  have hJ' := graphArc_mirror hR hsub hJ
  have hx' : -x ∈ Icc (-D.X) D.X := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨u, hu, hxi, hg, -⟩ := Gauge.graphFn_spec hJ hτ hx'
  obtain ⟨u', -, -, hg', huniq⟩ := Gauge.graphFn_spec (C := (Cyl.mirror D)) hJ' hτ hx
  have hs : ta + D.L ^ 4 * τ ∈ I := hsub (Gauge.mem_time D hτ)
  have hmem : 2 * c - u ∈ Icc (2 * c - up (ta + D.L ^ 4 * τ)) (2 * c - um (ta + D.L ^ 4 * τ)) :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hxi' : (Cyl.mirror D).xi (γ (ta + (Cyl.mirror D).L ^ 4 * τ, 2 * c - u)) = (Cyl.mirror D).L * x := by
    have := xiOf_mirror hR D hs (2 * c - u)
    simp only [xiOf, sub_sub_cancel] at this
    simp only [Cyl.mirror_L]
    rw [this, hxi]
    ring
  have hu' := huniq (2 * c - u) hmem hxi'
  rw [hg', hg, ← hu']
  simp only [Cyl.mirror_L]
  rw [eta_mirror hR D hs, sub_sub_cancel]

/-! ### Derivatives under `x ↦ −x` -/

/-- `∂ₓᵏ` on `[−X, X]` of `y ↦ g(−y)`, `k ≥ 1`, at every point (both sides vanish off the closed base). -/
theorem iteratedDerivWithin_negRel {f g : ℝ → ℝ} {X : ℝ} (hfg : ∀ y ∈ Icc (-X) X, f y = g (-y)) {k : ℕ}
    (hk : 1 ≤ k) (x : ℝ) :
    iteratedDerivWithin k f (Icc (-X) X) x = (-1) ^ k * iteratedDerivWithin k g (Icc (-X) X) (-x) := by
  by_cases hx : x ∈ Icc (-X) X
  · rw [iteratedDerivWithin_congr (g := fun y => g (-y)) (fun y hy => hfg y hy) hx,
      iteratedDerivWithin_comp_neg, Set.neg_Icc, neg_neg, smul_eq_mul]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hx' : -x ∉ Icc (-X) X := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    have hz : ∀ (h : ℝ → ℝ) (z : ℝ), z ∉ Icc (-X) X → derivWithin h (Icc (-X) X) z = 0 := fun h z hz =>
      derivWithin_zero_of_not_uniqueDiffWithinAt fun hu => hz (by
        simpa [isClosed_Icc.closure_eq] using hu.mem_closure)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, hz _ _ hx, hz _ _ hx', mul_zero]

/-- `h′` is the reflection `h(τ, −x)` of `h` for the derivatives of order `≥ 1`, at cylinder times `[0, T]`. -/
def NegRel (X T : ℝ) (h' h : ℝ × ℝ → ℝ) : Prop :=
  ∀ τ ∈ Icc 0 T, ∀ k : ℕ, 1 ≤ k → ∀ x, dx X h' k τ x = (-1) ^ k * dx X h k τ (-x)

theorem negRel_mirror (hR : ReflAbout I γ c) {D : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}
    (hsub : Icc ta tb ⊆ I) (hJ : GraphArc γ D ta tb um up) :
    NegRel D.X ((tb - ta) / D.L ^ 4)
      (graphFn γ (Cyl.mirror D) ta (fun s => 2 * c - up s) (fun s => 2 * c - um s)) (graphFn γ D ta um up) :=
  fun _ hτ _ hk x =>
    iteratedDerivWithin_negRel (fun _ hy => graphFn_mirror hR hsub hJ hτ hy) hk x

end Refl

section NegRel

variable {X T : ℝ} {h' h : ℝ × ℝ → ℝ}

theorem pow_neg_one_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem NegRel.abs (hN : NegRel X T h' h) {τ : ℝ} (hτ : τ ∈ Icc 0 T) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    |dx X h' k τ x| = |dx X h k τ (-x)| := by
  rw [hN τ hτ k hk x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem NegRel.abs_sub (hN : NegRel X T h' h) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hT : 0 ≤ T) {k : ℕ} (hk : 1 ≤ k)
    (x : ℝ) : |dx X h' k τ x - dx X h' k 0 x| = |dx X h k τ (-x) - dx X h k 0 (-x)| := by
  rw [hN τ hτ k hk x, hN 0 ⟨le_rfl, hT⟩ k hk x, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]

theorem NegRel.integral_sq (hN : NegRel X T h' h) {τ : ℝ} (hτ : τ ∈ Icc 0 T) {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    ∫ x in (-a)..a, dx X h' k τ x ^ 2 = ∫ x in (-a)..a, dx X h k τ x ^ 2 := by
  have : ∀ x, dx X h' k τ x ^ 2 = (fun y => dx X h k τ y ^ 2) (-x) := fun x => by
    rw [hN τ hτ k hk x, mul_pow, pow_neg_one_sq, one_mul]
  rw [intervalIntegral.integral_congr (g := fun x => (fun y => dx X h k τ y ^ 2) (-x)) (fun x _ => this x)]
  simpa using intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun y => dx X h k τ y ^ 2)

theorem NegRel.integral_sq_sub (hN : NegRel X T h' h) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (hT : 0 ≤ T) {k : ℕ}
    (hk : 1 ≤ k) (a : ℝ) :
    ∫ x in (-a)..a, (dx X h' k τ x - dx X h' k 0 x) ^ 2 =
      ∫ x in (-a)..a, (dx X h k τ x - dx X h k 0 x) ^ 2 := by
  have : ∀ x, (dx X h' k τ x - dx X h' k 0 x) ^ 2 =
      (fun y => (dx X h k τ y - dx X h k 0 y) ^ 2) (-x) := fun x => by
    rw [hN τ hτ k hk x, hN 0 ⟨le_rfl, hT⟩ k hk x, ← mul_sub, mul_pow, pow_neg_one_sq, one_mul]
  rw [intervalIntegral.integral_congr (g := fun x => (fun y => (dx X h k τ y - dx X h k 0 y) ^ 2) (-x))
    (fun x _ => this x)]
  simpa using intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun y => (dx X h k τ y - dx X h k 0 y) ^ 2)

theorem neg_mem_Icc_neg {a x : ℝ} (hx : x ∈ Icc (-a) a) : -x ∈ Icc (-a) a :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem NegRel.hypA (hN : NegRel X T h' h) {K₂ K₃ : ℝ} (hA : HypA X T K₂ K₃ h) : HypA X T K₂ K₃ h' where
  slope τ hτ x hx := by rw [hN.abs hτ le_rfl]; exact hA.slope τ hτ (-x) (neg_mem_Icc_neg hx)
  curv τ hτ x hx := by rw [hN.abs hτ (by norm_num)]; exact hA.curv τ hτ (-x) (neg_mem_Icc_neg hx)
  l2 τ hτ := by rw [hN.integral_sq hτ (by norm_num)]; exact hA.l2 τ hτ

theorem NegRel.hypI (hN : NegRel X T h' h) (hT : 0 ≤ T) {M : ℝ} (hI : HypI X M h) : HypI X M h' where
  jets j hj1 hj4 x hx := by
    rw [hN.abs ⟨le_rfl, hT⟩ hj1]; exact hI.jets j hj1 hj4 (-x) (neg_mem_Icc_neg hx)
  fifth := by rw [hN.integral_sq ⟨le_rfl, hT⟩ (by norm_num)]; exact hI.fifth

end NegRel

/-! ### (A4) -/

section A4

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c : ℝ}

/-- The data `OData` of a member transfer to the mirror member. -/
theorem oData_mirror (hR : ReflAbout I γ c) {F : OFamily} {D : Cyl} {t₁ a b : ℝ} (ht : t₁ ∈ I)
    (hJ : GraphArc γ D t₁ t₁ (fun _ => a) (fun _ => b)) (hO : OData F γ D t₁ a b) :
    OData F γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a) := by
  have hsub : Icc t₁ t₁ ⊆ I := by rw [Icc_self]; exact singleton_subset_iff.2 ht
  have hN := negRel_mirror hR hsub hJ
  have hT : (0 : ℝ) ≤ (t₁ - t₁) / D.L ^ 4 := by rw [sub_self, zero_div]
  have h0 : (0 : ℝ) ∈ Icc 0 ((t₁ - t₁) / D.L ^ 4) := ⟨le_rfl, hT⟩
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · exact hN.hypI hT hO.hI
  · show |dx D.X (h0Fn γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a)) 1 0 x| ≤ F.s0
    rw [show h0Fn γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a) =
      graphFn γ (Cyl.mirror D) t₁ (fun s => 2 * c - (fun _ => b) s) (fun s => 2 * c - (fun _ => a) s) from rfl,
      hN.abs h0 le_rfl]
    exact hO.slope (-x) (neg_mem_Icc_neg hx)
  · show |dx D.X (h0Fn γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a)) 2 0 x| ≤ F.m2
    rw [show h0Fn γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a) =
      graphFn γ (Cyl.mirror D) t₁ (fun s => 2 * c - (fun _ => b) s) (fun s => 2 * c - (fun _ => a) s) from rfl,
      hN.abs h0 (by norm_num)]
    exact hO.curv (-x) (neg_mem_Icc_neg hx)
  · show ∫ x in (-D.X)..D.X, dx D.X (h0Fn γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a)) 3 0 x ^ 2 ≤ F.n3 ^ 2
    rw [show h0Fn γ (Cyl.mirror D) t₁ (2 * c - b) (2 * c - a) =
      graphFn γ (Cyl.mirror D) t₁ (fun s => 2 * c - (fun _ => b) s) (fun s => 2 * c - (fun _ => a) s) from rfl,
      hN.integral_sq h0 (by norm_num)]
    exact hO.l2

/-- A centre of `reflectSet c Θ` and its member cylinder come from a centre of `Θ` and the mirror of its member
cylinder. -/
theorem reflect_member (hR : ReflAbout I γ c) {t₁ L X θc : ℝ} {Θ : Set ℝ} (ht : t₁ ∈ I)
    (hθ : θc ∈ reflectSet c Θ) {C : Cyl} (hC : IsMemberCyl (fun θ => γ (t₁, θ)) θc L X C) :
    ∃ θ' ∈ Θ, ∃ D : Cyl, θc = 2 * c - θ' ∧ C = (Cyl.mirror D) ∧ IsMemberCyl (fun θ => γ (t₁, θ)) θ' L X D := by
  obtain ⟨θ', hθ', rfl⟩ := hθ
  refine ⟨θ', hθ', (Cyl.mirror C), rfl, (Cyl.mirror_mirror C).symm, isMemberCyl_mirror hR ht ?_⟩
  rw [Cyl.mirror_mirror]; exact hC

theorem mem_reflect_arc {c θ' p q : ℝ} (h : θ' ∈ Icc p q) : 2 * c - θ' ∈ Icc (2 * c - q) (2 * c - p) :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

theorem oHandOff_mirror (hR : ReflAbout I γ c) {F : OFamily} {t₁ lam1 : ℝ} {Θ : Set ℝ} (ht : t₁ ∈ I)
    (h : OHandOff F γ t₁ lam1 Θ) : OHandOff F γ t₁ lam1 (reflectSet c Θ) := by
  intro θc hθ C hC
  obtain ⟨θ', hθ', D, rfl, rfl, hD⟩ := reflect_member hR ht hθ hC
  obtain ⟨a, b, ⟨hJ, hab⟩, hO⟩ := h θ' hθ' D hD
  have hsub : Icc t₁ t₁ ⊆ I := by rw [Icc_self]; exact singleton_subset_iff.2 ht
  exact ⟨2 * c - b, 2 * c - a, ⟨graphArc_mirror hR hsub hJ, mem_reflect_arc hab⟩, oData_mirror hR ht hJ hO⟩

theorem oApriori_mirror (hR : ReflAbout I γ c) {F : OFamily} {t₁ lam1 t : ℝ} {Θ : Set ℝ}
    (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (h : OApriori F γ t₁ lam1 Θ t) :
    OApriori F γ t₁ lam1 (reflectSet c Θ) t := by
  have ht : t₁ ∈ I := hsub ⟨le_rfl, htt⟩
  intro θc hθ C hC
  obtain ⟨θ', hθ', D, rfl, rfl, hD⟩ := reflect_member hR ht hθ hC
  obtain ⟨um, up, hJ, hmem, hA⟩ := h θ' hθ' D hD
  exact ⟨_, _, graphArc_mirror hR hsub hJ, mem_reflect_arc hmem, (negRel_mirror hR hsub hJ).hypA hA⟩

theorem memberDev_mirror (hR : ReflAbout I γ c) {F : OFamily} {t₁ lam1 t : ℝ} {Θ : Set ℝ} {d : Dev}
    (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (h : MemberDev F γ t₁ lam1 Θ t d) :
    MemberDev F γ t₁ lam1 (reflectSet c Θ) t d := by
  have ht : t₁ ∈ I := hsub ⟨le_rfl, htt⟩
  intro θc hθ C hC
  obtain ⟨θ', hθ', D, rfl, rfl, hD⟩ := reflect_member hR ht hθ hC
  obtain ⟨um, up, hJ, hmem, hA, hdev⟩ := h θ' hθ' D hD
  have hN := negRel_mirror hR hsub hJ
  have hT : (0 : ℝ) ≤ (t - t₁) / D.L ^ 4 := div_nonneg (by linarith) (pow_pos D.L_pos 4).le
  refine ⟨_, _, graphArc_mirror hR hsub hJ, mem_reflect_arc hmem, hN.hypA hA, fun τ hτ => ?_⟩
  obtain ⟨hpt, hint⟩ := hdev τ hτ
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx' : -x ∈ Icc (-1 : ℝ) 1 := neg_mem_Icc_neg hx
    simp only [Cyl.mirror_X]
    rw [hN.abs_sub hτ hT le_rfl, hN.abs_sub hτ hT (by norm_num)]
    exact hpt (-x) hx'
  · simp only [Cyl.mirror_X]
    rw [hN.integral_sq_sub hτ hT (by norm_num)]
    exact hint

/-- **Z5b / (A4) proved.** -/
theorem mirror_holds : mirror_statement := by
  intro I γ c F t₁ lam1 t Θ d _ hsub htt hR
  exact ⟨fun h => oHandOff_mirror hR (hsub ⟨le_rfl, htt⟩) h, fun h => oApriori_mirror hR hsub htt h,
    fun h => memberDev_mirror hR hsub htt h⟩

/-! ### Q5: the reflection centres `θ₀` and `θend = θ₀ ± π` -/

/-- `SymAbout` about `θ₀` is the reflection symmetry about `c = θ₀`. -/
theorem refl_of_symAbout {θ₀ : ℝ} (hsym : U1.SymAbout I γ θ₀) : ReflAbout I γ θ₀ := by
  intro s hs φ
  have := hsym s hs (φ - θ₀)
  rwa [show θ₀ - (φ - θ₀) = 2 * θ₀ - φ by ring, show θ₀ + (φ - θ₀) = φ by ring] at this

/-- **Q5.** With `2π`-periodicity, `SymAbout` about `θ₀` gives the reflection symmetry about `θend = θ₀ ± π`. -/
theorem refl_of_symAbout_end {θ₀ θend : ℝ} (hγ : IsCDF I γ) (hsym : U1.SymAbout I γ θ₀)
    (he : θend = θ₀ + π ∨ θend = θ₀ - π) : ReflAbout I γ θend := by
  intro s hs φ
  have h0 := refl_of_symAbout hsym s hs φ
  rcases he with rfl | rfl
  · rw [show 2 * (θ₀ + π) - φ = (2 * θ₀ - φ) + 2 * π by ring, hγ.periodic, h0]
  · rw [← h0, ← hγ.periodic s (2 * (θ₀ - π) - φ)]
    congr 2
    ring

/-- (A4) at `c = θ₀`. -/
theorem mirror_symAbout {θ₀ : ℝ} {F : OFamily} {t₁ lam1 t : ℝ} {Θ : Set ℝ} {d : Dev}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hsym : U1.SymAbout I γ θ₀) :
    (OHandOff F γ t₁ lam1 Θ → OHandOff F γ t₁ lam1 (reflectSet θ₀ Θ)) ∧
    (OApriori F γ t₁ lam1 Θ t → OApriori F γ t₁ lam1 (reflectSet θ₀ Θ) t) ∧
    (MemberDev F γ t₁ lam1 Θ t d → MemberDev F γ t₁ lam1 (reflectSet θ₀ Θ) t d) :=
  mirror_holds I γ θ₀ F t₁ lam1 t Θ d hγ hsub htt (refl_of_symAbout hsym)

/-- (A4) at `c = θend = θ₀ ± π` (Q5). -/
theorem mirror_end {θ₀ θend : ℝ} {F : OFamily} {t₁ lam1 t : ℝ} {Θ : Set ℝ} {d : Dev}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hsym : U1.SymAbout I γ θ₀)
    (he : θend = θ₀ + π ∨ θend = θ₀ - π) :
    (OHandOff F γ t₁ lam1 Θ → OHandOff F γ t₁ lam1 (reflectSet θend Θ)) ∧
    (OApriori F γ t₁ lam1 Θ t → OApriori F γ t₁ lam1 (reflectSet θend Θ) t) ∧
    (MemberDev F γ t₁ lam1 Θ t d → MemberDev F γ t₁ lam1 (reflectSet θend Θ) t d) :=
  mirror_holds I γ θend F t₁ lam1 t Θ d hγ hsub htt (refl_of_symAbout_end hγ hsym he)

end A4

/-- info: 'CWFlow.Hairclip.Zone3V2.mirror_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mirror_holds

/-- info: 'CWFlow.Hairclip.Zone3V2.mirror_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mirror_end

/-- info: 'CWFlow.Hairclip.Zone3V2.mirror_symAbout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mirror_symAbout

end CWFlow.Hairclip.Zone3V2
