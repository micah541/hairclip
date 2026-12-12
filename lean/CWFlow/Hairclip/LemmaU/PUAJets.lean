import CWFlow.Hairclip.LemmaU.PUTerms
import CWFlow.Hairclip.LemmaU.QHLink
import CWFlow.Hairclip.LemmaU.UBox
import CWFlow.Hairclip.LemmaU.PUEnergyTools
import CWFlow.Hairclip.SAD1.Coef

/-!
# Lemma U: Certified A-coefficient jet bounds on a box (`PUAJets`)

Shared across outer (`PUOuterCoef`, M7), inner (`PUInner`, M6a), and base (`PUBase`, M5) steps.

Reproduces in Lean the exact symbolic majorant `g_ghat.build_At` (`LU:295`, `LU:320`; `LU_M2/COEFF_LIST.md`)
for `AU B t i` (`i = 0, 1, 2`) and `aJ B t i r s = ∂_s^r (AU B t i) s` (`r ≤ 3`):
* `A₂ = 𝔞(V)` by explicit Faà di Bruno (`r ≤ 3`);
* `A₁ = −𝔞(V) + 𝔟(V)(V_s + pU₁)` by Leibniz + Faà di Bruno (`r ≤ 3`);
* `A₀ = Δ̄𝔞(U₁, V)(p² − p)U₁ + Δ̄𝔟(U₁, V)p²U₁²` via `SA.D1.Coef.dqA_eq_integral` / `dqB_eq_integral`,
  differentiating under the `∫₀¹` parameter integral (`PUE.hasDerivAt_integral_const_bound` + `VJ.pT`) and
  applying Faà di Bruno to `(𝔞′, 𝔟′)` along `W_θ = (1 − θ)U₁ + θV` (whose derivatives satisfy
  `|W_θ| ≤ M₀`, `|W_θ'| ≤ M₁`, `|W_θ^{(k)}| ≤ p^k U_m + |z_k|` uniformly in `θ ∈ [0, 1]`).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PU

open NumUHair
open _root_.CWFlow.Hairclip.LemmaO (coefA coefB coefA1 coefB1 hasDerivAt_coefA hasDerivAt_coefB)
open _root_.CWFlow.Hairclip.Step3.SA.D1.Coef (dqA dqB qB dqA_eq_integral coefB_sub contDiff_dqA contDiff_dqB)

/-! ### Integral representation for `dqB` -/

theorem dqB_self (U : ℝ) : dqB U U = coefB1 U := by
  have hU := (SA.D1.Coef.sq1_pos U).ne'
  unfold dqB qB coefB1
  field_simp; ring

theorem dqB_eq_integral (U V : ℝ) : dqB U V = ∫ θ in (0 : ℝ)..1, coefB1 (U + θ * (V - U)) := by
  have hc : Continuous fun θ : ℝ => coefB1 (U + θ * (V - U)) :=
    SA.D1.Coef.continuous_coefB1.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ => coefB (U + θ * (V - U)))
      (coefB1 (U + θ * (V - U)) * (V - U)) θ := fun θ _ =>
    ((hasDerivAt_coefB _).comp θ (((hasDerivAt_id θ).mul_const (V - U)).const_add U)).congr_deriv
      (by simp)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hF
  simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hF
  rcases eq_or_ne V U with h | h
  · subst h; simp [dqB_self]
  · have h' : V - U ≠ 0 := sub_ne_zero.2 h
    rw [coefB_sub] at hF
    exact mul_right_cancel₀ h' (by rw [mul_comm (dqB U V), hF])

/-! ### `ContDiff` and `iteratedDeriv` links for `coefA`, `coefB`, `coefA1`, `coefB1` -/

theorem deriv_coefA_eq : deriv coefA = coefA1 :=
  funext fun p => (hasDerivAt_coefA p).deriv

theorem deriv_coefB_eq : deriv coefB = coefB1 :=
  funext fun p => (hasDerivAt_coefB p).deriv

theorem contDiff_coefA1 : ContDiff ℝ ∞ coefA1 := by
  rw [← deriv_coefA_eq]
  simpa only [Function.iterate_one] using SA.D1.contDiff_coefA.iterate_deriv 1

theorem contDiff_coefB1 : ContDiff ℝ ∞ coefB1 := by
  rw [← deriv_coefB_eq]
  simpa only [Function.iterate_one] using SA.D1.contDiff_coefB.iterate_deriv 1

theorem iteratedDeriv_coefA1 (k : ℕ) (x : ℝ) :
    iteratedDeriv k coefA1 x = iteratedDeriv (k + 1) coefA x := by
  rw [← deriv_coefA_eq, iteratedDeriv_succ']

theorem iteratedDeriv_coefB1 (k : ℕ) (x : ℝ) :
    iteratedDeriv k coefB1 x = iteratedDeriv (k + 1) coefB x := by
  rw [← deriv_coefB_eq, iteratedDeriv_succ']

/-! ### Explicit Faà di Bruno identities (`q = 0, 1, 2, 3`) on an open interval -/

section FaaDiBruno

variable {F g : ℝ → ℝ} {I : Set ℝ}

private theorem hasDerivAt_comp_open (hF : ContDiff ℝ ∞ F) (hI : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun x => F (g x)) (iteratedDeriv 1 F (g s) * iteratedDeriv 1 g s) s := by
  have hFd := (hF.differentiable (by simp) (g s)).hasDerivAt
  have hgd := ((hg.contDiffAt (hI.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_one, iteratedDeriv_one]
  exact hFd.comp s hgd

theorem iteratedDeriv_comp_0 (s : ℝ) : iteratedDeriv 0 (fun x => F (g x)) s = F (g s) := by
  simp

theorem iteratedDeriv_comp_1 (hF : ContDiff ℝ ∞ F) (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I)
    {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv 1 (fun x => F (g x)) s = iteratedDeriv 1 F (g s) * iteratedDeriv 1 g s := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_comp_open hF hI hg hs).deriv

theorem iteratedDeriv_comp_2 (hF : ContDiff ℝ ∞ F) (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I)
    {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv 2 (fun x => F (g x)) s =
      iteratedDeriv 2 F (g s) * iteratedDeriv 1 g s ^ 2 + iteratedDeriv 1 F (g s) * iteratedDeriv 2 g s := by
  have e : deriv (fun x => F (g x)) =ᶠ[𝓝 s] fun x => iteratedDeriv 1 F (g x) * iteratedDeriv 1 g x := by
    filter_upwards [hI.mem_nhds hs] with x hx
    exact (hasDerivAt_comp_open hF hI hg hx).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', e.iteratedDeriv_eq 1, iteratedDeriv_one]
  have hF1 : ContDiff ℝ ∞ (iteratedDeriv 1 F) := by
    rw [iteratedDeriv_eq_iterate]; exact hF.iterate_deriv 1
  have hd1 := hasDerivAt_comp_open hF1 hI hg hs
  have hd2 := PUE.hasDerivAt_iteratedDeriv_open hI hg 1 hs
  have h11 : iteratedDeriv 1 (iteratedDeriv 1 F) (g s) = iteratedDeriv 2 F (g s) := by
    rw [PUE.iteratedDeriv_iteratedDeriv']
  rw [h11] at hd1
  exact (hd1.mul hd2).deriv.trans (by dsimp; ring)

theorem iteratedDeriv_comp_3 (hF : ContDiff ℝ ∞ F) (hI : IsOpen I) (hg : ContDiffOn ℝ ∞ g I)
    {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv 3 (fun x => F (g x)) s =
      iteratedDeriv 3 F (g s) * iteratedDeriv 1 g s ^ 3
        + 3 * iteratedDeriv 2 F (g s) * iteratedDeriv 1 g s * iteratedDeriv 2 g s
        + iteratedDeriv 1 F (g s) * iteratedDeriv 3 g s := by
  have e : iteratedDeriv 2 (fun x => F (g x)) =ᶠ[𝓝 s]
      fun x => iteratedDeriv 2 F (g x) * iteratedDeriv 1 g x ^ 2
        + iteratedDeriv 1 F (g x) * iteratedDeriv 2 g x := by
    filter_upwards [hI.mem_nhds hs] with x hx
    exact iteratedDeriv_comp_2 hF hI hg hx
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, e.deriv_eq]
  have hF1 : ContDiff ℝ ∞ (iteratedDeriv 1 F) := by
    rw [iteratedDeriv_eq_iterate]; exact hF.iterate_deriv 1
  have hF2 : ContDiff ℝ ∞ (iteratedDeriv 2 F) := by
    rw [iteratedDeriv_eq_iterate]; exact hF.iterate_deriv 2
  have dF1 := hasDerivAt_comp_open hF1 hI hg hs
  have dF2 := hasDerivAt_comp_open hF2 hI hg hs
  rw [PUE.iteratedDeriv_iteratedDeriv'] at dF1 dF2
  have dg1 := PUE.hasDerivAt_iteratedDeriv_open hI hg 1 hs
  have dg2 := PUE.hasDerivAt_iteratedDeriv_open hI hg 2 hs
  have hpow : HasDerivAt (fun x => iteratedDeriv 1 g x ^ 2) (2 * iteratedDeriv 1 g s * iteratedDeriv 2 g s) s :=
    (dg1.pow 2).congr_deriv (by ring)
  have htot := (dF2.mul hpow).add (dF1.mul dg2)
  exact htot.deriv.trans (by dsimp; ring)

end FaaDiBruno

/-! ### Differentiation under the `∫₀¹` parameter integral -/

section ParamIntegral

private theorem contDiffOn_pT_iter {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    ∀ (n : ℕ) {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ G O → ContDiffOn ℝ ∞ (VJ.pT^[n] G) O
  | 0, _, hG => hG
  | n + 1, _, hG => by
    rw [Function.iterate_succ_apply]
    exact contDiffOn_pT_iter hO n (VJ.contDiffOn_pT hO hG)

private theorem pT_iter_eq_iteratedDeriv {I : Set ℝ} (hI : IsOpen I) :
    ∀ (n : ℕ) {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ G (I ×ˢ (Set.univ : Set ℝ)) →
      ∀ {s θ : ℝ}, s ∈ I → (VJ.pT^[n] G) (s, θ) = iteratedDeriv n (fun y => G (y, θ)) s
  | 0, _, _, _, _, _ => by simp
  | n + 1, G, hG, s, θ, hs => by
    have hO : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
    have e : deriv (fun y => G (y, θ)) =ᶠ[𝓝 s] fun y => VJ.pT G (y, θ) := by
      filter_upwards [VJ.sliceT_mem_nhds hO ⟨hs, trivial⟩] with y hy
      exact (VJ.hasDerivAt_slice_t hO hG hy).deriv
    rw [Function.iterate_succ_apply, iteratedDeriv_succ', e.iteratedDeriv_eq n]
    exact pT_iter_eq_iteratedDeriv hI n (VJ.contDiffOn_pT hO hG) hs

private theorem hasDerivAt_integral_01_pT {I : Set ℝ} (hI : IsOpen I) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G (I ×ˢ (Set.univ : Set ℝ))) {x0 : ℝ} (hx0 : x0 ∈ I) :
    deriv (fun x => ∫ θ in (0 : ℝ)..1, G (x, θ)) =ᶠ[𝓝 x0]
      fun x => ∫ θ in (0 : ℝ)..1, VJ.pT G (x, θ) := by
  have hO : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.1 hI x0 hx0
  have hsub : Icc (x0 - r / 2) (x0 + r / 2) ⊆ I := fun x hx =>
    hrball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩)
  have hK_rect : IsCompact (Icc (x0 - r / 2) (x0 + r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hGpT : ContinuousOn (fun p : ℝ × ℝ => |VJ.pT G p|)
      (Icc (x0 - r / 2) (x0 + r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    continuous_abs.comp_continuousOn
      ((VJ.contDiffOn_pT hO hG).continuousOn.mono fun p hp => ⟨hsub hp.1, trivial⟩)
  set C := |VJ.pT G (x0, 0)| + sSup ((fun p => |VJ.pT G p|) ''
    (Icc (x0 - r / 2) (x0 + r / 2) ×ˢ Icc (0 : ℝ) 1))
  have hbd_rect : ∀ p ∈ Icc (x0 - r / 2) (x0 + r / 2) ×ˢ Icc (0 : ℝ) 1, |VJ.pT G p| ≤ C := by
    intro p hp
    have hle : |VJ.pT G p| ≤ sSup ((fun p => |VJ.pT G p|) ''
        (Icc (x0 - r / 2) (x0 + r / 2) ×ˢ Icc (0 : ℝ) 1)) :=
      le_csSup (hK_rect.bddAbove_image hGpT) ⟨p, hp, rfl⟩
    have h0 : 0 ≤ |VJ.pT G (x0, 0)| := abs_nonneg _
    linarith
  have hdr4 : 0 < r / 4 := by linarith
  filter_upwards [Metric.ball_mem_nhds x0 hdr4] with x hx
  have hx_sub : ∀ t ∈ Metric.ball x (r / 4), t ∈ Icc (x0 - r / 2) (x0 + r / 2) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at hx ht
    have hdx := abs_lt.1 hx; have hdt := abs_lt.1 ht
    exact ⟨by linarith, by linarith⟩
  have hx_rect : ∀ t ∈ Metric.ball x (r / 4), ∀ θ ∈ Icc (0 : ℝ) 1,
      (t, θ) ∈ Icc (x0 - r / 2) (x0 + r / 2) ×ˢ Icc (0 : ℝ) 1 := fun t ht θ hθ =>
    ⟨hx_sub t ht, hθ⟩
  have hDer := PUE.hasDerivAt_integral_const_bound (a := (0 : ℝ)) (b := 1) (t0 := x) (ε := r / 4) (C := C)
    (by norm_num) hdr4
    (fun t ht => hG.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun θ _ => ⟨hsub (hx_sub t ht), trivial⟩)
    ((VJ.contDiffOn_pT hO hG).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun θ _ => ⟨hsub (hx_sub x (Metric.mem_ball_self hdr4)), trivial⟩)
    (fun t ht θ hθ => hbd_rect (t, θ) (hx_rect t ht θ hθ))
    (fun t ht θ _ => VJ.hasDerivAt_slice_t hO hG ⟨hsub (hx_sub t ht), trivial⟩)
  exact hDer.deriv

private theorem iteratedDeriv_integral_01_aux {I : Set ℝ} (hI : IsOpen I) :
    ∀ (n : ℕ) {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ G (I ×ˢ (Set.univ : Set ℝ)) → ∀ {s : ℝ}, s ∈ I →
      iteratedDeriv n (fun x => ∫ θ in (0 : ℝ)..1, G (x, θ)) s =
        ∫ θ in (0 : ℝ)..1, (VJ.pT^[n] G) (s, θ)
  | 0, _, _, _, _ => by simp
  | n + 1, G, hG, s, hs => by
    have hO : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
    rw [iteratedDeriv_succ', (hasDerivAt_integral_01_pT hI hG hs).iteratedDeriv_eq n, Function.iterate_succ_apply]
    exact iteratedDeriv_integral_01_aux hI n (VJ.contDiffOn_pT hO hG) hs

theorem iteratedDeriv_integral_01 {I : Set ℝ} (hI : IsOpen I) {F U V : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hU : ContDiffOn ℝ ∞ U I) (hV : ContDiffOn ℝ ∞ V I)
    (n : ℕ) {s : ℝ} (hs : s ∈ I) :
    iteratedDeriv n (fun x => ∫ θ in (0 : ℝ)..1, F (U x + θ * (V x - U x))) s =
      ∫ θ in (0 : ℝ)..1, iteratedDeriv n (fun x => F (U x + θ * (V x - U x))) s := by
  have hO : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
  set G : ℝ × ℝ → ℝ := fun p => F (U p.1 + p.2 * (V p.1 - U p.1))
  have hUf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => U p.1) (I ×ˢ Set.univ) :=
    hU.comp contDiffOn_fst fun p hp => hp.1
  have hVf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => V p.1) (I ×ˢ Set.univ) :=
    hV.comp contDiffOn_fst fun p hp => hp.1
  have hG : ContDiffOn ℝ ∞ G (I ×ˢ Set.univ) :=
    hF.comp_contDiffOn (hUf.add (contDiffOn_snd.mul (hVf.sub hUf)))
  rw [iteratedDeriv_integral_01_aux hI n hG hs]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact pT_iter_eq_iteratedDeriv hI n hG hs

end ParamIntegral

/-! ### Auxiliary `pExp` constants & `abs` bounds -/

theorem pExp_gt_one : (1 : ℝ) < pExp := by norm_num [pExp]
theorem pExp_pos : 0 < pExp := by norm_num [pExp]
theorem pExp_sq_sub_pos : 0 < pExp ^ 2 - pExp := by norm_num [pExp]

private theorem abs_linear_comb {θ x y a b : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hx : |x| ≤ a) (hy : |y| ≤ b) (hab : a ≤ b) :
    |x + θ * (y - x)| ≤ b := by
  have h1 : x + θ * (y - x) = (1 - θ) * x + θ * y := by ring
  rw [h1]
  have ht0 : 0 ≤ θ := hθ.1
  have ht1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  calc |(1 - θ) * x + θ * y| ≤ |(1 - θ) * x| + |θ * y| := abs_add_le _ _
    _ = (1 - θ) * |x| + θ * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
    _ ≤ (1 - θ) * a + θ * b := by gcongr
    _ ≤ (1 - θ) * b + θ * b := by gcongr
    _ = b := by ring

private theorem abs_theta_add {θ x y a b : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + θ * y| ≤ a + b := by
  calc |x + θ * y| ≤ |x| + |θ * y| := abs_add_le _ _
    _ = |x| + θ * |y| := by rw [abs_mul, abs_of_nonneg hθ.1]
    _ ≤ a + 1 * b := by gcongr; exact hθ.2
    _ = a + b := by ring

/-! ### `AJetBox`: parametric A-jet bounds up to order `r = 3` -/

/-- Pointwise hypotheses at `(B, t, s)` validating the `g_ghat.build_At` jet bounds for `AU B t`. -/
structure AJetBox (B : BSData) (t s : ℝ) (I : Set ℝ) (M0 M1 Um : ℝ) (Fa Fb : ℕ → ℝ) : Prop where
  h1 : 0 < B.lam1
  hl : 0 < B.lam t
  hI : IsOpen I
  hsI : s ∈ I
  hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I
  hM0 : 0 ≤ M0
  hM1 : 0 ≤ M1
  hUm : 0 ≤ Um
  hUm_le_M0 : Um ≤ M0
  hpUm_le_M1 : pExp * Um ≤ M1
  hFa : ∀ k ≤ 4, PwLe (kFa k) (Icc (-M0) M0) (Fa k)
  hFb : ∀ k ≤ 4, PwLe (kFb k) (Icc (-M0) M0) (Fb k)
  hV0 : |SA.D1.Vsl B t s| ≤ M0
  hV1 : |deriv (SA.D1.Vsl B t) s| ≤ M1
  hU0 : |U1s B t s| ≤ Um

section AJetBounds

variable {B : BSData} {t s : ℝ} {I : Set ℝ} {M0 M1 Um : ℝ} {Fa Fb : ℕ → ℝ}

private theorem Fa_nn (H : AJetBox B t s I M0 M1 Um Fa Fb) {k : ℕ} (hk : k ≤ 4) : 0 ≤ Fa k :=
  (abs_nonneg _).trans (H.hFa k hk 0 ⟨by linarith [H.hM0], H.hM0⟩)

private theorem Fb_nn (H : AJetBox B t s I M0 M1 Um Fa Fb) {k : ℕ} (hk : k ≤ 4) : 0 ≤ Fb k :=
  (abs_nonneg _).trans (H.hFb k hk 0 ⟨by linarith [H.hM0], H.hM0⟩)

private theorem V_mem_Icc (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    SA.D1.Vsl B t s ∈ Icc (-M0) M0 := abs_le.1 H.hV0

private theorem V_sDer_eq (H : AJetBox B t s I M0 M1 Um Fa Fb) (k : ℕ) :
    iteratedDeriv k (SA.D1.Vsl B t) s = pExp ^ k * U1s B t s + zU B k t s := by
  have hVa : ContDiffAt ℝ k (SA.D1.Vsl B t) s :=
    (H.hV.contDiffAt (H.hI.mem_nhds H.hsI)).of_le (WithTop.coe_le_coe.2 le_top)
  have hUa : ContDiffAt ℝ k (U1s B t) s :=
    (U1s_contDiff H.h1 H.hl).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have e : zU B k t s = iteratedDeriv k (SA.D1.Vsl B t - U1s B t) s := rfl
  rw [e, iteratedDeriv_sub hVa hUa, iteratedDeriv_U1s H.h1 H.hl]
  ring

private theorem V1_abs_eq (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |iteratedDeriv 1 (SA.D1.Vsl B t) s| ≤ M1 := by
  rw [iteratedDeriv_one]; exact H.hV1

private theorem Vk_abs_le (H : AJetBox B t s I M0 M1 Um Fa Fb) (k : ℕ) :
    |iteratedDeriv k (SA.D1.Vsl B t) s| ≤ pExp ^ k * Um + |zU B k t s| := by
  rw [V_sDer_eq H k]
  calc |pExp ^ k * U1s B t s + zU B k t s| ≤ |pExp ^ k * U1s B t s| + |zU B k t s| := abs_add_le _ _
    _ = pExp ^ k * |U1s B t s| + |zU B k t s| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg pExp_pos.le _)]
    _ ≤ pExp ^ k * Um + |zU B k t s| :=
        add_le_add (mul_le_mul_of_nonneg_left H.hU0 (pow_nonneg pExp_pos.le _)) le_rfl

private theorem kFa_V_le (H : AJetBox B t s I M0 M1 Um Fa Fb) {k : ℕ} (hk : k ≤ 4) :
    |iteratedDeriv k coefA (SA.D1.Vsl B t s)| ≤ Fa k := H.hFa k hk _ (V_mem_Icc H)

private theorem kFb_V_le (H : AJetBox B t s I M0 M1 Um Fa Fb) {k : ℕ} (hk : k ≤ 4) :
    |iteratedDeriv k coefB (SA.D1.Vsl B t s)| ≤ Fb k := H.hFb k hk _ (V_mem_Icc H)

/-! #### `aJ B t 2 r s` (`A2U`) bounds, `r = 0..3` -/

theorem aJ_2_0_le (H : AJetBox B t s I M0 M1 Um Fa Fb) : |aJ B t 2 0 s| ≤ Fa 0 := by
  change |iteratedDeriv 0 (A2U B t) s| ≤ Fa 0
  rw [iteratedDeriv_zero]
  simpa only [A2U, iteratedDeriv_zero] using kFa_V_le H (k := 0) (by norm_num)

theorem aJ_2_1_le (H : AJetBox B t s I M0 M1 Um Fa Fb) : |aJ B t 2 1 s| ≤ Fa 1 * M1 := by
  change |iteratedDeriv 1 (fun x => coefA (SA.D1.Vsl B t x)) s| ≤ _
  rw [iteratedDeriv_comp_1 SA.D1.contDiff_coefA H.hI H.hV H.hsI, abs_mul]
  exact mul_le_mul (kFa_V_le H (k := 1) (by norm_num)) (V1_abs_eq H) (abs_nonneg _) (Fa_nn H (by norm_num))

theorem aJ_2_2_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 2 2 s| ≤ Fa 2 * M1 ^ 2 + Fa 1 * (pExp ^ 2 * Um + |zU B 2 t s|) := by
  change |iteratedDeriv 2 (fun x => coefA (SA.D1.Vsl B t x)) s| ≤ _
  rw [iteratedDeriv_comp_2 SA.D1.contDiff_coefA H.hI H.hV H.hsI]
  have h1 := mul_le_mul (kFa_V_le H (k := 2) (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (V1_abs_eq H) 2)
    (sq_nonneg _) (Fa_nn H (by norm_num))
  have h2 := mul_le_mul (kFa_V_le H (k := 1) (by norm_num)) (Vk_abs_le H 2) (abs_nonneg _) (Fa_nn H (by norm_num))
  rw [← abs_mul] at h2
  have h1' : |iteratedDeriv 2 coefA (SA.D1.Vsl B t s) * iteratedDeriv 1 (SA.D1.Vsl B t) s ^ 2| ≤ Fa 2 * M1 ^ 2 := by
    rw [abs_mul, abs_pow]; exact h1
  exact (abs_add_le _ _).trans (add_le_add h1' h2)

theorem aJ_2_3_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 2 3 s| ≤ Fa 3 * M1 ^ 3 + 3 * Fa 2 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
      + Fa 1 * (pExp ^ 3 * Um + |zU B 3 t s|) := by
  change |iteratedDeriv 3 (fun x => coefA (SA.D1.Vsl B t x)) s| ≤ _
  rw [iteratedDeriv_comp_3 SA.D1.contDiff_coefA H.hI H.hV H.hsI]
  have f1 := Fa_nn H (k := 1) (by norm_num); have f2 := Fa_nn H (k := 2) (by norm_num)
  have f3 := Fa_nn H (k := 3) (by norm_num)
  have h1 : |iteratedDeriv 3 coefA (SA.D1.Vsl B t s) * iteratedDeriv 1 (SA.D1.Vsl B t) s ^ 3| ≤ Fa 3 * M1 ^ 3 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (kFa_V_le H (k := 3) (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (V1_abs_eq H) 3)
      (pow_nonneg (abs_nonneg _) 3) f3
  have h2 : |3 * iteratedDeriv 2 coefA (SA.D1.Vsl B t s) * iteratedDeriv 1 (SA.D1.Vsl B t) s
      * iteratedDeriv 2 (SA.D1.Vsl B t) s| ≤ 3 * Fa 2 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|) := by
    rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (kFa_V_le H (k := 2) (by norm_num)) (by norm_num))
        (V1_abs_eq H) (abs_nonneg _) (mul_nonneg (by norm_num) f2))
      (Vk_abs_le H 2) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) f2) H.hM1)
  have h3 : |iteratedDeriv 1 coefA (SA.D1.Vsl B t s) * iteratedDeriv 3 (SA.D1.Vsl B t) s|
      ≤ Fa 1 * (pExp ^ 3 * Um + |zU B 3 t s|) := by
    rw [abs_mul]
    exact mul_le_mul (kFa_V_le H (k := 1) (by norm_num)) (Vk_abs_le H 3) (abs_nonneg _) f1
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-! #### Generic `dq` integral derivative bounds (`q = 0..3`) for `dqA`, `dqB` -/

private theorem abs_iteratedDeriv_dqF_le (H : AJetBox B t s I M0 M1 Um Fa Fb)
    {Fc : ℕ → ℝ} {F F1 : ℝ → ℝ} {dqF : ℝ → ℝ → ℝ} (_hF : ContDiff ℝ ∞ F) (hF1 : ContDiff ℝ ∞ F1)
    (hder : ∀ k x, iteratedDeriv k F1 x = iteratedDeriv (k + 1) F x)
    (heq : ∀ u v, dqF u v = ∫ θ in (0 : ℝ)..1, F1 (u + θ * (v - u)))
    (hFc : ∀ k ≤ 4, PwLe (fun x => |iteratedDeriv k F x|) (Icc (-M0) M0) (Fc k)) :
    (|iteratedDeriv 0 (fun x => dqF (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ Fc 1)
    ∧ (|iteratedDeriv 1 (fun x => dqF (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ Fc 2 * M1)
    ∧ (|iteratedDeriv 2 (fun x => dqF (U1s B t x) (SA.D1.Vsl B t x)) s|
        ≤ Fc 3 * M1 ^ 2 + Fc 2 * (pExp ^ 2 * Um + |zU B 2 t s|))
    ∧ (|iteratedDeriv 3 (fun x => dqF (U1s B t x) (SA.D1.Vsl B t x)) s|
        ≤ Fc 4 * M1 ^ 3 + 3 * Fc 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
          + Fc 2 * (pExp ^ 3 * Um + |zU B 3 t s|)) := by
  have fb_nn : ∀ k ≤ 4, 0 ≤ Fc k := fun k hk =>
    (abs_nonneg _).trans (hFc k hk 0 ⟨by linarith [H.hM0], H.hM0⟩)
  have hUc : ContDiffOn ℝ ∞ (U1s B t) I := (U1s_contDiff H.h1 H.hl).contDiffOn
  have hW : ∀ θ : ℝ, ContDiffOn ℝ ∞ (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) I :=
    fun θ => hUc.add (contDiffOn_const.mul (H.hV.sub hUc))
  have hW_abs0 : ∀ θ ∈ Icc (0 : ℝ) 1,
      U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s) ∈ Icc (-M0) M0 := fun θ hθ =>
    abs_le.1 (abs_linear_comb hθ H.hU0 H.hV0 H.hUm_le_M0)
  have hW_abs1 : ∀ θ ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv 1 (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s| ≤ M1 := by
    intro θ hθ
    have hVa := (H.hV.contDiffAt (H.hI.mem_nhds H.hsI)).differentiableAt (by simp)
    have hd : HasDerivAt (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))
        (pExp * U1s B t s + θ * (deriv (SA.D1.Vsl B t) s - pExp * U1s B t s)) s :=
      (hasDerivAt_U1s H.h1 H.hl s).add ((hVa.hasDerivAt.sub (hasDerivAt_U1s H.h1 H.hl s)).const_mul θ)
    rw [iteratedDeriv_one, hd.deriv]
    exact abs_linear_comb hθ (by rw [abs_mul, abs_of_nonneg pExp_pos.le]; exact mul_le_mul_of_nonneg_left H.hU0 pExp_pos.le |>.trans H.hpUm_le_M1)
      H.hV1 le_rfl
  have hW_absk : ∀ (k : ℕ) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 →
      |iteratedDeriv k (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s|
        ≤ pExp ^ k * Um + |zU B k t s| := by
    intro k θ hθ
    have hUa : ContDiffAt ℝ k (U1s B t) s :=
      (U1s_contDiff H.h1 H.hl).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
    have hVa : ContDiffAt ℝ k (SA.D1.Vsl B t) s :=
      (H.hV.contDiffAt (H.hI.mem_nhds H.hsI)).of_le (WithTop.coe_le_coe.2 le_top)
    have hd : ContDiffAt ℝ k (fun y => θ * (SA.D1.Vsl B t y - U1s B t y)) s :=
      contDiffAt_const.mul (hVa.sub hUa)
    rw [iteratedDeriv_fun_add hUa hd, iteratedDeriv_const_mul_field, iteratedDeriv_U1s H.h1 H.hl]
    exact abs_theta_add hθ (by rw [abs_mul, abs_of_nonneg (pow_nonneg pExp_pos.le _)]; exact mul_le_mul_of_nonneg_left H.hU0 (pow_nonneg pExp_pos.le _))
      le_rfl
  have hint_bnd : ∀ (q : ℕ) (C : ℝ), (∀ θ ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv q (fun x => F1 (U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))) s| ≤ C) →
      ContinuousOn (fun θ => iteratedDeriv q (fun x => F1 (U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))) s) (Icc 0 1) →
      |iteratedDeriv q (fun x => dqF (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ C := by
    intro q C hC hcont
    have efun : (fun x => dqF (U1s B t x) (SA.D1.Vsl B t x)) =
        fun x => ∫ θ in (0 : ℝ)..1, F1 (U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) :=
      funext fun x => heq _ _
    rw [efun, iteratedDeriv_integral_01 H.hI hF1 hUc H.hV q H.hsI]
    calc |∫ θ in (0 : ℝ)..1, iteratedDeriv q (fun x => F1 (U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))) s|
        ≤ ∫ θ in (0 : ℝ)..1, |iteratedDeriv q (fun x => F1 (U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))) s| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _θ in (0 : ℝ)..1, C :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((continuous_abs.comp_continuousOn hcont).intervalIntegrable_of_Icc (by norm_num))
            intervalIntegrable_const hC
      _ = C := by simp
  have hcont_fn : ∀ (k : ℕ) {G0 : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ G0 (I ×ˢ (Set.univ : Set ℝ)) →
      ContinuousOn (fun θ => iteratedDeriv k (fun x => G0 (x, θ)) s) (Icc 0 1) := by
    intro k G0 hG0
    have hO : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := H.hI.prod isOpen_univ
    have hpair : ContinuousOn (fun θ : ℝ => ((s, θ) : ℝ × ℝ)) (Icc (0 : ℝ) 1) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hc := (contDiffOn_pT_iter hO k hG0).continuousOn.comp hpair
      (fun θ _ => ⟨H.hsI, trivial⟩)
    exact hc.congr fun θ _ => (pT_iter_eq_iteratedDeriv H.hI k hG0 H.hsI).symm
  have hG_base : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F1 (U1s B t p.1 + p.2 * (SA.D1.Vsl B t p.1 - U1s B t p.1)))
      (I ×ˢ (Set.univ : Set ℝ)) :=
    hF1.comp_contDiffOn ((hUc.comp contDiffOn_fst fun _ h => h.1).add
      (contDiffOn_snd.mul ((H.hV.comp contDiffOn_fst fun _ h => h.1).sub
        (hUc.comp contDiffOn_fst fun _ h => h.1))))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hint_bnd 0 (Fc 1) (fun θ hθ => ?_)
      (hcont_fn 0 (G0 := fun p : ℝ × ℝ => F1 (U1s B t p.1 + p.2 * (SA.D1.Vsl B t p.1 - U1s B t p.1))) hG_base)
    rw [iteratedDeriv_zero]
    have h0 : F1 (U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s)) =
        iteratedDeriv 1 F (U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s)) := by
      rw [← iteratedDeriv_zero (f := F1), hder 0]
    rw [h0]
    exact hFc 1 (by norm_num) _ (hW_abs0 θ hθ)
  · refine hint_bnd 1 (Fc 2 * M1) (fun θ hθ => ?_)
      (hcont_fn 1 (G0 := fun p : ℝ × ℝ => F1 (U1s B t p.1 + p.2 * (SA.D1.Vsl B t p.1 - U1s B t p.1))) hG_base)
    have hc := iteratedDeriv_comp_1 (F := F1) (g := fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))
      hF1 H.hI (hW θ) H.hsI
    rw [hc, hder 1, abs_mul]
    exact mul_le_mul (hFc 2 (by norm_num) _ (hW_abs0 θ hθ)) (hW_abs1 θ hθ) (abs_nonneg _) (fb_nn 2 (by norm_num))
  · refine hint_bnd 2 (Fc 3 * M1 ^ 2 + Fc 2 * (pExp ^ 2 * Um + |zU B 2 t s|)) (fun θ hθ => ?_)
      (hcont_fn 2 (G0 := fun p : ℝ × ℝ => F1 (U1s B t p.1 + p.2 * (SA.D1.Vsl B t p.1 - U1s B t p.1))) hG_base)
    have hc := iteratedDeriv_comp_2 (F := F1) (g := fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))
      hF1 H.hI (hW θ) H.hsI
    rw [hc, hder 2, hder 1]
    have ha := mul_le_mul (hFc 3 (by norm_num) _ (hW_abs0 θ hθ))
      (pow_le_pow_left₀ (abs_nonneg _) (hW_abs1 θ hθ) 2) (sq_nonneg _) (fb_nn 3 (by norm_num))
    have hb := mul_le_mul (hFc 2 (by norm_num) _ (hW_abs0 θ hθ)) (hW_absk 2 θ hθ) (abs_nonneg _) (fb_nn 2 (by norm_num))
    rw [← abs_mul] at hb
    have ha' : |iteratedDeriv (2 + 1) F (U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s)) *
        iteratedDeriv 1 (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s ^ 2| ≤ Fc 3 * M1 ^ 2 := by
      rw [abs_mul, abs_pow]; exact ha
    exact (abs_add_le _ _).trans (add_le_add ha' hb)
  · refine hint_bnd 3 (Fc 4 * M1 ^ 3 + 3 * Fc 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
        + Fc 2 * (pExp ^ 3 * Um + |zU B 3 t s|)) (fun θ hθ => ?_)
      (hcont_fn 3 (G0 := fun p : ℝ × ℝ => F1 (U1s B t p.1 + p.2 * (SA.D1.Vsl B t p.1 - U1s B t p.1))) hG_base)
    have hc := iteratedDeriv_comp_3 (F := F1) (g := fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x))
      hF1 H.hI (hW θ) H.hsI
    rw [hc, hder 3, hder 2, hder 1]
    have ha : |iteratedDeriv (3 + 1) F (U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s)) * iteratedDeriv 1 (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s ^ 3| ≤ Fc 4 * M1 ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hFc 4 (by norm_num) _ (hW_abs0 θ hθ))
        (pow_le_pow_left₀ (abs_nonneg _) (hW_abs1 θ hθ) 3) (pow_nonneg (abs_nonneg _) 3) (fb_nn 4 (by norm_num))
    have hb : |3 * iteratedDeriv (2 + 1) F (U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s)) * iteratedDeriv 1 (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s * iteratedDeriv 2 (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s|
        ≤ 3 * Fc 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|) := by
      rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (hFc 3 (by norm_num) _ (hW_abs0 θ hθ)) (by norm_num))
          (hW_abs1 θ hθ) (abs_nonneg _) (mul_nonneg (by norm_num) (fb_nn 3 (by norm_num))))
        (hW_absk 2 θ hθ) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (fb_nn 3 (by norm_num))) H.hM1)
    have hc' : |iteratedDeriv (1 + 1) F (U1s B t s + θ * (SA.D1.Vsl B t s - U1s B t s)) * iteratedDeriv 3 (fun x => U1s B t x + θ * (SA.D1.Vsl B t x - U1s B t x)) s| ≤ Fc 2 * (pExp ^ 3 * Um + |zU B 3 t s|) := by
      rw [abs_mul]
      exact mul_le_mul (hFc 2 (by norm_num) _ (hW_abs0 θ hθ)) (hW_absk 3 θ hθ) (abs_nonneg _) (fb_nn 2 (by norm_num))
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc')

theorem abs_dqA_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    (|iteratedDeriv 0 (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ Fa 1)
    ∧ (|iteratedDeriv 1 (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ Fa 2 * M1)
    ∧ (|iteratedDeriv 2 (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) s|
        ≤ Fa 3 * M1 ^ 2 + Fa 2 * (pExp ^ 2 * Um + |zU B 2 t s|))
    ∧ (|iteratedDeriv 3 (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) s|
        ≤ Fa 4 * M1 ^ 3 + 3 * Fa 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
          + Fa 2 * (pExp ^ 3 * Um + |zU B 3 t s|)) :=
  abs_iteratedDeriv_dqF_le H SA.D1.contDiff_coefA contDiff_coefA1 iteratedDeriv_coefA1 dqA_eq_integral
    (fun k hk x hx => H.hFa k hk x hx)

theorem abs_dqB_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    (|iteratedDeriv 0 (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ Fb 1)
    ∧ (|iteratedDeriv 1 (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) s| ≤ Fb 2 * M1)
    ∧ (|iteratedDeriv 2 (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) s|
        ≤ Fb 3 * M1 ^ 2 + Fb 2 * (pExp ^ 2 * Um + |zU B 2 t s|))
    ∧ (|iteratedDeriv 3 (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) s|
        ≤ Fb 4 * M1 ^ 3 + 3 * Fb 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
          + Fb 2 * (pExp ^ 3 * Um + |zU B 3 t s|)) :=
  abs_iteratedDeriv_dqF_le H SA.D1.contDiff_coefB contDiff_coefB1 iteratedDeriv_coefB1 dqB_eq_integral
    (fun k hk x hx => H.hFb k hk x hx)

/-! #### `aJ B t 1 r s` (`A1U`) bounds, `r = 0..3` -/

private theorem abs_bV_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    (|iteratedDeriv 0 (fun x => coefB (SA.D1.Vsl B t x)) s| ≤ Fb 0)
    ∧ (|iteratedDeriv 1 (fun x => coefB (SA.D1.Vsl B t x)) s| ≤ Fb 1 * M1)
    ∧ (|iteratedDeriv 2 (fun x => coefB (SA.D1.Vsl B t x)) s| ≤ Fb 2 * M1 ^ 2 + Fb 1 * (pExp ^ 2 * Um + |zU B 2 t s|))
    ∧ (|iteratedDeriv 3 (fun x => coefB (SA.D1.Vsl B t x)) s|
        ≤ Fb 3 * M1 ^ 3 + 3 * Fb 2 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
          + Fb 1 * (pExp ^ 3 * Um + |zU B 3 t s|)) := by
  have f0 := Fb_nn H (k := 0) (by norm_num); have f1 := Fb_nn H (k := 1) (by norm_num)
  have f2 := Fb_nn H (k := 2) (by norm_num); have f3 := Fb_nn H (k := 3) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_zero]; exact kFb_V_le H (k := 0) (by norm_num)
  · rw [iteratedDeriv_comp_1 SA.D1.contDiff_coefB H.hI H.hV H.hsI, abs_mul]
    exact mul_le_mul (kFb_V_le H (k := 1) (by norm_num)) (V1_abs_eq H) (abs_nonneg _) f1
  · rw [iteratedDeriv_comp_2 SA.D1.contDiff_coefB H.hI H.hV H.hsI]
    have h1 : |iteratedDeriv 2 coefB (SA.D1.Vsl B t s) * iteratedDeriv 1 (SA.D1.Vsl B t) s ^ 2| ≤ Fb 2 * M1 ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (kFb_V_le H (k := 2) (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (V1_abs_eq H) 2)
        (sq_nonneg _) f2
    have h2 : |iteratedDeriv 1 coefB (SA.D1.Vsl B t s) * iteratedDeriv 2 (SA.D1.Vsl B t) s|
        ≤ Fb 1 * (pExp ^ 2 * Um + |zU B 2 t s|) := by
      rw [abs_mul]; exact mul_le_mul (kFb_V_le H (k := 1) (by norm_num)) (Vk_abs_le H 2) (abs_nonneg _) f1
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · rw [iteratedDeriv_comp_3 SA.D1.contDiff_coefB H.hI H.hV H.hsI]
    have h1 : |iteratedDeriv 3 coefB (SA.D1.Vsl B t s) * iteratedDeriv 1 (SA.D1.Vsl B t) s ^ 3| ≤ Fb 3 * M1 ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (kFb_V_le H (k := 3) (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) (V1_abs_eq H) 3)
        (pow_nonneg (abs_nonneg _) 3) f3
    have h2 : |3 * iteratedDeriv 2 coefB (SA.D1.Vsl B t s) * iteratedDeriv 1 (SA.D1.Vsl B t) s
        * iteratedDeriv 2 (SA.D1.Vsl B t) s| ≤ 3 * Fb 2 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|) := by
      rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (kFb_V_le H (k := 2) (by norm_num)) (by norm_num))
          (V1_abs_eq H) (abs_nonneg _) (mul_nonneg (by norm_num) f2))
        (Vk_abs_le H 2) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) f2) H.hM1)
    have h3 : |iteratedDeriv 1 coefB (SA.D1.Vsl B t s) * iteratedDeriv 3 (SA.D1.Vsl B t) s|
        ≤ Fb 1 * (pExp ^ 3 * Um + |zU B 3 t s|) := by
      rw [abs_mul]; exact mul_le_mul (kFb_V_le H (k := 1) (by norm_num)) (Vk_abs_le H 3) (abs_nonneg _) f1
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

private theorem abs_Vsum_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    (|iteratedDeriv 0 (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x) s| ≤ M1 + pExp * Um)
    ∧ (∀ k ∈ Finset.Icc 1 3,
        |iteratedDeriv k (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x) s|
          ≤ 2 * pExp ^ (k + 1) * Um + |zU B (k + 1) t s|) := by
  have hUc : ContDiffAt ℝ ∞ (U1s B t) s := (U1s_contDiff H.h1 H.hl).contDiffAt (x := s)
  have hdVc : ContDiffAt ℝ ∞ (deriv (SA.D1.Vsl B t)) s := by
    rw [← iteratedDeriv_one]
    exact (PUE.contDiffOn_iteratedDeriv_open H.hI H.hV 1).contDiffAt (H.hI.mem_nhds H.hsI)
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_zero]
    exact (abs_add_le _ _).trans (add_le_add H.hV1
      (by rw [abs_mul, abs_of_nonneg pExp_pos.le]; exact mul_le_mul_of_nonneg_left H.hU0 pExp_pos.le))
  · intro k _
    have hVder : iteratedDeriv k (deriv (SA.D1.Vsl B t)) s = iteratedDeriv (k + 1) (SA.D1.Vsl B t) s := by
      rw [← iteratedDeriv_succ']
    have hUc_k : ContDiffAt ℝ k (U1s B t) s := hUc.of_le (WithTop.coe_le_coe.2 le_top)
    have hdVc_k : ContDiffAt ℝ k (deriv (SA.D1.Vsl B t)) s := hdVc.of_le (WithTop.coe_le_coe.2 le_top)
    rw [iteratedDeriv_fun_add hdVc_k (contDiffAt_const.mul hUc_k), iteratedDeriv_const_mul_field,
      hVder, V_sDer_eq H (k + 1), iteratedDeriv_U1s H.h1 H.hl]
    rw [show pExp ^ (k + 1) * U1s B t s + zU B (k + 1) t s + pExp * (pExp ^ k * U1s B t s)
        = (2 * pExp ^ (k + 1)) * U1s B t s + zU B (k + 1) t s by rw [pow_succ']; ring]
    have h2p : 0 ≤ 2 * pExp ^ (k + 1) := mul_nonneg (by norm_num) (pow_nonneg pExp_pos.le _)
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg h2p]; exact mul_le_mul_of_nonneg_left H.hU0 h2p)
      le_rfl)

private theorem aJ_1_bounds_aux (H : AJetBox B t s I M0 M1 Um Fa Fb) (r : ℕ) (_hr : r ≤ 3) :
    |aJ B t 1 r s| ≤ |aJ B t 2 r s| + ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) *
      |iteratedDeriv q (fun x => coefB (SA.D1.Vsl B t x)) s| *
      |iteratedDeriv (r - q) (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x) s| := by
  have hUc : ContDiffAt ℝ ∞ (U1s B t) s := (U1s_contDiff H.h1 H.hl).contDiffAt (x := s)
  have hVc : ContDiffAt ℝ ∞ (SA.D1.Vsl B t) s := H.hV.contDiffAt (H.hI.mem_nhds H.hsI)
  have hA2 : ContDiffAt ℝ ∞ (A2U B t) s := SA.D1.contDiff_coefA.contDiffAt.comp s hVc
  have hbV : ContDiffAt ℝ ∞ (fun x => coefB (SA.D1.Vsl B t x)) s := SA.D1.contDiff_coefB.contDiffAt.comp s hVc
  have hdVc : ContDiffAt ℝ ∞ (deriv (SA.D1.Vsl B t)) s := by
    rw [← iteratedDeriv_one]
    exact (PUE.contDiffOn_iteratedDeriv_open H.hI H.hV 1).contDiffAt (H.hI.mem_nhds H.hsI)
  have hVs : ContDiffAt ℝ ∞ (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x) s :=
    hdVc.add (contDiffAt_const.mul hUc)
  have eA1 : A1U B t = -A2U B t + (fun x => coefB (SA.D1.Vsl B t x)) *
      (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x) := by
    funext x; rfl
  change |iteratedDeriv r (A1U B t) s| ≤ _
  have hA2_r : ContDiffAt ℝ r (-A2U B t) s := (hA2.neg).of_le (WithTop.coe_le_coe.2 le_top)
  have hbV_r : ContDiffAt ℝ r (fun x => coefB (SA.D1.Vsl B t x)) s := hbV.of_le (WithTop.coe_le_coe.2 le_top)
  have hVs_r : ContDiffAt ℝ r (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x) s := hVs.of_le (WithTop.coe_le_coe.2 le_top)
  have hprod : ContDiffAt ℝ r ((fun x => coefB (SA.D1.Vsl B t x)) *
      (fun x => deriv (SA.D1.Vsl B t) x + pExp * U1s B t x)) s := hbV_r.mul hVs_r
  rw [eA1, iteratedDeriv_add hA2_r hprod, iteratedDeriv_neg, iteratedDeriv_mul hbV_r hVs_r]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]; rfl
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

theorem aJ_1_0_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 1 0 s| ≤ Fa 0 + Fb 0 * (M1 + pExp * Um) := by
  have hb := (abs_bV_le H).1; have hv := (abs_Vsum_le H).1
  rw [iteratedDeriv_zero] at hb hv
  have hb0 := Fb_nn H (k := 0) (by norm_num)
  have h1 : |aJ B t 2 0 s| ≤ Fa 0 := aJ_2_0_le H
  have h2 := mul_le_mul hb hv (abs_nonneg _) hb0
  have aux := aJ_1_bounds_aux H 0 (by norm_num)
  norm_num at aux
  linarith

theorem aJ_1_1_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 1 1 s| ≤ Fa 1 * M1 + Fb 1 * M1 * (M1 + pExp * Um)
      + Fb 0 * (2 * pExp ^ 2 * Um + |zU B 2 t s|) := by
  obtain ⟨b0, b1, -, -⟩ := abs_bV_le H
  obtain ⟨v0, vk⟩ := abs_Vsum_le H
  have v1 := vk 1 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  simp only [Nat.reduceAdd] at v1
  have aux := aJ_1_bounds_aux H 1 (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at aux
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self] at aux
  have hA := aJ_2_1_le H
  have ht0 := mul_le_mul b0 v1 (abs_nonneg _) (Fb_nn H (by norm_num))
  have ht1 := mul_le_mul b1 v0 (abs_nonneg _) (mul_nonneg (Fb_nn H (by norm_num)) H.hM1)
  linarith

theorem aJ_1_2_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 1 2 s| ≤ (Fa 2 * M1 ^ 2 + Fa 1 * (pExp ^ 2 * Um + |zU B 2 t s|))
      + (Fb 2 * M1 ^ 2 + Fb 1 * (pExp ^ 2 * Um + |zU B 2 t s|)) * (M1 + pExp * Um)
      + 2 * (Fb 1 * M1) * (2 * pExp ^ 2 * Um + |zU B 2 t s|)
      + Fb 0 * (2 * pExp ^ 3 * Um + |zU B 3 t s|) := by
  obtain ⟨b0, b1, b2, -⟩ := abs_bV_le H
  obtain ⟨v0, vk⟩ := abs_Vsum_le H
  have v1 := vk 1 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  have v2 := vk 2 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  simp only [Nat.reduceAdd] at v1 v2
  have aux := aJ_1_bounds_aux H 2 (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at aux
  norm_num at aux
  rw [iteratedDeriv_zero] at b0 v0
  rw [iteratedDeriv_one] at b1 v1
  have hA := aJ_2_2_le H
  have ht0 := mul_le_mul b0 v2 (abs_nonneg _) (Fb_nn H (by norm_num))
  have ht1 := mul_le_mul_of_nonneg_left
    (mul_le_mul b1 v1 (abs_nonneg _) (mul_nonneg (Fb_nn H (by norm_num)) H.hM1)) (by norm_num : (0 : ℝ) ≤ 2)
  have ht2 := mul_le_mul b2 v0 (abs_nonneg _) ((abs_nonneg _).trans b2)
  linarith

theorem aJ_1_3_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 1 3 s| ≤ (Fa 3 * M1 ^ 3 + 3 * Fa 2 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
        + Fa 1 * (pExp ^ 3 * Um + |zU B 3 t s|))
      + (Fb 3 * M1 ^ 3 + 3 * Fb 2 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
          + Fb 1 * (pExp ^ 3 * Um + |zU B 3 t s|)) * (M1 + pExp * Um)
      + 3 * (Fb 2 * M1 ^ 2 + Fb 1 * (pExp ^ 2 * Um + |zU B 2 t s|)) * (2 * pExp ^ 2 * Um + |zU B 2 t s|)
      + 3 * (Fb 1 * M1) * (2 * pExp ^ 3 * Um + |zU B 3 t s|)
      + Fb 0 * (2 * pExp ^ 4 * Um + |zU B 4 t s|) := by
  obtain ⟨b0, b1, b2, b3⟩ := abs_bV_le H
  obtain ⟨v0, vk⟩ := abs_Vsum_le H
  have v1 := vk 1 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  have v2 := vk 2 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  have v3 := vk 3 (Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩)
  simp only [Nat.reduceAdd] at v1 v2 v3
  have aux := aJ_1_bounds_aux H 3 (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at aux
  norm_num at aux
  rw [iteratedDeriv_zero] at b0 v0
  rw [iteratedDeriv_one] at b1 v1
  have hA := aJ_2_3_le H
  have ht0 := mul_le_mul b0 v3 (abs_nonneg _) (Fb_nn H (by norm_num))
  have ht1 := mul_le_mul_of_nonneg_left
    (mul_le_mul b1 v2 (abs_nonneg _) (mul_nonneg (Fb_nn H (by norm_num)) H.hM1)) (by norm_num : (0 : ℝ) ≤ 3)
  have ht2 := mul_le_mul_of_nonneg_left
    (mul_le_mul b2 v1 (abs_nonneg _) ((abs_nonneg _).trans b2)) (by norm_num : (0 : ℝ) ≤ 3)
  have ht3 := mul_le_mul b3 v0 (abs_nonneg _) ((abs_nonneg _).trans b3)
  linarith

/-! #### `aJ B t 0 r s` (`A0U`) bounds, `r = 0..3` -/

private theorem iteratedDeriv_U1s_sq (H : AJetBox B t s I M0 M1 Um Fa Fb) (n : ℕ) :
    iteratedDeriv n (fun x => (pExp * U1s B t x) ^ 2) s = (2 * pExp) ^ n * (pExp * U1s B t s) ^ 2 := by
  have e : (fun x => (pExp * U1s B t x) ^ 2) = fun x => (pExp * U1amp B t) ^ 2 * Real.exp ((2 * pExp) * x) := by
    funext x
    rw [U1s_eq H.h1 H.hl, mul_pow, mul_pow, show (Real.exp (pExp * x)) ^ 2 = Real.exp ((2 * pExp) * x) by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    ring
  have e0 := congrArg (fun f : ℝ → ℝ => iteratedDeriv n f s) e
  rw [e0, iteratedDeriv_const_mul_exp, U1s_eq H.h1 H.hl]
  have eexp : Real.exp (pExp * s) ^ 2 = Real.exp ((2 * pExp) * s) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  dsimp only
  rw [← eexp]
  ring

private theorem aJ_0_bounds_aux (H : AJetBox B t s I M0 M1 Um Fa Fb) (r : ℕ) :
    |aJ B t 0 r s| ≤
      ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) * (
        |iteratedDeriv q (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) s|
          * ((pExp ^ 2 - pExp) * pExp ^ (r - q) * Um)
        + |iteratedDeriv q (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) s|
          * ((2 * pExp) ^ (r - q) * pExp ^ 2 * Um ^ 2)) := by
  have hUc : ContDiffAt ℝ ∞ (U1s B t) s := (U1s_contDiff H.h1 H.hl).contDiffAt
  have hVc : ContDiffAt ℝ ∞ (SA.D1.Vsl B t) s := H.hV.contDiffAt (H.hI.mem_nhds H.hsI)
  have hdA : ContDiffAt ℝ r (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) s :=
    ((contDiff_dqA.of_le (by simp)).contDiffAt.comp s (hUc.prodMk hVc)).of_le (WithTop.coe_le_coe.2 le_top)
  have hdB : ContDiffAt ℝ r (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) s :=
    ((contDiff_dqB.of_le (by simp)).contDiffAt.comp s (hUc.prodMk hVc)).of_le (WithTop.coe_le_coe.2 le_top)
  have hUlin : ContDiffAt ℝ r (fun x => (pExp ^ 2 - pExp) * U1s B t x) s :=
    (contDiffAt_const.mul hUc).of_le (WithTop.coe_le_coe.2 le_top)
  have hUsq : ContDiffAt ℝ r (fun x => (pExp * U1s B t x) ^ 2) s :=
    ((contDiffAt_const.mul hUc).pow 2).of_le (WithTop.coe_le_coe.2 le_top)
  have eA0 : A0U B t = fun x => dqA (U1s B t x) (SA.D1.Vsl B t x) * ((pExp ^ 2 - pExp) * U1s B t x)
      + dqB (U1s B t x) (SA.D1.Vsl B t x) * (pExp * U1s B t x) ^ 2 := by
    funext x; simp only [A0U, SA.D1.Coef.A0pt]; ring
  change |iteratedDeriv r (A0U B t) s| ≤ _
  rw [eA0, iteratedDeriv_fun_add (hdA.mul hUlin) (hdB.mul hUsq)]
  rw [show (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x) * ((pExp ^ 2 - pExp) * U1s B t x)) =
      (fun x => dqA (U1s B t x) (SA.D1.Vsl B t x)) * (fun x => (pExp ^ 2 - pExp) * U1s B t x) from rfl,
    iteratedDeriv_mul hdA hUlin]
  rw [show (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x) * (pExp * U1s B t x) ^ 2) =
      (fun x => dqB (U1s B t x) (SA.D1.Vsl B t x)) * (fun x => (pExp * U1s B t x) ^ 2) from rfl,
    iteratedDeriv_mul hdB hUsq, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  have hL : |iteratedDeriv (r - q) (fun x => (pExp ^ 2 - pExp) * U1s B t x) s|
      ≤ (pExp ^ 2 - pExp) * pExp ^ (r - q) * Um := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_U1s H.h1 H.hl, ← mul_assoc, abs_mul,
      abs_of_nonneg (mul_nonneg pExp_sq_sub_pos.le (pow_nonneg pExp_pos.le _))]
    exact mul_le_mul_of_nonneg_left H.hU0 (mul_nonneg pExp_sq_sub_pos.le (pow_nonneg pExp_pos.le _))
  have hR : |iteratedDeriv (r - q) (fun x => (pExp * U1s B t x) ^ 2) s|
      ≤ (2 * pExp) ^ (r - q) * pExp ^ 2 * Um ^ 2 := by
    rw [iteratedDeriv_U1s_sq H (r - q), show (2 * pExp) ^ (r - q) * (pExp * U1s B t s) ^ 2
        = (2 * pExp) ^ (r - q) * pExp ^ 2 * U1s B t s ^ 2 by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity [pExp_pos]) _) (sq_nonneg _)), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) H.hU0 2)
      (mul_nonneg (pow_nonneg (by positivity [pExp_pos]) _) (sq_nonneg _))
  refine (abs_add_le _ _).trans (le_of_le_of_eq (add_le_add ?_ ?_) (mul_add _ _ _).symm)
  · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) (Nat.cast_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (abs_nonneg _)) (Nat.cast_nonneg _)

theorem aJ_0_0_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 0 0 s| ≤ Fa 1 * ((pExp ^ 2 - pExp) * Um) + Fb 1 * (pExp ^ 2 * Um ^ 2) := by
  have aux := aJ_0_bounds_aux H 0
  norm_num at aux
  have ha := (abs_dqA_le H).1; have hb := (abs_dqB_le H).1
  rw [iteratedDeriv_zero] at ha hb
  have cA : 0 ≤ (pExp ^ 2 - pExp) * Um := mul_nonneg pExp_sq_sub_pos.le H.hUm
  have cB : 0 ≤ pExp ^ 2 * Um ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right ha cA, mul_le_mul_of_nonneg_right hb cB]

theorem aJ_0_1_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 0 1 s| ≤
      (Fa 1 * ((pExp ^ 2 - pExp) * pExp * Um) + Fb 1 * (2 * pExp * pExp ^ 2 * Um ^ 2))
      + (Fa 2 * M1 * ((pExp ^ 2 - pExp) * Um) + Fb 2 * M1 * (pExp ^ 2 * Um ^ 2)) := by
  have aux := aJ_0_bounds_aux H 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at aux
  norm_num at aux
  obtain ⟨ha0, ha1, -, -⟩ := abs_dqA_le H
  obtain ⟨hb0, hb1, -, -⟩ := abs_dqB_le H
  rw [iteratedDeriv_zero] at ha0 hb0
  rw [iteratedDeriv_one] at ha1 hb1
  have u1 : 0 ≤ (pExp ^ 2 - pExp) * pExp * Um := mul_nonneg (mul_nonneg pExp_sq_sub_pos.le pExp_pos.le) H.hUm
  have u0 : 0 ≤ (pExp ^ 2 - pExp) * Um := mul_nonneg pExp_sq_sub_pos.le H.hUm
  have v1 : 0 ≤ 2 * pExp * pExp ^ 2 * Um ^ 2 := by positivity [pExp_pos]
  have v0 : 0 ≤ pExp ^ 2 * Um ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right ha0 u1, mul_le_mul_of_nonneg_right hb0 v1,
    mul_le_mul_of_nonneg_right ha1 u0, mul_le_mul_of_nonneg_right hb1 v0]

theorem aJ_0_2_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 0 2 s| ≤
      (Fa 1 * ((pExp ^ 2 - pExp) * pExp ^ 2 * Um) + Fb 1 * ((2 * pExp) ^ 2 * pExp ^ 2 * Um ^ 2))
      + 2 * (Fa 2 * M1 * ((pExp ^ 2 - pExp) * pExp * Um) + Fb 2 * M1 * (2 * pExp * pExp ^ 2 * Um ^ 2))
      + ((Fa 3 * M1 ^ 2 + Fa 2 * (pExp ^ 2 * Um + |zU B 2 t s|)) * ((pExp ^ 2 - pExp) * Um)
        + (Fb 3 * M1 ^ 2 + Fb 2 * (pExp ^ 2 * Um + |zU B 2 t s|)) * (pExp ^ 2 * Um ^ 2)) := by
  have aux := aJ_0_bounds_aux H 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at aux
  norm_num at aux
  obtain ⟨ha0, ha1, ha2, -⟩ := abs_dqA_le H
  obtain ⟨hb0, hb1, hb2, -⟩ := abs_dqB_le H
  rw [iteratedDeriv_zero] at ha0 hb0
  rw [iteratedDeriv_one] at ha1 hb1
  have cA2 : 0 ≤ (pExp ^ 2 - pExp) * pExp ^ 2 * Um := mul_nonneg (mul_nonneg pExp_sq_sub_pos.le (sq_nonneg _)) H.hUm
  have cA1 : 0 ≤ (pExp ^ 2 - pExp) * pExp * Um := mul_nonneg (mul_nonneg pExp_sq_sub_pos.le pExp_pos.le) H.hUm
  have cA0 : 0 ≤ (pExp ^ 2 - pExp) * Um := mul_nonneg pExp_sq_sub_pos.le H.hUm
  have cB2 : 0 ≤ (2 * pExp) ^ 2 * pExp ^ 2 * Um ^ 2 := by positivity [pExp_pos]
  have cB1 : 0 ≤ 2 * pExp * pExp ^ 2 * Um ^ 2 := by positivity [pExp_pos]
  have cB0 : 0 ≤ pExp ^ 2 * Um ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right ha0 cA2, mul_le_mul_of_nonneg_right hb0 cB2,
    mul_le_mul_of_nonneg_right ha1 cA1, mul_le_mul_of_nonneg_right hb1 cB1,
    mul_le_mul_of_nonneg_right ha2 cA0, mul_le_mul_of_nonneg_right hb2 cB0]

theorem aJ_0_3_le (H : AJetBox B t s I M0 M1 Um Fa Fb) :
    |aJ B t 0 3 s| ≤
      (Fa 1 * ((pExp ^ 2 - pExp) * pExp ^ 3 * Um) + Fb 1 * ((2 * pExp) ^ 3 * pExp ^ 2 * Um ^ 2))
      + 3 * (Fa 2 * M1 * ((pExp ^ 2 - pExp) * pExp ^ 2 * Um) + Fb 2 * M1 * ((2 * pExp) ^ 2 * pExp ^ 2 * Um ^ 2))
      + 3 * ((Fa 3 * M1 ^ 2 + Fa 2 * (pExp ^ 2 * Um + |zU B 2 t s|)) * ((pExp ^ 2 - pExp) * pExp * Um)
          + (Fb 3 * M1 ^ 2 + Fb 2 * (pExp ^ 2 * Um + |zU B 2 t s|)) * (2 * pExp * pExp ^ 2 * Um ^ 2))
      + ((Fa 4 * M1 ^ 3 + 3 * Fa 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
            + Fa 2 * (pExp ^ 3 * Um + |zU B 3 t s|)) * ((pExp ^ 2 - pExp) * Um)
          + (Fb 4 * M1 ^ 3 + 3 * Fb 3 * M1 * (pExp ^ 2 * Um + |zU B 2 t s|)
            + Fb 2 * (pExp ^ 3 * Um + |zU B 3 t s|)) * (pExp ^ 2 * Um ^ 2)) := by
  have aux := aJ_0_bounds_aux H 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at aux
  norm_num at aux
  obtain ⟨ha0, ha1, ha2, ha3⟩ := abs_dqA_le H
  obtain ⟨hb0, hb1, hb2, hb3⟩ := abs_dqB_le H
  rw [iteratedDeriv_zero] at ha0 hb0
  rw [iteratedDeriv_one] at ha1 hb1
  have cA3 : 0 ≤ (pExp ^ 2 - pExp) * pExp ^ 3 * Um := mul_nonneg (mul_nonneg pExp_sq_sub_pos.le (by positivity [pExp_pos])) H.hUm
  have cA2 : 0 ≤ (pExp ^ 2 - pExp) * pExp ^ 2 * Um := mul_nonneg (mul_nonneg pExp_sq_sub_pos.le (sq_nonneg _)) H.hUm
  have cA1 : 0 ≤ (pExp ^ 2 - pExp) * pExp * Um := mul_nonneg (mul_nonneg pExp_sq_sub_pos.le pExp_pos.le) H.hUm
  have cA0 : 0 ≤ (pExp ^ 2 - pExp) * Um := mul_nonneg pExp_sq_sub_pos.le H.hUm
  have cB3 : 0 ≤ (2 * pExp) ^ 3 * pExp ^ 2 * Um ^ 2 := by positivity [pExp_pos]
  have cB2 : 0 ≤ (2 * pExp) ^ 2 * pExp ^ 2 * Um ^ 2 := by positivity [pExp_pos]
  have cB1 : 0 ≤ 2 * pExp * pExp ^ 2 * Um ^ 2 := by positivity [pExp_pos]
  have cB0 : 0 ≤ pExp ^ 2 * Um ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_right ha0 cA3, mul_le_mul_of_nonneg_right hb0 cB3,
    mul_le_mul_of_nonneg_right ha1 cA2, mul_le_mul_of_nonneg_right hb1 cB2,
    mul_le_mul_of_nonneg_right ha2 cA1, mul_le_mul_of_nonneg_right hb2 cB1,
    mul_le_mul_of_nonneg_right ha3 cA0, mul_le_mul_of_nonneg_right hb3 cB0]

end AJetBounds

/-! ### Concrete `QHair` literal A-sup tables (`base` and `ramp`) -/

/-- The base-box `|a^{(k)}|` sups on `[-3/20, 3/20]` (`NumUHair`). -/
def FaBaseLit : ℕ → ℝ
  | 0 => QHair.Fa_0_base
  | 1 => QHair.Fa_1_base
  | 2 => QHair.Fa_2_base
  | 3 => QHair.Fa_3_base
  | _ => QHair.Fa_4_base

/-- The base-box `|b^{(k)}|` sups on `[-3/20, 3/20]` (`NumUHair`). -/
def FbBaseLit : ℕ → ℝ
  | 0 => QHair.Fb_0_base
  | 1 => QHair.Fb_1_base
  | 2 => QHair.Fb_2_base
  | 3 => QHair.Fb_3_base
  | _ => QHair.Fb_4_base

/-- The inner-ramp `|a^{(k)}|` sups on `[-11/100, 11/100]` (`NumUHair`). -/
def FaRampLit : ℕ → ℝ
  | 0 => QHair.Fa_0_ramp
  | 1 => QHair.Fa_1_ramp
  | 2 => QHair.Fa_2_ramp
  | 3 => QHair.Fa_3_ramp
  | _ => QHair.Fa_4_ramp

/-- The inner-ramp `|b^{(k)}|` sups on `[-11/100, 11/100]` (`NumUHair`). -/
def FbRampLit : ℕ → ℝ
  | 0 => QHair.Fb_0_ramp
  | 1 => QHair.Fb_1_ramp
  | 2 => QHair.Fb_2_ramp
  | 3 => QHair.Fb_3_ramp
  | _ => QHair.Fb_4_ramp

theorem baseAJetBox {B : BSData} {t s : ℝ} {I : Set ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hI : IsOpen I) (hsI : s ∈ I)
    (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I) (hQ : QLink QHair)
    (hV0 : |SA.D1.Vsl B t s| ≤ 3 / 20) (hV1 : |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100)
    (hU0 : |U1s B t s| ≤ 9 / 100) :
    AJetBox B t s I (3 / 20) (52 / 100) (9 / 100) FaBaseLit FbBaseLit where
  h1 := h1
  hl := hl
  hI := hI
  hsI := hsI
  hV := hV
  hM0 := by norm_num
  hM1 := by norm_num
  hUm := by norm_num
  hUm_le_M0 := by norm_num
  hpUm_le_M1 := by norm_num [pExp]
  hFa := by
    intro k hk x hx
    interval_cases k
    · exact hQ.Fa_0_base x hx
    · exact hQ.Fa_1_base x hx
    · exact hQ.Fa_2_base x hx
    · exact hQ.Fa_3_base x hx
    · exact hQ.Fa_4_base x hx
  hFb := by
    intro k hk x hx
    interval_cases k
    · exact hQ.Fb_0_base x hx
    · exact hQ.Fb_1_base x hx
    · exact hQ.Fb_2_base x hx
    · exact hQ.Fb_3_base x hx
    · exact hQ.Fb_4_base x hx
  hV0 := hV0
  hV1 := hV1
  hU0 := hU0

theorem rampAJetBox {B : BSData} {t s : ℝ} {I : Set ℝ}
    (h1 : 0 < B.lam1) (hl : 0 < B.lam t) (hI : IsOpen I) (hsI : s ∈ I)
    (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B t) I) (hQ : QLink QHair)
    (hV0 : |SA.D1.Vsl B t s| ≤ 11 / 100) (hV1 : |deriv (SA.D1.Vsl B t) s| ≤ 52 / 100)
    (hU0 : |U1s B t s| ≤ 1 / 80) :
    AJetBox B t s I (11 / 100) (52 / 100) (1 / 80) FaRampLit FbRampLit where
  h1 := h1
  hl := hl
  hI := hI
  hsI := hsI
  hV := hV
  hM0 := by norm_num
  hM1 := by norm_num
  hUm := by norm_num
  hUm_le_M0 := by norm_num
  hpUm_le_M1 := by norm_num [pExp]
  hFa := by
    intro k hk x hx
    interval_cases k
    · exact hQ.Fa_0_ramp x hx
    · exact hQ.Fa_1_ramp x hx
    · exact hQ.Fa_2_ramp x hx
    · exact hQ.Fa_3_ramp x hx
    · exact hQ.Fa_4_ramp x hx
  hFb := by
    intro k hk x hx
    interval_cases k
    · exact hQ.Fb_0_ramp x hx
    · exact hQ.Fb_1_ramp x hx
    · exact hQ.Fb_2_ramp x hx
    · exact hQ.Fb_3_ramp x hx
    · exact hQ.Fb_4_ramp x hx
  hV0 := hV0
  hV1 := hV1
  hU0 := hU0

/-! ### Axiom guards -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.dqB_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dqB_eq_integral
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.aJ_0_3_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aJ_0_3_le
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.baseAJetBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseAJetBox
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PU.rampAJetBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rampAJetBox

end CWFlow.Hairclip.Step3.LemmaU.PU
