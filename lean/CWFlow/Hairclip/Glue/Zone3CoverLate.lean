import CWFlow.Hairclip.Glue.Zone3Cover
import CWFlow.Hairclip.H6.EndFace

/-!
# Coverage of zone III at bootstrap times `σ > τ₁` (layer (2) of A7c, the paper route D5a)

**STATUS: COMPILED** (`lake build CWFlow.Hairclip.Glue.Zone3CoverLate`, LEAN_NUM_THREADS=1, 2026-12-07; proof-level
repairs only, no statement changed). See PROGRESS_LOG §39, §40.

`PROGRESS_LOG.md` §36–§38; `NOTE_ZONE3_SLOPE.md` §1 (D5a: zone-III points stay in member cylinders because the
graph function moves by at most `C₀√t` on `|x| ≤ 1`, Lemma O).

## The argument
Fix a zone-III point `y` at `σ`, physical radius `r = λ(σ) y ∈ [253, 700]λ₁`, `y₁ = r/λ₁`. Take the cone member
with centre `ϑ₁(300)` (`y₁ ≤ 430`) or the far member with centre `ϑ₁(490)` (`y₁ > 430`), and its B4 arc `J` on
`[t₁, t(σ)]`.
* **Base (`τ₁`).** `ϑ₁(y₁) ∈ J(t₁)` along the hand-off chart (`xi_chart_handOff`, as in `zone3Cover_τ₁`).
* **Path.** `Φ(τ) = ϑ(τ, r/λ(τ))` (fixed physical radius), `T(τ) = t(τ)`, `τ ∈ [τ₁, σ]`; `Φ` is continuous by
  U-1 (d) (`U1dVConcl.unique`: `ϑ = Θr` on the moving region, `Θr` jointly `C^∞`).
* **Open–closed (`mem_arc_of_preconnected'`).** It suffices that `|ξ_C| < XL` at the points of the path that are
  **already known** to lie on `J`. At such a point `z = γ(t(τ), Φ(τ))`:
  * `|η_C(z)| ≤ (d₀ + X/4) L` — Lemma O's `C₀` deviation bound on `|x| ≤ 1` (`LemmaO.C0_bound`, via
    `H6.arc_eta_le_of_C0`) plus B4's slope `¼` beyond; `d₀ = 0.00227` (cone), `0.00093` (far)
    (`H6.cone_C0_dev`, `H6.far_C0_dev`);
  * `z − z₀ = rayDir·((r − λ₁y_c) + i(…)) + (ξ(τ) − ξ₁)` from the ray charts (member G at `τ`, hand-off at `τ₁`);
  * axis angle `|tan φ| ≤ 0.182` (`axis_angle_τ₁`), so `cos φ ≥ 0.9838` and
    `cos φ |ξ_C| ≤ |r − λ₁ y_c| + |ξ(τ) − ξ₁| + 0.182 cos φ |η_C|` (`xi_le_of_ray`: the transverse coordinate of
    the ray chart is eliminated, only the radius `r` and `η_C` enter);
  * drift `|ξ(τ) − ξ₁| ≤ 10⁻⁵ λ₁` (F2 `|a|, |b| ≤ 10⁻⁶` + FrameLaw: `ξ ± 10⁻⁵λ` is antitone; `frame_bounds`).
  Numbers: cone `(130 + 10⁻⁵)/0.9838 + 0.182·37.6135 = 138.99 < 150`; far
  `(210 + 10⁻⁵)/0.9838 + 0.182·56.606 = 223.77 < 226`.
* **Time ratio.** Lemma O needs `(t(σ) − t₁)/L⁴ ≤ 1.6001·10⁻⁷` (cone), `6.134·10⁻⁹` (far). (F2) gives
  `(1 − 4·10⁻⁶)(t(σ) − t₁) ≤ λ₁⁴` (`frame_bounds`), which suffices; `H6.Horizon` is stated with the certified
  `ā ≤ 2.14·10⁻⁷` (not a bootstrap member), so `arc_eta_le_of_C0` is applied to the **same cylinder** described
  with unit `λ₁' = (1 + 10⁻⁵)λ₁` and `Lrel' = Lrel/(1 + 10⁻⁵)` (`coneFam'`, `farFam'`), for which the horizon holds
  with `ā = 0` (`eta_cone`, `eta_far`). Pure reparametrisation; the data `(X, M, K, s₀, m₂, n₃)` are unchanged.

Only the far centre `490` and the cone centre `300` are used; no fact about `θend` is needed.

## Premises (no `…Hyp` structure)
* `hγ : IsCDF I γ`, `hsym : SymAbout …`, `hN : Num.TipS S`, `htip : SigmaTipBox S` — standard global premises;
* `H : HandOffWith …` — the hand-off; `hid : HandOffId …` / `hP : toFP (P τ₁) = P₁` — hand-off identification;
* `hτm`, `hsol` — the `modulation_bc` solution clause;
* `σ`, `hσ`, `hστ`, `hBS : BS σ` — the premises of `reg_open_statement` (used: `MemReg` (ray charts) and `MemF2`
  on `[τ₁, σ]`, `MemB4` at `σ`).
-/

open Set Filter Topology Metric Real
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CWFlow.Hairclip.Glue

/-! ### Generic tools -/

section generic

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **Arc membership persists along a connected family, open–closed form.** As `mem_arc_of_preconnected`, but the
strict bound `|ξ_C| < XL` is required only at the points `p ∈ K` where `Φ p` is already known to lie on `J(T p)`.
Pure topology plus `MonoArc.left/right`. -/
theorem mem_arc_of_preconnected' {X : Type*} [TopologicalSpace X] {γ : ℝ × ℝ → ℂ} {C : Gauge.Cyl}
    {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : Gauge.GraphArc γ C ta tb um up) {K : Set X} (hK : IsPreconnected K)
    {T Φ : X → ℝ} (hT : ContinuousOn T K) (hTK : ∀ p ∈ K, T p ∈ Icc ta tb) (hΦ : ContinuousOn Φ K)
    (hlt : ∀ p ∈ K, Φ p ∈ Icc (um (T p)) (up (T p)) → |C.xi (γ (T p, Φ p))| < C.X * C.L)
    {p₀ p₁ : X} (hp₀ : p₀ ∈ K) (hp₁ : p₁ ∈ K) (h₀ : Φ p₀ ∈ Icc (um (T p₀)) (up (T p₀))) :
    Φ p₁ ∈ Icc (um (T p₁)) (up (T p₁)) := by
  have hXL : 0 < C.X * C.L := mul_pos C.X_pos C.L_pos
  have hm : ContinuousOn (fun p => um (T p)) K := hJ.cont_m.comp hT fun p hp => hTK p hp
  have hp : ContinuousOn (fun p => up (T p)) K := hJ.cont_p.comp hT fun p hp => hTK p hp
  set F : X → ℝ := fun p => min (Φ p - um (T p)) (up (T p) - Φ p) with hF
  have hFc : ContinuousOn F K :=
    continuous_min.comp_continuousOn ((hΦ.sub hm).prodMk (hp.sub hΦ))
  have hne : ∀ p ∈ K, F p ≠ 0 := by
    intro p hpK h0
    have h1 : 0 ≤ Φ p - um (T p) := by
      have := min_le_left (Φ p - um (T p)) (up (T p) - Φ p)
      by_contra hc; push Not at hc
      have h2 : F p ≤ Φ p - um (T p) := this
      have h3 : F p < 0 := lt_of_le_of_lt h2 hc
      rw [h0] at h3; exact lt_irrefl _ h3
    have h2 : 0 ≤ up (T p) - Φ p := by
      have := min_le_right (Φ p - um (T p)) (up (T p) - Φ p)
      by_contra hc; push Not at hc
      have h3 : F p < 0 := lt_of_le_of_lt this hc
      rw [h0] at h3; exact lt_irrefl _ h3
    have hmem : Φ p ∈ Icc (um (T p)) (up (T p)) := ⟨by linarith, by linarith⟩
    have hb := hlt p hpK hmem
    rcases min_choice (Φ p - um (T p)) (up (T p) - Φ p) with he | he
    · have e : Φ p = um (T p) := by
        have : Φ p - um (T p) = 0 := by rw [← he]; exact h0
        linarith
      have hl : C.xi (γ (T p, um (T p))) = -(C.X * C.L) := hJ.left (T p) (hTK p hpK)
      rw [e, hl, abs_neg, abs_of_pos hXL] at hb
      exact lt_irrefl _ hb
    · have e : Φ p = up (T p) := by
        have : up (T p) - Φ p = 0 := by rw [← he]; exact h0
        linarith
      have hr : C.xi (γ (T p, up (T p))) = C.X * C.L := hJ.right (T p) (hTK p hpK)
      rw [e, hr, abs_of_pos hXL] at hb
      exact lt_irrefl _ hb
  have hF0 : 0 ≤ F p₀ := le_min (sub_nonneg.2 h₀.1) (sub_nonneg.2 h₀.2)
  have hF1 : 0 ≤ F p₁ := by
    by_contra hneg
    obtain ⟨p, hpK, hp0⟩ := hK.intermediate_value hp₁ hp₀ hFc ⟨(not_le.1 hneg).le, hF0⟩
    exact hne p hpK hp0
  have a1 : 0 ≤ Φ p₁ - um (T p₁) := hF1.trans (min_le_left _ _)
  have a2 : 0 ≤ up (T p₁) - Φ p₁ := hF1.trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- **Axial coordinate of a point given in ray coordinates.** Let `q = e·conj(sD)` (`|D| = |e| = 1`, `s = ±1`)
with `0 < Re q`, `|Im q| ≤ κ Re q`, and `w = D(a + ib) + d`. Then, with `ξ + iη = w ē`,
`Re q · |ξ| ≤ |a| + |d| + κ Re q · |η|`: the transverse ray coordinate `b` drops out. -/
theorem xi_le_of_ray {D e : ℂ} (hD : ‖D‖ = 1) (he : ‖e‖ = 1) {s κ : ℝ} (hs : s = 1 ∨ s = -1)
    (hq0 : 0 < (e * conj ((s : ℂ) * D)).re)
    (hq : |(e * conj ((s : ℂ) * D)).im| ≤ κ * (e * conj ((s : ℂ) * D)).re)
    {w d : ℂ} {a b : ℝ} (hw : w = D * ((a : ℂ) + (b : ℂ) * Complex.I) + d) :
    (e * conj ((s : ℂ) * D)).re * |(w * conj e).re| ≤
      |a| + ‖d‖ + κ * (e * conj ((s : ℂ) * D)).re * |(w * conj e).im| := by
  set q := e * conj ((s : ℂ) * D) with hqdef
  set v := w * conj e with hvdef
  have he1 : e * conj e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; simp
  have hD1 : conj D * D = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD]; simp
  have hcs : conj ((s : ℂ) * D) = (s : ℂ) * conj D := by
    rw [map_mul, Complex.conj_ofReal]
  have hqv : q * v = (s : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) + (s : ℂ) * (conj D * d) := by
    rw [hqdef, hvdef, hcs, hw]
    linear_combination ((s : ℂ) * (conj D * D) * ((a : ℂ) + (b : ℂ) * Complex.I) + (s : ℂ) * conj D * d) * he1 +
      (s : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) * hD1
  have hre : q.re * v.re - q.im * v.im = s * a + s * (conj D * d).re := by
    have h := congrArg Complex.re hqv
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.mul_im] at h
    rw [h]; simp only [Complex.mul_re]; ring
  have hR : |(conj D * d).re| ≤ ‖d‖ := by
    have := Complex.abs_re_le_norm (conj D * d)
    rwa [norm_mul, Complex.norm_conj, hD, one_mul] at this
  have hsa : |s * a| = |a| := by rcases hs with rfl | rfl <;> simp
  have hsR : |s * (conj D * d).re| ≤ ‖d‖ := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact hR
    · rw [neg_one_mul, abs_neg]; exact hR
  have hqim : |q.im * v.im| ≤ κ * q.re * |v.im| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have h1 : q.re * v.re = s * a + s * (conj D * d).re + q.im * v.im := by linarith
  have h2 : |q.re * v.re| ≤ |a| + ‖d‖ + κ * q.re * |v.im| := by
    rw [h1]
    calc |s * a + s * (conj D * d).re + q.im * v.im|
        ≤ |s * a| + |s * (conj D * d).re| + |q.im * v.im| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |a| + ‖d‖ + κ * q.re * |v.im| := by rw [hsa]; linarith
  rwa [abs_mul, abs_of_pos hq0] at h2

/-- `cos φ ≥ 0.9838` for an axis with `|tan φ| ≤ 0.182` (`q` a unit complex number). -/
theorem re_ge_of_slope {D e : ℂ} (hD : ‖D‖ = 1) (he : ‖e‖ = 1) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hq0 : 0 < (e * conj ((s : ℂ) * D)).re)
    (hq : |(e * conj ((s : ℂ) * D)).im| ≤ 0.182 * (e * conj ((s : ℂ) * D)).re) :
    0.9838 ≤ (e * conj ((s : ℂ) * D)).re := by
  set q := e * conj ((s : ℂ) * D) with hqdef
  have hqn : ‖q‖ = 1 := by
    rw [hqdef, norm_mul, Complex.norm_conj, norm_mul, he, hD]
    rcases hs with rfl | rfl <;> simp
  have hsq : q.re * q.re + q.im * q.im = 1 := by
    have := Complex.normSq_eq_norm_sq q
    rw [hqn, Complex.normSq_apply] at this
    linarith
  have him : q.im * q.im ≤ (0.182 * q.re) * (0.182 * q.re) := by
    have h0 : 0 ≤ 0.182 * q.re := by positivity
    have := mul_le_mul hq hq (abs_nonneg _) h0
    rwa [← abs_mul, abs_mul_self] at this
  by_contra hlt
  push Not at hlt
  nlinarith

/-- A curve point in a frame: `γ(t, θ) = λ Γ_P(θ) + ξ`. -/
theorem gamma_eq_curve {γ : ℝ × ℝ → ℂ} (Q : FramePt) (hQ : Q.lam ≠ 0) (θ' : ℝ) :
    γ (Q.t, θ') = (Q.lam : ℂ) * Q.curve γ θ' + (Q.xi : ℂ) := by
  have hl : (Q.lam : ℂ) ≠ 0 := by exact_mod_cast hQ
  unfold FramePt.curve
  field_simp
  ring

end generic

/-! ### Frame bounds from FrameLaw and (F2) on `[τ₁, σ]` -/

section frame

open CWFlow.Curve CWFlow.Hairclip Step3

/-- **Time window, `λ ≤ λ₁`, drift of the origin and the horizon** on `[τ₁, σ]`, from FrameLaw, `λ > 0` and (F2)
`|a|, |b| ≤ 10⁻⁶` (bootstrap member `MemF2` on `[τ₁, σ]`):
* `t₁ ≤ t(τ) ≤ t(σ)`;
* `λ(τ) ≤ λ₁`;
* `|ξ(τ) − ξ(τ₁)| ≤ 10⁻⁵ λ₁` (`ξ ± 10⁻⁵ λ` antitone, since `|b| ≤ 10⁻⁶ ≤ 10⁻⁵(¼ − 10⁻⁶)`);
* `(1 − 4·10⁻⁶)(t(σ) − t₁) ≤ λ₁⁴` (`λ⁴ + (1 − 4·10⁻⁶) t` antitone). -/
theorem frame_bounds {B : BSData} {σ : ℝ} (hσ : B.τ₁ ≤ σ)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ)
    (hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ) :
    (∀ τ ∈ Icc B.τ₁ σ, B.t1 ≤ (B.P τ).t ∧ (B.P τ).t ≤ (B.P σ).t) ∧
    (∀ τ ∈ Icc B.τ₁ σ, B.lam τ ≤ B.lam1) ∧
    (∀ τ ∈ Icc B.τ₁ σ, |(B.P τ).xi - (B.P B.τ₁).xi| ≤ 1 / 100000 * B.lam1) ∧
    (1 - 4 / 1000000) * ((B.P σ).t - B.t1) ≤ B.lam1 ^ 4 := by
  have h1 : B.τ₁ ∈ Icc B.τ₁ σ := ⟨le_rfl, hσ⟩
  have h2 : σ ∈ Icc B.τ₁ σ := ⟨hσ, le_rfl⟩
  have hoc : (Icc B.τ₁ σ).OrdConnected := ordConnected_Icc
  have ha : ∀ τ ∈ Icc B.τ₁ σ, |B.a τ| ≤ 1 / 1000000 := fun τ hτ => by
    have := (hF2 τ hτ).1; norm_num at this ⊢; exact this
  have hb : ∀ τ ∈ Icc B.τ₁ σ, |B.b τ| ≤ 1 / 1000000 := fun τ hτ => by
    have := (hF2 τ hτ).2; norm_num at this ⊢; exact this
  -- `t` monotone
  have ht_mono : MonotoneOn (fun τ => (B.P τ).t) (Icc B.τ₁ σ) :=
    M1.monotoneOn_of_hasDerivWithinAt hoc (fun τ hτ => (hFL τ hτ).t_deriv.hasDerivWithinAt)
      (fun τ hτ => pow_nonneg (hlam τ hτ).le 4)
  -- `λ` antitone
  have hl_anti : AntitoneOn B.lam (Icc B.τ₁ σ) :=
    M1.antitoneOn_of_hasDerivWithinAt hoc (fun τ hτ => (hFL τ hτ).lam_deriv.hasDerivWithinAt)
      (fun τ hτ => by
        have h1 := (abs_le.1 (ha τ hτ)).2
        have h2 := hlam τ hτ
        nlinarith)
  -- drift
  have hG1 : AntitoneOn (fun τ => (B.P τ).xi + 1 / 100000 * B.lam τ) (Icc B.τ₁ σ) :=
    M1.antitoneOn_of_hasDerivWithinAt hoc
      (fun τ hτ => ((hFL τ hτ).xi_deriv.add ((hFL τ hτ).lam_deriv.const_mul (1 / 100000))).hasDerivWithinAt)
      (fun τ hτ => by
        have h1 := abs_le.1 (ha τ hτ)
        have h2 := abs_le.1 (hb τ hτ)
        have h3 := hlam τ hτ
        nlinarith)
  have hG2 : AntitoneOn (fun τ => -(B.P τ).xi + 1 / 100000 * B.lam τ) (Icc B.τ₁ σ) :=
    M1.antitoneOn_of_hasDerivWithinAt hoc
      (fun τ hτ => ((hFL τ hτ).xi_deriv.neg.add ((hFL τ hτ).lam_deriv.const_mul (1 / 100000))).hasDerivWithinAt)
      (fun τ hτ => by
        have h1 := abs_le.1 (ha τ hτ)
        have h2 := abs_le.1 (hb τ hτ)
        have h3 := hlam τ hτ
        nlinarith)
  -- horizon
  have hd : ∀ x ∈ Icc B.τ₁ σ, HasDerivWithinAt (fun τ => B.lam τ ^ 4 + (1 - 4 / 1000000) * (B.P τ).t)
      (4 * B.lam x ^ 3 * (-(1 / 4 - B.a x) * B.lam x) + (1 - 4 / 1000000) * B.lam x ^ 4)
      (Icc B.τ₁ σ) x := fun x hx =>
    (((hFL x hx).lam_deriv.hasDerivWithinAt.pow 4).add
      ((hFL x hx).t_deriv.hasDerivWithinAt.const_mul (1 - 4 / 1000000))).congr_deriv
      (by rw [show (4 : ℕ) - 1 = 3 from rfl]; push_cast; ring)
  have hH : AntitoneOn (fun τ => B.lam τ ^ 4 + (1 - 4 / 1000000) * (B.P τ).t) (Icc B.τ₁ σ) :=
    M1.antitoneOn_of_hasDerivWithinAt hoc hd fun x hx => by
      have ha_le : B.a x ≤ 1 / 1000000 := (le_abs_self _).trans (ha x hx)
      have hl4 : 0 < B.lam x ^ 4 := pow_pos (hlam x hx) 4
      have e : 4 * B.lam x ^ 3 * (-(1 / 4 - B.a x) * B.lam x) + (1 - 4 / 1000000) * B.lam x ^ 4 =
          4 * B.lam x ^ 4 * (B.a x - 1 / 1000000) := by ring
      rw [e]
      nlinarith
  refine ⟨fun τ hτ => ⟨ht_mono h1 hτ hτ.1, ht_mono hτ h2 hτ.2⟩, fun τ hτ => hl_anti h1 hτ hτ.1, ?_, ?_⟩
  · intro τ hτ
    have e1 := hG1 h1 hτ hτ.1
    have e2 := hG2 h1 hτ hτ.1
    have hl0 := hlam τ hτ
    simp only at e1 e2
    have hl1 : B.lam B.τ₁ = B.lam1 := rfl
    rw [hl1] at e1 e2
    rw [abs_le]; constructor <;> nlinarith
  · have e := hH h1 h2 hσ
    simp only at e
    have hl1 : B.lam B.τ₁ = B.lam1 := rfl
    have ht1 : (B.P B.τ₁).t = B.t1 := rfl
    rw [hl1, ht1] at e
    have : 0 ≤ B.lam σ ^ 4 := pow_nonneg (hlam σ h2).le 4
    linarith

end frame

/-! ### The arc height `η` from Lemma O's `C₀` bound, without the certified `ā` -/

section eta

open CWFlow.Curve CWFlow.Hairclip Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn)
open CWFlow.Hairclip.LemmaO (HypA)

/-- The cone family described with unit `λ₁' = (1 + 10⁻⁵) λ₁`: `Lrel' = 50/(1 + 10⁻⁵)`, all data unchanged. Only
a device to apply `H6.arc_eta_le_of_C0` (whose horizon premise is stated with `ā ≤ 2.14·10⁻⁷`) with `ā = 0`. -/
def coneFam' : OFamily := ⟨5000000 / 100001, 3, 12 / 100, 18 / 100, 8 / 100, 3 / 100, 4 / 1000⟩

/-- The far family with unit `(1 + 10⁻⁵) λ₁`; see `coneFam'`. -/
def farFam' : OFamily := ⟨11300000 / 100001, 2, 15 / 100, 3 / 10, 8 / 100, 4 / 100, 4 / 1000⟩

/-- `t − t₁ ≤ λ₁⁴/(1 − 4·10⁻⁶)` implies `t − t₁ ≤ ((1 + 10⁻⁵) λ₁)⁴`. -/
theorem horizon_shift {lam1 t₁ t : ℝ} (hl : 0 < lam1) (h : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4) :
    Horizon (lam1 * (100001 / 100000)) 0 t₁ t := by
  refine ⟨by positivity, le_rfl, by norm_num, ?_⟩
  rw [mul_zero, sub_zero, div_one, mul_pow]
  have h4 : 0 < lam1 ^ 4 := pow_pos hl 4
  rcases le_or_gt (t - t₁) 0 with h0 | h0
  · nlinarith
  · nlinarith

/-- **Arc height in a cone member** on `[t₁, t]` (Lemma O `C₀` on `|x| ≤ 1`, B4 slope `¼` beyond):
`|η_C| ≤ (0.00227 + 3/4)·50λ₁ = 37.6135 λ₁`. Premises: flow (`hγ`, `hsub`), the time bound from (F2), the member
data (H5) (`hArc`, `hD`) and B4 (`hJ`, `hθ`, `hA`). -/
theorem eta_cone {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t θc ac bc : ℝ} {um up : ℝ → ℝ} {c : Cyl}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (hc : IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam.Lrel * lam1) coneFam.X c)
    (hArc : ArcAt γ c t₁ θc ac bc) (hD : OData coneFam γ c t₁ ac bc)
    (hJ : GraphArc γ c t₁ t um up) (hθ : θc ∈ Icc (um t₁) (up t₁))
    (hA : HypA c.X ((t - t₁) / c.L ^ 4) coneFam.K coneFam.K (graphFn γ c t₁ um up)) :
    ∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (um s) (up s), |c.eta (γ (s, u))| ≤ 37.6135 * lam1 := by
  have hc' : IsMemberCyl (fun θ => γ (t₁, θ)) θc (coneFam'.Lrel * (lam1 * (100001 / 100000))) coneFam'.X c :=
    ⟨hc.1, hc.2.1, by
      rw [hc.2.2.1]; show (50 : ℝ) * lam1 = 5000000 / 100001 * (lam1 * (100001 / 100000)); ring, hc.2.2.2⟩
  have hD' : OData coneFam' γ c t₁ ac bc := ⟨hD.hI, hD.slope, hD.curv, hD.l2⟩
  have hX : c.X = 3 := hc.2.2.2
  have hL : c.L = 50 * lam1 := by rw [hc.2.2.1]; norm_num [coneFam]
  have key := arc_eta_le_of_C0 (Fc := coneFam') (P := LemmaO.coneP) (abar := 0) (ρ := 1.6001e-7)
    (d0c := 0.00227) hγ hsub htt (horizon_shift hl htime) hc' hArc hD' hJ hθ hA
    (by norm_num [coneFam']) LemmaO.cone_adm (by norm_num [coneFam', LemmaO.coneP])
    (by norm_num [coneFam', LemmaO.coneP]) rfl (by norm_num [coneFam', LemmaO.coneP])
    (by unfold timeRatio coneFam'; norm_num) cone_C0_dev (by norm_num) (by norm_num [coneFam'])
    (by rw [hX]; norm_num) (by rw [hX]; norm_num)
  intro s hs u hu
  have := key s hs u hu
  rw [hX, hL] at this
  linarith

/-- **Arc height in a far member** on `[t₁, t]`: `|η_C| ≤ (0.00093 + 2/4)·113λ₁ ≤ 56.606 λ₁`. -/
theorem eta_far {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 t θc ac bc : ℝ} {um up : ℝ → ℝ} {c : Cyl}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hl : 0 < lam1)
    (htime : (1 - 4 / 1000000) * (t - t₁) ≤ lam1 ^ 4)
    (hc : IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam.Lrel * lam1) farFam.X c)
    (hArc : ArcAt γ c t₁ θc ac bc) (hD : OData farFam γ c t₁ ac bc)
    (hJ : GraphArc γ c t₁ t um up) (hθ : θc ∈ Icc (um t₁) (up t₁))
    (hA : HypA c.X ((t - t₁) / c.L ^ 4) farFam.K farFam.K (graphFn γ c t₁ um up)) :
    ∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (um s) (up s), |c.eta (γ (s, u))| ≤ 56.606 * lam1 := by
  have hc' : IsMemberCyl (fun θ => γ (t₁, θ)) θc (farFam'.Lrel * (lam1 * (100001 / 100000))) farFam'.X c :=
    ⟨hc.1, hc.2.1, by
      rw [hc.2.2.1]; show (113 : ℝ) * lam1 = 11300000 / 100001 * (lam1 * (100001 / 100000)); ring, hc.2.2.2⟩
  have hD' : OData farFam' γ c t₁ ac bc := ⟨hD.hI, hD.slope, hD.curv, hD.l2⟩
  have hX : c.X = 2 := hc.2.2.2
  have hL : c.L = 113 * lam1 := by rw [hc.2.2.1]; norm_num [farFam]
  have key := arc_eta_le_of_C0 (Fc := farFam') (P := LemmaO.farP) (abar := 0) (ρ := 6.134e-9)
    (d0c := 0.00093) hγ hsub htt (horizon_shift hl htime) hc' hArc hD' hJ hθ hA
    (by norm_num [farFam']) LemmaO.far_adm (by norm_num [farFam', LemmaO.farP])
    (by norm_num [farFam', LemmaO.farP]) rfl (by norm_num [farFam', LemmaO.farP])
    (by unfold timeRatio farFam'; norm_num) far_C0_dev (by norm_num) (by norm_num [farFam'])
    (by rw [hX]; norm_num) (by rw [hX]; norm_num)
  intro s hs u hu
  have := key s hs u hu
  rw [hX, hL] at this
  nlinarith

end eta

/-! ### The core: one member, one zone-III radius -/

section core

open CWFlow.Curve CWFlow.Hairclip Step3 U1P

/-- **Core of layer (2) for `σ ≥ τ₁`.** For a member cylinder `C` (centre `ϑ₁(y_c)`, family `Fm`) with a graph
arc `J` on `[t₁, t(σ)]` through the centre whose height is `≤ E λ₁` (from `eta_cone`/`eta_far`), and a radius
`r = λ₁ y₁`, `y₁ ∈ [253, 700]`, satisfying the two fixed-number conditions `hbase` (hand-off chart at `τ₁`) and
`hnum` (path): the ray-chart parameter at radius `r` at time `σ` lies on `J(t(σ))`.
Premises: `hγ`, `ht` — flow; `hid`, `H` — hand-off identification and hand-off; `hFL`, `hlam` — FrameLaw and
`λ > 0` on `[τ₁, σ]` (modulation path); `hBS` — `BS σ` (used: `MemReg`, `MemF2` on `[τ₁, σ]`); `hϑc` — joint
continuity of `ϑ` on the moving region (U-1 (d), `contOn_ϑ_bsOfMod`). -/
theorem cover_core {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ σ yG0 B.Ymax))
    {Fm : OFamily} {yc E y₁ : ℝ} (hyc : yc ∈ Icc yG0 700) (hy₁ : y₁ ∈ Icc 253 700)
    {C : Gauge.Cyl} (hC : IsMemberCyl (fun θ' => γ (B.t1, θ')) (B.ϑ₁ yc) (Fm.Lrel * B.lam1) Fm.X C)
    {um up : ℝ → ℝ} (hJ : Gauge.GraphArc γ C B.t1 (B.P σ).t um up)
    (hθ : B.ϑ₁ yc ∈ Icc (um B.t1) (up B.t1))
    (heta : ∀ s ∈ Icc B.t1 (B.P σ).t, ∀ v ∈ Icc (um s) (up s), |C.eta (γ (s, v))| ≤ E * B.lam1)
    (hbase : ∀ y' ∈ uIcc yc y₁, (1 + 0.182 * 0.182) * |y' - yc| < Fm.X * Fm.Lrel)
    (hnum : (|y₁ - yc| + 1 / 100000) / 0.9838 + 0.182 * E < Fm.X * Fm.Lrel) :
    B.ϑ (σ, B.lam1 * y₁ / B.lam σ) ∈ Icc (um (B.P σ).t) (up (B.P σ).t) := by
  have hσI : σ ∈ Icc B.τ₁ σ := ⟨hστ, le_rfl⟩
  have h1I : B.τ₁ ∈ Icc B.τ₁ σ := ⟨le_rfl, hστ⟩
  have hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ := fun τ hτ => (hBS τ hτ).2.1.2.1
  obtain ⟨htm, hlle, hdrift, -⟩ := frame_bounds hστ hFL hlam hF2
  have hl1 : B.lam1 = P₁.lam := hid.lam1_eq
  have hl : 0 < B.lam1 := hl1 ▸ H.lam_pos
  have et : B.t1 = P₁.t := hid.t1_eq
  have hP1 : B.P B.τ₁ = P₁ := hid.1
  have hϑτ : ∀ y, B.ϑ (B.τ₁, y) = ϑ y := hid.2.2.2.2.1
  have hϑ1 : B.ϑ₁ = ϑ := hid.2.2.2.2.2.1
  have htt : B.t1 ≤ (B.P σ).t := (htm σ hσI).1
  have hXL : C.X * C.L = Fm.X * Fm.Lrel * B.lam1 := by rw [hC.2.2.2, hC.2.2.1]; ring
  -- Step A: the base point at `τ₁`, along the hand-off chart
  have hy₁' : y₁ ∈ Icc yG0 700 := ⟨by unfold yG0; linarith [hy₁.1], hy₁.2⟩
  have hC' : IsMemberCyl (fun θ' => γ (P₁.t, θ')) (ϑ yc) (Fm.Lrel * B.lam1) Fm.X C := by
    rw [← et, ← hϑ1]; exact hC
  have hX := xi_chart_handOff hγ ht H hyc hC'
  have hθ' : ϑ yc ∈ Icc (um B.t1) (up B.t1) := by rw [← hϑ1]; exact hθ
  have hbase0 : ϑ y₁ ∈ Icc (um B.t1) (up B.t1) := by
    refine mem_arc_of_chart hJ ⟨le_rfl, htt⟩ (φ := ϑ) (s₀ := yc) (s₁ := y₁) ?_ ?_ hθ'
    · exact H.charts.ray.ϑ_contDiffOn.continuousOn.mono (uIcc_subset_Icc hyc hy₁')
    · intro s hs
      have hs' := uIcc_subset_Icc hyc hy₁' hs
      have h1 := hX s hs'
      rw [← et] at h1
      rw [hXL]
      calc |C.xi (γ (B.t1, ϑ s))| ≤ P₁.lam * ((1 + 0.182 * 0.182) * |s - yc|) := h1
        _ < P₁.lam * (Fm.X * Fm.Lrel) := mul_lt_mul_of_pos_left (hbase s hs) (hl1 ▸ hl)
        _ = Fm.X * Fm.Lrel * B.lam1 := by rw [hl1]; ring
  -- Step B: the path at fixed physical radius `λ₁ y₁`
  have hlc : ContinuousOn B.lam (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).lam_deriv.continuousAt.continuousWithinAt
  have hTc : ContinuousOn (fun τ => (B.P τ).t) (Icc B.τ₁ σ) := fun τ hτ =>
    (hFL τ hτ).t_deriv.continuousAt.continuousWithinAt
  have hreg : ∀ τ ∈ Icc B.τ₁ σ, (τ, B.lam1 * y₁ / B.lam τ) ∈ regionV B.τ₁ σ yG0 B.Ymax := by
    intro τ hτ
    have hlτ := hlam τ hτ
    have hle := hlle τ hτ
    refine ⟨hτ, ?_, ?_⟩
    · show yG0 ≤ B.lam1 * y₁ / B.lam τ
      rw [le_div_iff₀ hlτ]; unfold yG0; nlinarith [hy₁.1]
    · show B.lam1 * y₁ / B.lam τ ≤ 700 * B.lam1 / B.lam τ
      exact div_le_div_of_nonneg_right (by nlinarith [hy₁.2]) hlτ.le
  have hΦc : ContinuousOn (fun τ => B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) (Icc B.τ₁ σ) :=
    hϑc.comp (continuousOn_id.prodMk (continuousOn_const.div hlc fun τ hτ => (hlam τ hτ).ne')) hreg
  have hb0 : B.ϑ (B.τ₁, B.lam1 * y₁ / B.lam B.τ₁) ∈ Icc (um (B.P B.τ₁).t) (up (B.P B.τ₁).t) := by
    have e : B.lam1 * y₁ / B.lam B.τ₁ = y₁ := by
      show B.lam1 * y₁ / B.lam1 = y₁
      field_simp
    rw [e, hϑτ]; exact hbase0
  -- the hand-off centre point
  have hz0 : C.z0 = (P₁.lam : ℂ) * S.rayPt yc (h yc) + (P₁.xi : ℂ) := by
    rw [hC.1]
    show γ (B.t1, B.ϑ₁ yc) = _
    rw [et, hϑ1, gamma_eq_curve (γ := γ) P₁ H.lam_pos.ne', H.charts.ray.graph yc hyc]
  refine mem_arc_of_preconnected' hJ isPreconnected_Icc hTc htm hΦc ?_ h1I hσI hb0
  intro τ hτ hmem
  have hlτ := hlam τ hτ
  have hyτ : B.lam1 * y₁ / B.lam τ ∈ Icc yG0 (B.Ymax τ) := (hreg τ hτ).2
  have hray := (hBS τ hτ).1.2.1.ray.graph _ hyτ
  have hz : γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) =
      ((B.P τ).lam : ℂ) * S.rayPt (B.lam1 * y₁ / B.lam τ) (B.h (τ, B.lam1 * y₁ / B.lam τ)) +
        ((B.P τ).xi : ℂ) := by
    rw [gamma_eq_curve (γ := γ) (B.P τ) hlτ.ne']
    exact congrArg (fun z => ((B.P τ).lam : ℂ) * z + ((B.P τ).xi : ℂ)) hray
  have ha : (B.P τ).lam * (B.lam1 * y₁ / B.lam τ) - P₁.lam * yc = B.lam1 * (y₁ - yc) := by
    have : (B.P τ).lam = B.lam τ := rfl
    rw [this, ← hl1]; field_simp
  have hw : γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) - C.z0 =
      S.rayDir * (((B.lam1 * (y₁ - yc) : ℝ) : ℂ) +
        (((B.P τ).lam * B.h (τ, B.lam1 * y₁ / B.lam τ) - P₁.lam * h yc : ℝ) : ℂ) * Complex.I) +
      (((B.P τ).xi - P₁.xi : ℝ) : ℂ) := by
    rw [hz, hz0, ← ha]
    unfold Shrinker.rayPt
    push_cast
    ring
  obtain ⟨s, hs, hq0, hq⟩ := axis_angle_τ₁ hγ ht hP1 hϑ1 H hyc hC
  have hgeo := xi_le_of_ray S.norm_rayDir C.norm_e hs hq0 hq hw
  have hcge := re_ge_of_slope S.norm_rayDir C.norm_e hs hq0 hq
  set c := (C.e * conj ((s : ℂ) * S.rayDir)).re with hcdef
  -- the three inputs
  have hxi : C.xi (γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ))) =
      ((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) - C.z0) * conj C.e).re := rfl
  have heta' : |((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) - C.z0) * conj C.e).im| ≤ E * B.lam1 :=
    heta _ (htm τ hτ) _ hmem
  have hd : ‖((((B.P τ).xi - P₁.xi : ℝ)) : ℂ)‖ ≤ 1 / 100000 * B.lam1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← hP1]; exact hdrift τ hτ
  have ha' : |B.lam1 * (y₁ - yc)| = B.lam1 * |y₁ - yc| := by rw [abs_mul, abs_of_pos hl]
  rw [ha'] at hgeo
  rw [hxi, hXL]
  set Xi := |((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) - C.z0) * conj C.e).re|
  set Et := |((γ ((B.P τ).t, B.ϑ (τ, B.lam1 * y₁ / B.lam τ)) - C.z0) * conj C.e).im|
  set A0 := |y₁ - yc| + 1 / 100000 with hA0
  set G := Fm.X * Fm.Lrel
  have hc0 : 0 < c := hq0
  have hA0n : 0 ≤ A0 := by positivity
  have hM : A0 < 0.9838 * (G - 0.182 * E) := by
    have := hnum
    rw [div_add' _ _ _ (by norm_num : (0.9838 : ℝ) ≠ 0), div_lt_iff₀ (by norm_num)] at this
    linarith
  have hMpos : 0 < G - 0.182 * E := by nlinarith
  have h1 : c * Xi ≤ B.lam1 * A0 + 0.182 * c * (E * B.lam1) := by
    have e1 : 0.182 * c * Et ≤ 0.182 * c * (E * B.lam1) :=
      mul_le_mul_of_nonneg_left heta' (by positivity)
    rw [hA0]; nlinarith
  by_contra hge
  push Not at hge
  have h2 : c * (G * B.lam1) ≤ B.lam1 * A0 + 0.182 * c * (E * B.lam1) :=
    le_trans (mul_le_mul_of_nonneg_left hge hc0.le) h1
  have h3 : B.lam1 * (c * (G - 0.182 * E)) ≤ B.lam1 * A0 := by
    have e : c * (G * B.lam1) - 0.182 * c * (E * B.lam1) = B.lam1 * (c * (G - 0.182 * E)) := by ring
    linarith
  have h4 : c * (G - 0.182 * E) ≤ A0 := le_of_mul_le_mul_left h3 hl
  have h5 : 0.9838 * (G - 0.182 * E) ≤ c * (G - 0.182 * E) :=
    mul_le_mul_of_nonneg_right hcge hMpos.le
  linarith

/-- Transfer of arc membership between two graph arcs over `C` on `[t₁, T]` through the same centre
(`Gauge.arcUnique` + `H6.arcAt_unique`). -/
theorem mem_arc_transfer {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Gauge.Cyl} {t₁ T θc x : ℝ} {um up um' up' : ℝ → ℝ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ T ⊆ I) (htt : t₁ ≤ T)
    (hJ : Gauge.GraphArc γ C t₁ T um up) (hJ' : Gauge.GraphArc γ C t₁ T um' up')
    (hθ : θc ∈ Icc (um t₁) (up t₁)) (hθ' : θc ∈ Icc (um' t₁) (up' t₁))
    (hx : x ∈ Icc (um' T) (up' T)) : x ∈ Icc (um T) (up T) := by
  have h1 : t₁ ∈ Icc t₁ T := ⟨le_rfl, htt⟩
  obtain ⟨e1, e2⟩ := H6.arcAt_unique (H6.graphArc_slice hJ h1) (H6.graphArc_slice hJ' h1) hθ hθ'
  obtain ⟨f1, f2⟩ := Gauge.arcUnique I γ C t₁ T um up um' up' hγ hsub hJ hJ' e1 e2 T ⟨htt, le_rfl⟩
  rw [f1, f2]; exact hx

end core

/-! ### Layer (2) for `σ > τ₁`, generic bootstrap data -/

section cover

open CWFlow.Curve CWFlow.Hairclip Step3 U1P

/-- **`Zone3Cover` at every `σ > τ₁`** for bootstrap data identified with the hand-off, given the modulation-path
facts on `[τ₁, σ]` and the joint continuity of `ϑ` (U-1 (d)).
Two members: cone, centre `ϑ₁(300)`, for `λ(σ)y ≤ 430λ₁`; far, centre `ϑ₁(490) = farR0`, beyond.
Premises: `hγ`, `ht` — flow (G6a); `hid`, `H` — hand-off identification (G6b) and hand-off; `hwin` — time window
`[t₁, t(σ)] ⊆ I` (modulation path); `hFL`, `hlam` — FrameLaw and `λ > 0` on `[τ₁, σ]` (modulation path);
`hBS : BS σ` — premise of `reg_open_statement` (used: `MemReg`, `MemF2` on `[τ₁, σ]`, `MemB4` at `σ`); `hϑc` —
U-1 (d) (`contOn_ϑ_bsOfMod`). -/
theorem zone3Cover_late_of {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {P₁ : FramePt} {u θ h ϑ : ℝ → ℝ} {θend σ : ℝ}
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hid : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hστ : B.τ₁ ≤ σ) (hwin : Icc B.t1 (B.P σ).t ⊆ I)
    (hFL : ∀ τ ∈ Icc B.τ₁ σ, FrameLaw B τ) (hlam : ∀ τ ∈ Icc B.τ₁ σ, 0 < B.lam τ)
    (hBS : Step3.BS S D γ θ₀ B K σ)
    (hϑc : ContinuousOn (fun p : ℝ × ℝ => B.ϑ p) (regionV B.τ₁ σ yG0 B.Ymax)) :
    Zone3Cover γ B σ := by
  have hσI : σ ∈ Icc B.τ₁ σ := ⟨hστ, le_rfl⟩
  have hF2 : ∀ τ ∈ Icc B.τ₁ σ, MemF2 B τ := fun τ hτ => (hBS τ hτ).2.1.2.1
  obtain ⟨htm, -, -, hhor⟩ := frame_bounds hστ hFL hlam hF2
  have hl1 : B.lam1 = P₁.lam := hid.lam1_eq
  have hl : 0 < B.lam1 := hl1 ▸ H.lam_pos
  have htt : B.t1 ≤ (B.P σ).t := (htm σ hσI).1
  have h5 := h5_of_handOff hid H
  have hB4 : MemB4 γ B σ := (hBS σ hσI).2.1.2.2.2.2
  have hlσ : 0 < B.lam σ := hlam σ hσI
  intro y hy hz
  set y₁ := B.lam σ * y / B.lam1 with hy₁def
  have hyy : B.lam1 * y₁ / B.lam σ = y := by rw [hy₁def]; field_simp
  have hy₁ : y₁ ∈ Icc 253 700 := by
    constructor
    · rw [hy₁def, le_div_iff₀ hl]; have := hz; unfold rChi at this; linarith
    · rw [hy₁def, div_le_iff₀ hl]
      have h2 := hy.2
      unfold BSData.Ymax at h2
      rw [le_div_iff₀ hlσ] at h2
      linarith
  rcases le_or_gt y₁ 430 with hle | hgt
  · -- cone member, centre `y_c = 300`
    have hmem : B.ϑ₁ 300 ∈ coneCentres B.ϑ₁ :=
      mem_image_of_mem _ ⟨by norm_num [coneR0], by norm_num [coneR1]⟩
    refine ⟨300, ⟨by norm_num [yG0], by norm_num⟩, coneFam, Or.inl ⟨rfl, hmem⟩, ?_⟩
    intro C hC um up hJ hθ
    obtain ⟨um', up', hJ', hθ', hA'⟩ := hB4.1 _ hmem C hC
    obtain ⟨a, b, hArc, hD⟩ := h5.1 _ hmem C hC
    have heta := eta_cone hγ hwin htt hl hhor hC hArc hD hJ' hθ' hA'
    have hcore := cover_core (E := 37.6135) hγ ht hid H hστ hFL hlam hBS hϑc
      ⟨by norm_num [yG0], by norm_num⟩ hy₁ hC hJ' hθ' heta ?_ ?_
    · rw [hyy] at hcore
      exact mem_arc_transfer hγ hwin htt hJ hJ' hθ hθ' hcore
    · intro y' hy'
      have := abs_sub_le_of_uIcc (lo := 253) (hi := 430) hy' ⟨by norm_num, by norm_num⟩ ⟨hy₁.1, hle⟩
      have hmx : max ((430 : ℝ) - 300) (300 - 253) = 130 := by norm_num
      rw [hmx] at this
      have : (1 + 0.182 * 0.182) * |y' - 300| ≤ (1 + 0.182 * 0.182) * 130 :=
        mul_le_mul_of_nonneg_left this (by norm_num)
      norm_num [coneFam] at this ⊢
      linarith
    · have h1 : |y₁ - 300| ≤ 130 := abs_le.2 ⟨by linarith [hy₁.1], by linarith⟩
      norm_num [coneFam]
      have : (|y₁ - 300| + 1 / 100000) / 0.9838 ≤ (130 + 1 / 100000) / 0.9838 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      norm_num at this
      linarith
  · -- far member, centre `y_c = 490 = farR0`
    have hmem : B.ϑ₁ 490 ∈ farCentres B.ϑ₁ B.θend := by
      show B.ϑ₁ farR0 ∈ uIcc (B.ϑ₁ farR0) B.θend
      exact left_mem_uIcc
    refine ⟨490, ⟨by norm_num [yG0], by norm_num⟩, farFam, Or.inr ⟨rfl, hmem⟩, ?_⟩
    intro C hC um up hJ hθ
    obtain ⟨um', up', hJ', hθ', hA'⟩ := hB4.2 _ hmem C hC
    obtain ⟨a, b, hArc, hD⟩ := h5.2 _ hmem C hC
    have heta := eta_far hγ hwin htt hl hhor hC hArc hD hJ' hθ' hA'
    have hcore := cover_core (E := 56.606) hγ ht hid H hστ hFL hlam hBS hϑc
      ⟨by norm_num [yG0], by norm_num⟩ hy₁ hC hJ' hθ' heta ?_ ?_
    · rw [hyy] at hcore
      exact mem_arc_transfer hγ hwin htt hJ hJ' hθ hθ' hcore
    · intro y' hy'
      have := abs_sub_le_of_uIcc (lo := 430) (hi := 700) hy' ⟨by norm_num, by norm_num⟩ ⟨hgt.le, hy₁.2⟩
      have hmx : max ((700 : ℝ) - 490) (490 - 430) = 210 := by norm_num
      rw [hmx] at this
      have : (1 + 0.182 * 0.182) * |y' - 490| ≤ (1 + 0.182 * 0.182) * 210 :=
        mul_le_mul_of_nonneg_left this (by norm_num)
      norm_num [farFam] at this ⊢
      linarith
    · have h1 : |y₁ - 490| ≤ 210 := abs_le.2 ⟨by linarith, by linarith [hy₁.2]⟩
      norm_num [farFam]
      have : (|y₁ - 490| + 1 / 100000) / 0.9838 ≤ (210 + 1 / 100000) / 0.9838 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      norm_num at this
      linarith

end cover

/-! ### Along the modulation path: U-1 (d) continuity of `ϑ`, `Zone3Cover`, the zone-III slope -/

section field

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P Lift M1

/-- **Joint continuity of the ray parametrisation `ϑ` on the moving region** for modulation-built data
(U-1 (d): every (G)-witness is `Θr(τ, ·)`, `Θr` jointly `C^∞`). The route of `contOn_ray_bsOfMod`.
Premises: `hN`, `htip` — shrinker numerics; `hγ`, `hsym` — flow (G6a); `hsol` — `modulation_bc` solution clause on
`[τ₁, σ]`; `ha` — `a ≤ ¼` on `[τ₁, σ]` ((F2)); `hreg` — `MemReg` on `[τ₁, σ]` (bootstrap members). -/
theorem contOn_ϑ_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hlt : τ₁ < σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousOn (fun p : ℝ × ℝ => (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).ϑ p)
      (regionV τ₁ σ yG0 (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax) := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hτ1 : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hlt.le⟩
  have hBlam : ∀ τ ∈ Icc τ₁ σ, B.lam τ = (P τ).2.1 := fun τ hτ => by
    show (B.P τ).lam = _; rw [hP τ hτ]
  have ha' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := fun τ hτ => by
    have := ha τ hτ
    simp only [hB, bsOfMod] at this
    rwa [extPath_of_le hτ.1] at this
  have hY : ∀ τ ∈ Icc τ₁ σ, 700 ≤ B.Ymax τ := by
    intro τ hτ
    have hl := lam_le_of_path (fun τ hτ => (hpath τ hτ).2.2.2.2.1) (fun τ hτ => (hpath τ hτ).2.2.1) ha' τ hτ
    refine ymax_ge_of_lam_le ?_ ?_
    · rw [hBlam τ hτ]; exact (hpath τ hτ).2.2.1
    · show B.lam τ ≤ B.lam τ₁
      rw [hBlam τ hτ, hBlam τ₁ hτ1]; exact hl
  have hlc0 : ContinuousOn (fun τ => (P τ).2.1) (Icc τ₁ σ) :=
    fun τ hτ => ((hpath τ hτ).2.2.2.2.1).continuousWithinAt
  have hYc : ContinuousOn B.Ymax (Icc τ₁ σ) :=
    ymax_continuousOn hlc0 (fun τ hτ => (hpath τ hτ).2.2.1) hBlam
  have hgw : ∀ τ ∈ Icc τ₁ σ, GRayAt S ((B.P τ).curve γ) θtip (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x))
      (fun y => B.h (τ, y)) (fun y => B.ϑ (τ, y)) := fun τ hτ =>
    ⟨(hreg τ hτ).2.1, fun x hx => ((hreg τ hτ).1.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => ((hreg τ hτ).1.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hG : ∀ τ ∈ Icc τ₁ σ, ∃ u θ h ϑ : ℝ → ℝ,
      GRayAt S (FramePt.curve ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ γ) θtip (B.Ymax τ) u θ h ϑ := by
    intro τ hτ
    have hg := hgw τ hτ
    rw [hP τ hτ] at hg
    exact ⟨_, _, _, _, hg⟩
  obtain ⟨W, Θr, H, hU⟩ := U1dV_of_tipS S hN D.toSlowData I γ θtip hγ (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ B.Ymax hlt hYc
    (fun τ hτ => lt_of_lt_of_le (by norm_num) (hY τ hτ)) hpath hG
  refine (hU.Θ_smooth.continuousOn.mono hU.region_sub).congr fun p hp => ?_
  have hg := hgw p.1 hp.1
  rw [hP p.1 hp.1] at hg
  exact (hU.unique p.1 hp.1 _ _ _ _ hg p.2 hp.2).2

/-- **`Zone3Cover` for modulation-built data at every `σ ≥ τ₁`** (hand-off identification `hid`).
Premises: `hN`, `htip` — shrinker numerics; `hγ`, `hsym` — flow (G6a); `hτm`, `hsol` — `modulation_bc` solution
clause; `hid`, `H` — hand-off identification and hand-off; `σ`, `hσ`, `hστ`, `hBS` — premises of
`reg_open_statement`. -/
theorem zone3Cover_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑh : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} {u₁ θ₁ h₁ : ℝ → ℝ}
    (hid : HandOffId (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend) P₁ u₁ θ₁ h₁ ϑh θend)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u₁ θ₁ h₁ ϑh θend)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend) K σ) :
    Zone3Cover γ (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend) σ := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑh θend with hB
  have hw := hsol_window hτm hsol hστ
  have h1I : τ₁ ∈ Icc τ₁ σ := ⟨le_rfl, hσ⟩
  have ht1 : P₁.t ∈ I := by
    rw [← hid.1]
    show (B.P τ₁).t ∈ I
    rw [hB, bsOfMod_P_of_le le_rfl]; exact (hw τ₁ h1I).1.1.1
  rcases hσ.lt_or_eq with hlt | heq
  · obtain ⟨-, hwin⟩ := tWindow_bsOfMod S D I γ θtip τ₁ σ P u θ hy ϑ ϑh θend hlt hw
    have hFL : ∀ τ ∈ Icc τ₁ σ, FrameLaw B τ := fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hw τ hτ).2
    have hlam : ∀ τ ∈ Icc τ₁ σ, 0 < B.lam τ := fun τ hτ => by
      show 0 < (B.P τ).lam
      rw [hB, bsOfMod_P_of_le hτ.1]; exact (hw τ hτ).1.1.2.1
    have hϑc := contOn_ϑ_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P (u := u) (θ := θ) (hy := hy) (ϑ := ϑ)
      (ϑ₁ := ϑh) (θend := θend) hlt hw (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1)
      (fun τ hτ => (hBS τ hτ).1)
    exact zone3Cover_late_of hγ ht1 hid H hσ hwin hFL hlam hBS hϑc
  · subst heq
    exact zone3Cover_τ₁ hγ ht1 hid H

/-- **`Zone3Cover` for `bsCanon` at every `σ ≥ τ₁`** (identification `handOffId_bsCanon hP`). -/
theorem zone3Cover_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    Zone3Cover γ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ :=
  zone3Cover_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ τm P _ _ _ _ ϑ θend K hτm hsol
    (handOffId_bsCanon hP) H σ hσ hστ hBS

/-- **The zone-III strict slope `|f(σ, y)| ≤ 0.453 < ½` for `bsCanon` at every `σ ≥ τ₁`, without `hcov`**:
exactly the premise `hA7c` of `slope_strict_of_parts` with `κc = 0.453`.
Premises: those of `zone3_slope_bsCanon` minus `hcov`, plus the standard global premises `hN`, `hsym`, `htip`. -/
theorem zone3_slope_late_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ)
    (K : BSConsts) (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (σ : ℝ) (hσ : τ₁ ≤ σ) (hστ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ y ∈ Icc yG0 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).Ymax σ),
      rChi * (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1 ≤
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam σ * y →
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).f σ y| ≤ 0.453 :=
  zone3_slope_bsCanon S D I γ θtip hγ τ₁ τm P u θ h ϑ θend K hτm hsol hP H σ hσ hστ hBS
    (zone3Cover_bsCanon S hN D I γ θtip hγ hsym htip τ₁ τm P u θ h ϑ θend K hτm hsol hP H σ hσ hστ hBS)

end field

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.mem_arc_of_preconnected'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_arc_of_preconnected'

/-- info: 'CWFlow.Hairclip.Glue.xi_le_of_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms xi_le_of_ray

/-- info: 'CWFlow.Hairclip.Glue.frame_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_bounds

/-- info: 'CWFlow.Hairclip.Glue.eta_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eta_cone

/-- info: 'CWFlow.Hairclip.Glue.eta_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eta_far

/-- info: 'CWFlow.Hairclip.Glue.cover_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover_core

/-- info: 'CWFlow.Hairclip.Glue.zone3Cover_late_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3Cover_late_of

/-- info: 'CWFlow.Hairclip.Glue.contOn_ϑ_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_ϑ_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.zone3Cover_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3Cover_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.zone3Cover_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3Cover_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.zone3_slope_late_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zone3_slope_late_bsCanon

end CWFlow.Hairclip.Glue
