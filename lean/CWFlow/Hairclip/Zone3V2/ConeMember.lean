import CWFlow.Hairclip.Zone3V2.ConeCover
import CWFlow.Hairclip.Zone3V2.ConePoint

/-!
# Zone III v2, unit Z5a (cone regime), part 6: slope and curvature at a covered point

Unit Z5AP. Steps 4–5 of the H6 proof with the end-face drift written out (`H6/EndFace.lean` §4 had only the
numbers). A point `p = γ(σ, u)` of the base arc `J_C(σ)` that lies on a member arc `J_M(σ)` with `|x_M| ≤ 1`:

* `p′`: the `t₁`-point of `J_M` at the same `x_M`; `|ξ_C(p′)| ≤ X_C L_C + L_M d₀ |Im r|` (Lemma O's `C⁰`);
* `p_e`: a `t₁`-point of `J_M ∩ J_C` with `|x_M(p_e) − x_M| ≤ d₀ 0.16/0.9742` (`drift_real` along `J_M(t₁)`);
* slope (`slope_transfer`): `|h^C_x(p)| ≤ tan(arctan s₀ + d₁ + m₂^M Δ)`;
* curvature (`curv_local` at `σ` and at `t₁`): `L_C|k(p)| ≤ (1 + s₀²)^{3/2} m₂^C + (L_C/L_M)(d₂ + n₃^M √Δ)`.
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

theorem xi_cylPt (M : Cyl) (y v : ℝ) : M.xi (cylPt M y v) = M.L * y ∧ M.eta (cylPt M y v) = M.L * v := by
  have he : M.e * conj M.e = 1 := mul_conj_unit M.norm_e
  have h : (cylPt M y v - M.z0) * conj M.e = (M.L : ℂ) * ((y : ℂ) + (v : ℂ) * Complex.I) := by
    unfold cylPt; linear_combination ((M.L : ℂ) * ((y : ℂ) + (v : ℂ) * Complex.I)) * he
  unfold Cyl.xi Cyl.eta
  rw [h]
  simp [Complex.mul_re, Complex.mul_im]

theorem cxi_cylPt (C M : Cyl) (y v : ℝ) :
    C.xi (cylPt M y v) = C.xi M.z0 + M.L * (y * (M.e * conj C.e).re - v * (M.e * conj C.e).im) := by
  have h := xi_sub_eq_of_cyl M C (cylPt M y v) M.z0
  obtain ⟨h1, h2⟩ := xi_cylPt M y v
  have h0 : M.xi M.z0 = 0 := by simp [Cyl.xi]
  have h0' : M.eta M.z0 = 0 := by simp [Cyl.eta]
  rw [h1, h2, h0, h0'] at h
  linear_combination h

/-- Bounds on a unit `w` with `0 < Re w`, `|Im w| ≤ 0.16`. -/
theorem re_ge_987 {w : ℂ} (hw : ‖w‖ = 1) (h0 : 0 < w.re) (h1 : |w.im| ≤ 0.16) : 0.987 ≤ w.re := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at this; nlinarith
  have him : w.im ^ 2 ≤ 0.16 ^ 2 := by
    have := sq_abs w.im; nlinarith [abs_nonneg w.im]
  nlinarith

section member

variable {t₁ t : ℝ} {C M : Cyl} {umC upC umM upM : ℝ → ℝ} {Fc Fm : OFamily} {ac bc am bm : ℝ}

/-- **Slope and curvature at a covered point.** -/
theorem member_point (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t)
    (hJC : GraphArc γ C t₁ t umC upC) (hJM : GraphArc γ M t₁ t umM upM)
    (hslC : ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C t₁ umC upC) 1 τ x| ≤ 1 / 4)
    (hslM : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ x ∈ Icc (-M.X) M.X,
      |dx M.X (graphFn γ M t₁ umM upM) 1 τ x| ≤ 1 / 4)
    -- the `t₁` data of `C` and `M` on their `t₁` arcs (H5)
    (hmaC : umC t₁ = ac) (hpbC : upC t₁ = bc) (hDC : OData Fc γ C t₁ ac bc)
    (hmaM : umM t₁ = am) (hpbM : upM t₁ = bm) (hDM : OData Fm γ M t₁ am bm)
    (hs0C : Fc.s0 ≤ 0.08) (hs0M : Fm.s0 ≤ 0.08) (hX2 : 2 ≤ M.X) (hn3 : 0 ≤ Fm.n3)
    -- the deviations of `M` on `|x| ≤ 1`
    {d0 d1 d2 : ℝ}
    (hC0 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |graphFn γ M t₁ umM upM (τ, y) - graphFn γ M t₁ umM upM (0, y)| ≤ d0)
    (hd1 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |dx M.X (graphFn γ M t₁ umM upM) 1 τ y - dx M.X (graphFn γ M t₁ umM upM) 1 0 y| ≤ d1)
    (hd2 : ∀ τ ∈ Icc 0 ((t - t₁) / M.L ^ 4), ∀ y ∈ Icc (-1 : ℝ) 1,
      |dx M.X (graphFn γ M t₁ umM upM) 2 τ y - dx M.X (graphFn γ M t₁ umM upM) 2 0 y| ≤ d2)
    -- the axes and the meeting arcs
    (hcos : 0 < (C.e * conj M.e).re) (hsin : |(C.e * conj M.e).im| ≤ 0.16)
    (hmeet : ∀ s ∈ Icc t₁ t, max (umC s) (umM s) ≤ min (upC s) (upM s))
    -- the numbers
    {Δ dA dK : ℝ} (hΔ : d0 * 0.16 / 0.9742 ≤ Δ) (hd0 : 0 ≤ d0) (hΔ1 : Δ ≤ 1 / 2)
    (hdA : d1 + Fm.m2 * Δ ≤ dA) (hdA1 : dA ≤ 1 / 10)
    (hdK : C.L / M.L * (d2 + Fm.n3 * √Δ) ≤ dK)
    -- the point
    {σ u : ℝ} (hσ : σ ∈ Icc t₁ t) (huC : u ∈ Icc (umC σ) (upC σ)) (huM : u ∈ Icc (umM σ) (upM σ))
    (hxM : |M.xi (γ (σ, u))| ≤ M.L) :
    |dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) (C.xi (γ (σ, u)) / C.L)| ≤
        Real.tan (Real.arctan 0.08 + dA) ∧
      |dx C.X (graphFn γ C t₁ umC upC) 2 ((σ - t₁) / C.L ^ 4) (C.xi (γ (σ, u)) / C.L) /
          (1 + dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) (C.xi (γ (σ, u)) / C.L) ^ 2) ^
            ((3 : ℝ) / 2)| ≤ p32 (sq1 0.08) * Fc.m2 + dK := by
  have hLC := C.L_pos
  have hLM := M.L_pos
  have ht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, hlt.le⟩
  -- the relative axis
  set w := C.e * conj M.e with hw
  set r := M.e * conj C.e with hr
  have hrw : r = conj w := by rw [hr, hw, map_mul, Complex.conj_conj, mul_comm]
  have hr_re : r.re = w.re := by rw [hrw, Complex.conj_re]
  have hr_im : r.im = -w.im := by rw [hrw, Complex.conj_im]
  have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, C.norm_e, M.norm_e, one_mul]
  have hre987 : 0.987 ≤ w.re := re_ge_987 hwn hcos hsin
  have hang : |w.im| < 4 * w.re := by linarith
  have hang' : |r.im| < 4 * r.re := by rw [hr_im, abs_neg, hr_re]; exact hang
  have hrim : |r.im| ≤ 0.16 := by rw [hr_im, abs_neg]; exact hsin
  -- the point at `σ`
  obtain ⟨hτC, -, hxC, -, -⟩ := pt_on_arc hJC hσ huC
  obtain ⟨hτM, -, hxMI, -, -⟩ := pt_on_arc hJM hσ huM
  set τM := (σ - t₁) / M.L ^ 4 with hτMdef
  set xm := M.xi (γ (σ, u)) / M.L with hxmdef
  have hxm : xm ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hxM
    exact ⟨by rw [hxmdef, le_div_iff₀ hLM]; linarith, by rw [hxmdef, div_le_iff₀ hLM]; linarith⟩
  have hv_m := slope_tq hγ hsub hlt hJM hσ huM
  have hv_C := slope_tq hγ hsub hlt hJC hσ huC
  -- the `t₁`-point `p′` at the same `x_M`
  have hτ0 : (0 : ℝ) ∈ Icc 0 ((t - t₁) / M.L ^ 4) := ⟨le_rfl, div_nonneg (by linarith) (by positivity)⟩
  have hτ0C : (0 : ℝ) ∈ Icc 0 ((t - t₁) / C.L ^ 4) := ⟨le_rfl, div_nonneg (by linarith) (by positivity)⟩
  have hxmX : xm ∈ Icc (-M.X) M.X := ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
  obtain ⟨u', hu', hpt', hxi'⟩ := arc_pt hJM hτ0 hxmX
  simp only [mul_zero, add_zero] at hu' hpt' hxi'
  have hxm' : M.xi (γ (t₁, u')) / M.L = xm := by rw [hxi']; field_simp
  have hv'_m : dx M.X (graphFn γ M t₁ umM upM) 1 0 xm = tq (pθ γ (t₁, u') * conj M.e) := by
    have := slope_tq hγ hsub hlt hJM ht1 hu'
    rwa [sub_self, zero_div, hxm'] at this
  -- `|ξ_C(p′)| ≤ X_C L_C + L_M d₀ 0.16`
  have hetap' : M.eta (γ (t₁, u')) = M.L * graphFn γ M t₁ umM upM (0, xm) := by
    have := eta_at hJM ht1 hu' (y := xm) hxi'
    rwa [sub_self, zero_div] at this
  have hetap : M.eta (γ (σ, u)) = M.L * graphFn γ M t₁ umM upM (τM, xm) :=
    eta_at hJM hσ huM (y := xm) (by rw [hxmdef]; field_simp)
  have hxCp : |C.xi (γ (σ, u))| ≤ C.X * C.L := by
    have h1 := hxC.1; have h2 := hxC.2
    rw [le_div_iff₀ hLC] at h1; rw [div_le_iff₀ hLC] at h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hxCp' : |C.xi (γ (t₁, u'))| ≤ C.X * C.L + M.L * d0 * 0.16 := by
    have hid := xi_sub_eq_of_cyl M C (γ (t₁, u')) (γ (σ, u))
    have e1 : M.xi (γ (t₁, u')) - M.xi (γ (σ, u)) = 0 := by
      rw [hxi', hxmdef]; field_simp; ring
    rw [e1, zero_mul, zero_sub, hetap', hetap, ← mul_sub] at hid
    have hc0 := hC0 τM hτM xm hxm
    have hb : |M.L * (graphFn γ M t₁ umM upM (0, xm) - graphFn γ M t₁ umM upM (τM, xm)) * r.im| ≤
        M.L * d0 * 0.16 := by
      rw [abs_mul, abs_mul, abs_of_pos hLM, abs_sub_comm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc0 hLM.le) hrim (abs_nonneg _) (by positivity)
    have : C.xi (γ (t₁, u')) = C.xi (γ (σ, u)) +
        -(M.L * (graphFn γ M t₁ umM upM (0, xm) - graphFn γ M t₁ umM upM (τM, xm)) * r.im) := by
      linarith
    rw [this]
    calc _ ≤ |C.xi (γ (σ, u))| + |-(M.L * (graphFn γ M t₁ umM upM (0, xm) -
          graphFn γ M t₁ umM upM (τM, xm)) * r.im)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; exact add_le_add hxCp hb
  -- the `t₁` graph of `M`
  set g0 : ℝ → ℝ := fun y => graphFn γ M t₁ umM upM (0, y) with hg0
  have hg0s : ContDiffOn ℝ ∞ g0 (Icc (-M.X) M.X) := slice_smooth hγ hsub hlt hJM hτ0
  have hg0sl : ∀ y ∈ Icc (-M.X) M.X, |iteratedDerivWithin 1 g0 (Icc (-M.X) M.X) y| ≤ 0.08 := by
    intro y hy
    have := hDM.slope y (by rw [show M.X = M.X from rfl]; exact hy)
    have e := dx_zero (X := M.X) (γ := γ) (C := M) hmaM hpbM 1 y
    exact (le_of_eq_of_le (congrArg abs e) this).trans hs0M
  have hg0c2 : ∀ y ∈ Icc (-M.X) M.X, |iteratedDerivWithin 2 g0 (Icc (-M.X) M.X) y| ≤ Fm.m2 := by
    intro y hy
    have e := dx_zero (X := M.X) (γ := γ) (C := M) hmaM hpbM 2 y
    exact le_of_eq_of_le (congrArg abs e) (hDM.curv y hy)
  -- the coordinate `φ = ξ_C` along `J_M(t₁)`
  set φ : ℝ → ℝ := fun y => C.xi (cylPt M y (g0 y)) with hφ
  have hφe : ∀ y, φ y = C.xi M.z0 + M.L * (y * r.re - g0 y * r.im) := fun y => cxi_cylPt C M y (g0 y)
  have hφc : ContinuousOn φ (Icc (-M.X) M.X) := by
    have : φ = fun y => C.xi M.z0 + M.L * (y * r.re - g0 y * r.im) := funext hφe
    rw [this]
    exact continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_id.mul continuousOn_const).sub (hg0s.continuousOn.mul continuousOn_const)))
  have hmono : ∀ y1 ∈ Icc (-M.X) M.X, ∀ y2 ∈ Icc (-M.X) M.X, y1 ≤ y2 →
      0.9742 * M.L * (y2 - y1) ≤ φ y2 - φ y1 := by
    intro y1 hy1 y2 hy2 h12
    rw [hφe, hφe]
    have hl := slice_lip hg0s hg0sl hy1 hy2
    rw [abs_of_nonneg (by linarith : 0 ≤ y2 - y1)] at hl
    have hgi : |(g0 y2 - g0 y1) * r.im| ≤ 0.08 * (y2 - y1) * 0.16 := by
      rw [abs_mul]; exact mul_le_mul hl hrim (abs_nonneg _) (mul_nonneg (by norm_num) (by linarith))
    have := (abs_le.1 hgi).2
    have hre' : 0.987 ≤ r.re := by rw [hr_re]; exact hre987
    have e : C.xi M.z0 + M.L * (y2 * r.re - g0 y2 * r.im) - (C.xi M.z0 + M.L * (y1 * r.re - g0 y1 * r.im)) =
        M.L * ((y2 - y1) * r.re - (g0 y2 - g0 y1) * r.im) := by ring
    rw [e]
    have h4 : 0.987 * (y2 - y1) ≤ (y2 - y1) * r.re := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hre' (by linarith)
    have h3 : 0.9742 * (y2 - y1) ≤ (y2 - y1) * r.re - (g0 y2 - g0 y1) * r.im := by linarith
    calc 0.9742 * M.L * (y2 - y1) = M.L * (0.9742 * (y2 - y1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hLM.le
  -- a common `t₁` point
  have hm1 := hmeet t₁ ht1
  set u₀ := max (umC t₁) (umM t₁) with hu₀
  have hu₀C : u₀ ∈ Icc (umC t₁) (upC t₁) :=
    ⟨le_max_left _ _, hm1.trans (min_le_left _ _)⟩
  have hu₀M : u₀ ∈ Icc (umM t₁) (upM t₁) :=
    ⟨le_max_right _ _, hm1.trans (min_le_right _ _)⟩
  obtain ⟨-, -, hx0I, -, hG0⟩ := pt_on_arc hJM ht1 hu₀M
  rw [sub_self, zero_div] at hG0
  set x0 := M.xi (γ (t₁, u₀)) / M.L with hx0def
  have hφx0 : φ x0 = C.xi (γ (t₁, u₀)) := by
    show C.xi (cylPt M x0 (graphFn γ M t₁ umM upM (0, x0))) = _
    rw [hG0, cylPt_self]
  have h0 : |φ x0| ≤ C.X * C.L := by
    rw [hφx0]
    have hF : xiOf C γ (t₁, u₀) ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
      rw [← MonoArc.image_eq hJC ht1]; exact ⟨u₀, hu₀C, rfl⟩
    exact abs_le.2 hF
  have hφxm : φ xm = C.xi (γ (t₁, u')) := by
    show C.xi (cylPt M xm (graphFn γ M t₁ umM upM (0, xm))) = _
    rw [hpt']
  have h1 : |φ xm| ≤ C.X * C.L + M.L * d0 * 0.16 := by rw [hφxm]; exact hxCp'
  obtain ⟨xe, hxe, hφxe, hdx⟩ := drift_real hφc hmono (by positivity) hx0I hxmX h0 h1 (by positivity)
  have hdx' : |xm - xe| ≤ Δ := by
    refine hdx.trans (le_trans (le_of_eq ?_) hΔ)
    field_simp
  -- the point `p_e`
  obtain ⟨ue, hue, hpte, hxie⟩ := arc_pt hJM hτ0 hxe
  simp only [mul_zero, add_zero] at hue hpte hxie
  have hxe' : M.xi (γ (t₁, ue)) / M.L = xe := by rw [hxie]; field_simp
  have hφue : C.xi (γ (t₁, ue)) = φ xe := by
    show _ = C.xi (cylPt M xe (graphFn γ M t₁ umM upM (0, xe)))
    rw [hpte]
  have hueC : ue ∈ Icc (umC t₁) (upC t₁) := by
    refine lemmaO4_mem hγ hsub hlt hJM hJC hslM hang' ht1 ?_ hue (by rw [hφue]; exact hφxe)
    rw [max_comm, min_comm]; exact hm1
  set xCe := C.xi (γ (t₁, ue)) / C.L with hxCedef
  obtain ⟨-, -, hxCeI, -, -⟩ := pt_on_arc hJC ht1 hueC
  have hve_m : dx M.X (graphFn γ M t₁ umM upM) 1 0 xe = tq (pθ γ (t₁, ue) * conj M.e) := by
    have := slope_tq hγ hsub hlt hJM ht1 hue
    rwa [sub_self, zero_div, hxe'] at this
  have hve_C : dx C.X (graphFn γ C t₁ umC upC) 1 0 xCe = tq (pθ γ (t₁, ue) * conj C.e) := by
    have := slope_tq hγ hsub hlt hJC ht1 hueC
    rwa [sub_self, zero_div] at this
  -- the slope
  have hveC_s0 : |tq (pθ γ (t₁, ue) * conj C.e)| ≤ 0.08 := by
    rw [← hve_C]
    have e := dx_zero (X := C.X) (γ := γ) (C := C) hmaC hpbC 1 xCe
    exact (le_of_eq_of_le (congrArg abs e) (hDC.slope xCe hxCeI)).trans hs0C
  have hpos_m : ∀ {s q : ℝ}, s ∈ Icc t₁ t → q ∈ Icc (umM s) (upM s) → 0 < (pθ γ (s, q) * conj M.e).re := by
    intro s q hs hq
    rw [← Gauge.pθ_xiOf hγ (hsub hs) q]; exact hJM.pos s hs q hq
  have hd1' := hd1 τM hτM xm hxm
  have hlip1 := deriv_lip (by linarith) hg0s hg0c2 hxe hxmX
  have hm20 : 0 ≤ Fm.m2 := (abs_nonneg _).trans (hg0c2 0 ⟨by linarith, by linarith⟩)
  have hangd : |Real.arctan (tq (pθ γ (σ, u) * conj M.e)) - Real.arctan (tq (pθ γ (t₁, ue) * conj M.e))| ≤ dA := by
    rw [← hv_m, ← hve_m]
    have a1 := arctan_lip (dx M.X (graphFn γ M t₁ umM upM) 1 τM xm) (dx M.X (graphFn γ M t₁ umM upM) 1 0 xm)
    have a2 := arctan_lip (dx M.X (graphFn γ M t₁ umM upM) 1 0 xm) (dx M.X (graphFn γ M t₁ umM upM) 1 0 xe)
    have hl : |iteratedDerivWithin 1 g0 (Icc (-M.X) M.X) xm - iteratedDerivWithin 1 g0 (Icc (-M.X) M.X) xe| ≤
        Fm.m2 * Δ := hlip1.trans (mul_le_mul_of_nonneg_left hdx' hm20)
    have hl' : |dx M.X (graphFn γ M t₁ umM upM) 1 0 xm - dx M.X (graphFn γ M t₁ umM upM) 1 0 xe| ≤
        Fm.m2 * Δ := hl
    calc _ = |(Real.arctan (dx M.X (graphFn γ M t₁ umM upM) 1 τM xm) -
            Real.arctan (dx M.X (graphFn γ M t₁ umM upM) 1 0 xm)) +
          (Real.arctan (dx M.X (graphFn γ M t₁ umM upM) 1 0 xm) -
            Real.arctan (dx M.X (graphFn γ M t₁ umM upM) 1 0 xe))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ d1 + Fm.m2 * Δ := add_le_add (a1.trans hd1') (a2.trans hl')
      _ ≤ dA := hdA
  have hr2 : |tq r| ≤ 1 / 2 := by
    unfold tq
    have hre' : 0.987 ≤ r.re := by rw [hr_re]; exact hre987
    rw [abs_div, abs_of_pos (show (0 : ℝ) < r.re by linarith),
      div_le_iff₀ (show (0 : ℝ) < r.re by linarith)]
    linarith
  have hB : Real.arctan 0.08 + dA < π / 2 := by
    have h1 : Real.arctan 0.08 ≤ π / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by norm_num)
    linarith [Real.two_le_pi]
  have hslope := slope_transfer (v := pθ γ (σ, u)) (ve := pθ γ (t₁, ue)) (eC := C.e) (em := M.e) M.norm_e
    (by rw [← hr, hr_re]; linarith) hr2 (hpos_m hσ huM)
    (by rw [← hv_m]; exact (hslM τM hτM xm hxMI).trans (by norm_num)) (hpos_m ht1 hue)
    (by rw [← hve_m]; exact (hslM 0 hτ0 xe hxe).trans (by norm_num)) (by norm_num) hveC_s0 hangd hB
  refine ⟨by rw [hv_C]; exact hslope, ?_⟩
  -- the curvature
  have hint : |M.xi (γ (σ, u))| < M.X * M.L := by
    have := mul_lt_mul_of_pos_right (show (1 : ℝ) < M.X by linarith) hLM
    linarith
  have hcl := curv_local hγ hsub hlt hJC hJM hslC hslM hang hσ (hmeet σ hσ) huC hint
  have hxe2 : |xe| < M.X := by
    have : |xe| ≤ |xm| + |xm - xe| := by
      calc |xe| = |xm - (xm - xe)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have := abs_le.2 ⟨hxm.1, hxm.2⟩
    linarith
  have hint0 : |M.xi (γ (t₁, ue))| < M.X * M.L := by
    rw [hxie, abs_mul, abs_of_pos hLM]
    have := mul_lt_mul_of_pos_left hxe2 hLM
    linarith
  have hcl0 := curv_local hγ hsub hlt hJC hJM hslC hslM hang ht1 (hmeet t₁ ht1) hueC hint0
  rw [sub_self, zero_div, zero_div, hxe'] at hcl0
  -- `|K_C(0, x_Ce)| ≤ m₂^C`
  have hKC0 : |dx C.X (graphFn γ C t₁ umC upC) 2 0 xCe /
      (1 + dx C.X (graphFn γ C t₁ umC upC) 1 0 xCe ^ 2) ^ ((3 : ℝ) / 2)| ≤ Fc.m2 := by
    refine (abs_curv_le _ _).trans ?_
    have e := dx_zero (X := C.X) (γ := γ) (C := C) hmaC hpbC 2 xCe
    exact le_of_eq_of_le (congrArg abs e) (hDC.curv xCe hxCeI)
  set KM0 := dx M.X (graphFn γ M t₁ umM upM) 2 0 xe / (1 + dx M.X (graphFn γ M t₁ umM upM) 1 0 xe ^ 2) ^
    ((3 : ℝ) / 2) with hKM0
  have hKM0b : |KM0| ≤ M.L / C.L * Fc.m2 := by
    have e : KM0 = M.L / C.L * (dx C.X (graphFn γ C t₁ umC upC) 2 0 xCe /
        (1 + dx C.X (graphFn γ C t₁ umC upC) 1 0 xCe ^ 2) ^ ((3 : ℝ) / 2)) := by
      rw [hcl0]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hKC0 (by positivity)
  have hslM0 : |dx M.X (graphFn γ M t₁ umM upM) 1 0 xe| ≤ 0.08 := hg0sl xe hxe
  have hg2e := abs_g2_le hslM0 hKM0b
  -- Cauchy–Schwarz between `x_e` and `x_M`
  have hl2 : ∫ x in (-M.X)..M.X, iteratedDerivWithin 3 g0 (Icc (-M.X) M.X) x ^ 2 ≤ Fm.n3 ^ 2 := by
    show ∫ x in (-M.X)..M.X, dx M.X (graphFn γ M t₁ umM upM) 3 0 x ^ 2 ≤ Fm.n3 ^ 2
    simp only [dx_zero hmaM hpbM]
    exact hDM.l2
  have hcs : |dx M.X (graphFn γ M t₁ umM upM) 2 0 xm - dx M.X (graphFn γ M t₁ umM upM) 2 0 xe| ≤
      √Δ * Fm.n3 := by
    rcases le_total xe xm with h | h
    · have := deriv_cs (by linarith) hg0s hn3 hl2 hxe hxmX h
      refine this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hn3)
      have := abs_le.1 hdx'; linarith
    · have := deriv_cs (by linarith) hg0s hn3 hl2 hxmX hxe h
      rw [abs_sub_comm]
      refine this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hn3)
      have := abs_le.1 hdx'; linarith
  have hd2' := hd2 τM hτM xm hxm
  have hKM : |dx M.X (graphFn γ M t₁ umM upM) 2 τM xm /
      (1 + dx M.X (graphFn γ M t₁ umM upM) 1 τM xm ^ 2) ^ ((3 : ℝ) / 2)| ≤
      p32 (sq1 0.08) * (M.L / C.L * Fc.m2) + √Δ * Fm.n3 + d2 := by
    refine (abs_curv_le _ _).trans ?_
    have t1 := abs_sub_abs_le_abs_sub (dx M.X (graphFn γ M t₁ umM upM) 2 τM xm)
      (dx M.X (graphFn γ M t₁ umM upM) 2 0 xm)
    have t2 := abs_sub_abs_le_abs_sub (dx M.X (graphFn γ M t₁ umM upM) 2 0 xm)
      (dx M.X (graphFn γ M t₁ umM upM) 2 0 xe)
    linarith
  rw [hcl, abs_mul, abs_of_pos (div_pos hLC hLM)]
  have hp32 : 0 ≤ p32 (sq1 0.08) := by unfold p32 sq1; positivity
  calc C.L / M.L * |_| ≤ C.L / M.L * (p32 (sq1 0.08) * (M.L / C.L * Fc.m2) + √Δ * Fm.n3 + d2) :=
        mul_le_mul_of_nonneg_left hKM (by positivity)
    _ = p32 (sq1 0.08) * Fc.m2 + C.L / M.L * (d2 + Fm.n3 * √Δ) := by field_simp; ring
    _ ≤ _ := by linarith

end member

end CWFlow.Hairclip.Zone3V2.Cone
