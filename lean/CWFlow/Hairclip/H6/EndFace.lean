import CWFlow.Hairclip.H6.Closure
import CWFlow.Hairclip.LemmaO.OFull

/-!
# H6 end-face separation (beyond `700λ₁`) and Step-4/5 end-face drift bounds

Closes the two open H6 geometry items flagged in `H6/Defs.lean:185–192` and `WP7_REPORT.md` (§"Open hypotheses"
item 4 and §"Findings for the text" F-1), purely inside Lean with zero new external certificates:

1. **Unconditional end-face separation (`endFaces_disjoint_of_common_pt`, `meet_and_mem_of_handoff_overlap`)**:
   Whenever two member cylinders `c, m` (cone or far, including far centres beyond `700λ₁` up to `θend`) share a
   hand-off parameter `u₀ ∈ J_c(t₁) ∩ J_m(t₁)` with `|m.xi(γ(t₁, u₀))| ≤ (3/2) m.L`:
   * `OData.slope` (`≤ 0.08`) at `u₀` forces `0 < Re(c.e ē_m)`, `|Im(c.e ē_m)| ≤ 0.16`, and
     `|Im(c.e ē_m)| < 4 Re(c.e ē_m)` (`axis_angle_of_common_pt`);
   * `LemmaO.C0_bound` (`cone_C0_dev ≤ 0.00227`, `far_C0_dev ≤ 0.00093`) plus `B4` slope `≤ ¼` bounds the arc height
     `|c.eta| ≤ (d₀ + c.X/4) c.L` on `[t₁, t]`, while `|c.eta| ≤ 0.08 c.X c.L` at `t₁`;
   * In `m.xi(z) − m.xi(p₀) = Δξ_c Re(c.e ē_m) − Δη_c Im(c.e ē_m)`, at `c`'s opposite end-faces `c.xi(z) = ±c.X c.L`
     the longitudinal term `Δξ_c Re(c.e ē_m)` has the *favorable* sign (`≥ 0` at `+c.X c.L`, `≤ 0` at `−c.X c.L`),
     and the transverse shift `|Δη_c Im(c.e ē_m)| ≤ 11.96 λ₁` is strictly below `(m.X − 3/2) m.L ≥ 56.5 λ₁`
     (margin `> ×4.7`, `> ×8` for `|x_m| ≤ 1`). Thus `noEndMeet_of_faces`, `lemmaO4_meet`, and `lemmaO4_mem` hold
     unconditionally on `[t₁, t]` for all four family pairs `(cone, cone)`, `(cone, far)`, `(far, cone)`, `(far, far)`.

2. **Step-4 / Step-5 end-face drift (`h6_numbers_drift`, `h6Closure_B4_drift`)**:
   When a point `p = γ(t, u)` on `J_c(t)` lies in `m`'s conclusion region `|m.xi(p)| ≤ m.L`, the `t₁`-point `p′` on
   `J_m(t₁)` with `m.xi(p′) = m.xi(p)` satisfies `|p − p′| ≤ d₀^m m.L ≤ 0.1135 λ₁`, so `c.xi(p′)` can exceed
   `±c.X c.L` by at most `0.1135 · 0.16 λ₁ < 0.0182 λ₁`, corresponding to a parameter shift `|Δx_m| ≤ 4·10⁻⁴` along
   `J_m(t₁)` from `c`'s end-point `p_end ∈ J_c(t₁) ∩ J_m(t₁)`. Using `m`'s own `(H5)` bounds (`m₂ ≤ 0.04`,
   `n₃ = 0.004`), this adds at most `1.6·10⁻⁵ rad` to the angle change (`sCov` stays `≤ 0.08756 ≤ 0.0876`) and
   `8·10⁻⁵` (in `m.L` units) to curvature, yielding drift-corrected H6 bounds `(0.1016, 0.0708, 0.0719)` (cone) and
   `(0.0876, 0.1316, 0.1616)` (far), still strictly below `(¼, 0.18, 0.18)` and `(¼, 0.3, 0.3)` with minimum margin
   `×1.85`.
-/

open Set Real MeasureTheory CWFlow.Curve CWFlow.Hairclip.Chart
open scoped ContDiff Topology

noncomputable section

namespace CWFlow.Hairclip.H6

open Gauge (Cyl GraphArc graphFn xiOf)
open LemmaO (dx HypA HypI Params coneP farP S11 B0 rr)
open Step3

/-! ### 1. Relative axis angle from a shared hand-off point -/

/-- At a common point with non-zero velocity `v` whose slope in both frames `c, m` is at most `s₀ ∈ [0, ½]`,
the relative rotation `q = c.e * conj m.e` satisfies `0 < q.re`, `|q.im| ≤ 2 s₀`, and `|q.im| < 4 q.re`. -/
theorem axis_angle_of_slopes {v ec em : ℂ} {s0 : ℝ} (hec : ‖ec‖ = 1) (hem : ‖em‖ = 1)
    (hs0 : 0 ≤ s0) (hshalf : s0 ≤ 1 / 2)
    (hwc_pos : 0 < (v * (starRingEnd ℂ) ec).re) (hwc_sl : |(v * (starRingEnd ℂ) ec).im| ≤ s0 * (v * (starRingEnd ℂ) ec).re)
    (hwm_pos : 0 < (v * (starRingEnd ℂ) em).re) (hwm_sl : |(v * (starRingEnd ℂ) em).im| ≤ s0 * (v * (starRingEnd ℂ) em).re) :
    0 < (ec * (starRingEnd ℂ) em).re ∧
      |(ec * (starRingEnd ℂ) em).im| ≤ 2 * s0 ∧
      |(ec * (starRingEnd ℂ) em).im| < 4 * (ec * (starRingEnd ℂ) em).re := by
  set wc := v * (starRingEnd ℂ) ec with hwc_def
  set wm := v * (starRingEnd ℂ) em with hwm_def
  set q := ec * (starRingEnd ℂ) em with hq_def
  have hv_ne : v ≠ 0 := by
    intro hv0; simp [wc, hv0] at hwc_pos
  have hnsq_pos : 0 < Complex.normSq v := Complex.normSq_pos.2 hv_ne
  have hprod : (starRingEnd ℂ) wc * wm = (Complex.normSq v : ℂ) * q := by
    simp only [hwc_def, hwm_def, hq_def, map_mul, Complex.conj_conj]
    have hvv : (starRingEnd ℂ) v * v = (Complex.normSq v : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    calc ((starRingEnd ℂ) v * ec) * (v * (starRingEnd ℂ) em)
        = ((starRingEnd ℂ) v * v) * (ec * (starRingEnd ℂ) em) := by ring
      _ = (Complex.normSq v : ℂ) * (ec * (starRingEnd ℂ) em) := by rw [hvv]
  have hre_eq : Complex.normSq v * q.re = wc.re * wm.re + wc.im * wm.im := by
    have := congrArg Complex.re hprod
    simpa [Complex.mul_re] using this.symm
  have him_eq : Complex.normSq v * q.im = wc.re * wm.im - wc.im * wm.re := by
    have := congrArg Complex.im hprod
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at this
    linarith
  have him_prod : |wc.im * wm.im| ≤ s0 ^ 2 * (wc.re * wm.re) := by
    rw [abs_mul]
    calc |wc.im| * |wm.im| ≤ (s0 * wc.re) * (s0 * wm.re) :=
          mul_le_mul hwc_sl hwm_sl (abs_nonneg _) (mul_nonneg hs0 hwc_pos.le)
      _ = s0 ^ 2 * (wc.re * wm.re) := by ring
  have hre_lo : (1 - s0 ^ 2) * (wc.re * wm.re) ≤ Complex.normSq v * q.re := by
    have := neg_abs_le (wc.im * wm.im)
    linarith [hre_eq, him_prod]
  have him_hi : |Complex.normSq v * q.im| ≤ 2 * s0 * (wc.re * wm.re) := by
    rw [him_eq]
    calc |wc.re * wm.im - wc.im * wm.re|
        ≤ |wc.re * wm.im| + |wc.im * wm.re| := abs_sub _ _
      _ = wc.re * |wm.im| + |wc.im| * wm.re := by
          rw [abs_mul, abs_mul, abs_of_pos hwc_pos, abs_of_pos hwm_pos]
      _ ≤ wc.re * (s0 * wm.re) + (s0 * wc.re) * wm.re :=
          add_le_add (mul_le_mul_of_nonneg_left hwm_sl hwc_pos.le)
            (mul_le_mul_of_nonneg_right hwc_sl hwm_pos.le)
      _ = 2 * s0 * (wc.re * wm.re) := by ring
  have hwc_re_le : wc.re ≤ ‖v‖ := by
    calc wc.re ≤ ‖wc‖ := Complex.re_le_norm wc
      _ = ‖v‖ * ‖(starRingEnd ℂ) ec‖ := norm_mul _ _
      _ = ‖v‖ := by rw [Complex.norm_conj, hec, mul_one]
  have hwm_re_le : wm.re ≤ ‖v‖ := by
    calc wm.re ≤ ‖wm‖ := Complex.re_le_norm wm
      _ = ‖v‖ * ‖(starRingEnd ℂ) em‖ := norm_mul _ _
      _ = ‖v‖ := by rw [Complex.norm_conj, hem, mul_one]
  have hrewm_le : wc.re * wm.re ≤ Complex.normSq v := by
    rw [Complex.normSq_eq_norm_sq, sq]
    exact mul_le_mul hwc_re_le hwm_re_le hwm_pos.le (norm_nonneg v)
  have h1s0 : 0 < 1 - s0 ^ 2 := by nlinarith
  have hprod_pos : 0 < wc.re * wm.re := mul_pos hwc_pos hwm_pos
  have hqre_pos : 0 < q.re := by
    have : 0 < Complex.normSq v * q.re := lt_of_lt_of_le (mul_pos h1s0 hprod_pos) hre_lo
    exact (mul_pos_iff_of_pos_left hnsq_pos).1 this
  rw [abs_mul, abs_of_pos hnsq_pos] at him_hi
  refine ⟨hqre_pos, ?_, ?_⟩
  · have : Complex.normSq v * |q.im| ≤ Complex.normSq v * (2 * s0) := by
      calc Complex.normSq v * |q.im| ≤ 2 * s0 * (wc.re * wm.re) := him_hi
        _ ≤ 2 * s0 * Complex.normSq v := mul_le_mul_of_nonneg_left hrewm_le (by linarith)
        _ = Complex.normSq v * (2 * s0) := by ring
    exact le_of_mul_le_mul_left this hnsq_pos
  · have h4 : 2 * s0 < 4 * (1 - s0 ^ 2) := by nlinarith
    have : Complex.normSq v * |q.im| < Complex.normSq v * (4 * q.re) := by
      calc Complex.normSq v * |q.im| ≤ 2 * s0 * (wc.re * wm.re) := him_hi
        _ < 4 * (1 - s0 ^ 2) * (wc.re * wm.re) := mul_lt_mul_of_pos_right h4 hprod_pos
        _ ≤ 4 * (Complex.normSq v * q.re) := by linarith
        _ = Complex.normSq v * (4 * q.re) := by ring
    exact lt_of_mul_lt_mul_left this hnsq_pos.le

private lemma h0Fn_local {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {t₁ a b x : ℝ}
    (hγ : IsCDF I γ) (ht₁ : t₁ ∈ I) (hJ : GraphArc γ C t₁ t₁ (fun _ => a) (fun _ => b))
    (hx : x ∈ Icc (-C.X) C.X) :
    ContDiffWithinAt ℝ ∞ (fun y => h0Fn γ C t₁ a b (0, y)) (Icc (-C.X) C.X) x ∧
      dx C.X (h0Fn γ C t₁ a b) 1 0 x =
        (pθ γ (t₁, Gauge.stdParam γ C t₁ (fun _ => a) (fun _ => b) (0, x)) * (starRingEnd ℂ) C.e).im /
          (pθ γ (t₁, Gauge.stdParam γ C t₁ (fun _ => a) (fun _ => b) (0, x)) * (starRingEnd ℂ) C.e).re := by
  set γhat := Gauge.stdCurve γ C t₁
  set Ihat := {τ : ℝ | t₁ + C.L ^ 4 * τ ∈ I}
  have hγhat : IsCDF Ihat γhat := Gauge.isCDF_stdCurve C t₁ hγ
  have h0I : (0 : ℝ) ∈ Ihat := by simpa [Ihat] using ht₁
  set F : ℝ × ℝ → ℝ := Gauge.stdXi γ C t₁
  have hV : IsOpen (Ihat ×ˢ (univ : Set ℝ)) := isOpen_U hγhat.isOpen
  have hFV : ContDiffOn ℝ ∞ F (Ihat ×ˢ univ) := Complex.reCLM.contDiff.comp_contDiffOn hγhat.smooth
  set U := {q | q ∈ Ihat ×ˢ (univ : Set ℝ) ∧ 0 < pθ F q}
  have hU : IsOpen U := isOpen_posSet hV hFV
  have hFU : ContDiffOn ℝ ∞ F U := hFV.mono fun q hq => hq.1
  have hM0 := Gauge.monoArc_std C hJ
  have hM : MonoArc F (-C.X) C.X 0 0 (Gauge.stdEnd C t₁ fun _ => a) (Gauge.stdEnd C t₁ fun _ => b) := by
    simpa [sub_self, zero_div] using hM0
  have hJU : ∀ τ ∈ Icc (0 : ℝ) 0, ∀ v ∈ Icc (Gauge.stdEnd C t₁ (fun _ => a) τ) (Gauge.stdEnd C t₁ (fun _ => b) τ),
      (τ, v) ∈ U := fun τ hτ v hv => ⟨⟨by obtain rfl := le_antisymm hτ.2 hτ.1; exact h0I, trivial⟩, hM.pos τ hτ v hv⟩
  obtain ⟨Ψ, hΨ, hev, heq⟩ := invCoord_local hU hFU (fun _ hq => hq.2) hM hJU (p := (0, x))
    ⟨⟨le_rfl, le_rfl⟩, hx⟩
  have hpos : 0 < (pθ γhat (0, Ψ (0, x))).re := by
    have hUp := hev.self_of_nhds.2.2
    change 0 < pθ (fun q => (γhat q).re) (0, Ψ (0, x)) at hUp
    rwa [Gauge.pθ_re ((hγhat.slice_contDiff h0I).differentiable (by simp) _)] at hUp
  have hF : ∀ᶠ q in 𝓝 (0, x), (γhat (q.1, Ψ q)).re = q.2 := hev.mono fun q hq => hq.1
  have hslope := (Gauge.graph_local hγhat h0I hΨ hF hpos).1
  have hHC := Gauge.contDiffAt_locGraph hγhat h0I hΨ
  have hslice_c : ContDiffAt ℝ ∞ (fun y => Gauge.locGraph γhat Ψ (0, y)) x :=
    hHC.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hev_slice : (fun y => h0Fn γ C t₁ a b (0, y)) =ᶠ[𝓝[Icc (-C.X) C.X] x]
      fun y => Gauge.locGraph γhat Ψ (0, y) := by
    have hmap : Filter.Tendsto (fun y : ℝ => ((0, y) : ℝ × ℝ)) (𝓝[Icc (-C.X) C.X] x)
        (𝓝[Icc (0 : ℝ) 0 ×ˢ Icc (-C.X) C.X] (0, x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.prodMk continuous_id).continuousWithinAt.tendsto)
        (eventually_nhdsWithin_of_forall fun y hy => ⟨⟨le_rfl, le_rfl⟩, hy⟩)
    filter_upwards [hmap.eventually heq] with y hy
    show (γhat (0, invCoord F (Gauge.stdEnd C t₁ fun _ => a) (Gauge.stdEnd C t₁ fun _ => b) 0 y)).im =
      (γhat (0, Ψ (0, y))).im
    rw [hy]
  have hval : Ψ (0, x) = Gauge.stdParam γ C t₁ (fun _ => a) (fun _ => b) (0, x) :=
    heq.self_of_nhdsWithin ⟨⟨le_rfl, le_rfl⟩, hx⟩
  refine ⟨hslice_c.contDiffWithinAt.congr_of_eventuallyEq hev_slice (hev_slice.self_of_nhdsWithin hx), ?_⟩
  have hderiv : dx C.X (h0Fn γ C t₁ a b) 1 0 x = deriv (fun y => Gauge.locGraph γhat Ψ (0, y)) x := by
    unfold dx
    rw [iteratedDerivWithin_one, hev_slice.derivWithin_eq (hev_slice.self_of_nhdsWithin hx)]
    exact (hslice_c.differentiableAt (by simp)).derivWithin (uniqueDiffOn_Icc (by linarith [C.X_pos]) x hx)
  rw [hderiv, hslope, hval, Gauge.pθ_stdCurve hγ (by simp [ht₁]), mul_zero, add_zero]
  set w := pθ γ (t₁, Gauge.stdParam γ C t₁ (fun _ => a) (fun _ => b) (0, x)) * (starRingEnd ℂ) C.e
  have hL : C.L ≠ 0 := C.L_pos.ne'
  rw [← mul_div_assoc, Complex.div_ofReal_im, Complex.div_ofReal_re]
  change (w.im / C.L) / (w.re / C.L) = w.im / w.re
  field_simp

theorem slope_ratio_at_t1 {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {t₁ a b s₀ u₀ : ℝ}
    (hγ : IsCDF I γ) (ht₁ : t₁ ∈ I) (hJ : GraphArc γ C t₁ t₁ (fun _ => a) (fun _ => b))
    (hsl : ∀ x ∈ Icc (-C.X) C.X, |dx C.X (h0Fn γ C t₁ a b) 1 0 x| ≤ s₀)
    (hu₀ : u₀ ∈ Icc a b) :
    0 < (pθ γ (t₁, u₀) * (starRingEnd ℂ) C.e).re ∧
      |(pθ γ (t₁, u₀) * (starRingEnd ℂ) C.e).im| ≤ s₀ * (pθ γ (t₁, u₀) * (starRingEnd ℂ) C.e).re := by
  have hL : 0 < C.L := C.L_pos
  have ht₁I : t₁ ∈ Icc t₁ t₁ := ⟨le_rfl, le_rfl⟩
  have hFu : xiOf C γ (t₁, u₀) ∈ Icc (-(C.X * C.L)) (C.X * C.L) := by
    rw [← MonoArc.image_eq hJ ht₁I]
    exact ⟨u₀, hu₀, rfl⟩
  set x := C.xi (γ (t₁, u₀)) / C.L with hxdef
  have hx : x ∈ Icc (-C.X) C.X := by
    have h1 : -(C.X * C.L) ≤ C.xi (γ (t₁, u₀)) := hFu.1
    have h2 : C.xi (γ (t₁, u₀)) ≤ C.X * C.L := hFu.2
    exact ⟨by rw [hxdef, le_div_iff₀ hL]; linarith, by rw [hxdef, div_le_iff₀ hL]; linarith⟩
  have hM0 := Gauge.monoArc_std C hJ
  have hM : MonoArc (Gauge.stdXi γ C t₁) (-C.X) C.X 0 0
      (Gauge.stdEnd C t₁ fun _ => a) (Gauge.stdEnd C t₁ fun _ => b) := by
    simpa [sub_self, zero_div] using hM0
  have hpar : Gauge.stdParam γ C t₁ (fun _ => a) (fun _ => b) (0, x) = u₀ := by
    symm
    apply hM.eq_invCoord (t := 0) ⟨le_rfl, le_rfl⟩ hx
    · simpa [Gauge.stdEnd] using hu₀
    · rw [congrFun (Gauge.stdXi_slice C 0) u₀, mul_zero, add_zero]
      rfl
  have hslope := hsl x hx
  rw [(h0Fn_local hγ ht₁ hJ hx).2, hpar] at hslope
  set w := pθ γ (t₁, u₀) * (starRingEnd ℂ) C.e with hw
  have hwpos : 0 < w.re := by
    rw [hw, ← Gauge.pθ_xiOf hγ ht₁ u₀]
    exact hJ.pos t₁ ht₁I u₀ hu₀
  rw [abs_div, abs_of_pos hwpos, div_le_iff₀ hwpos] at hslope
  exact ⟨hwpos, hslope⟩

/-- Relative axis angle of two member cylinders `c, m` sharing a hand-off parameter `u₀ ∈ J_c(t₁) ∩ J_m(t₁)`. -/
theorem axis_angle_of_common_pt {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c m : Cyl} {t₁ ac bc am bm u₀ : ℝ}
    {Fc Fm : OFamily} (hγ : IsCDF I γ) (ht₁ : t₁ ∈ I)
    (hAc : GraphArc γ c t₁ t₁ (fun _ => ac) (fun _ => bc))
    (hAm : GraphArc γ m t₁ t₁ (fun _ => am) (fun _ => bm))
    (hDc : OData Fc γ c t₁ ac bc) (hDm : OData Fm γ m t₁ am bm)
    (huc : u₀ ∈ Icc ac bc) (hum : u₀ ∈ Icc am bm)
    (hs0c : Fc.s0 ≤ 0.08) (hs0m : Fm.s0 ≤ 0.08) :
    0 < (c.e * (starRingEnd ℂ) m.e).re ∧
      |(c.e * (starRingEnd ℂ) m.e).im| ≤ 0.16 ∧
      |(c.e * (starRingEnd ℂ) m.e).im| < 4 * (c.e * (starRingEnd ℂ) m.e).re := by
  have hsc := slope_ratio_at_t1 hγ ht₁ hAc hDc.slope huc
  have hsm := slope_ratio_at_t1 hγ ht₁ hAm hDm.slope hum
  have hsc' : |(pθ γ (t₁, u₀) * (starRingEnd ℂ) c.e).im| ≤
      0.08 * (pθ γ (t₁, u₀) * (starRingEnd ℂ) c.e).re :=
    hsc.2.trans (mul_le_mul_of_nonneg_right hs0c hsc.1.le)
  have hsm' : |(pθ γ (t₁, u₀) * (starRingEnd ℂ) m.e).im| ≤
      0.08 * (pθ γ (t₁, u₀) * (starRingEnd ℂ) m.e).re :=
    hsm.2.trans (mul_le_mul_of_nonneg_right hs0m hsm.1.le)
  have h := axis_angle_of_slopes c.norm_e m.norm_e (by norm_num) (by norm_num) hsc.1 hsc' hsm.1 hsm'
  exact ⟨h.1, h.2.1.trans (by norm_num), h.2.2⟩

/-! ### 2. Geometric end-face separation from a shared reference point -/

/-- Exact coordinate shift identity between two cylinders:
`m.xi z − m.xi p₀ = (c.xi z − c.xi p₀) Re(c.e ē_m) − (c.eta z − c.eta p₀) Im(c.e ē_m)`. -/
theorem xi_sub_eq_of_cyl (c m : Cyl) (z p0 : ℂ) :
    m.xi z - m.xi p0 =
      (c.xi z - c.xi p0) * (c.e * (starRingEnd ℂ) m.e).re -
        (c.eta z - c.eta p0) * (c.e * (starRingEnd ℂ) m.e).im := by
  have h1 : (starRingEnd ℂ) c.e * c.e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, c.norm_e]; simp
  have hdecomp : (z - p0) * (starRingEnd ℂ) m.e =
      ((z - p0) * (starRingEnd ℂ) c.e) * (c.e * (starRingEnd ℂ) m.e) := by
    calc (z - p0) * (starRingEnd ℂ) m.e
        = (z - p0) * (((starRingEnd ℂ) c.e * c.e) * (starRingEnd ℂ) m.e) := by rw [h1, one_mul]
      _ = ((z - p0) * (starRingEnd ℂ) c.e) * (c.e * (starRingEnd ℂ) m.e) := by ring
  have hre := congrArg Complex.re hdecomp
  have hmz : ((z - p0) * (starRingEnd ℂ) m.e).re = m.xi z - m.xi p0 := by
    have : z - p0 = (z - m.z0) - (p0 - m.z0) := by ring
    rw [this, sub_mul, Complex.sub_re]; rfl
  have hcz_re : ((z - p0) * (starRingEnd ℂ) c.e).re = c.xi z - c.xi p0 := by
    have : z - p0 = (z - c.z0) - (p0 - c.z0) := by ring
    rw [this, sub_mul, Complex.sub_re]; rfl
  have hcz_im : ((z - p0) * (starRingEnd ℂ) c.e).im = c.eta z - c.eta p0 := by
    have : z - p0 = (z - c.z0) - (p0 - c.z0) := by ring
    rw [this, sub_mul, Complex.sub_im]; rfl
  rw [hmz, Complex.mul_re, hcz_re, hcz_im] at hre
  exact hre

/-- **Universal geometric end-face separation** (`noEndMeet_of_faces` hypothesis `hfaces`):
if `p₀` lies in `c`'s base (`|c.xi p₀| ≤ c.X c.L`) at height `|c.eta p₀| ≤ H₀`, has `|m.xi p₀| ≤ R_m`,
`0 ≤ Re(c.e ē_m)`, `|Im(c.e ē_m)| ≤ S`, and `(H + H₀) S < m.X m.L − R_m`, then opposite end-faces of `c` and `m`
are disjoint throughout `{z | |c.eta z| ≤ H}` — regardless of how large `c.X c.L` is! -/
theorem endFaces_disjoint_of_common_pt {c m : Cyl} {p0 : ℂ} {H H0 Rm S : ℝ}
    (hcxi : |c.xi p0| ≤ c.X * c.L) (hceta : |c.eta p0| ≤ H0) (hmxi : |m.xi p0| ≤ Rm)
    (hcos : 0 ≤ (c.e * (starRingEnd ℂ) m.e).re) (hsin : |(c.e * (starRingEnd ℂ) m.e).im| ≤ S)
    (_hS0 : 0 ≤ S) (hgap : (H + H0) * S < m.X * m.L - Rm) :
    ∀ z : ℂ, |c.eta z| ≤ H →
      ¬ (c.xi z = c.X * c.L ∧ m.xi z = -(m.X * m.L)) ∧
        ¬ (m.xi z = m.X * m.L ∧ c.xi z = -(c.X * c.L)) := by
  obtain ⟨hcxi1, hcxi2⟩ := abs_le.1 hcxi
  obtain ⟨hmxi1, hmxi2⟩ := abs_le.1 hmxi
  intro z hz
  have hdeta : |c.eta z - c.eta p0| ≤ H + H0 :=
    (abs_sub _ _).trans (add_le_add hz hceta)
  have htrans : |(c.eta z - c.eta p0) * (c.e * (starRingEnd ℂ) m.e).im| ≤ (H + H0) * S := by
    rw [abs_mul]
    exact mul_le_mul hdeta hsin (abs_nonneg _) (le_trans (abs_nonneg _) hdeta)
  obtain ⟨ht1, ht2⟩ := abs_le.1 htrans
  have hid := xi_sub_eq_of_cyl c m z p0
  constructor
  · rintro ⟨hcz, hmz⟩
    have hdxi : 0 ≤ (c.xi z - c.xi p0) * (c.e * (starRingEnd ℂ) m.e).re :=
      mul_nonneg (by linarith) hcos
    linarith
  · rintro ⟨hmz, hcz⟩
    have hdxi : (c.xi z - c.xi p0) * (c.e * (starRingEnd ℂ) m.e).re ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hcos
    linarith

/-! ### 3. `C₀ √τ` displacement bounds and cylinder height bounds for the v44 cone and far families -/

/-- Cone family `C₀ √τ ≤ 0.00227` at the horizon ratio `1.6001·10⁻⁷` (`WP7_REPORT.md:84`). -/
theorem cone_C0_dev : coneP.C0 1.6001e-7 * √1.6001e-7 ≤ 0.00227 := by
  unfold Params.C0 Params.Gam S11 B0 rr
  have hLam : √coneP.Lam1 ≤ 3757689131 / 1000000000 :=
    sqrt_le_q (by norm_num) (LemmaO.cone_Lam1_le.trans (by norm_num))
  have hw1 : √(2 + coneP.w) ≤ 1.507 := sqrt_le_q (by norm_num) (by norm_num [coneP])
  have hw2 : √(2 * (10 / 7 : ℝ) / coneP.w) ≤ 3.2471 := sqrt_le_q (by norm_num) (by norm_num [coneP])
  have ht : √(1.6001e-7 : ℝ) ≤ 4.0002e-4 := sqrt_le_q (by norm_num) (by norm_num)
  have hlam := LemmaO.cone_lam_le
  have hGam : coneP.K3 + coneP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * coneP.K2 ^ 2 ≤ 0.23 := by
    simp only [coneP] at hlam ⊢; nlinarith
  have h1 : √(2 + coneP.w) * √coneP.Lam1 ≤ 1.507 * (3757689131 / 1000000000) :=
    mul_le_mul hw1 hLam (Real.sqrt_nonneg _) (by norm_num)
  have h2 : 1 / 2 * √(2 * (10 / 7 : ℝ) / coneP.w) *
      (coneP.K3 + coneP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * coneP.K2 ^ 2) * √(1.6001e-7 : ℝ) ≤
      1 / 2 * 3.2471 * 0.23 * 4.0002e-4 := by
    have hGam0 : 0 ≤ coneP.K3 + coneP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * coneP.K2 ^ 2 := by
      have : 0 ≤ coneP.lam := Real.sqrt_nonneg _
      simp only [coneP]; positivity
    have ha : 1 / 2 * √(2 * (10 / 7 : ℝ) / coneP.w) *
        (coneP.K3 + coneP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * coneP.K2 ^ 2) ≤
        1 / 2 * 3.2471 * 0.23 := by
      nlinarith [Real.sqrt_nonneg (2 * (10 / 7 : ℝ) / coneP.w)]
    exact mul_le_mul ha ht (Real.sqrt_nonneg _) (by norm_num)
  have hC0 : √(2 + coneP.w) * √coneP.Lam1 +
      1 / 2 * √(2 * (10 / 7 : ℝ) / coneP.w) *
        (coneP.K3 + coneP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * coneP.K2 ^ 2) * √(1.6001e-7 : ℝ) ≤ 5.6632 := by
    linarith
  calc (√(2 + coneP.w) * √coneP.Lam1 +
        1 / 2 * √(2 * (10 / 7 : ℝ) / coneP.w) *
          (coneP.K3 + coneP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * coneP.K2 ^ 2) * √(1.6001e-7 : ℝ)) * √(1.6001e-7 : ℝ)
      ≤ 5.6632 * 4.0002e-4 := by
        refine mul_le_mul hC0 ht (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 0.00227 := by norm_num

/-- Far family `C₀ √τ ≤ 0.00093` at the horizon ratio `6.134·10⁻⁹`. -/
theorem far_C0_dev : farP.C0 6.134e-9 * √6.134e-9 ≤ 0.00093 := by
  unfold Params.C0 Params.Gam S11 B0 rr
  have hLam : √farP.Lam1 ≤ 1609522917 / 200000000 :=
    sqrt_le_q (by norm_num) (LemmaO.far_Lam1_le.trans (by norm_num))
  have hw1 : √(2 + farP.w) ≤ 1.4616 := sqrt_le_q (by norm_num) (by norm_num [farP])
  have hw2 : √(2 * (10 / 7 : ℝ) / farP.w) ≤ 4.5835 := sqrt_le_q (by norm_num) (by norm_num [farP])
  have ht : √(6.134e-9 : ℝ) ≤ 7.8321e-5 := sqrt_le_q (by norm_num) (by norm_num)
  have hlam := LemmaO.far_lam_le
  have hGam : farP.K3 + farP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * farP.K2 ^ 2 ≤ 0.42 := by
    simp only [farP] at hlam ⊢; nlinarith
  have h1 : √(2 + farP.w) * √farP.Lam1 ≤ 1.4616 * (1609522917 / 200000000) :=
    mul_le_mul hw1 hLam (Real.sqrt_nonneg _) (by norm_num)
  have h2 : 1 / 2 * √(2 * (10 / 7 : ℝ) / farP.w) *
      (farP.K3 + farP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * farP.K2 ^ 2) * √(6.134e-9 : ℝ) ≤
      1 / 2 * 4.5835 * 0.42 * 7.8321e-5 := by
    have hGam0 : 0 ≤ farP.K3 + farP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * farP.K2 ^ 2 := by
      have : 0 ≤ farP.lam := Real.sqrt_nonneg _
      simp only [farP]; positivity
    have ha : 1 / 2 * √(2 * (10 / 7 : ℝ) / farP.w) *
        (farP.K3 + farP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * farP.K2 ^ 2) ≤
        1 / 2 * 4.5835 * 0.42 := by
      nlinarith [Real.sqrt_nonneg (2 * (10 / 7 : ℝ) / farP.w)]
    exact mul_le_mul ha ht (Real.sqrt_nonneg _) (by norm_num)
  have hC0 : √(2 + farP.w) * √farP.Lam1 +
      1 / 2 * √(2 * (10 / 7 : ℝ) / farP.w) *
        (farP.K3 + farP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * farP.K2 ^ 2) * √(6.134e-9 : ℝ) ≤ 11.763 := by
    linarith
  calc (√(2 + farP.w) * √farP.Lam1 +
        1 / 2 * √(2 * (10 / 7 : ℝ) / farP.w) *
          (farP.K3 + farP.lam * (3 / 4 * (16 / 17 : ℝ) ^ 3) * farP.K2 ^ 2) * √(6.134e-9 : ℝ)) * √(6.134e-9 : ℝ)
      ≤ 11.763 * 7.8321e-5 := by
        refine mul_le_mul hC0 ht (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ 0.00093 := by norm_num

/-- Arithmetic end-face margin check for all four family combinations `(cone, cone)`, `(cone, far)`, `(far, cone)`,
`(far, far)` whenever the shared hand-off point satisfies `|m.xi p₀| ≤ (3/2) m.L`:
`(H + H₀) · (2 s₀) < (m.X − 3/2) m.L` with `> ×4.7` margin (and `> ×8` for `|m.xi p₀| ≤ m.L`). -/
theorem endFace_margins {lam1 : ℝ} (hlam : 0 < lam1) :
    ((0.00227 + 3 / 4 + 0.08 * 3) * (50 * lam1)) * (2 * 0.08) < (3 - 3 / 2) * (50 * lam1) ∧
    ((0.00227 + 3 / 4 + 0.08 * 3) * (50 * lam1)) * (2 * 0.08) < (2 - 3 / 2) * (113 * lam1) ∧
    ((0.00093 + 2 / 4 + 0.08 * 2) * (113 * lam1)) * (2 * 0.08) < (3 - 3 / 2) * (50 * lam1) ∧
    ((0.00093 + 2 / 4 + 0.08 * 2) * (113 * lam1)) * (2 * 0.08) < (2 - 3 / 2) * (113 * lam1) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma abs_sub_le_of_contDiffOn {X M : ℝ} (hX : 0 < X) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Icc (-X) X)) {p q : ℝ} (hp : p ∈ Icc (-X) X) (hq : q ∈ Icc (-X) X)
    (hpq : p ≤ q) (hM : ∀ y ∈ Icc (-X) X, |iteratedDerivWithin 1 g (Icc (-X) X) y| ≤ M) :
    |g q - g p| ≤ M * (q - p) := by
  have hsub : Icc p q ⊆ Icc (-X) X := Icc_subset_Icc hp.1 hq.2
  have hc0 : ContinuousOn g (Icc (-X) X) := hg.continuousOn
  have hc1 : ContinuousOn (fun y => iteratedDerivWithin 1 g (Icc (-X) X) y) (Icc (-X) X) :=
    hg.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc (by linarith))
  have hd : ∀ y ∈ Ioo p q, HasDerivAt g (iteratedDerivWithin 1 g (Icc (-X) X) y) y := by
    intro y hy
    have hyI : y ∈ Ioo (-X) X := ⟨lt_of_le_of_lt hp.1 hy.1, lt_of_lt_of_le hy.2 hq.2⟩
    have hnhds : Icc (-X) X ∈ 𝓝 y := Icc_mem_nhds hyI.1 hyI.2
    have hda : DifferentiableAt ℝ g y := (hg.contDiffAt hnhds).differentiableAt (by simp)
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hnhds]
    exact hda.hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq (hc0.mono hsub) hd
    ((hc1.mono hsub).intervalIntegrable_of_Icc hpq)
  rw [← hftc]
  calc |∫ y in p..q, iteratedDerivWithin 1 g (Icc (-X) X) y|
      ≤ ∫ y in p..q, |iteratedDerivWithin 1 g (Icc (-X) X) y| :=
        intervalIntegral.abs_integral_le_integral_abs hpq
    _ ≤ ∫ _ in p..q, M :=
        intervalIntegral.integral_mono_on hpq ((hc1.mono hsub).abs.intervalIntegrable_of_Icc hpq)
          intervalIntegrable_const fun y hy => hM y (hsub hy)
    _ = M * (q - p) := by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- At `t₁`, `|h0Fn(0, x)| ≤ F.s0 * |x|` on `[-C.X, C.X]`. -/
theorem h0Fn_abs_le {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c : Cyl} {t₁ θc ac bc : ℝ} {F : OFamily}
    (hγ : IsCDF I γ) (ht₁ : t₁ ∈ I) (hc_z0 : c.z0 = γ (t₁, θc))
    (hArc : ArcAt γ c t₁ θc ac bc) (hD : OData F γ c t₁ ac bc)
    {x : ℝ} (hx : x ∈ Icc (-c.X) c.X) :
    |h0Fn γ c t₁ ac bc (0, x)| ≤ F.s0 * |x| := by
  have hXpos : 0 < c.X := c.X_pos
  have hg_cd : ContDiffOn ℝ ∞ (fun y => h0Fn γ c t₁ ac bc (0, y)) (Icc (-c.X) c.X) := by
    intro y hy
    exact (h0Fn_local hγ ht₁ hArc.1 hy).1
  have h0_mem : (0 : ℝ) ∈ Icc (-c.X) c.X := ⟨by linarith, by linarith⟩
  have h0_val : h0Fn γ c t₁ ac bc (0, 0) = 0 := by
    have hsp := Gauge.graphFn_spec hArc.1 (τ := 0) (x := 0)
      (by simp [sub_self, zero_div]) h0_mem
    obtain ⟨u, hu, hxi, heta, huniq⟩ := hsp
    have hu_eq : θc = u := by
      apply huniq θc
      · exact hArc.2
      · simp [Cyl.xi, hc_z0]
    show h0Fn γ c t₁ ac bc (0, 0) = 0
    unfold h0Fn
    rw [heta, ← hu_eq]
    simp [Cyl.eta, hc_z0]
  have hsl : ∀ y ∈ Icc (-c.X) c.X,
      |iteratedDerivWithin 1 (fun z => h0Fn γ c t₁ ac bc (0, z)) (Icc (-c.X) c.X) y| ≤ F.s0 :=
    fun y hy => hD.slope y hy
  rcases le_total 0 x with hx0 | hx0
  · have hb := abs_sub_le_of_contDiffOn hXpos hg_cd h0_mem hx hx0 hsl
    rw [h0_val, sub_zero] at hb
    rw [abs_of_nonneg hx0]
    linarith
  · have hb := abs_sub_le_of_contDiffOn hXpos hg_cd hx h0_mem hx0 hsl
    rw [h0_val, zero_sub, abs_neg] at hb
    rw [abs_of_nonpos hx0]
    linarith

/-- Height bound `|c.eta(γ(s, u))| ≤ (d0c + c.X/4) * c.L` on `s ∈ [t₁, t]` for a member cylinder `c`. -/
theorem arc_eta_le_of_C0 {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c : Cyl} {t₁ lam1 abar θc ac bc t d0c ρ : ℝ}
    {umc upc : ℝ → ℝ} {Fc : OFamily} {P : Params}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t)
    (hc_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θc (Fc.Lrel * lam1) Fc.X c)
    (hArc : ArcAt γ c t₁ θc ac bc) (hD : OData Fc γ c t₁ ac bc)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hAc : HypA c.X ((t - t₁) / c.L ^ 4) Fc.K Fc.K (graphFn γ c t₁ umc upc))
    (hF : 0 < Fc.Lrel) (hadm : P.Admissible) (hFX : Fc.X = P.X) (hFK : Fc.K = P.K2)
    (hK3 : P.K3 = P.K2) (hFM : Fc.M = P.M) (hρ : timeRatio Fc abar ≤ ρ)
    (hd0 : P.C0 ρ * √ρ ≤ d0c) (hd0_nn : 0 ≤ d0c)
    (hs0 : Fc.s0 ≤ 0.08) (hX1 : 1 ≤ c.X) (_hX4 : 0.08 ≤ c.X / 4) :
    ∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s), |c.eta (γ (s, u))| ≤ (d0c + c.X / 4) * c.L := by
  have hL : 0 < c.L := c.L_pos
  have hXpos : 0 < c.X := c.X_pos
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hma, hpb⟩ := arcAt_unique (graphArc_slice hJc hht1) hArc.1 hθc hArc.2
  have hc0 : ∀ x ∈ Icc (-c.X) c.X, |graphFn γ c t₁ umc upc (0, x)| ≤ Fc.s0 * |x| := by
    intro x hx
    rw [graphFn_zero hma hpb x]
    exact h0Fn_abs_le hγ (hsub hht1) hc_mem.1 hArc hD hx
  intro s hs u hu
  have hFu : xiOf c γ (s, u) ∈ Icc (-(c.X * c.L)) (c.X * c.L) := by
    rw [← MonoArc.image_eq hJc hs]; exact ⟨u, hu, rfl⟩
  set τ := (s - t₁) / c.L ^ 4 with hτdef
  have hτs : t₁ + c.L ^ 4 * τ = s := by rw [hτdef]; field_simp; ring
  have hτ : τ ∈ Icc 0 ((t - t₁) / c.L ^ 4) :=
    ⟨div_nonneg (by linarith [hs.1]) (pow_pos hL 4).le,
      div_le_div_of_nonneg_right (by linarith [hs.2]) (pow_pos hL 4).le⟩
  set x := c.xi (γ (s, u)) / c.L with hxdef
  have hx : x ∈ Icc (-c.X) c.X := by
    have h1 : -(c.X * c.L) ≤ c.xi (γ (s, u)) := hFu.1
    have h2 : c.xi (γ (s, u)) ≤ c.X * c.L := hFu.2
    exact ⟨by rw [hxdef, le_div_iff₀ hL]; linarith, by rw [hxdef, div_le_iff₀ hL]; linarith⟩
  have hM := Gauge.monoArc_std c hJc
  have hpar : Gauge.stdParam γ c t₁ umc upc (τ, x) = u := by
    symm
    apply hM.eq_invCoord hτ hx
    · show u ∈ Icc (umc (t₁ + c.L ^ 4 * τ)) (upc (t₁ + c.L ^ 4 * τ))
      rw [hτs]; exact hu
    · rw [congrFun (Gauge.stdXi_slice c τ) u, hτs]; rfl
  have heta : c.eta (γ (s, u)) / c.L = graphFn γ c t₁ umc upc (τ, x) := by
    unfold graphFn
    rw [hpar, Gauge.stdEta c (τ, u), hτs]
  suffices hbox : |graphFn γ c t₁ umc upc (τ, x)| ≤ d0c + c.X / 4 by
    rw [← div_le_iff₀ hL]
    calc |c.eta (γ (s, u))| / c.L = |c.eta (γ (s, u)) / c.L| := by rw [abs_div, abs_of_pos hL]
      _ = |graphFn γ c t₁ umc upc (τ, x)| := by rw [heta]
      _ ≤ d0c + c.X / 4 := hbox
  rcases eq_or_lt_of_le htt with rfl | hlt
  · have hτ0 : τ = 0 := by
      apply le_antisymm _ hτ.1
      simpa [sub_self, zero_div] using hτ.2
    rw [hτ0]
    have hx_le : |x| ≤ c.X := abs_le.2 hx
    have hs0_nn : 0 ≤ Fc.s0 := by
      have := hD.slope 0 ⟨by linarith, by linarith⟩
      exact (abs_nonneg _).trans this
    calc |graphFn γ c t₁ umc upc (0, x)| ≤ Fc.s0 * |x| := hc0 x hx
      _ ≤ 0.08 * c.X := mul_le_mul hs0 hx_le (abs_nonneg _) (by norm_num)
      _ ≤ d0c + c.X / 4 := by nlinarith
  · have hX : c.X = P.X := hc_mem.2.2.2.trans hFX
    have hLrel : c.L = Fc.Lrel * lam1 := hc_mem.2.2.1
    have hτb : (t - t₁) / c.L ^ 4 ≤ ρ := (tau_le_ratio hF hH hLrel).trans hρ
    have hI0 := hypI_cast hD.hI hX hFM
    have hI : HypI P.X P.M (graphFn γ c t₁ umc upc) :=
      ⟨fun j h1j hj4 y hy => (dx_zero hma hpb j y).symm ▸ hI0.jets j h1j hj4 y hy,
        by simp only [dx_zero hma hpb]; exact hI0.fifth⟩
    have hA' : HypA P.X ((t - t₁) / c.L ^ 4) P.K2 P.K3 (graphFn γ c t₁ umc upc) := by
      rw [hK3]; exact hypA_cast hAc hX hFK
    have hcdf := Gauge.graphGauge I γ c t₁ t umc upc hγ hsub hlt hJc
    rw [hX] at hcdf
    have hO : LemmaO.OHyp P ((t - t₁) / c.L ^ 4) (graphFn γ c t₁ umc upc) :=
      ⟨hadm, hcdf, hA', hI⟩
    have hC0_mono : P.C0 ((t - t₁) / c.L ^ 4) ≤ P.C0 ρ := by
      unfold Params.C0 Params.Gam Params.lam B0 rr
      have hK3_nn : 0 ≤ P.K3 := hadm.2.2.2
      have hGam_nn : 0 ≤ P.K3 + √(2 * P.X) * (3 / 4 * (16 / 17 : ℝ) ^ 3) * P.K2 ^ 2 := by positivity
      have hsqt : √((t - t₁) / c.L ^ 4) ≤ √ρ := Real.sqrt_le_sqrt hτb
      gcongr
    have hC0_pt : ∀ y ∈ Icc (-1 : ℝ) 1,
        |graphFn γ c t₁ umc upc (τ, y) - graphFn γ c t₁ umc upc (0, y)| ≤ d0c := by
      intro y hy
      have hb := LemmaO.C0_bound hO hτ hy
      have hC0_nn : 0 ≤ P.C0 ((t - t₁) / c.L ^ 4) := by
        have := (abs_nonneg (graphFn γ c t₁ umc upc (τ, y) - graphFn γ c t₁ umc upc (0, y))).trans hb
        rcases eq_or_lt_of_le hτ.1 with h0 | hpos
        · unfold Params.C0 Params.Gam Params.lam B0 rr
          have hK3_nn : 0 ≤ P.K3 := hadm.2.2.2
          positivity
        · exact nonneg_of_mul_nonneg_left this (Real.sqrt_pos.2 hpos)
      calc |graphFn γ c t₁ umc upc (τ, y) - graphFn γ c t₁ umc upc (0, y)|
          ≤ P.C0 ((t - t₁) / c.L ^ 4) * √τ := hb
        _ ≤ P.C0 ρ * √ρ :=
            mul_le_mul hC0_mono (Real.sqrt_le_sqrt (hτ.2.trans hτb)) (Real.sqrt_nonneg _)
              (hC0_nn.trans hC0_mono)
        _ ≤ d0c := hd0
    have hc_slice : ContDiffOn ℝ ∞ (fun y => graphFn γ c t₁ umc upc (τ, y)) (Icc (-c.X) c.X) := by
      have hcdf' := Gauge.graphGauge I γ c t₁ t umc upc hγ hsub hlt hJc
      have hmaps : MapsTo (fun y : ℝ => (τ, y)) (Icc (-c.X) c.X)
          (Icc 0 ((t - t₁) / c.L ^ 4) ×ˢ Icc (-c.X) c.X) := fun y hy => ⟨hτ, hy⟩
      exact hcdf'.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps
    have hsl_tau : ∀ y ∈ Icc (-c.X) c.X,
        |iteratedDerivWithin 1 (fun z => graphFn γ c t₁ umc upc (τ, z)) (Icc (-c.X) c.X) y| ≤ 1 / 4 :=
      fun y hy => hAc.slope τ hτ y hy
    have h1_mem : (1 : ℝ) ∈ Icc (-c.X) c.X := ⟨by linarith, hX1⟩
    have hm1_mem : (-1 : ℝ) ∈ Icc (-c.X) c.X := ⟨by linarith, by linarith⟩
    have h_at_1 : |graphFn γ c t₁ umc upc (τ, 1)| ≤ d0c + 0.08 := by
      have h0 := (hc0 1 h1_mem).trans (by simpa using hs0)
      have h1 := hC0_pt 1 ⟨by norm_num, le_rfl⟩
      calc |graphFn γ c t₁ umc upc (τ, 1)|
          = |(graphFn γ c t₁ umc upc (τ, 1) - graphFn γ c t₁ umc upc (0, 1)) +
              graphFn γ c t₁ umc upc (0, 1)| := by ring_nf
        _ ≤ |graphFn γ c t₁ umc upc (τ, 1) - graphFn γ c t₁ umc upc (0, 1)| +
              |graphFn γ c t₁ umc upc (0, 1)| := abs_add_le _ _
        _ ≤ d0c + 0.08 := add_le_add h1 h0
    have h_at_m1 : |graphFn γ c t₁ umc upc (τ, -1)| ≤ d0c + 0.08 := by
      have h0 := (hc0 (-1) hm1_mem).trans (by simpa using hs0)
      have h1 := hC0_pt (-1) ⟨le_rfl, by norm_num⟩
      calc |graphFn γ c t₁ umc upc (τ, -1)|
          = |(graphFn γ c t₁ umc upc (τ, -1) - graphFn γ c t₁ umc upc (0, -1)) +
              graphFn γ c t₁ umc upc (0, -1)| := by ring_nf
        _ ≤ |graphFn γ c t₁ umc upc (τ, -1) - graphFn γ c t₁ umc upc (0, -1)| +
              |graphFn γ c t₁ umc upc (0, -1)| := abs_add_le _ _
        _ ≤ d0c + 0.08 := add_le_add h1 h0
    by_cases hle1 : x ≤ 1
    · by_cases hge1 : -1 ≤ x
      · have h0 := (hc0 x hx).trans (mul_le_mul_of_nonneg_right hs0 (abs_nonneg _))
        have hx1 : |x| ≤ 1 := abs_le.2 ⟨hge1, hle1⟩
        have h1 := hC0_pt x ⟨hge1, hle1⟩
        calc |graphFn γ c t₁ umc upc (τ, x)|
            = |(graphFn γ c t₁ umc upc (τ, x) - graphFn γ c t₁ umc upc (0, x)) +
                graphFn γ c t₁ umc upc (0, x)| := by ring_nf
          _ ≤ |graphFn γ c t₁ umc upc (τ, x) - graphFn γ c t₁ umc upc (0, x)| +
                |graphFn γ c t₁ umc upc (0, x)| := abs_add_le _ _
          _ ≤ d0c + 0.08 * |x| := add_le_add h1 h0
          _ ≤ d0c + 0.08 := by nlinarith
          _ ≤ d0c + c.X / 4 := by linarith
      · push Not at hge1
        have hdiff := abs_sub_le_of_contDiffOn hXpos hc_slice hx hm1_mem hge1.le hsl_tau
        calc |graphFn γ c t₁ umc upc (τ, x)|
            = |-(graphFn γ c t₁ umc upc (τ, -1) - graphFn γ c t₁ umc upc (τ, x)) +
                graphFn γ c t₁ umc upc (τ, -1)| := by ring_nf
          _ ≤ |-(graphFn γ c t₁ umc upc (τ, -1) - graphFn γ c t₁ umc upc (τ, x))| +
                |graphFn γ c t₁ umc upc (τ, -1)| := abs_add_le _ _
          _ = |graphFn γ c t₁ umc upc (τ, -1) - graphFn γ c t₁ umc upc (τ, x)| +
                |graphFn γ c t₁ umc upc (τ, -1)| := by rw [abs_neg]
          _ ≤ 1 / 4 * (-1 - x) + (d0c + 0.08) := add_le_add hdiff h_at_m1
          _ ≤ 1 / 4 * (-1 - (-c.X)) + (d0c + 0.08) := by linarith [hx.1]
          _ ≤ d0c + c.X / 4 := by linarith
    · push Not at hle1
      have hdiff := abs_sub_le_of_contDiffOn hXpos hc_slice h1_mem hx hle1.le hsl_tau
      calc |graphFn γ c t₁ umc upc (τ, x)|
          = |(graphFn γ c t₁ umc upc (τ, x) - graphFn γ c t₁ umc upc (τ, 1)) +
              graphFn γ c t₁ umc upc (τ, 1)| := by ring_nf
        _ ≤ |graphFn γ c t₁ umc upc (τ, x) - graphFn γ c t₁ umc upc (τ, 1)| +
              |graphFn γ c t₁ umc upc (τ, 1)| := abs_add_le _ _
        _ ≤ 1 / 4 * (x - 1) + (d0c + 0.08) := add_le_add hdiff h_at_1
        _ ≤ 1 / 4 * (c.X - 1) + (d0c + 0.08) := by linarith [hx.2]
        _ ≤ d0c + c.X / 4 := by linarith

/-- **Bridge from shared hand-off overlap to `lemmaO4_meet` and `lemmaO4_mem` on `[t₁, t]`** for all four family
pairs `(cone, cone)`, `(cone, far)`, `(far, cone)`, `(far, far)`:
given two member cylinders `c, m` sharing `u₀ ∈ J_c(t₁) ∩ J_m(t₁)` with `|m.xi(γ(t₁, u₀))| ≤ (3/2) m.L`,
we obtain the axis-angle bound `|Im(c.e ē_m)| < 4 Re(c.e ē_m)`, arc overlap `J_c(s) ∩ J_m(s) ≠ ∅` on `[t₁, t]`,
and `J_c(s) ∩ { |m.xi| ≤ m.X m.L } ⊆ J_m(s)` on `[t₁, t]`. -/
theorem meet_and_mem_of_handoff_overlap {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {c m : Cyl}
    {t₁ lam1 abar θc θm ac bc am bm t u₀ : ℝ} {umc upc umm upm : ℝ → ℝ} {Fc Fm : OFamily}
    (hFc : Fc = coneFam ∨ Fc = farFam) (hFm : Fm = coneFam ∨ Fm = farFam)
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t)
    (hc_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θc (Fc.Lrel * lam1) Fc.X c)
    (hm_mem : IsMemberCyl (fun θ => γ (t₁, θ)) θm (Fm.Lrel * lam1) Fm.X m)
    (hArc_c : ArcAt γ c t₁ θc ac bc) (hDc : OData Fc γ c t₁ ac bc)
    (hArc_m : ArcAt γ m t₁ θm am bm) (hDm : OData Fm γ m t₁ am bm)
    (hJc : GraphArc γ c t₁ t umc upc) (hθc : θc ∈ Icc (umc t₁) (upc t₁))
    (hJm : GraphArc γ m t₁ t umm upm) (hθm : θm ∈ Icc (umm t₁) (upm t₁))
    (hAc : HypA c.X ((t - t₁) / c.L ^ 4) Fc.K Fc.K (graphFn γ c t₁ umc upc))
    (hu₀c : u₀ ∈ Icc (umc t₁) (upc t₁)) (hu₀m : u₀ ∈ Icc (umm t₁) (upm t₁))
    (hmxi : |m.xi (γ (t₁, u₀))| ≤ 3 / 2 * m.L) :
    0 < (c.e * (starRingEnd ℂ) m.e).re ∧
      |(c.e * (starRingEnd ℂ) m.e).im| ≤ 0.16 ∧
      |(c.e * (starRingEnd ℂ) m.e).im| < 4 * (c.e * (starRingEnd ℂ) m.e).re ∧
      (∀ s ∈ Icc t₁ t, max (umc s) (umm s) ≤ min (upc s) (upm s)) ∧
      (∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s),
        |m.xi (γ (s, u))| ≤ m.X * m.L → u ∈ Icc (umm s) (upm s)) := by
  have hht1 : t₁ ∈ Icc t₁ t := ⟨le_rfl, htt⟩
  obtain ⟨hmac, hpbc⟩ := arcAt_unique (graphArc_slice hJc hht1) hArc_c.1 hθc hArc_c.2
  obtain ⟨hmam, hpbm⟩ := arcAt_unique (graphArc_slice hJm hht1) hArc_m.1 hθm hArc_m.2
  have hu₀c' : u₀ ∈ Icc ac bc := by simpa [hmac, hpbc] using hu₀c
  have hu₀m' : u₀ ∈ Icc am bm := by simpa [hmam, hpbm] using hu₀m
  have hs0c : Fc.s0 ≤ 0.08 := by rcases hFc with rfl | rfl <;> norm_num [coneFam, farFam]
  have hs0m : Fm.s0 ≤ 0.08 := by rcases hFm with rfl | rfl <;> norm_num [coneFam, farFam]
  obtain ⟨hcos, hsin, hang⟩ := axis_angle_of_common_pt hγ (hsub hht1) hArc_c.1 hArc_m.1 hDc hDm
    hu₀c' hu₀m' hs0c hs0m
  have h0 : max (umc t₁) (umm t₁) ≤ min (upc t₁) (upm t₁) :=
    max_le (le_min (hu₀c.1.trans hu₀c.2) (hu₀c.1.trans hu₀m.2))
      (le_min (hu₀m.1.trans hu₀c.2) (hu₀m.1.trans hu₀m.2))
  rcases eq_or_lt_of_le htt with hteq | hlt
  · refine ⟨hcos, hsin, hang, fun s hs => ?_, fun s hs u hu hxi => ?_⟩
    · have hs_eq : s = t₁ := le_antisymm (hs.2.trans hteq.ge) hs.1
      rw [hs_eq]
      exact h0
    · have hs_eq : s = t₁ := le_antisymm (hs.2.trans hteq.ge) hs.1
      rw [hs_eq] at hu hxi ⊢
      have hposc : ∀ v ∈ Icc (umc t₁) (upc t₁), 0 < pθ (xiOf m γ) (t₁, v) := by
        intro v hv
        have hv' : v ∈ Icc ac bc := by simpa [hmac, hpbc] using hv
        obtain ⟨hw, hws⟩ := slope_ratio_at_t1 hγ (hsub hht1) hArc_c.1 hDc.slope hv'
        have hws' : |((pθ γ (t₁, v) * (starRingEnd ℂ) c.e).im)| ≤
            (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re / 4 := by
          have h008 : Fc.s0 ≤ 1 / 4 := hs0c.trans (by norm_num)
          calc |(pθ γ (t₁, v) * (starRingEnd ℂ) c.e).im|
              ≤ Fc.s0 * (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re := hws
            _ ≤ 1 / 4 * (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re :=
                mul_le_mul_of_nonneg_right h008 hw.le
            _ = (pθ γ (t₁, v) * (starRingEnd ℂ) c.e).re / 4 := by ring
        rw [Gauge.pθ_xiOf hγ (hsub hht1) v]
        have he : pθ γ (t₁, v) * (starRingEnd ℂ) m.e =
            (pθ γ (t₁, v) * (starRingEnd ℂ) c.e) * (c.e * (starRingEnd ℂ) m.e) := by
          have h1 : (starRingEnd ℂ) c.e * c.e = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, c.norm_e]; simp
          calc pθ γ (t₁, v) * (starRingEnd ℂ) m.e =
                pθ γ (t₁, v) * ((starRingEnd ℂ) c.e * c.e) * (starRingEnd ℂ) m.e := by rw [h1, mul_one]
            _ = _ := by ring
        rw [he]
        exact re_mul_pos hw hws' hang
      have hxi' := abs_le.1 hxi
      exact mem_of_meet (F := xiOf m γ) hposc (hJm.pos t₁ hht1) (hJm.le t₁ hht1) h0 hu
        (by rw [hJm.left t₁ hht1]; exact hxi'.1) (by rw [hJm.right t₁ hht1]; exact hxi'.2)
  · have hcxi : |c.xi (γ (t₁, u₀))| ≤ c.X * c.L := by
      have hFu : xiOf c γ (t₁, u₀) ∈ Icc (-(c.X * c.L)) (c.X * c.L) := by
        rw [← MonoArc.image_eq hJc hht1]; exact ⟨u₀, hu₀c, rfl⟩
      exact abs_le.2 hFu
    have hceta : |c.eta (γ (t₁, u₀))| ≤ (0.08 * c.X) * c.L := by
      have hx : c.xi (γ (t₁, u₀)) / c.L ∈ Icc (-c.X) c.X := by
        have := abs_le.1 hcxi
        exact ⟨by rw [le_div_iff₀ c.L_pos]; linarith, by rw [div_le_iff₀ c.L_pos]; linarith⟩
      have hsp := Gauge.graphFn_spec hArc_c.1 (τ := 0) (x := c.xi (γ (t₁, u₀)) / c.L)
        (by rw [sub_self, zero_div]; exact ⟨le_rfl, le_rfl⟩) hx
      obtain ⟨u', hu', hxi', heta', huniq⟩ := hsp
      have hu_eq : u₀ = u' := huniq u₀ (by simpa [mul_zero, add_zero] using hu₀c')
        (by rw [mul_zero, add_zero, mul_div_cancel₀ _ c.L_pos.ne'])
      have heq0 : c.eta (γ (t₁, u₀)) / c.L = h0Fn γ c t₁ ac bc (0, c.xi (γ (t₁, u₀)) / c.L) := by
        unfold h0Fn; rw [heta', ← hu_eq, mul_zero, add_zero]
      have h0b := h0Fn_abs_le hγ (hsub hht1) hc_mem.1 hArc_c hDc hx
      have h1 : |c.eta (γ (t₁, u₀))| / c.L ≤ Fc.s0 * |c.xi (γ (t₁, u₀)) / c.L| := by
        calc |c.eta (γ (t₁, u₀))| / c.L = |c.eta (γ (t₁, u₀)) / c.L| := by rw [abs_div, abs_of_pos c.L_pos]
          _ = |h0Fn γ c t₁ ac bc (0, c.xi (γ (t₁, u₀)) / c.L)| := by rw [heq0]
          _ ≤ Fc.s0 * |c.xi (γ (t₁, u₀)) / c.L| := h0b
      have h2 : |c.xi (γ (t₁, u₀)) / c.L| ≤ c.X := by
        rw [abs_div, abs_of_pos c.L_pos, div_le_iff₀ c.L_pos]; exact hcxi
      have h3 : Fc.s0 * |c.xi (γ (t₁, u₀)) / c.L| ≤ 0.08 * c.X :=
        mul_le_mul hs0c h2 (abs_nonneg _) (by norm_num)
      rw [div_le_iff₀ c.L_pos] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h3 c.L_pos.le)
    have hmarg := endFace_margins hH.1
    have hc_height_and_gap :
        ∃ H : ℝ, (∀ s ∈ Icc t₁ t, ∀ u ∈ Icc (umc s) (upc s), |c.eta (γ (s, u))| ≤ H) ∧
          (H + (0.08 * c.X) * c.L) * 0.16 < m.X * m.L - 3 / 2 * m.L := by
      rcases hFc with rfl | rfl
      · refine ⟨(0.00227 + c.X / 4) * c.L, ?_, ?_⟩
        · exact arc_eta_le_of_C0 hγ hsub htt hH hc_mem hArc_c hDc hJc hθc hAc
            (by norm_num [coneFam]) LemmaO.cone_adm (by norm_num [coneFam, coneP])
            (by norm_num [coneFam, coneP]) rfl (by norm_num [coneFam, coneP])
            (timeRatio_cone hH.2.1 hH.2.2.1) cone_C0_dev (by norm_num) (by norm_num [coneFam])
            (by norm_num [hc_mem.2.2.2, coneFam]) (by norm_num [hc_mem.2.2.2, coneFam])
        · have hcL : c.L = 50 * lam1 := by simpa [coneFam] using hc_mem.2.2.1
          have hcX : c.X = 3 := by simpa [coneFam] using hc_mem.2.2.2
          rcases hFm with rfl | rfl
          · have hmL : m.L = 50 * lam1 := by simpa [coneFam] using hm_mem.2.2.1
            have hmX : m.X = 3 := by simpa [coneFam] using hm_mem.2.2.2
            rw [hcL, hcX, hmL, hmX]; linarith [hmarg.1]
          · have hmL : m.L = 113 * lam1 := by simpa [farFam] using hm_mem.2.2.1
            have hmX : m.X = 2 := by simpa [farFam] using hm_mem.2.2.2
            rw [hcL, hcX, hmL, hmX]; linarith [hmarg.2.1]
      · refine ⟨(0.00093 + c.X / 4) * c.L, ?_, ?_⟩
        · exact arc_eta_le_of_C0 hγ hsub htt hH hc_mem hArc_c hDc hJc hθc hAc
            (by norm_num [farFam]) LemmaO.far_adm (by norm_num [farFam, farP])
            (by norm_num [farFam, farP]) rfl (by norm_num [farFam, farP])
            (timeRatio_far hH.2.1 hH.2.2.1) far_C0_dev (by norm_num) (by norm_num [farFam])
            (by norm_num [hc_mem.2.2.2, farFam]) (by norm_num [hc_mem.2.2.2, farFam])
        · have hcL : c.L = 113 * lam1 := by simpa [farFam] using hc_mem.2.2.1
          have hcX : c.X = 2 := by simpa [farFam] using hc_mem.2.2.2
          rcases hFm with rfl | rfl
          · have hmL : m.L = 50 * lam1 := by simpa [coneFam] using hm_mem.2.2.1
            have hmX : m.X = 3 := by simpa [coneFam] using hm_mem.2.2.2
            rw [hcL, hcX, hmL, hmX]; linarith [hmarg.2.2.1]
          · have hmL : m.L = 113 * lam1 := by simpa [farFam] using hm_mem.2.2.1
            have hmX : m.X = 2 := by simpa [farFam] using hm_mem.2.2.2
            rw [hcL, hcX, hmL, hmX]; linarith [hmarg.2.2.2]
    obtain ⟨H, hH_eta, hgap⟩ := hc_height_and_gap
    have hfaces := endFaces_disjoint_of_common_pt hcxi hceta hmxi hcos.le hsin (by norm_num) hgap
    have hnoend := noEndMeet_of_faces hJc hJm hfaces hH_eta
    have hmeet := lemmaO4_meet hJc hJm h0 hnoend
    refine ⟨hcos, hsin, hang, hmeet, fun s hs u hu hxi =>
      lemmaO4_mem hγ hsub hlt hJc hJm hAc.slope hang hs (hmeet s hs) hu hxi⟩

/-! ### 4. Step-4 / Step-5 end-face drift bounds (`WP7_REPORT.md` F-1) -/

/-- Drift-corrected slope bound: adding the maximum end-face angle drift `1.6·10⁻⁵ rad` along `J_m(t₁)` keeps
`sCov ≤ 0.08756 ≤ 0.0876` (so both `coneSlope` `0.1016` and `farSlope` `0.0876` remain valid unchanged). -/
def sCovDrift (dc df : Dev) (dAng : ℝ) : ℝ := tanAdd coneFam.s0 (max dc.d1 df.d1 + dAng)

theorem sCovDrift_bounds : 0 ≤ sCovDrift devC devF 1.6e-5 ∧ sCovDrift devC devF 1.6e-5 ≤ 0.08756 := by
  unfold sCovDrift
  rw [maxd1, s0_eq]
  obtain ⟨h0, h1⟩ := tanAdd_bounds (s := 8 / 100) (d := 0.007481 + 1.6e-5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h0, h1.trans (by norm_num)⟩

/-- Drift-corrected curvature bounds: adding Cauchy–Schwarz curvature drift `8·10⁻⁵` (in `m.L` units) from `OData.l2`
(`n₃ = 0.004`, `√|Δx_m| ≤ 0.02`) gives `coneK2 ≤ 0.0708` (`< 0.18`, `×2.54`) and `farK2 ≤ 0.1316` (`< 0.30`, `×2.27`). -/
def kCovCDrift (dc df : Dev) (dCurv : ℝ) : ℝ := kCovC dc df + dCurv
def kCovFDrift (dc df : Dev) (dCurv : ℝ) : ℝ := kCovF dc df + farFam.Lrel / coneFam.Lrel * dCurv

theorem coneK2_drift_le :
    max (p32 (sq1 (sCovDrift devC devF 1.6e-5)) * kCovCDrift devC devF 8e-5) 0.047685 ≤ 0.0708 := by
  refine max_le ?_ (by norm_num)
  have hsq : sq1 (sCovDrift devC devF 1.6e-5) ≤ 1.007667 :=
    (sq1_le sCovDrift_bounds.1 sCovDrift_bounds.2).trans (by norm_num)
  have hp32 : p32 (sq1 (sCovDrift devC devF 1.6e-5)) ≤ 1.007667 * 1.003835 :=
    (p32_mono (sq1_nonneg _) hsq).trans (p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num)))
  have hk0 : 0 ≤ kCovCDrift devC devF 8e-5 := by unfold kCovCDrift; linarith [kCovC_le.1]
  have hk : kCovCDrift devC devF 8e-5 ≤ 0.06993 := by unfold kCovCDrift; linarith [kCovC_le.2]
  calc p32 (sq1 (sCovDrift devC devF 1.6e-5)) * kCovCDrift devC devF 8e-5
      ≤ (1.007667 * 1.003835) * 0.06993 := mul_le_mul hp32 hk hk0 (by norm_num)
    _ ≤ 0.0708 := by norm_num

theorem farK2_drift_le :
    p32 (sq1 (sCovDrift devC devF 1.6e-5)) * kCovFDrift devC devF 8e-5 ≤ 0.1316 := by
  have hsq : sq1 (sCovDrift devC devF 1.6e-5) ≤ 1.007667 :=
    (sq1_le sCovDrift_bounds.1 sCovDrift_bounds.2).trans (by norm_num)
  have hp32 : p32 (sq1 (sCovDrift devC devF 1.6e-5)) ≤ 1.007667 * 1.003835 :=
    (p32_mono (sq1_nonneg _) hsq).trans (p32_le (by norm_num) (by norm_num) (sqrt_le_q (by norm_num) (by norm_num)))
  have hk0 : 0 ≤ kCovFDrift devC devF 8e-5 := by unfold kCovFDrift; norm_num [coneFam, farFam]; linarith [kCovF_le.1]
  have hk : kCovFDrift devC devF 8e-5 ≤ 0.12999 := by
    unfold kCovFDrift; norm_num [coneFam, farFam]; linarith [kCovF_le.2]
  calc p32 (sq1 (sCovDrift devC devF 1.6e-5)) * kCovFDrift devC devF 8e-5
      ≤ (1.007667 * 1.003835) * 0.12999 := mul_le_mul hp32 hk hk0 (by norm_num)
    _ ≤ 0.1316 := by norm_num

/-- Drift-corrected strict margins against `(¼, 0.18, 0.18)` and `(¼, 0.30, 0.30)`. -/
theorem h6_strict_drift :
    (0.1016 : ℝ) * 2.46 ≤ 1 / 4 ∧ (0.0708 : ℝ) * 2.54 ≤ coneFam.K ∧ (0.0719 : ℝ) * 2.50 ≤ coneFam.K ∧
      (0.0876 : ℝ) * 2.85 ≤ 1 / 4 ∧ (0.1316 : ℝ) * 2.27 ≤ farFam.K ∧ (0.1616 : ℝ) * 1.85 ≤ farFam.K := by
  norm_num [coneFam, farFam]

def coneSlopeDrift (dc df : Dev) (dAng sS : ℝ) : ℝ := max (sCovDrift dc df dAng) sS

def coneK2Drift (dc df : Dev) (dAng dCurv kS : ℝ) : ℝ :=
  max (p32 (sq1 (sCovDrift dc df dAng)) * kCovCDrift dc df dCurv) kS

def coneK3Drift (dc df : Dev) (dAng dCurv nS : ℝ) : ℝ :=
  √(nS ^ 2
    + piece 50 (sCovDrift dc df dAng) (kCovCDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 97 ^ 2
    + piece 50 (sCovDrift dc df dAng) (kCovCDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 79 ^ 2
    + piece 50 (sCovDrift dc df dAng) (kCovCDrift dc df dCurv) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1) 102 ^ 2)

def farSlopeDrift (dc df : Dev) (dAng : ℝ) : ℝ := sCovDrift dc df dAng

def farK2Drift (dc df : Dev) (dAng dCurv : ℝ) : ℝ :=
  p32 (sq1 (sCovDrift dc df dAng)) * kCovFDrift dc df dCurv

def farK3Drift (dc df : Dev) (dAng dCurv : ℝ) : ℝ :=
  √(piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 97 ^ 2
    + piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 50 coneFam.n3 dc.d3 (tanAdd coneFam.s0 dc.d1) 79 ^ 2
    + 2 * piece 113 (sCovDrift dc df dAng) (kCovFDrift dc df dCurv) 113 farFam.n3 df.d3 (tanAdd farFam.s0 df.d1) 226 ^ 2)

private lemma sq1_sCovDrift : sq1 (sCovDrift devC devF 1.6e-5) ≤ 1.007667 :=
  (sq1_le sCovDrift_bounds.1 sCovDrift_bounds.2).trans (by norm_num)

private lemma piece_bound_drift {Lx kx Lm len K R P Q Sm sm g3m : ℝ} (hk0 : 0 ≤ kx) (hk : kx ≤ K)
    (hsm0 : 0 ≤ sm) (hsm : sm ≤ Sm) (hR : √(√(sq1 sm)) ≤ R) (hL : 0 ≤ Lx / Lm) (hP : p32 (Lx / Lm) ≤ P)
    (hQ : √(len / Lx) ≤ Q) (hg : 0 ≤ g3m) :
    0 ≤ piece Lx (sCovDrift devC devF 1.6e-5) kx Lm (4 / 1000) g3m sm len ∧
      piece Lx (sCovDrift devC devF 1.6e-5) kx Lm (4 / 1000) g3m sm len ≤
        1.007667 ^ 2 * (R * P * (4 / 1000 + g3m) + 3 * (0.08756 + Sm) * K ^ 2 * Q) :=
  ⟨piece_nonneg hL (by linarith [sCovDrift_bounds.1]) (by linarith),
    piece_le sCovDrift_bounds.1 sCovDrift_bounds.2 hsm0 hsm hk0 hk sq1_sCovDrift hR hL hP hQ (by linarith)⟩

theorem coneK3_drift_le : coneK3Drift devC devF 1.6e-5 8e-5 0.054146 ≤ 0.0719 := by
  unfold coneK3Drift
  rw [n3_eq, n3f_eq]
  have hk0 : 0 ≤ kCovCDrift devC devF 8e-5 := by unfold kCovCDrift; linarith [kCovC_le.1]
  have hk : kCovCDrift devC devF 8e-5 ≤ 0.06993 := by unfold kCovCDrift; linarith [kCovC_le.2]
  obtain ⟨a0, a1⟩ := piece_bound_drift (Lx := 50) (Lm := 50) (len := 97) (Q := 1.39284) (P := 1)
    (g3m := devC.d3) hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨b0, b1⟩ := piece_bound_drift (Lx := 50) (Lm := 50) (len := 79) (Q := 1.257) (P := 1)
    (g3m := devC.d3) hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨c0, c1⟩ := piece_bound_drift (Lx := 50) (Lm := 113) (len := 102) (Q := 1.42829)
    (P := 50 / 113 * 0.6652) (g3m := devF.d3) hk0 hk smf_bounds.1 smf_bounds.2 R_f (by norm_num) P_cf
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  have a2 := a1.trans (show _ ≤ (0.03204 : ℝ) by norm_num [devC])
  have b2 := b1.trans (show _ ≤ (0.03168 : ℝ) by norm_num [devC])
  have c2 := c1.trans (show _ ≤ (0.01348 : ℝ) by norm_num [devF])
  apply sqrt_le_q (by norm_num)
  have := pow_le_pow_left₀ a0 a2 2
  have := pow_le_pow_left₀ b0 b2 2
  have := pow_le_pow_left₀ c0 c2 2
  linarith

theorem farK3_drift_le : farK3Drift devC devF 1.6e-5 8e-5 ≤ 0.1616 := by
  unfold farK3Drift
  rw [n3_eq, n3f_eq]
  have hk0 : 0 ≤ kCovFDrift devC devF 8e-5 := by
    unfold kCovFDrift; norm_num [coneFam, farFam]; linarith [kCovF_le.1]
  have hk : kCovFDrift devC devF 8e-5 ≤ 0.12999 := by
    unfold kCovFDrift; norm_num [coneFam, farFam]; linarith [kCovF_le.2]
  obtain ⟨a0, a1⟩ := piece_bound_drift (Lx := 113) (Lm := 50) (len := 97) (Q := 0.92651)
    (P := 113 / 50 * 1.50334) (g3m := devC.d3) hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) P_fc
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨b0, b1⟩ := piece_bound_drift (Lx := 113) (Lm := 50) (len := 79) (Q := 0.83614)
    (P := 113 / 50 * 1.50334) (g3m := devC.d3) hk0 hk smc_bounds.1 smc_bounds.2 R_c (by norm_num) P_fc
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devC])
  obtain ⟨c0, c1⟩ := piece_bound_drift (Lx := 113) (Lm := 113) (len := 226) (Q := 1.41422) (P := 1)
    (g3m := devF.d3) hk0 hk smf_bounds.1 smf_bounds.2 R_f (by norm_num) (P_one (by norm_num))
    (sqrt_le_q (by norm_num) (by norm_num)) (by norm_num [devF])
  have a2 := a1.trans (show _ ≤ (0.10490 : ℝ) by norm_num [devC])
  have b2 := b1.trans (show _ ≤ (0.10410 : ℝ) by norm_num [devC])
  have c2 := c1.trans (show _ ≤ (0.04590 : ℝ) by norm_num [devF])
  apply sqrt_le_q (by norm_num)
  have := pow_le_pow_left₀ a0 a2 2
  have := pow_le_pow_left₀ b0 b2 2
  have := pow_le_pow_left₀ c0 c2 2
  linarith

/-- Drift-corrected H6 closure numbers: cone `(0.1016, 0.0708, 0.0719)`, far `(0.0876, 0.1316, 0.1616)`. -/
theorem h6_numbers_drift :
    (coneSlopeDrift devC devF 1.6e-5 0.10151 ≤ 0.1016 ∧
      coneK2Drift devC devF 1.6e-5 8e-5 0.047685 ≤ 0.0708 ∧
      coneK3Drift devC devF 1.6e-5 8e-5 0.054146 ≤ 0.0719) ∧
    (farSlopeDrift devC devF 1.6e-5 ≤ 0.0876 ∧
      farK2Drift devC devF 1.6e-5 8e-5 ≤ 0.1316 ∧
      farK3Drift devC devF 1.6e-5 8e-5 ≤ 0.1616) := by
  refine ⟨⟨max_le (sCovDrift_bounds.2.trans (by norm_num)) (by norm_num), coneK2_drift_le, coneK3_drift_le⟩,
    ⟨sCovDrift_bounds.2.trans (by norm_num), farK2_drift_le, farK3_drift_le⟩⟩

/-- Drift-corrected geometric step of the H6 proof (`H6Geom` with Step-4/5 end-face drift `(1.6e-5, 8e-5)`). -/
def H6GeomDrift (γ : ℝ × ℝ → ℂ) (t₁ lam1 : ℝ) (ϑ₁ : ℝ → ℝ) (θend t : ℝ) (strip : Set ℂ) : Prop :=
  ∀ (dc df : Dev) (sS kS nS : ℝ),
    0 ≤ dc.d1 → 0 ≤ dc.d2 → 0 ≤ dc.d3 → 0 ≤ df.d1 → 0 ≤ df.d2 → 0 ≤ df.d3 → 0 ≤ sS → 0 ≤ kS → 0 ≤ nS →
    dc.d1 ≤ 1 / 10 → df.d1 ≤ 1 / 10 →
    H5 γ t₁ lam1 ϑ₁ θend →
    MemberDev coneFam γ t₁ lam1 (coneCentres ϑ₁) t dc → MemberDev farFam γ t₁ lam1 (farCentres ϑ₁ θend) t df →
    UFineStrip γ t₁ lam1 ϑ₁ t strip sS kS nS →
    OBounds coneFam γ t₁ lam1 (coneCentres ϑ₁) t
        (coneSlopeDrift dc df 1.6e-5 sS) (coneK2Drift dc df 1.6e-5 8e-5 kS) (coneK3Drift dc df 1.6e-5 8e-5 nS) ∧
      OBounds farFam γ t₁ lam1 (farCentres ϑ₁ θend) t
        (farSlopeDrift dc df 1.6e-5) (farK2Drift dc df 1.6e-5 8e-5) (farK3Drift dc df 1.6e-5 8e-5)

/-- Drift-corrected H6 closure (`OBounds` with explicit constants `(0.1016, 0.0708, 0.0719)` and `(0.0876, 0.1316, 0.1616)`). -/
theorem h6Closure_drift {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar : ℝ} {ϑ₁ : ℝ → ℝ} {θend t : ℝ} {strip : Set ℂ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t)
    (h5 : H5 γ t₁ lam1 ϑ₁ θend) (hB : B4 γ t₁ lam1 ϑ₁ θend t)
    (hU : UFineStrip γ t₁ lam1 ϑ₁ t strip 0.10151 0.047685 0.054146) (hG : H6GeomDrift γ t₁ lam1 ϑ₁ θend t strip) :
    OBounds coneFam γ t₁ lam1 (coneCentres ϑ₁) t 0.1016 0.0708 0.0719 ∧
      OBounds farFam γ t₁ lam1 (farCentres ϑ₁ θend) t 0.0876 0.1316 0.1616 := by
  have dc := memberDev_cone hγ hsub htt hH h5.1 hB.1
  have df := memberDev_far hγ hsub htt hH h5.2 hB.2
  obtain ⟨hc, hf⟩ := hG devC devF 0.10151 0.047685 0.054146 (by norm_num [devC]) (by norm_num [devC])
    (by norm_num [devC]) (by norm_num [devF]) (by norm_num [devF]) (by norm_num [devF]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [devC]) (by norm_num [devF]) h5 dc df hU
  obtain ⟨⟨c1, c2, c3⟩, ⟨f1, f2, f3⟩⟩ := h6_numbers_drift
  exact ⟨hc.mono c1 c2 (Real.sqrt_nonneg _) c3, hf.mono f1 f2 (Real.sqrt_nonneg _) f3⟩

/-- Drift-corrected H6 closure lifted back to `Step3.B4`. -/
theorem h6Closure_B4_drift {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {t₁ lam1 abar : ℝ} {ϑ₁ : ℝ → ℝ} {θend t : ℝ} {strip : Set ℂ}
    (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (htt : t₁ ≤ t) (hH : Horizon lam1 abar t₁ t)
    (h5 : H5 γ t₁ lam1 ϑ₁ θend) (hB : B4 γ t₁ lam1 ϑ₁ θend t)
    (hU : UFineStrip γ t₁ lam1 ϑ₁ t strip 0.10151 0.047685 0.054146) (hG : H6GeomDrift γ t₁ lam1 ϑ₁ θend t strip) :
    B4 γ t₁ lam1 ϑ₁ θend t := by
  obtain ⟨hc, hf⟩ := h6Closure_drift hγ hsub htt hH h5 hB hU hG
  exact ⟨hc.oApriori (by norm_num) (by norm_num [coneFam]) (by norm_num) (by norm_num [coneFam]),
    hf.oApriori (by norm_num) (by norm_num [farFam]) (by norm_num) (by norm_num [farFam])⟩

/-! ## Axiom audit -/

/-- info: 'CWFlow.Hairclip.H6.axis_angle_of_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axis_angle_of_slopes
/-- info: 'CWFlow.Hairclip.H6.slope_ratio_at_t1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slope_ratio_at_t1
/-- info: 'CWFlow.Hairclip.H6.axis_angle_of_common_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms axis_angle_of_common_pt
/-- info: 'CWFlow.Hairclip.H6.endFaces_disjoint_of_common_pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endFaces_disjoint_of_common_pt
/-- info: 'CWFlow.Hairclip.H6.h0Fn_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h0Fn_abs_le
/-- info: 'CWFlow.Hairclip.H6.arc_eta_le_of_C0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arc_eta_le_of_C0
/-- info: 'CWFlow.Hairclip.H6.meet_and_mem_of_handoff_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet_and_mem_of_handoff_overlap
/-- info: 'CWFlow.Hairclip.H6.cone_C0_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cone_C0_dev
/-- info: 'CWFlow.Hairclip.H6.far_C0_dev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_C0_dev
/-- info: 'CWFlow.Hairclip.H6.endFace_margins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endFace_margins
/-- info: 'CWFlow.Hairclip.H6.sCovDrift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sCovDrift_bounds
/-- info: 'CWFlow.Hairclip.H6.coneK2_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coneK2_drift_le
/-- info: 'CWFlow.Hairclip.H6.farK2_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farK2_drift_le
/-- info: 'CWFlow.Hairclip.H6.coneK3_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coneK3_drift_le
/-- info: 'CWFlow.Hairclip.H6.farK3_drift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms farK3_drift_le
/-- info: 'CWFlow.Hairclip.H6.h6_strict_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6_strict_drift
/-- info: 'CWFlow.Hairclip.H6.h6_numbers_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6_numbers_drift
/-- info: 'CWFlow.Hairclip.H6.h6Closure_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6Closure_drift
/-- info: 'CWFlow.Hairclip.H6.h6Closure_B4_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h6Closure_B4_drift

end CWFlow.Hairclip.H6
