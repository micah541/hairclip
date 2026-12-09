import CWFlow.Hairclip.Zone3V2.ConeDev
import CWFlow.Hairclip.Zone3V2.FrameChange

/-!
# Zone III v2, unit Z5a (cone regime), part 3: graph arcs, points, slopes and the local frame change

Unit Z5AP. Generic facts about one or two graph arcs (no family data):

* `cylPt_self`, `pt_on_arc`: a parameter `u ∈ J(σ)` is the point over `x = ξ(γ(σ, u))/L` at cylinder time
  `(σ − t_a)/L⁴`, with `h = η/L`;
* `slope_tq`: `h_x = Im w / Re w`, `w = γ_u ē`;
* `curv_local`: **the local frame change of the curvature** at a point of two meeting arcs `J_K(σ)`, `J_M(σ)`
  (slopes `≤ ¼`, axes `tan ω < 4`) lying strictly inside the base of `M`:
  `h^K_xx/(1 + (h^K_x)²)^{3/2} = (L_K/L_M) h^M_xx/(1 + (h^M_x)²)^{3/2}` (`FC.frame_jets` on a small interval,
  `FC.curv_id`); the `K`-derivatives within `[−X_K, X_K]` (one-sided at the ends), the `M`-point interior.
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

/-- `tan` of the angle of `w` with the real axis. -/
def tq (w : ℂ) : ℝ := w.im / w.re

theorem cylPt_self (K : Cyl) (z : ℂ) : cylPt K (K.xi z / K.L) (K.eta z / K.L) = z := by
  have hL : (K.L : ℂ) ≠ 0 := by exact_mod_cast K.L_pos.ne'
  have he : K.e * conj K.e = 1 := mul_conj_unit K.norm_e
  unfold cylPt Cyl.xi Cyl.eta
  set w := (z - K.z0) * conj K.e with hw
  have h1 : (K.L : ℂ) * (((w.re / K.L : ℝ) : ℂ) + ((w.im / K.L : ℝ) : ℂ) * Complex.I) = w := by
    push_cast
    field_simp
    exact Complex.re_add_im w
  rw [h1, hw]
  linear_combination (z - K.z0) * he

theorem iDW_inter {f : ℝ → ℝ} {s u : Set ℝ} {x : ℝ} (hu : u ∈ 𝓝 x) (n : ℕ) :
    iteratedDerivWithin n f (s ∩ u) x = iteratedDerivWithin n f s x := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_inter hu]

section arc

variable {K : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ}

/-- A parameter of the arc at time `σ` is the point over `x = ξ/L` at cylinder time `(σ − t_a)/L⁴`. -/
theorem pt_on_arc (hJ : GraphArc γ K ta tb um up) {σ u : ℝ} (hσ : σ ∈ Icc ta tb)
    (hu : u ∈ Icc (um σ) (up σ)) :
    (σ - ta) / K.L ^ 4 ∈ Icc 0 ((tb - ta) / K.L ^ 4) ∧ ta + K.L ^ 4 * ((σ - ta) / K.L ^ 4) = σ ∧
      K.xi (γ (σ, u)) / K.L ∈ Icc (-K.X) K.X ∧
      Gauge.stdParam γ K ta um up ((σ - ta) / K.L ^ 4, K.xi (γ (σ, u)) / K.L) = u ∧
      graphFn γ K ta um up ((σ - ta) / K.L ^ 4, K.xi (γ (σ, u)) / K.L) = K.eta (γ (σ, u)) / K.L := by
  have hL : 0 < K.L := K.L_pos
  have hL4 : 0 < K.L ^ 4 := pow_pos hL 4
  set τ := (σ - ta) / K.L ^ 4 with hτdef
  have hτs : ta + K.L ^ 4 * τ = σ := by rw [hτdef]; field_simp; ring
  have hτ : τ ∈ Icc 0 ((tb - ta) / K.L ^ 4) :=
    ⟨div_nonneg (by linarith [hσ.1]) hL4.le, div_le_div_of_nonneg_right (by linarith [hσ.2]) hL4.le⟩
  have hFu : xiOf K γ (σ, u) ∈ Icc (-(K.X * K.L)) (K.X * K.L) := by
    rw [← MonoArc.image_eq hJ hσ]; exact ⟨u, hu, rfl⟩
  set x := K.xi (γ (σ, u)) / K.L with hxdef
  have hx : x ∈ Icc (-K.X) K.X := by
    have h1 : -(K.X * K.L) ≤ K.xi (γ (σ, u)) := hFu.1
    have h2 : K.xi (γ (σ, u)) ≤ K.X * K.L := hFu.2
    exact ⟨by rw [hxdef, le_div_iff₀ hL]; linarith, by rw [hxdef, div_le_iff₀ hL]; linarith⟩
  have hM := Gauge.monoArc_std K hJ
  have hpar : Gauge.stdParam γ K ta um up (τ, x) = u := by
    symm
    apply hM.eq_invCoord hτ hx
    · show u ∈ Icc (um (ta + K.L ^ 4 * τ)) (up (ta + K.L ^ 4 * τ))
      rw [hτs]; exact hu
    · rw [congrFun (Gauge.stdXi_slice K τ) u, hτs]
      rfl
  refine ⟨hτ, hτs, hx, hpar, ?_⟩
  unfold graphFn
  rw [hpar, Gauge.stdEta K (τ, u), hτs]

/-- Every point over `(τ, x)` is `γ(σ, u)` for a parameter `u ∈ J(σ)`, `σ = t_a + L⁴τ`. -/
theorem arc_pt (hJ : GraphArc γ K ta tb um up) {τ x : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / K.L ^ 4))
    (hx : x ∈ Icc (-K.X) K.X) :
    ∃ u ∈ Icc (um (ta + K.L ^ 4 * τ)) (up (ta + K.L ^ 4 * τ)),
      cylPt K x (graphFn γ K ta um up (τ, x)) = γ (ta + K.L ^ 4 * τ, u) ∧
      K.xi (γ (ta + K.L ^ 4 * τ, u)) = K.L * x := by
  obtain ⟨u, hu, hxi, heta, -⟩ := Gauge.graphFn_spec hJ hτ hx
  refine ⟨u, hu, ?_, hxi⟩
  have hx' : x = K.xi (γ (ta + K.L ^ 4 * τ, u)) / K.L := by
    rw [hxi]; field_simp [K.L_pos.ne']
  rw [heta]
  conv_lhs => rw [hx']
  exact cylPt_self K _

/-- The slope at a point of the arc: `h_x = Im w / Re w`, `w = γ_u ē`. -/
theorem slope_tq (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb) (hJ : GraphArc γ K ta tb um up)
    {σ u : ℝ} (hσ : σ ∈ Icc ta tb) (hu : u ∈ Icc (um σ) (up σ)) :
    dx K.X (graphFn γ K ta um up) 1 ((σ - ta) / K.L ^ 4) (K.xi (γ (σ, u)) / K.L) =
      tq (pθ γ (σ, u) * conj K.e) := by
  obtain ⟨hτ, hτs, hx, hpar, -⟩ := pt_on_arc hJ hσ hu
  rw [Gauge.dx_one_graphFn hγ hsub hab hJ hτ hx, hpar, Gauge.pθ_stdCurve hγ (by rw [hτs]; exact hsub hσ), hτs]
  unfold tq
  rw [← mul_div_assoc, Complex.div_ofReal_im, Complex.div_ofReal_re]
  have hL : K.L ≠ 0 := K.L_pos.ne'
  field_simp

/-- The slice `y ↦ h(τ, y)` is smooth on the closed base. -/
theorem slice_smooth (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb)
    (hJ : GraphArc γ K ta tb um up) {τ : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / K.L ^ 4)) :
    ContDiffOn ℝ ∞ (fun y => graphFn γ K ta um up (τ, y)) (Icc (-K.X) K.X) := by
  have hcdf := Gauge.graphGauge I γ K ta tb um up hγ hsub hab hJ
  have hmaps : MapsTo (fun y : ℝ => (τ, y)) (Icc (-K.X) K.X)
      (Icc 0 ((tb - ta) / K.L ^ 4) ×ˢ Icc (-K.X) K.X) := fun y hy => ⟨hτ, hy⟩
  exact hcdf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps

/-- Lipschitz bound from a slope bound on the closed base. -/
theorem slice_lip {G : ℝ → ℝ} {X M : ℝ} (hG : ContDiffOn ℝ ∞ G (Icc (-X) X))
    (hsl : ∀ y ∈ Icc (-X) X, |iteratedDerivWithin 1 G (Icc (-X) X) y| ≤ M) {a b : ℝ}
    (ha : a ∈ Icc (-X) X) (hb : b ∈ Icc (-X) X) : |G b - G a| ≤ M * |b - a| := by
  have hd : DifferentiableOn ℝ G (Icc (-X) X) := hG.differentiableOn (by simp)
  have := (convex_Icc (-X) X).norm_image_sub_le_of_norm_derivWithin_le hd
    (fun z hz => by rw [Real.norm_eq_abs, ← iteratedDerivWithin_one]; exact hsl z hz) ha hb
  simpa [Real.norm_eq_abs] using this

end arc

/-! ### The local frame change of the curvature -/

section loc

variable {ta tb : ℝ} {K M : Cyl} {umK upK umM upM : ℝ → ℝ}

theorem curv_local (hγ : IsCDF I γ) (hsub : Icc ta tb ⊆ I) (hab : ta < tb)
    (hJK : GraphArc γ K ta tb umK upK) (hJM : GraphArc γ M ta tb umM upM)
    (hslK : ∀ τ ∈ Icc 0 ((tb - ta) / K.L ^ 4), ∀ x ∈ Icc (-K.X) K.X,
      |dx K.X (graphFn γ K ta umK upK) 1 τ x| ≤ 1 / 4)
    (hslM : ∀ τ ∈ Icc 0 ((tb - ta) / M.L ^ 4), ∀ x ∈ Icc (-M.X) M.X,
      |dx M.X (graphFn γ M ta umM upM) 1 τ x| ≤ 1 / 4)
    (hang : |(K.e * conj M.e).im| < 4 * (K.e * conj M.e).re)
    {σ : ℝ} (hσ : σ ∈ Icc ta tb) (hmeet : max (umK σ) (umM σ) ≤ min (upK σ) (upM σ))
    {u : ℝ} (huK : u ∈ Icc (umK σ) (upK σ)) (hint : |M.xi (γ (σ, u))| < M.X * M.L) :
    dx K.X (graphFn γ K ta umK upK) 2 ((σ - ta) / K.L ^ 4) (K.xi (γ (σ, u)) / K.L) /
        (1 + dx K.X (graphFn γ K ta umK upK) 1 ((σ - ta) / K.L ^ 4) (K.xi (γ (σ, u)) / K.L) ^ 2) ^
          ((3 : ℝ) / 2) =
      K.L / M.L * (dx M.X (graphFn γ M ta umM upM) 2 ((σ - ta) / M.L ^ 4) (M.xi (γ (σ, u)) / M.L) /
        (1 + dx M.X (graphFn γ M ta umM upM) 1 ((σ - ta) / M.L ^ 4) (M.xi (γ (σ, u)) / M.L) ^ 2) ^
          ((3 : ℝ) / 2)) := by
  have hKL := K.L_pos
  have hML := M.L_pos
  obtain ⟨hτK, hτKs, hxK, -, hGx⟩ := pt_on_arc hJK hσ huK
  set τK := (σ - ta) / K.L ^ 4 with hτKdef
  set τM := (σ - ta) / M.L ^ 4 with hτMdef
  have hτM : τM ∈ Icc 0 ((tb - ta) / M.L ^ 4) :=
    ⟨div_nonneg (by linarith [hσ.1]) (pow_pos hML 4).le,
      div_le_div_of_nonneg_right (by linarith [hσ.2]) (pow_pos hML 4).le⟩
  have hτMs : ta + M.L ^ 4 * τM = σ := by rw [hτMdef]; field_simp; ring
  set xK := K.xi (γ (σ, u)) / K.L with hxKdef
  set xM := M.xi (γ (σ, u)) / M.L with hxMdef
  set G : ℝ → ℝ := fun y => graphFn γ K ta umK upK (τK, y) with hGdef
  set g : ℝ → ℝ := fun y => graphFn γ M ta umM upM (τM, y) with hgdef
  have hG : ContDiffOn ℝ ∞ G (Icc (-K.X) K.X) := slice_smooth hγ hsub hab hJK hτK
  have hg : ContDiffOn ℝ ∞ g (Icc (-M.X) M.X) := slice_smooth hγ hsub hab hJM hτM
  set w := K.e * conj M.e with hw
  have hMe := mul_conj_unit M.norm_e
  have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, K.norm_e, M.norm_e, one_mul]
  have hcs : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hwn, Complex.normSq_apply] at h; linarith
  have hc0 : 0 < w.re := by have := abs_nonneg w.im; linarith
  have hre1 : |w.re| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg w.im]
  have him1 : |w.im| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg w.re]
  set lam := K.L / M.L with hlam
  have hlam0 : 0 < lam := div_pos hKL hML
  set R : ℂ := (K.z0 - M.z0) * conj M.e with hR
  set Xf : ℝ → ℝ := fun y => R.re / M.L + lam * (w.re * y - w.im * G y) with hXf
  -- the frame algebra
  have key : ∀ y : ℝ, R + w * ((K.L : ℂ) * ((y : ℂ) + (G y : ℂ) * Complex.I)) =
      (cylPt K y (G y) - M.z0) * conj M.e := by
    intro y; unfold cylPt; rw [hR, hw]; ring
  have hXi : ∀ y : ℝ, M.xi (cylPt K y (G y)) / M.L = Xf y := by
    intro y
    have hre : ((cylPt K y (G y) - M.z0) * conj M.e).re = R.re + K.L * (w.re * y - w.im * G y) := by
      rw [← key y]
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    show ((cylPt K y (G y) - M.z0) * conj M.e).re / M.L = _
    rw [hre]
    simp only [hXf, hlam]
    field_simp
  have hEta : ∀ y : ℝ, M.eta (cylPt K y (G y)) / M.L = R.im / M.L + lam * (w.im * y + w.re * G y) := by
    intro y
    have him : ((cylPt K y (G y) - M.z0) * conj M.e).im = R.im + K.L * (w.im * y + w.re * G y) := by
      rw [← key y]
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    show ((cylPt K y (G y) - M.z0) * conj M.e).im / M.L = _
    rw [him, hlam]
    field_simp
  -- the centre point
  have hpt0 : cylPt K xK (G xK) = γ (σ, u) := by
    show cylPt K xK (graphFn γ K ta umK upK (τK, xK)) = γ (σ, u)
    rw [hGx]; exact cylPt_self K _
  have hxMeq : Xf xK = xM := by rw [← hXi xK, hpt0]
  -- Lipschitz in `y`
  have hslG : ∀ y ∈ Icc (-K.X) K.X, |iteratedDerivWithin 1 G (Icc (-K.X) K.X) y| ≤ 1 / 4 :=
    fun y hy => hslK τK hτK y hy
  have hXint : |xM| < M.X := by
    rw [hxMdef, abs_div, abs_of_pos hML, div_lt_iff₀ hML]; exact hint
  set ε := (M.X - |xM|) / (2 * lam) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  set S := Icc (-K.X) K.X ∩ Icc (xK - ε) (xK + ε) with hS
  have hSsub : S ⊆ Icc (-K.X) K.X := inter_subset_left
  have hXfS : ∀ y ∈ S, |Xf y| < M.X := by
    intro y hy
    have h1 := slice_lip hG hslG hxK (hSsub hy)
    have hy2 : |y - xK| ≤ ε := abs_le.2 ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hd : |Xf y - Xf xK| ≤ lam * (5 / 4 * ε) := by
      have e : Xf y - Xf xK = lam * (w.re * (y - xK) - w.im * (G y - G xK)) := by
        simp only [hXf]; ring
      rw [e, abs_mul, abs_of_pos hlam0]
      refine mul_le_mul_of_nonneg_left ?_ hlam0.le
      calc |w.re * (y - xK) - w.im * (G y - G xK)| ≤ |w.re * (y - xK)| + |w.im * (G y - G xK)| :=
            abs_sub _ _
        _ ≤ 1 * ε + 1 * (1 / 4 * ε) := by
            rw [abs_mul, abs_mul]
            gcongr
            exact h1.trans (by nlinarith)
        _ = 5 / 4 * ε := by ring
    have hl : lam * (5 / 4 * ε) < M.X - |xM| := by
      rw [hε]; field_simp; nlinarith [abs_nonneg xM]
    have := abs_sub_abs_le_abs_sub (Xf y) (Xf xK)
    rw [hxMeq] at this hd
    linarith
  have hxS : xK ∈ S := ⟨hxK, by constructor <;> linarith⟩
  have hSI : S = Icc (max (-K.X) (xK - ε)) (min K.X (xK + ε)) := Icc_inter_Icc
  have hSu : UniqueDiffOn ℝ S := by
    rw [hSI]
    refine uniqueDiffOn_Icc (max_lt (lt_min (by linarith [K.X_pos]) (by linarith [hxK.1]))
      (lt_min (by linarith [hxK.2]) (by linarith)))
  -- points of `S` lie on `J_M(σ)`; the graph relation
  have hgX : ∀ y ∈ S, g (Xf y) = R.im / M.L + lam * (w.im * y + w.re * G y) := by
    intro y hy
    obtain ⟨uy, huy, hpt, -⟩ := arc_pt hJK hτK (hSsub hy)
    rw [hτKs] at huy hpt
    have hpt' : cylPt K y (G y) = γ (σ, uy) := hpt
    have hxy := hXfS y hy
    have hxiM : |M.xi (γ (σ, uy))| ≤ M.X * M.L := by
      rw [← hpt', ← mul_div_cancel₀ (M.xi (cylPt K y (G y))) hML.ne', hXi y, abs_mul, abs_of_pos hML]
      nlinarith
    have huyM := lemmaO4_mem hγ hsub hab hJK hJM hslK hang hσ hmeet huy hxiM
    have hXy : Xf y ∈ Icc (-M.X) M.X := ⟨by linarith [(abs_lt.1 hxy).1], by linarith [(abs_lt.1 hxy).2]⟩
    obtain ⟨u', hu', hxi', heta', huniq⟩ := Gauge.graphFn_spec hJM hτM hXy
    rw [hτMs] at hu' hxi' heta' huniq
    have he : uy = u' := huniq uy huyM (by
      rw [← hpt', ← hXi y]; field_simp)
    show graphFn γ M ta umM upM (τM, Xf y) = _
    rw [heta', ← he, ← hpt', hEta y]
  have hgc : ∀ y ∈ S, ContDiffAt ℝ 3 g (Xf y) := by
    intro y hy
    have hxy := hXfS y hy
    have hmem : Icc (-M.X) M.X ∈ 𝓝 (Xf y) :=
      Icc_mem_nhds (by linarith [(abs_lt.1 hxy).1]) (by linarith [(abs_lt.1 hxy).2])
    exact (hg.contDiffAt hmem).of_le (WithTop.coe_le_coe.2 le_top)
  have hG3 : ContDiffOn ℝ 3 G S := (hG.mono hSsub).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨-, h1, -, h2, -⟩ := FC.frame_jets (X := Xf) (A := R.re / M.L) (B := R.im / M.L) (c := w.re)
    (s := w.im) (lam := lam) hSu hG3 hgc (fun y _ => rfl) hgX hcs hlam0.ne' xK hxS
  rw [hxMeq] at h1 h2
  have hXint' : xM ∈ Icc (-M.X) M.X := ⟨by linarith [(abs_lt.1 hXint).1], by linarith [(abs_lt.1 hXint).2]⟩
  have hgcM : ContDiffAt ℝ 3 g xM := by have := hgc xK hxS; rwa [hxMeq] at this
  have hMu : UniqueDiffOn ℝ (Icc (-M.X) M.X) := uniqueDiffOn_Icc (by linarith [M.X_pos])
  have hgd1 : dx M.X (graphFn γ M ta umM upM) 1 τM xM = deriv g xM := by
    show iteratedDerivWithin 1 g (Icc (-M.X) M.X) xM = _
    rw [iteratedDerivWithin_eq_iteratedDeriv hMu (hgcM.of_le (by norm_num)) hXint', iteratedDeriv_one]
  have hgd2 : dx M.X (graphFn γ M ta umM upM) 2 τM xM = iteratedDeriv 2 g xM := by
    show iteratedDerivWithin 2 g (Icc (-M.X) M.X) xM = _
    rw [iteratedDerivWithin_eq_iteratedDeriv hMu (hgcM.of_le (by norm_num)) hXint']
  have hnb : Icc (xK - ε) (xK + ε) ∈ 𝓝 xK := Icc_mem_nhds (by linarith) (by linarith)
  have hGd1 : dx K.X (graphFn γ K ta umK upK) 1 τK xK = derivWithin G S xK := by
    show iteratedDerivWithin 1 G (Icc (-K.X) K.X) xK = _
    rw [iteratedDerivWithin_one, hS, derivWithin_inter hnb]
  have hGd2 : dx K.X (graphFn γ K ta umK upK) 2 τK xK = iteratedDerivWithin 2 G S xK := by
    show iteratedDerivWithin 2 G (Icc (-K.X) K.X) xK = _
    rw [hS, iDW_inter hnb]
  have hD : 0 < w.re + w.im * deriv g xM := by
    have hb := hslM τM hτM xM hXint'
    rw [hgd1] at hb
    have h3 : |w.im * deriv g xM| ≤ |w.im| * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have h4 := (abs_le.1 h3).1
    have h5 : |w.im| * (1 / 4) < w.re := by linarith
    linarith
  have hfin : iteratedDerivWithin 2 G S xK / (1 + derivWithin G S xK ^ 2) ^ ((3 : ℝ) / 2) =
      lam * (iteratedDeriv 2 g xM / (1 + deriv g xM ^ 2) ^ ((3 : ℝ) / 2)) := by
    clear_value G g S Xf lam R w
    exact FC.curv_id hD rfl hcs h1 h2
  rw [hGd1, hGd2, hgd1, hgd2]
  exact hfin

end loc

end CWFlow.Hairclip.Zone3V2.Cone
