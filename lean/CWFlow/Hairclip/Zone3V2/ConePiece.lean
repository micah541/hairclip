import CWFlow.Hairclip.Zone3V2.ConeMember

/-!
# Zone III v2, unit Z5a (cone regime), part 7: the `L²` piece of one member

Unit Z5AP. Step 6 of the H6 proof for one `x`-interval `[a, b]` of a base at cylinder time `τ_C` whose points are
covered by a member `M` with `|x_M| ≤ 1`: `FrameChange.frameChange_holds` with `g_c` the slice of the base, `g_m`
the slice of the member (two-sided at `|x_M| ≤ 1 < X_M`), `x_m = ξ_M/L_M` and `β = π/6`:

`(∫_a^b (h^C_xxx)²)^{1/2} ≤ piece(L_C, s_c, k_c, L_M, n, 0, s_m, L_C(b − a))`.

Also: `iDW_Icc_sub` (derivatives within a sub-interval), `member_n` (`‖h^M_xxx(τ)‖_{L²(−1, 1)} ≤ n₃ + d₃`,
Minkowski), `add_le_tanAdd` (`s + d ≤ tan(arctan s + d)`), `piece_scale` (unit `λ₁` and the length).
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ}

/-! ### Small lemmas -/

/-- Derivatives within a sub-interval agree with those within the whole interval. -/
theorem iDW_Icc_sub {f : ℝ → ℝ} {S T : Set ℝ} (hT : UniqueDiffOn ℝ T) (hS : UniqueDiffOn ℝ S) (hST : S ⊆ T)
    (hf : ContDiffOn ℝ ∞ f T) : ∀ k : ℕ, ∀ x ∈ S, iteratedDerivWithin k f S x = iteratedDerivWithin k f T x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hd : DifferentiableOn ℝ (iteratedDerivWithin k f T) T :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast WithTop.coe_lt_top _) hT
    have h1 : derivWithin (iteratedDerivWithin k f S) S x = derivWithin (iteratedDerivWithin k f T) S x :=
      derivWithin_congr (fun y hy => ih y hy) (ih x hx)
    rw [h1]
    exact ((hd x (hST hx)).hasDerivWithinAt.mono hST).derivWithin (hS x hx)

theorem add_le_tanAdd {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hB : Real.arctan s + d < π / 2) :
    s + d ≤ tanAdd s d := by
  have h1 : Real.arctan (s + d) ≤ Real.arctan s + d := by
    have := arctan_lip (s + d) s
    rw [show s + d - s = d by ring, abs_of_nonneg hd] at this
    linarith [le_abs_self (Real.arctan (s + d) - Real.arctan s)]
  have hmem1 : Real.arctan (s + d) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have h0 : 0 ≤ Real.arctan s := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone hs
  have hmem2 : Real.arctan s + d ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hB⟩
  have := Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 h1
  rwa [Real.tan_arctan] at this

theorem piece_scale {l Lc Lm sc kc n3 d3 sm a b len : ℝ} (hl : 0 < l) (hLc : 0 < Lc) (hLm : 0 < Lm)
    (hsc : 0 ≤ sc) (hsm : 0 ≤ sm) (hab : a ≤ b) (hlen : Lc * (b - a) ≤ len) :
    piece (Lc * l) sc kc (Lm * l) (n3 + d3) 0 sm (Lc * l * (b - a)) ≤ piece Lc sc kc Lm n3 d3 sm len := by
  unfold piece
  have e1 : Lc * l / (Lm * l) = Lc / Lm := by field_simp
  have e2 : Lc * l * (b - a) / (Lc * l) = Lc * (b - a) / Lc := by field_simp
  rw [e1, e2, add_zero]
  have h1 : √(Lc * (b - a) / Lc) ≤ √(len / Lc) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlen hLc.le)
  have hk : 0 ≤ 3 * (sc + sm) * kc ^ 2 := by positivity
  gcongr

/-! ### The piece -/

section piece

variable {t₁ t : ℝ} {C M : Cyl} {umC upC umM upM : ℝ → ℝ}

theorem segment_L2 (hγ : IsCDF I γ) (hsub : Icc t₁ t ⊆ I) (hlt : t₁ < t)
    (hJC : GraphArc γ C t₁ t umC upC) (hJM : GraphArc γ M t₁ t umM upM)
    (hslC : ∀ τ ∈ Icc 0 ((t - t₁) / C.L ^ 4), ∀ x ∈ Icc (-C.X) C.X,
      |dx C.X (graphFn γ C t₁ umC upC) 1 τ x| ≤ 1 / 4)
    (hcos : 0.987 ≤ (C.e * conj M.e).re) (hsin : |(C.e * conj M.e).im| ≤ 0.16) (hX2 : 2 ≤ M.X)
    {σ : ℝ} (hσ : σ ∈ Icc t₁ t) {a b : ℝ} (hab : a < b) (haI : -C.X ≤ a) (hbI : b ≤ C.X)
    (hcov : ∀ x ∈ Icc a b, ∀ u ∈ Icc (umC σ) (upC σ), C.xi (γ (σ, u)) = C.L * x →
      u ∈ Icc (umM σ) (upM σ) ∧ |M.xi (γ (σ, u))| ≤ M.L)
    {sc kc sm n : ℝ}
    (hsc : ∀ x ∈ Icc a b, |dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) x| ≤ sc)
    (hkc : ∀ x ∈ Icc a b, |dx C.X (graphFn γ C t₁ umC upC) 2 ((σ - t₁) / C.L ^ 4) x| /
      (1 + dx C.X (graphFn γ C t₁ umC upC) 1 ((σ - t₁) / C.L ^ 4) x ^ 2) ^ ((3 : ℝ) / 2) ≤ kc)
    (hsm : ∀ y ∈ Icc (-1 : ℝ) 1, |dx M.X (graphFn γ M t₁ umM upM) 1 ((σ - t₁) / M.L ^ 4) y| ≤ sm)
    (hsm1 : sm ≤ 1 / 4)
    (hn : ∫ y in (-1 : ℝ)..1, dx M.X (graphFn γ M t₁ umM upM) 3 ((σ - t₁) / M.L ^ 4) y ^ 2 ≤ n ^ 2)
    (hn0 : 0 ≤ n) :
    √(∫ x in a..b, dx C.X (graphFn γ C t₁ umC upC) 3 ((σ - t₁) / C.L ^ 4) x ^ 2) ≤
      piece C.L sc kc M.L n 0 sm (C.L * (b - a)) := by
  have hLC := C.L_pos
  have hLM := M.L_pos
  obtain ⟨hτC, hτCs⟩ : (σ - t₁) / C.L ^ 4 ∈ Icc 0 ((t - t₁) / C.L ^ 4) ∧
      t₁ + C.L ^ 4 * ((σ - t₁) / C.L ^ 4) = σ :=
    ⟨⟨div_nonneg (by linarith [hσ.1]) (by positivity), div_le_div_of_nonneg_right (by linarith [hσ.2])
      (by positivity)⟩, by field_simp; ring⟩
  obtain ⟨hτM, hτMs⟩ : (σ - t₁) / M.L ^ 4 ∈ Icc 0 ((t - t₁) / M.L ^ 4) ∧
      t₁ + M.L ^ 4 * ((σ - t₁) / M.L ^ 4) = σ :=
    ⟨⟨div_nonneg (by linarith [hσ.1]) (by positivity), div_le_div_of_nonneg_right (by linarith [hσ.2])
      (by positivity)⟩, by field_simp; ring⟩
  set τC := (σ - t₁) / C.L ^ 4
  set τM := (σ - t₁) / M.L ^ 4
  set gc : ℝ → ℝ := fun x => graphFn γ C t₁ umC upC (τC, x) with hgc
  set gm : ℝ → ℝ := fun y => graphFn γ M t₁ umM upM (τM, y) with hgm
  have hgcS : ContDiffOn ℝ ∞ gc (Icc (-C.X) C.X) := slice_smooth hγ hsub hlt hJC hτC
  have hgmS : ContDiffOn ℝ ∞ gm (Icc (-M.X) M.X) := slice_smooth hγ hsub hlt hJM hτM
  have hS : Icc a b ⊆ Icc (-C.X) C.X := Icc_subset_Icc haI hbI
  have hUT : UniqueDiffOn ℝ (Icc (-C.X) C.X) := uniqueDiffOn_Icc (by linarith [C.X_pos])
  have hUS : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsubD := iDW_Icc_sub hUT hUS hS hgcS
  set w := C.e * conj M.e with hw
  have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, C.norm_e, M.norm_e, one_mul]
  -- the member coordinate of the base points
  set xm : ℝ → ℝ := fun x => M.xi (cylPt C x (gc x)) / M.L with hxm
  have hxme : ∀ x, xm x = M.xi C.z0 / M.L + C.L / M.L * (x * w.re - gc x * w.im) := by
    intro x
    simp only [hxm]
    rw [cxi_cylPt M C x (gc x), hw]
    field_simp
  -- the point, its parameter, its member coordinate
  have hpt : ∀ x ∈ Icc a b, ∃ u ∈ Icc (umC σ) (upC σ), cylPt C x (gc x) = γ (σ, u) ∧
      C.xi (γ (σ, u)) = C.L * x := by
    intro x hx
    obtain ⟨u, hu, h1, h2⟩ := arc_pt hJC hτC (hS hx)
    rw [hτCs] at hu h1 h2
    exact ⟨u, hu, h1, h2⟩
  have hmap : MapsTo xm (Icc a b) (Icc (-1) 1) := by
    intro x hx
    obtain ⟨u, hu, h1, h2⟩ := hpt x hx
    obtain ⟨-, hM⟩ := hcov x hx u hu h2
    show M.xi (cylPt C x (gc x)) / M.L ∈ Icc (-1) 1
    rw [h1]
    obtain ⟨m1, m2⟩ := abs_le.1 hM
    exact ⟨by rw [le_div_iff₀ hLM]; linarith, by rw [div_le_iff₀ hLM]; linarith⟩
  have hint : ∀ x ∈ Icc a b, xm x ∈ Ioo (-M.X) M.X := fun x hx =>
    ⟨by linarith [(hmap hx).1], by linarith [(hmap hx).2]⟩
  have hgmc : ∀ y ∈ Ioo (-M.X) M.X, ContDiffAt ℝ ∞ gm y := fun y hy =>
    hgmS.contDiffAt (Icc_mem_nhds hy.1 hy.2)
  have hptm : ∀ x ∈ Icc a b, cylPt C x (gc x) = cylPt M (xm x) (gm (xm x)) := by
    intro x hx
    obtain ⟨u, hu, h1, h2⟩ := hpt x hx
    obtain ⟨huM, -⟩ := hcov x hx u hu h2
    have hxI : xm x ∈ Icc (-M.X) M.X := ⟨(hint x hx).1.le, (hint x hx).2.le⟩
    obtain ⟨u', hu', hxi', heta', huniq⟩ := Gauge.graphFn_spec hJM hτM hxI
    rw [hτMs] at hu' hxi' heta' huniq
    have he : u = u' := huniq u huM (by
      show M.xi (γ (σ, u)) = M.L * (M.xi (cylPt C x (gc x)) / M.L)
      rw [h1]; field_simp)
    rw [h1]
    show γ (σ, u) = cylPt M (xm x) (graphFn γ M t₁ umM upM (τM, xm x))
    rw [heta', ← he]
    have : xm x = M.xi (γ (σ, u)) / M.L := by show M.xi (cylPt C x (gc x)) / M.L = _; rw [h1]
    rw [this, cylPt_self]
  -- continuity and monotonicity of `x_m`
  have hgcl : ∀ x1 ∈ Icc a b, ∀ x2 ∈ Icc a b, |gc x2 - gc x1| ≤ 1 / 4 * |x2 - x1| := fun x1 h1 x2 h2 =>
    slice_lip hgcS (fun y hy => hslC τC hτC y hy) (hS h1) (hS h2)
  have hxmc : ContinuousOn xm (Icc a b) := by
    have : xm = fun x => M.xi C.z0 / M.L + C.L / M.L * (x * w.re - gc x * w.im) := funext hxme
    rw [this]
    exact continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_id.mul continuousOn_const).sub ((hgcS.continuousOn.mono hS).mul continuousOn_const)))
  have hmono : StrictMonoOn xm (Icc a b) := by
    intro x1 h1 x2 h2 h12
    rw [hxme, hxme]
    have hl := hgcl x1 h1 x2 h2
    rw [abs_of_pos (by linarith : (0 : ℝ) < x2 - x1)] at hl
    have hi : |(gc x2 - gc x1) * w.im| ≤ 1 / 4 * (x2 - x1) * 0.16 := by
      rw [abs_mul]; exact mul_le_mul hl hsin (abs_nonneg _) (by nlinarith)
    have := (abs_le.1 hi).2
    have h4 : 0.987 * (x2 - x1) ≤ (x2 - x1) * w.re := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos (by linarith)
    have h5 : 0 < (x2 * w.re - gc x2 * w.im) - (x1 * w.re - gc x1 * w.im) := by
      have e : (x2 * w.re - gc x2 * w.im) - (x1 * w.re - gc x1 * w.im) =
          (x2 - x1) * w.re - (gc x2 - gc x1) * w.im := by ring
      rw [e]; linarith
    have h6 : 0 < C.L / M.L := div_pos hLC hLM
    nlinarith
  -- the angles
  have hβ0 : (0 : ℝ) ≤ π / 6 := by positivity
  have hcosβ : Real.cos (π / 6) ≤ w.re := by
    rw [Real.cos_pi_div_six]
    have : √3 ≤ 1.974 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsinβ : |w.im| ≤ Real.sin (π / 6) := by rw [Real.sin_pi_div_six]; linarith
  have hsm0 : 0 ≤ sm := (abs_nonneg _).trans (hsm 0 ⟨by norm_num, by norm_num⟩)
  have hltβ : Real.arctan sm + π / 6 < π / 2 := by
    have : Real.arctan sm ≤ π / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by linarith)
    linarith [Real.pi_pos]
  -- derivatives of `g_m` at interior points
  have hMU : UniqueDiffOn ℝ (Icc (-M.X) M.X) := uniqueDiffOn_Icc (by linarith [M.X_pos])
  have hgmD : ∀ k : ℕ, ∀ y ∈ Ioo (-M.X) M.X,
      dx M.X (graphFn γ M t₁ umM upM) k τM y = iteratedDeriv k gm y := by
    intro k y hy
    exact iteratedDerivWithin_eq_iteratedDeriv hMU ((hgmc y hy).of_le (WithTop.coe_le_coe.2 le_top))
      ⟨hy.1.le, hy.2.le⟩
  have hder : ∀ x ∈ Icc a b, |deriv gm (xm x)| ≤ sm := by
    intro x hx
    have := hsm (xm x) (hmap hx)
    rwa [hgmD 1 _ (hint x hx), iteratedDeriv_one] at this
  obtain ⟨-, -, hL2⟩ := frameChange_holds C M gc gm xm a b (π / 6) sm sc kc n hab (hgcS.mono hS |>.of_le
    (WithTop.coe_le_coe.2 le_top)) (fun x hx => (hgmc _ (hint x hx)).of_le (WithTop.coe_le_coe.2 le_top)) hxmc hmono
    hmap hptm hβ0 hsm0 hn0 hltβ hcosβ hsinβ hder
  have h1 : ∀ x ∈ Icc a b, derivWithin gc (Icc a b) x = dx C.X (graphFn γ C t₁ umC upC) 1 τC x := by
    intro x hx; rw [← iteratedDerivWithin_one, hsubD 1 x hx]; rfl
  have h2 : ∀ x ∈ Icc a b, iteratedDerivWithin 2 gc (Icc a b) x = dx C.X (graphFn γ C t₁ umC upC) 2 τC x :=
    fun x hx => hsubD 2 x hx
  have h3 : ∀ x ∈ Icc a b, iteratedDerivWithin 3 gc (Icc a b) x = dx C.X (graphFn γ C t₁ umC upC) 3 τC x :=
    fun x hx => hsubD 3 x hx
  have hgm1 : ∀ y ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ 3 gm y := fun y hy =>
    (hgmc y ⟨by linarith [hy.1], by linarith [hy.2]⟩).of_le (WithTop.coe_le_coe.2 le_top)
  have hn' : ∫ y in (-1 : ℝ)..1, iteratedDeriv 3 gm y ^ 2 ≤ n ^ 2 := by
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun y hy => ?_) hn
    rw [uIcc_of_le (by norm_num)] at hy
    rw [hgmD 3 y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  have key := hL2 (fun x hx => by rw [h1 x hx]; exact hsc x hx) (fun x hx => by rw [h1 x hx, h2 x hx]; exact hkc x hx)
    hgm1 hn'
  refine le_of_eq_of_le ?_ key
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab.le] at hx
  rw [h3 x hx]

end piece

/-! ### The member `L²` norm on `|x| ≤ 1` -/

theorem member_n {X : ℝ} {h : ℝ × ℝ → ℝ} {τ n3 d3 : ℝ} (hX : 1 ≤ X)
    (h0c : ContinuousOn (fun y => dx X h 3 0 y) (Icc (-X) X))
    (hτc : ContinuousOn (fun y => dx X h 3 τ y) (Icc (-X) X))
    (hl2 : ∫ y in (-X)..X, dx X h 3 0 y ^ 2 ≤ n3 ^ 2) (hn3 : 0 ≤ n3)
    (hd3 : ∫ y in (-1 : ℝ)..1, (dx X h 3 τ y - dx X h 3 0 y) ^ 2 ≤ d3 ^ 2) (hd30 : 0 ≤ d3) :
    ∫ y in (-1 : ℝ)..1, dx X h 3 τ y ^ 2 ≤ (n3 + d3) ^ 2 := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ Icc (-X) X := Icc_subset_Icc (by linarith) hX
  set f : ℝ → ℝ := fun y => dx X h 3 0 y
  set g : ℝ → ℝ := fun y => dx X h 3 τ y - dx X h 3 0 y
  have hfc : ContinuousOn f (Icc (-1) 1) := h0c.mono hsub
  have hgc : ContinuousOn g (Icc (-1) 1) := (hτc.mono hsub).sub (h0c.mono hsub)
  have ii : ∀ F : ℝ → ℝ, ContinuousOn F (Icc (-1) 1) → IntervalIntegrable F volume (-1) 1 :=
    fun F hF => hF.intervalIntegrable_of_Icc (by norm_num)
  have hW : ∀ x ∈ Icc (-1 : ℝ) 1, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) x := fun _ _ => zero_le_one
  have hmin := Toolkit.wl2_add_le (W := fun _ => 1) (f := f) (g := g) (by norm_num) hW
    (ii _ (continuousOn_const.mul (hfc.pow 2))) (ii _ (continuousOn_const.mul (hgc.pow 2)))
    (ii _ ((continuousOn_const.mul hfc).mul hgc))
  have hf : K6.wl2 (fun _ => (1 : ℝ)) (-1) 1 f ≤ n3 := by
    have hmono := Toolkit.wl2_mono_interval (W := fun _ => 1) (f := f) (by linarith : -X ≤ -1) (by norm_num) hX
      (fun _ _ => zero_le_one)
      ((continuousOn_const.mul (h0c.pow 2)).intervalIntegrable_of_Icc (by linarith))
    refine hmono.trans ?_
    unfold K6.wl2; rw [Real.sqrt_le_left hn3]; simpa using hl2
  have hg : K6.wl2 (fun _ => (1 : ℝ)) (-1) 1 g ≤ d3 := by
    unfold K6.wl2; rw [Real.sqrt_le_left hd30]; simpa using hd3
  have hfg : (fun x => f x + g x) = fun y => dx X h 3 τ y := by funext y; simp [f, g]
  rw [hfg] at hmin
  have htot := hmin.trans (add_le_add hf hg)
  unfold K6.wl2 at htot
  have hI0 : 0 ≤ ∫ y in (-1 : ℝ)..1, (1 : ℝ) * dx X h 3 τ y ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun y _ => by positivity)
  have e1 : (∫ y in (-1 : ℝ)..1, (1 : ℝ) * dx X h 3 τ y ^ 2) = ∫ y in (-1 : ℝ)..1, dx X h 3 τ y ^ 2 := by
    simp
  rw [e1] at hI0 htot
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
  rwa [Real.sq_sqrt hI0] at this

end CWFlow.Hairclip.Zone3V2.Cone
