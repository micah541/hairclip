import CWFlow.Hairclip.Zone3V2.Z6Unif

/-!
# Z6 (B4 open), part 3: time continuity of one member's jets, with explicit uniform constants

Unit Z6P. One graph arc `J(s) = [um s, up s]` on `[t₁, t]` over a cylinder `C`, a time `T ∈ [t₁, t]` at which the
slope is `≤ ¼`. Given a minimum speed `m`, a modulus `ρ` for `Re a₁` (`< m/4`) and for the clipped jets `Gk`
(`< ε`), and `δ ≤ ρ` with `‖γ(s, u) − γ(T, u)‖ < mρ/8` for `s ∈ [T, T + δ]`, every jet moves by `≤ ε`:
`|∂ₓᵏh(s, x) − ∂ₓᵏh(T, x)| ≤ ε` for `s ∈ [T, T + δ]`, `x ∈ [−X, X]`, `k = 1, 2, 3` (`member_jets_close`).

Route: `Re a₁ ≥ m/2` on `J(T)` (slope `≤ ¼`), `≥ m/4` on the `ρ/2`-neighbourhood; the ends of `J(s)` do not move
out by more than `ρ/2` (IVT on the end + MVT for `ξ(T, ·)`); the roots over `x` at `s` and `T` are `ρ/2`-close
(MVT); then the moduli.
-/

open Set Real Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Z6

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx)

/-- `Re w ≥ m/2` from `|Im w / Re w| ≤ ¼`, `Re w > 0`, `‖w‖ ≥ m ≥ 0`. -/
theorem re_ge_of_slope {w : ℂ} {m : ℝ} (h0 : 0 < w.re) (hs : |w.im / w.re| ≤ 1 / 4) (hm0 : 0 ≤ m)
    (hm : m ≤ ‖w‖) : m / 2 ≤ w.re := by
  rw [abs_div, abs_of_pos h0, div_le_iff₀ h0] at hs
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him : w.im ^ 2 ≤ (w.re / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hm2 : m ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hm0 hm 2
  nlinarith

theorem xi_sub (C : Cyl) (z z' : ℂ) : C.xi z - C.xi z' = ((z - z') * conj C.e).re := by
  simp only [Cyl.xi, ← Complex.sub_re]; ring_nf

theorem abs_xi_sub_le (C : Cyl) (z z' : ℂ) : |C.xi z - C.xi z'| ≤ ‖z - z'‖ := by
  rw [xi_sub]; exact Glue.re_mul_conj_le _ C

/-- The parameter over `x` at cylinder time `τ`. -/
theorem param_spec {γ : ℝ × ℝ → ℂ} {C : Cyl} {ta tb : ℝ} {um up : ℝ → ℝ} (hJ : GraphArc γ C ta tb um up)
    {τ x : ℝ} (hτ : τ ∈ Icc 0 ((tb - ta) / C.L ^ 4)) (hx : x ∈ Icc (-C.X) C.X) :
    Gauge.stdParam γ C ta um up (τ, x) ∈ Icc (um (ta + C.L ^ 4 * τ)) (up (ta + C.L ^ 4 * τ)) ∧
      C.xi (γ (ta + C.L ^ 4 * τ, Gauge.stdParam γ C ta um up (τ, x))) = C.L * x := by
  have hM := Gauge.monoArc_std C hJ
  refine ⟨hM.invCoord_mem hτ hx, ?_⟩
  have h := hM.invCoord_eq hτ hx
  have e := congrFun (Gauge.stdXi_slice C (γ := γ) (ta := ta) τ) (Gauge.stdParam γ C ta um up (τ, x))
  have h' : Gauge.stdXi γ C ta (τ, Gauge.stdParam γ C ta um up (τ, x)) = x := h
  rw [e] at h'
  simp only [xiOf] at h'
  rw [div_eq_iff C.L_pos.ne'] at h'
  linarith

section member

variable {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {C : Cyl} {t₁ T₁ t T m ρ δ ε : ℝ} {um up : ℝ → ℝ}

/-- **The jets of one member move by `≤ ε` on `[T, T + δ]`.** -/
theorem member_jets_close (hγ : IsCDF I γ) (hsub : Icc t₁ T₁ ⊆ I) (hJ : GraphArc γ C t₁ t um up)
    (hlt : t₁ < t) (htT : t ≤ T₁) (hT1 : t₁ ≤ T) (hTt : T ≤ t)
    (hm0 : 0 < m) (hm : ∀ s ∈ Icc t₁ T₁, ∀ u, m ≤ ‖A1 γ (s, u)‖)
    (hρ : 0 < ρ)
    (hR : ∀ s ∈ Icc t₁ T₁, ∀ s' ∈ Icc t₁ T₁, ∀ u u' : ℝ, |s - s'| ≤ ρ → |u - u'| ≤ ρ →
      |(A1 γ (s, u) * conj C.e).re - (A1 γ (s', u') * conj C.e).re| < m / 4)
    (hG : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ s ∈ Icc t₁ T₁, ∀ s' ∈ Icc t₁ T₁, ∀ u u' : ℝ, |s - s'| ≤ ρ →
      |u - u'| ≤ ρ → |Gk γ C.e C.L (m / 4) k (s, u) - Gk γ C.e C.L (m / 4) k (s', u')| < ε)
    (hδρ : δ ≤ ρ) (hδ : ∀ s ∈ Icc T t, s - T ≤ δ → ∀ u, ‖γ (s, u) - γ (T, u)‖ < m * ρ / 8)
    (hslT : ∀ x ∈ Icc (-C.X) C.X, |dx C.X (graphFn γ C t₁ um up) 1 ((T - t₁) / C.L ^ 4) x| ≤ 1 / 4) :
    ∀ s ∈ Icc T t, s - T ≤ δ → ∀ x ∈ Icc (-C.X) C.X, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |dx C.X (graphFn γ C t₁ um up) k ((s - t₁) / C.L ^ 4) x -
        dx C.X (graphFn γ C t₁ um up) k ((T - t₁) / C.L ^ 4) x| ≤ ε := by
  have hL := C.L_pos
  have hL4 : 0 < C.L ^ 4 := pow_pos hL 4
  have hsubt : Icc t₁ t ⊆ I := (Icc_subset_Icc_right htT).trans hsub
  have hTI : T ∈ Icc t₁ t := ⟨hT1, hTt⟩
  have hT1' : T ∈ Icc t₁ T₁ := ⟨hT1, hTt.trans htT⟩
  set η := ρ / 2 with hη
  set R1 : ℝ × ℝ → ℝ := fun q => (A1 γ q * conj C.e).re with hR1
  set ξ : ℝ × ℝ → ℝ := xiOf C γ with hξ
  -- `∂_u ξ = Re a₁`
  have hpξ : ∀ s ∈ I, ∀ v, HasDerivAt (fun w => ξ (s, w)) (R1 (s, v)) v := by
    intro s hs v
    have hd : DifferentiableAt ℝ (fun w => ξ (s, w)) v :=
      ((contDiff_slice (Gauge.contDiffOn_xiOf hγ) hs).differentiable (by simp)) v
    have := hd.hasDerivAt
    have e : deriv (fun w => ξ (s, w)) v = R1 (s, v) := Gauge.pθ_xiOf hγ hs v
    rwa [e] at this
  -- step 0: `Re a₁ ≥ m/2` on `J(T)`
  have hTlt : (T - t₁) / C.L ^ 4 ∈ Icc 0 ((t - t₁) / C.L ^ 4) :=
    ⟨div_nonneg (by linarith) hL4.le, div_le_div_of_nonneg_right (by linarith) hL4.le⟩
  have hJT : ∀ v ∈ Icc (um T) (up T), m / 2 ≤ R1 (T, v) := by
    intro v hv
    obtain ⟨-, -, hx, -, -⟩ := Cone.pt_on_arc hJ hTI hv
    have hs := hslT _ hx
    rw [Cone.slope_tq hγ hsubt hlt hJ hTI hv] at hs
    have h0 : 0 < R1 (T, v) := by
      have := hJ.pos T hTI v hv
      rwa [Gauge.pθ_xiOf hγ (hsubt hTI)] at this
    have hn : ‖A1 γ (T, v) * conj C.e‖ = ‖A1 γ (T, v)‖ := by
      rw [norm_mul, Complex.norm_conj, C.norm_e, mul_one]
    exact re_ge_of_slope h0 hs hm0.le (hn ▸ hm T hT1' v)
  -- step 1: `Re a₁ ≥ m/4` on the `η`-neighbourhood of `J(T)`
  have hle : um T ≤ up T := hJ.le T hTI
  set D := Icc (um T - η) (up T + η) with hD
  have hJD : ∀ v ∈ D, m / 4 ≤ R1 (T, v) := by
    intro v hv
    set v' := max (um T) (min v (up T)) with hv'
    have hv'J : v' ∈ Icc (um T) (up T) := ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
    have hvv : |v - v'| ≤ ρ := by
      rw [abs_le]; constructor
      · have : v' ≤ max (um T) v := max_le_max le_rfl (min_le_left _ _)
        rcases le_total (um T) v with h | h
        · rw [max_eq_right h] at this; linarith
        · rw [max_eq_left h] at this; linarith [hv.1]
      · have h1 : min v (up T) ≤ v' := le_max_right _ _
        rcases le_total v (up T) with h | h
        · rw [min_eq_left h] at h1; linarith
        · rw [min_eq_right h] at h1; linarith [hv.2]
    have := hR T hT1' T hT1' v v' (by simp; linarith) hvv
    have h2 := hJT v' hv'J
    rw [abs_lt] at this
    show m / 4 ≤ (A1 γ (T, v) * conj C.e).re
    have : (A1 γ (T, v') * conj C.e).re = R1 (T, v') := rfl
    linarith
  -- step 2: MVT for `ξ(T, ·)` on `D`
  have hmvt : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → m / 4 * (y - x) ≤ ξ (T, y) - ξ (T, x) := by
    have hTI' : T ∈ I := hsubt hTI
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ?_ ?_ ?_
    · exact fun v _ => (hpξ T hTI' v).continuousAt.continuousWithinAt
    · exact fun v _ => (hpξ T hTI' v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [(hpξ T hTI' v).deriv]
      exact hJD v (interior_subset hv)
  -- step 3: `ξ(s, ·)` vs `ξ(T, ·)`
  have hξd : ∀ s ∈ Icc T t, s - T ≤ δ → ∀ v, |ξ (s, v) - ξ (T, v)| < m * ρ / 8 := fun s hs hsδ v =>
    lt_of_le_of_lt (abs_xi_sub_le C _ _) (hδ s hs hsδ v)
  have hmη : m * ρ / 8 = m / 4 * η := by rw [hη]; ring
  -- step 4: outward control of the ends
  have hout : ∀ s ∈ Icc T t, s - T ≤ δ → um T - η ≤ um s ∧ up s ≤ up T + η := by
    intro s hs hsδ
    have hsub' : Icc T s ⊆ Icc t₁ t := Icc_subset_Icc hT1 hs.2
    constructor
    · by_contra hcon
      push Not at hcon
      obtain ⟨s', hs', hu'⟩ := intermediate_value_Icc' hs.1 (hJ.cont_m.mono hsub')
        (show um T - η ∈ Icc (um s) (um T) from ⟨hcon.le, by linarith⟩)
      have hs'I : s' ∈ Icc T t := ⟨hs'.1, hs'.2.trans hs.2⟩
      have h1 : ξ (s', um T - η) = -(C.X * C.L) := by rw [← hu']; exact hJ.left s' (hsub' hs')
      have h2 : ξ (T, um T) = -(C.X * C.L) := hJ.left T hTI
      have h3 := hmvt (um T - η) ⟨le_rfl, by linarith⟩ (um T) ⟨by linarith, by linarith⟩ (by linarith)
      have h4 := hξd s' hs'I (by linarith [hs'.2]) (um T - η)
      rw [abs_lt] at h4
      nlinarith
    · by_contra hcon
      push Not at hcon
      obtain ⟨s', hs', hu'⟩ := intermediate_value_Icc hs.1 (hJ.cont_p.mono hsub')
        (show up T + η ∈ Icc (up T) (up s) from ⟨by linarith, hcon.le⟩)
      have hs'I : s' ∈ Icc T t := ⟨hs'.1, hs'.2.trans hs.2⟩
      have h1 : ξ (s', up T + η) = C.X * C.L := by rw [← hu']; exact hJ.right s' (hsub' hs')
      have h2 : ξ (T, up T) = C.X * C.L := hJ.right T hTI
      have h3 := hmvt (up T) ⟨by linarith, by linarith⟩ (up T + η) ⟨by linarith, le_rfl⟩ (by linarith)
      have h4 := hξd s' hs'I (by linarith [hs'.2]) (up T + η)
      rw [abs_lt] at h4
      nlinarith
  -- step 5: the roots
  intro s hs hsδ x hx k hk1 hk3
  have hsI : s ∈ Icc t₁ t := ⟨hT1.trans hs.1, hs.2⟩
  have hs1' : s ∈ Icc t₁ T₁ := ⟨hsI.1, hs.2.trans htT⟩
  have hslt : (s - t₁) / C.L ^ 4 ∈ Icc 0 ((t - t₁) / C.L ^ 4) :=
    ⟨div_nonneg (by linarith [hsI.1]) hL4.le, div_le_div_of_nonneg_right (by linarith [hs.2]) hL4.le⟩
  have ets : ∀ r, t₁ + C.L ^ 4 * ((r - t₁) / C.L ^ 4) = r := fun r => by field_simp; ring
  obtain ⟨hus, hxs⟩ := param_spec hJ hslt hx
  obtain ⟨huT, hxT⟩ := param_spec hJ hTlt hx
  rw [ets] at hus hxs huT hxT
  set u := Gauge.stdParam γ C t₁ um up ((s - t₁) / C.L ^ 4, x) with hu
  set uT := Gauge.stdParam γ C t₁ um up ((T - t₁) / C.L ^ 4, x) with huTdef
  obtain ⟨ho1, ho2⟩ := hout s hs hsδ
  have huD : u ∈ D := ⟨by linarith [hus.1], by linarith [hus.2]⟩
  have huTD : uT ∈ D := ⟨by linarith [huT.1], by linarith [huT.2]⟩
  have hxsξ : ξ (s, u) = C.L * x := hxs
  have hxTξ : ξ (T, uT) = C.L * x := hxT
  have h4 := hξd s hs hsδ u
  rw [abs_lt] at h4
  have hclose : |u - uT| ≤ ρ := by
    rw [abs_le]
    rcases le_total u uT with h | h
    · have := hmvt u huD uT huTD h
      constructor <;> nlinarith
    · have := hmvt uT huTD u huD h
      constructor <;> nlinarith
  -- step 6: `Re a₁ ≥ m/4` at both points; `G = F`
  have hRT : m / 2 ≤ R1 (T, uT) := hJT uT huT
  have hRs : m / 4 ≤ R1 (s, u) := by
    have := hR s hs1' T hT1' u uT (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith) hclose
    rw [abs_lt] at this
    show m / 4 ≤ (A1 γ (s, u) * conj C.e).re
    have e : (A1 γ (T, uT) * conj C.e).re = R1 (T, uT) := rfl
    linarith
  obtain ⟨-, hFs⟩ := dx_graphFn_eq hγ hsubt hlt hJ hslt hx
  obtain ⟨-, hFT⟩ := dx_graphFn_eq hγ hsubt hlt hJ hTlt hx
  rw [hFs k hk1 hk3, hFT k hk1 hk3, ets, ets, ← hu, ← huTdef,
    ← Gk_eq (L := C.L) hRs k hk1 hk3, ← Gk_eq (L := C.L) (by linarith : m / 4 ≤ R1 (T, uT)) k hk1 hk3]
  exact (hG k hk1 hk3 s hs1' T hT1' u uT (by rw [abs_of_nonneg (by linarith [hs.1])]; linarith)
    hclose).le

end member

/-- info: 'CWFlow.Hairclip.Zone3V2.Z6.member_jets_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms member_jets_close

end CWFlow.Hairclip.Zone3V2.Z6
