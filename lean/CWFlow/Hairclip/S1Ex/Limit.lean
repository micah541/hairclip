import CWFlow.Hairclip.S1Ex.Exist

/-!
# S1Ex: the limit `L → ∞`

The truncated solutions `LSol 𝒞 L ε s u` have their tip data `(ε, s, u s)` in a fixed compact set. Along a subsequence the
data converge; the solutions, shifted to start at `x = 0`, converge on every `[0, X]` to the solution with the limit data
(Grönwall for the clamped field), and closed conditions pass to the limit. Result: `FinSol`, one solution on `[s, ∞)`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- **What the finite part and the far field deliver together**: a solution of (Sys) on `[s, ∞)`, `m = q = 0` at `s`, with
literal bounds. -/
structure FinSol (𝒞 : Set (ℝ × ℝ × E4)) (ε s : ℝ) (u : ℝ → E4) : Prop where
  hε : ε ∈ Icc em ep
  hs : |s + 2.249077651121065| ≤ 4e-13
  ode : ∀ σ ∈ Ici s, HasDerivWithinAt u (F (u σ)) (Ici s) σ
  m0 : u s 1 = 0
  q0 : u s 3 = 0
  k0 : |u s 0 - 1.539820637871967| ≤ 2e-13
  p0 : |u s 2 + 2.500806276619851| ≤ 2e-12
  tube : ∀ (n : ℕ) (x : Piece), PM[n]? = some x → ∀ σ, s ≤ σ →
    σ ∈ Icc (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4) →
    ∀ j, |u σ j - Pv x.1 (8 * (Sx - σ) - (2 * (n : ℝ) + 1)) j| ≤ vR Data.Ew4 j
  hk : ∀ σ, Sx ≤ σ → |u σ 0| ≤ 1.57e-17 * Real.exp (-(σ - Sx))
  hm : ∀ σ, Sx ≤ σ → |u σ 1| ≤ 2.94e-17 * Real.exp (-(σ - Sx))
  hp : ∀ σ, Sx ≤ σ → |u σ 2| ≤ 2.21e-16 * Real.exp (-(σ - Sx))
  hq : ∀ σ, Sx ≤ σ → |u σ 3 - σ| ≤ 9.3e-34 * Real.exp (-(σ - Sx))
  mem : ∀ σ, Sx ≤ σ → (ε, σ, u σ) ∈ 𝒞

/-- The compact set of tip data. -/
def tipD : Set E4 := {y | y 1 = 0 ∧ y 3 = 0 ∧ |y 0 - 1.539820637871967| ≤ 2e-13 ∧ |y 2 + 2.500806276619851| ≤ 2e-12}

theorem isCompact_tipD : IsCompact tipD := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c : ∀ j : Fin 4, Continuous fun y : E4 => y j := fun j => continuous_apply j
    exact (isClosed_eq (c 1) continuous_const).inter ((isClosed_eq (c 3) continuous_const).inter
      ((isClosed_le ((c 0).sub continuous_const).abs continuous_const).inter
        (isClosed_le ((c 2).add continuous_const).abs continuous_const)))
  · refine (Metric.isBounded_closedBall (x := (0 : E4)) (r := 3)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    obtain ⟨h1, h3, h0, h2⟩ := hy
    rw [abs_le] at h0 h2
    refine forall4 ?_ ?_ ?_ ?_ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith [h0.1, h0.2, h2.1, h2.2]

/-- Convergence of the shifted solutions on one interval `[0, X]`. -/
theorem limit_on {𝒞 : Set (ℝ × ℝ × E4)} {L ε s : ℕ → ℝ} {u : ℕ → ℝ → E4} (h : ∀ n, LSol 𝒞 (L n) (ε n) (s n) (u n))
    (hL : ∀ n : ℕ, (n : ℝ) ≤ L n) {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : E4}
    (hy : Tendsto (fun n => u (φ n) (s (φ n))) atTop (𝓝 y)) {X : ℝ} (hX : 0 ≤ X) :
    ∃ z : ℝ → E4, (∀ x ∈ Icc 0 X, Tendsto (fun n => u (φ n) (x + s (φ n))) atTop (𝓝 (z x))) ∧
      ∀ x ∈ Icc 0 X, HasDerivWithinAt z (F (z x)) (Icc 0 X) x := by
  have hs : ∀ n, -3 ≤ s n ∧ s n ≤ -2 := fun n => by
    have := abs_le.1 (h n).hs; constructor <;> linarith [this.1, this.2]
  set M : ℝ := X + 104 with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨z, hz0, hz⟩ := exists_sol (lipschitz_G hM0) (norm_G_le hM0) hX y
  have hzc : ContinuousOn z (Icc 0 X) := fun x hx => (hz x hx).continuousWithinAt
  -- for large `n` the shifted solution exists on `[0, X]`, is bounded by `M` and close to `z`
  have hin : ∀ n : ℕ, X ≤ n → ∀ x ∈ Icc 0 X, x + s n ∈ Icc (s n) (L n) := fun n hn x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2, hL n, (hs n).2]⟩
  have hbd : ∀ n : ℕ, X ≤ n → ∀ x ∈ Icc 0 X, ∀ j, |u n (x + s n) j| ≤ M := fun n hn x hx j => by
    have h1 := (h n).bdd _ (hin n hn x hx) j
    have h2 : |x + s n| ≤ X + 3 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, (hs n).1, (hs n).2]
    linarith
  have hder : ∀ n : ℕ, X ≤ n → ∀ x ∈ Icc 0 X,
      HasDerivWithinAt (fun x => u n (x + s n)) (G M (u n (x + s n))) (Icc 0 X) x := fun n hn x hx => by
    rw [G_eq (hbd n hn x hx)]
    have h' : HasDerivWithinAt (fun x : ℝ => x + s n) 1 (Icc 0 X) x := by
      simpa using ((hasDerivAt_id x).add_const (s n)).hasDerivWithinAt
    have := HasDerivWithinAt.scomp x ((h n).ode _ (hin n hn x hx)) h' (hin n hn)
    rw [one_smul] at this
    exact this
  have hdist : ∀ n : ℕ, X ≤ n → ∀ x ∈ Icc 0 X,
      dist (u n (x + s n)) (z x) ≤ dist (u n (s n)) y * Real.exp (KG M * (x - 0)) := fun n hn x hx => by
    have hr : ∀ {v : ℝ → E4}, (∀ x ∈ Icc 0 X, HasDerivWithinAt v (G M (v x)) (Icc 0 X) x) →
        ∀ x ∈ Ico 0 X, HasDerivWithinAt v (G M (v x)) (Ici x) x := fun hv x hx =>
      (hv x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    refine dist_le_of_trajectories_ODE (v := fun _ => G M) (fun _ => lipschitz_G hM0)
      (f := fun x => u n (x + s n)) (fun x hx => (hder n hn x hx).continuousWithinAt) (hr (hder n hn)) hzc (hr hz)
      ?_ x hx
    rw [hz0, zero_add]
  have hev : ∀ᶠ n in atTop, X ≤ (φ n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈X⌉₊] with n hn
    exact (Nat.le_ceil X).trans (by exact_mod_cast hn.trans (hφ.id_le n))
  have hT : ∀ x ∈ Icc 0 X, Tendsto (fun n => u (φ n) (x + s (φ n))) atTop (𝓝 (z x)) := by
    intro x hx
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun n => dist (u (φ n) (s (φ n))) y * Real.exp (KG M * (x - 0))) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 hy).mul_const (Real.exp (KG M * (x - 0)))
      rwa [zero_mul] at this
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
    filter_upwards [hev] with n hn using hdist _ hn x hx
  refine ⟨z, hT, fun x hx => ?_⟩
  have hzb : ∀ j, |z x j| ≤ M := fun j => by
    have h1 := ((continuous_apply j).continuousAt.tendsto.comp (hT x hx)).abs
    refine le_of_tendsto h1 ?_
    filter_upwards [hev] with n hn using hbd _ hn x hx j
  have := hz x hx
  rwa [G_eq hzb] at this

/-- **The compactness limit.** -/
theorem exists_FinSol {𝒞 : Set (ℝ × ℝ × E4)} (hT : TailHyp 𝒞) : ∃ ε s u, FinSol 𝒞 ε s u := by
  obtain ⟨h𝒞, L₀, hT⟩ := hT
  have hSx : (0 : ℝ) < Sx := by norm_num [Sx]
  set L : ℕ → ℝ := fun n => max L₀ Sx + n with hLdef
  have hL : ∀ n : ℕ, (n : ℝ) ≤ L n := fun n => by
    have := le_max_right L₀ Sx
    show (n : ℝ) ≤ max L₀ Sx + n
    linarith
  have hex : ∀ n : ℕ, ∃ ε s u, LSol 𝒞 (L n) ε s u := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨U, hU⟩ := hT (L n) (by
      show L₀ ≤ max L₀ Sx + n
      linarith [le_max_left L₀ Sx])
    exact exists_LSol (by
      show Sx ≤ max L₀ Sx + n
      linarith [le_max_right L₀ Sx]) hU
  choose ε s u h using hex
  -- the convergent subsequence of tip data
  set K : Set (ℝ × ℝ × E4) := Icc em ep ×ˢ (Icc (-2.249077651121065 - 4e-13) (-2.249077651121065 + 4e-13) ×ˢ tipD)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_tipD)
  have hmem : ∀ n, (ε n, s n, u n (s n)) ∈ K := fun n => by
    have := abs_le.1 (h n).hs
    exact ⟨(h n).hε, ⟨by linarith [this.1], by linarith [this.2]⟩, (h n).m0, (h n).q0, (h n).k0, (h n).p0⟩
  obtain ⟨⟨e, r, y⟩, ⟨he, hr, hyD⟩, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hlε : Tendsto (fun n => ε (φ n)) atTop (𝓝 e) := (continuous_fst.tendsto _).comp hlim
  have hls : Tendsto (fun n => s (φ n)) atTop (𝓝 r) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hly : Tendsto (fun n => u (φ n) (s (φ n))) atTop (𝓝 y) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hr' : r ≤ -2 := by have := hr.2; simp only at this; linarith
  -- the limit solution
  choose! Z hZT hZd using fun X (hX : (0 : ℝ) ≤ X) => limit_on h hL hφ hly hX
  set v : ℝ → E4 := fun x => Z x x with hv
  have hvT : ∀ x, 0 ≤ x → Tendsto (fun n => u (φ n) (x + s (φ n))) atTop (𝓝 (v x)) := fun x hx =>
    hZT x hx x ⟨hx, le_rfl⟩
  have hvZ : ∀ X, 0 ≤ X → ∀ x ∈ Icc 0 X, v x = Z X x := fun X hX x hx =>
    tendsto_nhds_unique (hvT x hx.1) (hZT X hX x hx)
  have hvd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt v (F (v x)) (Ici 0) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have hX : (0 : ℝ) ≤ x + 1 := by linarith
    have h1 := hZd (x + 1) hX x ⟨hx, by linarith⟩
    rw [← hvZ (x + 1) hX x ⟨hx, by linarith⟩] at h1
    refine (h1.congr (fun t ht => hvZ (x + 1) hX t ht) (hvZ (x + 1) hX x ⟨hx, by linarith⟩)).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one x))] with t ht ht'
    exact ⟨ht, le_of_lt ht'⟩
  have hv0 : v 0 = y := by
    refine tendsto_nhds_unique (hvT 0 le_rfl) ?_
    simpa using hly
  set w : ℝ → E4 := fun σ => v (σ - r) with hw
  have hwd : ∀ σ ∈ Ici r, HasDerivWithinAt w (F (w σ)) (Ici r) σ := by
    intro σ hσ
    have h' : HasDerivWithinAt (fun σ : ℝ => σ - r) 1 (Ici r) σ := by
      simpa using ((hasDerivAt_id σ).sub_const r).hasDerivWithinAt
    have := HasDerivWithinAt.scomp σ (hvd (σ - r) (show (0 : ℝ) ≤ σ - r from sub_nonneg.2 hσ)) h'
      (fun t ht => show (0 : ℝ) ≤ t - r from sub_nonneg.2 ht)
    rw [one_smul] at this
    exact this
  have hwc : ContinuousOn w (Ici r) := fun σ hσ => (hwd σ hσ).continuousWithinAt
  -- closed conditions pass to the limit, first on open sets, then on their closure
  have hcl : ∀ (𝒦 : Set (ℝ × ℝ × E4)) (O : Set ℝ), IsClosed 𝒦 → IsOpen O →
      (∀ n, ∀ σ ∈ Icc (s n) (L n), σ ∈ O → (ε n, σ, u n σ) ∈ 𝒦) →
      ∀ σ, r ≤ σ → σ ∈ closure (O ∩ Ici r) → (e, σ, w σ) ∈ 𝒦 := by
    intro 𝒦 O h𝒦 hO hn σ hσ hσc
    have hopen : ∀ σ ∈ O ∩ Ici r, (e, σ, w σ) ∈ 𝒦 := by
      rintro σ ⟨hσO, hσr⟩
      have hx : 0 ≤ σ - r := sub_nonneg.2 hσr
      have hσT : Tendsto (fun n => σ - r + s (φ n)) atTop (𝓝 σ) := by
        have := hls.const_add (σ - r)
        rwa [sub_add_cancel] at this
      refine h𝒦.mem_of_tendsto (hlε.prodMk_nhds (hσT.prodMk_nhds (hvT _ hx))) ?_
      filter_upwards [hσT.eventually (hO.mem_nhds hσO), eventually_ge_atTop ⌈σ - r⌉₊] with n hnO hnl
      refine hn _ _ ⟨by linarith, ?_⟩ hnO
      have h1 : σ - r ≤ (φ n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnl.trans (hφ.id_le n))
      have h2 := abs_le.1 (h (φ n)).hs
      linarith [hL (φ n), h2.2]
    have hg : ContinuousOn (fun σ => (e, σ, w σ)) (Ici r) :=
      continuousOn_const.prodMk (continuousOn_id.prodMk hwc)
    have := ((hg σ hσ).mono inter_subset_right).mem_closure hσc hopen
    rwa [h𝒦.closure_eq] at this
  have hfar : ∀ (𝒦 : Set (ℝ × ℝ × E4)), IsClosed 𝒦 →
      (∀ n, ∀ σ ∈ Icc (s n) (L n), Sx ≤ σ → (ε n, σ, u n σ) ∈ 𝒦) → ∀ σ, Sx ≤ σ → (e, σ, w σ) ∈ 𝒦 := by
    intro 𝒦 h𝒦 hn σ hσ
    refine hcl 𝒦 (Ioi Sx) h𝒦 isOpen_Ioi (fun n σ hσ h => hn n σ hσ (le_of_lt h)) σ (by linarith) ?_
    have : Ioi Sx ∩ Ici r = Ioi Sx := inter_eq_left.2 fun t ht => by
      have : Sx < t := ht
      show r ≤ t
      linarith
    rw [this, closure_Ioi]; exact hσ
  have cj : ∀ j : Fin 4, Continuous fun a : ℝ × ℝ × E4 => a.2.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have cσ : Continuous fun a : ℝ × ℝ × E4 => a.2.1 := continuous_fst.comp continuous_snd
  have cb : ∀ C : ℝ, Continuous fun a : ℝ × ℝ × E4 => C * Real.exp (-(a.2.1 - Sx)) := fun C =>
    continuous_const.mul (Real.continuous_exp.comp (cσ.sub continuous_const).neg)
  obtain ⟨y1, y3, y0, y2⟩ := hyD
  have hwr : w r = y := by rw [hw]; simp [hv0]
  refine ⟨e, r, w, he, ?_, hwd, by rw [hwr]; exact y1, by rw [hwr]; exact y3, by rw [hwr]; exact y0,
    by rw [hwr]; exact y2, ?_, ?_, ?_, ?_, ?_, hfar 𝒞 h𝒞 fun n σ hσ h' => (h n).mem σ hσ h'⟩
  · have h1 := hr.1; have h2 := hr.2
    simp only at h1 h2
    rw [abs_le]; constructor <;> linarith
  · intro n x hx σ hσ hσn j
    have hn : (n : ℝ) ≤ 114 := by
      have : n < PM.length := (List.getElem?_eq_some_iff.1 hx).1
      rw [length_PM] at this
      exact_mod_cast Nat.le_of_lt_succ this
    have hPc : Continuous fun a : ℝ × ℝ × E4 => Pv x.1 (8 * (Sx - a.2.1) - (2 * (n : ℝ) + 1)) j := by
      have hc : ∀ τ : ℝ, ContinuousAt (fun τ => Pv x.1 τ j) τ := fun τ => by
        have h2 : Continuous fun τ => Pv x.1 τ j :=
          forall4 (P := fun j => Continuous fun τ => Pv x.1 τ j) ((continuous_evalR _).div_const _)
            ((continuous_evalR _).div_const _) ((continuous_evalR _).div_const _)
            ((continuous_evalR _).div_const _) j
        exact h2.continuousAt
      exact (continuous_iff_continuousAt.2 hc).comp
        ((continuous_const.mul (continuous_const.sub cσ)).sub continuous_const)
    refine hcl {a | |a.2.2 j - Pv x.1 (8 * (Sx - a.2.1) - (2 * (n : ℝ) + 1)) j| ≤ vR Data.Ew4 j}
      (Ioo (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4)) (isClosed_le ((cj j).sub hPc).abs continuous_const)
      isOpen_Ioo (fun m σ hσ h' => (h m).tube n x hx σ hσ ⟨h'.1.le, h'.2.le⟩ j) σ hσ ?_
    have hrb : r < Sx - (n : ℝ) / 4 := by
      have : (Sx : ℝ) = 3375 / 128 := rfl
      have h2 := hr.2
      simp only at h2
      rw [this]; linarith
    have hab : max (Sx - ((n : ℝ) + 1) / 4) r < Sx - (n : ℝ) / 4 := max_lt (by linarith) hrb
    have hsub : Ioo (max (Sx - ((n : ℝ) + 1) / 4) r) (Sx - (n : ℝ) / 4) ⊆
        Ioo (Sx - ((n : ℝ) + 1) / 4) (Sx - (n : ℝ) / 4) ∩ Ici r := fun t ht =>
      ⟨⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, ((le_max_right _ _).trans_lt ht.1).le⟩
    refine closure_mono hsub ?_
    rw [closure_Ioo hab.ne]
    exact ⟨max_le hσn.1 hσ, hσn.2⟩
  · exact hfar {a | |a.2.2 0| ≤ 1.57e-17 * Real.exp (-(a.2.1 - Sx))} (isClosed_le (cj 0).abs (cb _))
      fun n σ hσ h' => (h n).hk σ hσ h'
  · exact hfar {a | |a.2.2 1| ≤ 2.94e-17 * Real.exp (-(a.2.1 - Sx))} (isClosed_le (cj 1).abs (cb _))
      fun n σ hσ h' => (h n).hm σ hσ h'
  · exact hfar {a | |a.2.2 2| ≤ 2.21e-16 * Real.exp (-(a.2.1 - Sx))} (isClosed_le (cj 2).abs (cb _))
      fun n σ hσ h' => (h n).hp σ hσ h'
  · exact hfar {a | |a.2.2 3 - a.2.1| ≤ 9.3e-34 * Real.exp (-(a.2.1 - Sx))}
      (isClosed_le ((cj 3).sub cσ).abs (cb _)) fun n σ hσ h' => (h n).hq σ hσ h'

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.exists_FinSol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.exists_FinSol
