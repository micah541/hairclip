import CWFlow.Hairclip.S1Ex.TailTube

/-!
# S1Ex, far field (5): the far-field hypothesis `TailHyp`

Records: `s1spec/writeup/lean_wp/TAKEOVER/S1EX_T/`. For every `L ≥ S` and every parameter `ε` the clamped system is
solved backward from the rational ansatz at `σ = L`; by `core` the solution stays in `Tube`, which is independent of `L`.
`TailSet` is the closed set carried to the limit: the state at `σ` is the ansatz with parameter `ε`, up to the errors of
`Tube`. `tailHyp : TailHyp TailSet` is the statement consumed by the finite part.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex.Tail

/-- `μ = (σ/4)^{1/3}` -/
def mu (σ : ℝ) : ℝ := (σ / 4) ^ (1 / 3 : ℝ)

theorem continuous_mu : Continuous mu :=
  (Real.continuous_rpow_const (by norm_num)).comp (continuous_id.div_const 4)

theorem mu_cube {σ : ℝ} (h : 0 ≤ σ) : 4 * mu σ ^ 3 = σ := by
  rw [mu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num; ring

theorem mu_nonneg {σ : ℝ} (h : 0 ≤ σ) : 0 ≤ mu σ := by rw [mu]; positivity

theorem le_mu {σ : ℝ} (h : Sx ≤ σ) : 15 / 8 ≤ mu σ := by
  have hS : (0 : ℝ) < Sx := by norm_num [Sx]
  have h0 : 0 ≤ σ := hS.le.trans h
  by_contra hc
  have : mu σ ^ 3 < (15 / 8) ^ 3 := pow_lt_pow_left₀ (not_le.1 hc) (mu_nonneg h0) (by norm_num)
  have h3 := mu_cube h0
  norm_num [Sx] at h this
  linarith

theorem mu_mono {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) : mu σ ≤ mu τ := by
  rw [mu, mu]; gcongr

/-- **The closed set carried to the limit**: `x = (ε, σ, u)` with `u` in the far-field enclosure of the ansatz with
parameter `ε` at `σ` (for `σ ≥ S`; see `tube_of_mem`). -/
def TailSet : Set (ℝ × ℝ × E4) := {x | Tube x.1 (max (15 / 8) (mu x.2.1)) x.2.2}

theorem tube_of_mem {ε σ : ℝ} {u : E4} (hσ : Sx ≤ σ) : (ε, σ, u) ∈ TailSet ↔ Tube ε (mu σ) u := by
  rw [TailSet, mem_ofPred_eq, max_eq_right (le_mu hσ)]

theorem isClosed_TailSet : IsClosed TailSet := by
  have cm : Continuous fun x : ℝ × ℝ × E4 => max (15 / 8) (mu x.2.1) :=
    continuous_const.max (continuous_mu.comp (by fun_prop))
  have hm : ∀ x : ℝ × ℝ × E4, 0 < max (15 / 8) (mu x.2.1) := fun x => lt_max_of_lt_left (by norm_num)
  generalize hM : (fun x : ℝ × ℝ × E4 => max (15 / 8) (mu x.2.1)) = m at cm
  have hm : ∀ x, 0 < m x := fun x => by rw [← hM]; exact hm x
  have e : TailSet = {x | Tube x.1 (m x) x.2.2} := by rw [← hM]; rfl
  have cex : Continuous fun x => ex (m x) := by unfold ex; fun_prop
  have cen : Continuous fun x => en (m x) := by unfold en; fun_prop
  have ctt : Continuous fun x => tt (m x) := by
    unfold tt
    exact continuous_const.div (by fun_prop) fun x => by have := hm x; positivity
  have crh : Continuous fun x => rh (m x) := by
    unfold rh
    exact (continuous_const.div cm fun x => (hm x).ne').pow 16
  have cu : ∀ i, Continuous fun x : ℝ × ℝ × E4 => x.2.2 i := fun i => by fun_prop
  have cY : ∀ l, Continuous fun x : ℝ × ℝ × E4 => x.1 * ev l (tt (m x)) := fun l =>
    continuous_fst.mul ((continuous_ev l).comp ctt)
  have c0 : Continuous fun x : ℝ × ℝ × E4 => D0 x.1 (m x) x.2.2 :=
    (((cex.mul cm).mul (cu 0)).div_const _).sub (cY a0)
  have c1 : Continuous fun x : ℝ × ℝ × E4 => D1 x.1 (m x) x.2.2 :=
    ((cex.mul (cu 1)).div_const _).sub (cY a1)
  have c2 : Continuous fun x : ℝ × ℝ × E4 => D2 x.1 (m x) x.2.2 :=
    ((cex.mul (cu 2)).div (by fun_prop) fun x => by have := hm x; positivity).sub (cY a2)
  have cV : Continuous fun x : ℝ × ℝ × E4 => VV (D0 x.1 (m x) x.2.2) (D1 x.1 (m x) x.2.2) (D2 x.1 (m x) x.2.2) := by
    unfold VV; fun_prop
  have e2 : TailSet = {x | VV (D0 x.1 (m x) x.2.2) (D1 x.1 (m x) x.2.2) (D2 x.1 (m x) x.2.2) ≤
        6 * zt ^ 2 * rh (m x) ^ 2} ∩
      ({x | |D0 x.1 (m x) x.2.2 - D1 x.1 (m x) x.2.2 + D2 x.1 (m x) x.2.2| ≤ 3 * al * rh (m x)} ∩
        {x | |x.2.2 3 - 4 * m x ^ 3| ≤ vr * en (m x) ^ 2}) := by
    rw [e]; ext x
    exact ⟨fun h => ⟨h.V, h.A, h.r⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e2]
  exact (isClosed_le cV (continuous_const.mul (crh.pow 2))).inter
    ((isClosed_le ((c0.sub c1).add c2).abs (continuous_const.mul crh)).inter
      (isClosed_le ((cu 3).sub (continuous_const.mul (cm.pow 3))).abs (continuous_const.mul (cen.pow 2))))

/-! ### From `μ` to `σ` -/

theorem en_le {μ : ℝ} (hμ : 15 / 8 ≤ μ) : en μ ≤ Real.exp (-(4 * μ ^ 3 - Sx)) ∧
    μ / (15 / 8) * en μ ≤ Real.exp (-(4 * μ ^ 3 - Sx)) := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 15 / 8 * (4 * μ ^ 3 - Sx) ≤ 3 * μ ^ 4 - 3 * (15 / 8) ^ 4 := by
    have := mul_nonneg (sq_nonneg (μ - 15 / 8)) (by positivity : 0 ≤ 3 * μ ^ 2 + 15 / 4 * μ + (15 / 8) ^ 2)
    rw [Sx]; nlinarith
  have h2 : μ / (15 / 8) - 1 ≤ 7 / 8 * (4 * μ ^ 3 - Sx) := by
    have := mul_nonneg (sub_nonneg.2 hμ) (by nlinarith : 0 ≤ μ ^ 2 + 15 / 8 * μ + (15 / 8) ^ 2 - 1)
    rw [Sx]; nlinarith
  have h3 : 0 ≤ μ / (15 / 8) - 1 := by rw [sub_nonneg, le_div_iff₀ (by norm_num)]; linarith
  constructor
  · exact Real.exp_le_exp.2 (by linarith)
  · have h4 : μ / (15 / 8) ≤ Real.exp (μ / (15 / 8) - 1) := by linarith [Real.add_one_le_exp (μ / (15 / 8) - 1)]
    calc _ ≤ Real.exp (μ / (15 / 8) - 1) * en μ := by gcongr; exact (en_pos μ).le
      _ = Real.exp (μ / (15 / 8) - 1 + -(3 * μ ^ 4 - 3 * (15 / 8) ^ 4)) := by rw [en, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The bounds of the interface, at one point. -/
theorem Tube.bounds {ε σ : ℝ} {u : E4} (h : Tube ε (mu σ) u) (hσ : Sx ≤ σ) (hε : |ε| ≤ eb) :
    |u 0| ≤ 1.57e-17 * Real.exp (-(σ - Sx)) ∧ |u 1| ≤ 2.94e-17 * Real.exp (-(σ - Sx)) ∧
      |u 2| ≤ 2.21e-16 * Real.exp (-(σ - Sx)) ∧ |u 3 - σ| ≤ 9.3e-34 * Real.exp (-(σ - Sx)) := by
  have hS : (0 : ℝ) < Sx := by norm_num [Sx]
  have hμ := le_mu hσ
  have hμ0 : 0 < mu σ := by linarith
  have h3 := mu_cube (hS.le.trans hσ)
  obtain ⟨b0, b1, b2⟩ := h.bd hμ hε
  obtain ⟨e1, e2⟩ := en_le hμ
  have hr := h.r
  rw [h3] at e1 e2 hr
  have he := en_pos (mu σ)
  have he1 := en_le_one hμ
  have hH : 0 < HH := by norm_num [HH]
  have hv : 0 < vr := by norm_num [vr]
  generalize Real.exp (-(σ - Sx)) = E at *
  have hE : 0 < E := he.trans_le e1
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc _ ≤ HH * en (mu σ) := b0
      _ ≤ HH * E := by gcongr
      _ ≤ _ := by gcongr; norm_num [HH]
  · calc _ ≤ 15 / 8 * HH * en (mu σ) := b1
      _ ≤ 15 / 8 * HH * E := by gcongr
      _ ≤ _ := by gcongr; norm_num [HH]
  · calc _ ≤ 4 * mu σ * (15 / 8) * HH * en (mu σ) := b2
      _ = 4 * (15 / 8) ^ 2 * HH * (mu σ / (15 / 8) * en (mu σ)) := by ring
      _ ≤ 4 * (15 / 8) ^ 2 * HH * E := by gcongr
      _ ≤ _ := by gcongr; norm_num [HH]
  · calc _ ≤ vr * en (mu σ) ^ 2 := hr
      _ ≤ vr * en (mu σ) := by
        have : en (mu σ) ^ 2 ≤ en (mu σ) := by nlinarith
        gcongr
      _ ≤ vr * E := by gcongr
      _ ≤ _ := by gcongr; norm_num [vr]

/-! ### The start enclosure at `S` -/

theorem Yq0 : |evq a0 t0 - 1600713642310821621686083406799311936495776493531133704395131 / 2 ^ 200| ≤ 1 / 2 ^ 200 := by
  decide +kernel
theorem Yq1 : |15 / 8 * evq a1 t0 - -3021264255976236209018565162627696674236585332338579168532467 / 2 ^ 200| ≤
    1 / 2 ^ 200 := by decide +kernel
theorem Yq2 : |225 / 16 * evq a2 t0 - 22661110878639086521011544811407113532965910420107562611154913 / 2 ^ 200| ≤
    1 / 2 ^ 200 := by decide +kernel

theorem start_aux {u ε y Y c D e : ℝ} (hc : 0 < c) (hu : |u / c - ε * y| ≤ D) (hy : |c * y - Y| ≤ 1 / 2 ^ 200)
    (hε : |ε| ≤ eb) (hD : c * D + eb * (1 / 2 ^ 200) ≤ e) : |u - ε * Y| ≤ e := by
  have e1 : u - ε * Y = c * (u / c - ε * y) + ε * (c * y - Y) := by field_simp; ring
  rw [e1]
  refine (abs_add_le _ _).trans (le_trans ?_ hD)
  rw [abs_mul, abs_mul, abs_of_pos hc]
  have : 0 ≤ eb := (abs_nonneg _).trans hε
  gcongr

theorem Tube.start {ε : ℝ} {u : E4} (h : Tube ε (15 / 8) u) (hε : |ε| ≤ eb) :
    (∀ j : Fin 3, |u j.castSucc - ε * Yq j.castSucc| ≤ eS j.castSucc) ∧ |u 3 - Sx| ≤ eS 3 := by
  obtain ⟨h0, h1, h2⟩ := h.dev le_rfl
  have hr := h.r
  have ex1 : ex (15 / 8) = 1 := by simp [ex]
  have en1 : en (15 / 8) = 1 := by simp [en]
  have rh1 : rh (15 / 8) = 1 := by norm_num [rh]
  have tt1 : tt (15 / 8) = ((t0 : ℚ) : ℝ) := by norm_num [tt, t0]
  rw [rh1, mul_one, D0, N0, ex1, tt1, ev_cast] at h0
  rw [rh1, mul_one, D1, N1, ex1, tt1, ev_cast] at h1
  rw [rh1, mul_one, D2, N2, ex1, tt1, ev_cast] at h2
  have y0 := (Rat.cast_le (K := ℝ)).2 Yq0
  have y1 := (Rat.cast_le (K := ℝ)).2 Yq1
  have y2 := (Rat.cast_le (K := ℝ)).2 Yq2
  push_cast at y0 y1 y2
  have h0' : |u 0 / 1 - ε * ((evq a0 t0 : ℚ) : ℝ)| ≤ al + 2 * zt := by rw [div_one]; convert h0 using 3; ring
  have h1' : |u 1 / (15 / 8) - ε * ((evq a1 t0 : ℚ) : ℝ)| ≤ al + 2 * zt := by convert h1 using 3; ring
  have h2' : |u 2 / (225 / 16) - ε * ((evq a2 t0 : ℚ) : ℝ)| ≤ al + 2 * zt := by convert h2 using 3; ring
  have k0 := start_aux (e := 28570176 / 2 ^ 150) (c := 1) one_pos h0' (by rw [one_mul]; exact y0) hε
    (by norm_num [al, zt, eb])
  have k1 := start_aux (e := 53569080 / 2 ^ 150) (c := 15 / 8) (by norm_num) h1' y1 hε
    (by norm_num [al, zt, eb])
  have k2 := start_aux (e := 401768097 / 2 ^ 150) (c := 225 / 16) (by norm_num) h2' y2 hε
    (by norm_num [al, zt, eb])
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · exact k0
    · exact k1
    · exact k2
  · rw [en1] at hr
    have : (4 : ℝ) * (15 / 8) ^ 3 = Sx := by norm_num [Sx]
    rw [this] at hr
    refine hr.trans ?_
    show _ ≤ (1319758017643 / 2 ^ 150 : ℝ)
    norm_num [vr]

/-! ### The family -/

/-- The ansatz at `σ = 4μ³` with `q = σ`. -/
def st (μ ε : ℝ) : E4 := ![ε * (15 / 8 / μ * ev a0 (tt μ) * en μ), ε * (15 / 8 * ev a1 (tt μ) * en μ),
  ε * (4 * μ * (15 / 8) * ev a2 (tt μ) * en μ), 4 * μ ^ 3]

theorem continuous_st (μ : ℝ) : Continuous (st μ) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [st] <;> fun_prop

theorem D_st {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) : D0 ε μ (st μ ε) = 0 ∧ D1 ε μ (st μ ε) = 0 ∧ D2 ε μ (st μ ε) = 0 := by
  have h := ex_en μ
  have e0 : st μ ε 0 = ε * (15 / 8 / μ * ev a0 (tt μ) * en μ) := rfl
  have e1 : st μ ε 1 = ε * (15 / 8 * ev a1 (tt μ) * en μ) := rfl
  have e2 : st μ ε 2 = ε * (4 * μ * (15 / 8) * ev a2 (tt μ) * en μ) := rfl
  refine ⟨?_, ?_, ?_⟩
  · have : N0 μ (st μ ε) = ex μ * en μ * (ε * ev a0 (tt μ)) := by rw [N0, e0]; field_simp
    rw [D0, this, h]; ring
  · have : N1 μ (st μ ε) = ex μ * en μ * (ε * ev a1 (tt μ)) := by rw [N1, e1]; field_simp
    rw [D1, this, h]; ring
  · have : N2 μ (st μ ε) = ex μ * en μ * (ε * ev a2 (tt μ)) := by rw [N2, e2]; field_simp
    rw [D2, this, h]; ring

/-- Backward solutions of the clamped system from a start value at `L`, with continuous dependence at `S`. -/
theorem exists_back {M L : ℝ} (hM : 0 ≤ M) (hL : Sx ≤ L) (y : ℝ → E4) (hy : Continuous y) :
    ∃ U : ℝ → ℝ → E4, (∀ ε, U ε L = y ε) ∧
      (∀ ε, ∀ σ ∈ Icc Sx L, HasDerivWithinAt (U ε) (G M (U ε σ)) (Icc Sx L) σ) ∧ Continuous fun ε => U ε Sx := by
  have hlip : LipschitzWith (KG M) (fun u => -G M u) := (lipschitz_G hM).neg
  have hab : -L ≤ -Sx := neg_le_neg hL
  choose W hW0 hW using fun ε => exists_sol hlip (C := M ^ 2 + M + 1) (fun u => by rw [norm_neg]; exact norm_G_le hM u)
    hab (y ε)
  refine ⟨fun ε σ => W ε (-σ), fun ε => hW0 ε, fun ε σ hσ => ?_, ?_⟩
  · have h1 := hW ε (-σ) ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩
    have h2 := h1.scomp σ ((hasDerivAt_neg σ).hasDerivWithinAt (s := Icc Sx L))
      (fun τ hτ => ⟨neg_le_neg hτ.2, neg_le_neg hτ.1⟩)
    refine h2.congr_deriv ?_
    simp
  · have hc : ∀ ε, ContinuousOn (W ε) (Icc (-L) (-Sx)) := fun ε t ht => (hW ε t ht).continuousWithinAt
    have hd : ∀ ε, ∀ t ∈ Ico (-L) (-Sx), HasDerivWithinAt (W ε) (-G M (W ε t)) (Ici t) t := fun ε t ht =>
      (hW ε t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    rw [continuous_iff_continuousAt]
    intro ε
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun ε' =>
      dist_le_of_trajectories_ODE (v := fun _ u => -G M u) (K := KG M) (fun _ => hlip) (hc ε') (hd ε') (hc ε) (hd ε)
        (by rw [hW0, hW0]) (-Sx) (right_mem_Icc.2 hab)) ?_)
    have h := (tendsto_iff_dist_tendsto_zero.1 (hy.tendsto ε)).mul_const (Real.exp (KG M * (-Sx - -L)))
    rwa [zero_mul] at h

theorem abs_le_eb {ε : ℝ} (h : ε ∈ Icc em ep) : |ε| ≤ eb := by
  have h1 : (0 : ℝ) ≤ em := by norm_num [em]
  have h2 : ep ≤ eb := by norm_num [ep, eb]
  rw [abs_of_nonneg (h1.trans h.1)]
  exact h.2.trans h2

/-- For every `L ≥ S` there is a family on `[S, L]`, with constants independent of `L`. -/
theorem exists_family {L : ℝ} (hL : Sx ≤ L) : ∃ U : ℝ → ℝ → E4, TailFamily TailSet L U := by
  have hS : (0 : ℝ) < Sx := by norm_num [Sx]
  have hL0 : 0 ≤ L := hS.le.trans hL
  have hm1 := le_mu hL
  have hm0 : 0 < mu L := by linarith
  have h3 := mu_cube hL0
  obtain ⟨U, hUL, hU, hUc⟩ := exists_back (M := L + 1) (by linarith) hL (st (mu L)) (continuous_st _)
  have hSx : (4 : ℝ) * (15 / 8) ^ 3 = Sx := by norm_num [Sx]
  -- the enclosure along `σ = 4μ³`
  have hT : ∀ ε ∈ Icc em ep, ∀ μ ∈ Icc (15 / 8) (mu L), Tube ε μ (U ε (4 * μ ^ 3)) := by
    intro ε hε
    obtain ⟨d0, d1, d2⟩ := D_st hm0 ε
    have hend : U ε (4 * mu L ^ 3) = st (mu L) ε := by rw [h3]; exact hUL ε
    refine core (w := fun μ => U ε (4 * μ ^ 3)) (M := L + 1) (abs_le_eb hε) hm1 (by rw [h3]) ?_
      (by simp only [hend]; exact d0) (by simp only [hend]; exact d1) (by simp only [hend]; exact d2)
      (by simp only [hend]; rfl)
    intro μ hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hmem : ∀ ν ∈ Icc (15 / 8) (mu L), 4 * ν ^ 3 ∈ Icc Sx L := fun ν hν => by
      have hν0 : 0 < ν := by linarith [hν.1]
      constructor
      · rw [← hSx]; gcongr; exact hν.1
      · rw [← h3]; gcongr; exact hν.2
    have h1 := (hU ε _ (hmem μ hμ)).scomp μ (((hasDerivAt_pow 3 μ).const_mul 4).hasDerivWithinAt
      (s := Icc (15 / 8) (mu L))) hmem
    refine h1.congr_deriv ?_
    congr 1; push_cast; ring
  have hT' : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, Tube ε (mu σ) (U ε σ) := fun ε hε σ hσ => by
    have h := hT ε hε (mu σ) ⟨le_mu hσ.1, mu_mono (hS.le.trans hσ.1) hσ.2⟩
    rwa [mu_cube (hS.le.trans hσ.1)] at h
  have hstart : ∀ ε ∈ Icc em ep, Tube ε (15 / 8) (U ε Sx) := fun ε hε => by
    have h := hT ε hε (15 / 8) ⟨le_rfl, hm1⟩
    rwa [hSx] at h
  refine ⟨U, ⟨fun ε hε σ hσ => ?_, hUc.continuousOn, fun ε hε => ((hstart ε hε).start (abs_le_eb hε)).1,
    fun ε hε => ((hstart ε hε).start (abs_le_eb hε)).2, fun ε hε σ hσ => ?_, fun ε hε σ hσ => ?_, fun ε hε σ hσ => ?_,
    fun ε hε σ hσ => ?_, fun ε hε σ hσ => (tube_of_mem hσ.1).2 (hT' ε hε σ hσ)⟩⟩
  · have h := hU ε σ hσ
    rwa [G_eq ((hT' ε hε σ hσ).le_M (le_mu hσ.1) (abs_le_eb hε)
      (by rw [mu_cube (hS.le.trans hσ.1)]; linarith [hσ.2]))] at h
  · exact ((hT' ε hε σ hσ).bounds hσ.1 (abs_le_eb hε)).1
  · exact ((hT' ε hε σ hσ).bounds hσ.1 (abs_le_eb hε)).2.1
  · exact ((hT' ε hε σ hσ).bounds hσ.1 (abs_le_eb hε)).2.2.1
  · exact ((hT' ε hε σ hσ).bounds hσ.1 (abs_le_eb hε)).2.2.2

/-- **The far-field hypothesis of the finite part, proved** (interface `S1Ex/Sys.lean`, `TailHyp`). -/
theorem tailHyp : TailHyp TailSet := ⟨isClosed_TailSet, Sx, fun _ hL => exists_family hL⟩

end CWFlow.Hairclip.S1Ex.Tail

/-- info: 'CWFlow.Hairclip.S1Ex.Tail.tailHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.Tail.tailHyp
