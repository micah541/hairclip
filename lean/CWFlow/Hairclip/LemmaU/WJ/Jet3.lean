import CWFlow.Hairclip.SAD1.Xi3

/-!
# Lemma U, unit M1 (part 1): third-order jets with a finite break set

`TAKEOVER/LU_PLAN/LU_PLAN.md` §2, unit M1. Records `TAKEOVER/LU_M1/`.

A function of `s` whose first two derivatives exist everywhere and whose second derivative is differentiable off a
finite break set `B` (the class of the Lemma U weight: `Ψ_ρ ∈ C²`, `Ψ‴` bounded and piecewise continuous,
`lemmaU_v44.tex:281`) is recorded as four functions `J 0, J 1, J 2, J 3` with

* `J 0′ = J 1`, `J 1′ = J 2` at every point, `J 2` continuous;
* `J 2′ = J 3` off `B`, `J 3` continuous off `B`;
* `J 3` measurable and bounded on every compact interval (so integrable there, `IsJ3.i3`).

This is exactly the form the divergence-form identities `SA.D1.Div.divForm_j_i` consume
(`SAD1/DivAlg.lean`, `SAD1/DivAlg2.lean`: rules off a `Finset` `Bk`, `X m` continuous for `m < 3`).

Proved here: products (`IsJ3.mul`, Leibniz up to order 3, `mulJ_eq_sum`), affine reparametrisation
(`IsJ3.affine`), `1 − J` (`IsJ3.oneSub`), smooth functions (`IsJ3.smooth`), the smoothstep
(`isJ3_sJ`: `S, S′, S″, S‴` with breaks `{0, 1}`), and the identification of jets with `iteratedDeriv` on an open
set where the rules hold (`iteratedDeriv_eq_jet`).
-/

open Set Real MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.WJ

open CWFlow.Hairclip.Step3.SA.D1

/-- `F` is bounded on `[a, b]` by a nonnegative constant. -/
def BddOn (F : ℝ → ℝ) (a b : ℝ) : Prop := ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc a b, |F s| ≤ M

theorem BddOn.of_continuous {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) : BddOn F a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
  have := hC s hs
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem BddOn.add {F G : ℝ → ℝ} {a b : ℝ} (hF : BddOn F a b) (hG : BddOn G a b) :
    BddOn (fun s => F s + G s) a b := by
  obtain ⟨M, hM0, hM⟩ := hF
  obtain ⟨N, hN0, hN⟩ := hG
  exact ⟨M + N, by positivity, fun s hs => (abs_add_le _ _).trans (add_le_add (hM s hs) (hN s hs))⟩

theorem BddOn.mul {F G : ℝ → ℝ} {a b : ℝ} (hF : BddOn F a b) (hG : BddOn G a b) :
    BddOn (fun s => F s * G s) a b := by
  obtain ⟨M, hM0, hM⟩ := hF
  obtain ⟨N, hN0, hN⟩ := hG
  refine ⟨M * N, by positivity, fun s hs => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM s hs) (hN s hs) (abs_nonneg _) hM0

theorem BddOn.const_mul {F : ℝ → ℝ} {a b : ℝ} (hF : BddOn F a b) (c : ℝ) : BddOn (fun s => c * F s) a b :=
  (BddOn.of_continuous continuous_const a b).mul hF

theorem BddOn.integrableOn {F : ℝ → ℝ} {a b : ℝ} (hm : Measurable F) (hF : BddOn F a b) :
    IntegrableOn F (Icc a b) volume := by
  obtain ⟨M, _, hM⟩ := hF
  refine Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun s hs => ?_)
  simpa [Real.norm_eq_abs] using hM s hs

/-- **Third-order jets with break set `B`** (see the module docstring). -/
structure IsJ3 (J : ℕ → ℝ → ℝ) (B : Finset ℝ) : Prop where
  d0 : ∀ s, HasDerivAt (J 0) (J 1 s) s
  d1 : ∀ s, HasDerivAt (J 1) (J 2 s) s
  c2 : Continuous (J 2)
  d2 : ∀ s, s ∉ B → HasDerivAt (J 2) (J 3 s) s
  c3 : ∀ s, s ∉ B → ContinuousAt (J 3) s
  m3 : Measurable (J 3)
  b3 : ∀ a b : ℝ, BddOn (J 3) a b

namespace IsJ3

variable {J f g : ℕ → ℝ → ℝ} {B B' : Finset ℝ}

theorem c0 (h : IsJ3 J B) : Continuous (J 0) :=
  continuous_iff_continuousAt.2 fun s => (h.d0 s).continuousAt

theorem c1 (h : IsJ3 J B) : Continuous (J 1) :=
  continuous_iff_continuousAt.2 fun s => (h.d1 s).continuousAt

theorem cont (h : IsJ3 J B) : ∀ m < 3, Continuous (J m) := by
  intro m hm
  interval_cases m
  · exact h.c0
  · exact h.c1
  · exact h.c2

/-- The rules `D J_m = J_{m+1}`, `m < 3`, off `B` (the `hX` premise of `divForm_j_i`). -/
theorem deriv_lt (h : IsJ3 J B) : ∀ s, s ∉ B → ∀ m < 3, HasDerivAt (J m) (J (m + 1) s) s := by
  intro s hs m hm
  interval_cases m
  · exact h.d0 s
  · exact h.d1 s
  · exact h.d2 s hs

theorem i3 (h : IsJ3 J B) (a b : ℝ) : IntegrableOn (J 3) (Icc a b) volume :=
  (h.b3 a b).integrableOn h.m3

theorem mono (h : IsJ3 J B) (hB : B ⊆ B') : IsJ3 J B' where
  d0 := h.d0
  d1 := h.d1
  c2 := h.c2
  d2 := fun s hs => h.d2 s fun h' => hs (hB h')
  c3 := fun s hs => h.c3 s fun h' => hs (hB h')
  m3 := h.m3
  b3 := h.b3

end IsJ3

/-! ### Products (Leibniz to order 3) -/

/-- The jets of a product: `(fg)^{(m)} = Σ_k C(m,k) f^{(k)} g^{(m−k)}`, written out for `m ≤ 3` (`0` beyond). -/
def mulJ (f g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => f 0 s * g 0 s
  | 1 => fun s => f 1 s * g 0 s + f 0 s * g 1 s
  | 2 => fun s => f 2 s * g 0 s + 2 * (f 1 s * g 1 s) + f 0 s * g 2 s
  | 3 => fun s => f 3 s * g 0 s + 3 * (f 2 s * g 1 s) + 3 * (f 1 s * g 2 s) + f 0 s * g 3 s
  | _ + 4 => fun _ => 0

/-- `mulJ` is the Leibniz sum for `m ≤ 3`. -/
theorem mulJ_eq_sum (f g : ℕ → ℝ → ℝ) {m : ℕ} (hm : m ≤ 3) (s : ℝ) :
    mulJ f g m s = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * f k s * g (m - k) s := by
  interval_cases m <;> simp [mulJ, Finset.sum_range_succ, Nat.choose] <;> ring

theorem IsJ3.mul {f g : ℕ → ℝ → ℝ} {B : Finset ℝ} (hf : IsJ3 f B) (hg : IsJ3 g B) : IsJ3 (mulJ f g) B where
  d0 s := by
    show HasDerivAt (fun s => f 0 s * g 0 s) (f 1 s * g 0 s + f 0 s * g 1 s) s
    exact (hf.d0 s).mul (hg.d0 s)
  d1 s := by
    show HasDerivAt (fun s => f 1 s * g 0 s + f 0 s * g 1 s)
      (f 2 s * g 0 s + 2 * (f 1 s * g 1 s) + f 0 s * g 2 s) s
    exact (((hf.d1 s).mul (hg.d0 s)).add ((hf.d0 s).mul (hg.d1 s))).congr_deriv (by ring)
  c2 := by
    show Continuous fun s => f 2 s * g 0 s + 2 * (f 1 s * g 1 s) + f 0 s * g 2 s
    have := hf.c0; have := hf.c1; have := hf.c2; have := hg.c0; have := hg.c1; have := hg.c2
    fun_prop
  d2 s hs := by
    show HasDerivAt (fun s => f 2 s * g 0 s + 2 * (f 1 s * g 1 s) + f 0 s * g 2 s)
      (f 3 s * g 0 s + 3 * (f 2 s * g 1 s) + 3 * (f 1 s * g 2 s) + f 0 s * g 3 s) s
    exact ((((hf.d2 s hs).mul (hg.d0 s)).add (((hf.d1 s).mul (hg.d1 s)).const_mul 2)).add
      ((hf.d0 s).mul (hg.d2 s hs))).congr_deriv (by ring)
  c3 s hs := by
    show ContinuousAt (fun s => f 3 s * g 0 s + 3 * (f 2 s * g 1 s) + 3 * (f 1 s * g 2 s) + f 0 s * g 3 s) s
    have a0 := hf.c0.continuousAt (x := s); have a1 := hf.c1.continuousAt (x := s)
    have a2 := hf.c2.continuousAt (x := s); have a3 := hf.c3 s hs
    have b0 := hg.c0.continuousAt (x := s); have b1 := hg.c1.continuousAt (x := s)
    have b2 := hg.c2.continuousAt (x := s); have b3 := hg.c3 s hs
    exact (((a3.mul b0).add ((a2.mul b1).const_mul 3)).add ((a1.mul b2).const_mul 3)).add (a0.mul b3)
  m3 := by
    show Measurable fun s => f 3 s * g 0 s + 3 * (f 2 s * g 1 s) + 3 * (f 1 s * g 2 s) + f 0 s * g 3 s
    have := hf.m3; have := hg.m3
    have := hf.c0.measurable; have := hf.c1.measurable; have := hf.c2.measurable
    have := hg.c0.measurable; have := hg.c1.measurable; have := hg.c2.measurable
    fun_prop
  b3 a b := by
    show BddOn (fun s => f 3 s * g 0 s + 3 * (f 2 s * g 1 s) + 3 * (f 1 s * g 2 s) + f 0 s * g 3 s) a b
    have C := fun (F : ℝ → ℝ) (hF : Continuous F) => BddOn.of_continuous hF a b
    exact ((((hf.b3 a b).mul (C _ hg.c0)).add (((C _ hf.c2).mul (C _ hg.c1)).const_mul 3)).add
      (((C _ hf.c1).mul (C _ hg.c2)).const_mul 3)).add ((C _ hf.c0).mul (hg.b3 a b))

/-! ### `1 − J` and affine reparametrisation -/

/-- The jets of `1 − J`. -/
def oneSubJ (J : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun s => 1 - J 0 s
  | m + 1 => fun s => -J (m + 1) s

theorem IsJ3.oneSub {J : ℕ → ℝ → ℝ} {B : Finset ℝ} (h : IsJ3 J B) : IsJ3 (oneSubJ J) B where
  d0 s := (h.d0 s).const_sub 1
  d1 s := (h.d1 s).neg
  c2 := h.c2.neg
  d2 s hs := (h.d2 s hs).neg
  c3 s hs := (h.c3 s hs).neg
  m3 := h.m3.neg
  b3 a b := by
    obtain ⟨M, hM0, hM⟩ := h.b3 a b
    exact ⟨M, hM0, fun s hs => by simp only [oneSubJ, abs_neg]; exact hM s hs⟩

/-- The jets of `s ↦ J((s − a)/L)`: `J_m((s − a)/L)/L^m`. -/
def affineJ (J : ℕ → ℝ → ℝ) (a L : ℝ) : ℕ → ℝ → ℝ := fun m s => J m ((s - a) / L) / L ^ m

theorem hasDerivAt_affine (a L s : ℝ) : HasDerivAt (fun s => (s - a) / L) (1 / L) s :=
  ((hasDerivAt_id s).sub_const a).div_const L

/-- **Affine reparametrisation.** `L > 0`; the break set `B` is carried to `a + L·B`, which must lie in `B'`. -/
theorem IsJ3.affine {J : ℕ → ℝ → ℝ} {B B' : Finset ℝ} (h : IsJ3 J B) {a L : ℝ} (hL : 0 < L)
    (hB : ∀ t ∈ B, a + L * t ∈ B') : IsJ3 (affineJ J a L) B' := by
  have hL0 : L ≠ 0 := hL.ne'
  have key : ∀ (m : ℕ) (s : ℝ), HasDerivAt (J m) (J (m + 1) ((s - a) / L)) ((s - a) / L) →
      HasDerivAt (affineJ J a L m) (affineJ J a L (m + 1) s) s := by
    intro m s hd
    have := (hd.comp s (hasDerivAt_affine a L s)).div_const (L ^ m)
    refine this.congr_deriv ?_
    simp only [affineJ, pow_succ]
    field_simp
  have hnot : ∀ s, s ∉ B' → (s - a) / L ∉ B := by
    intro s hs ht
    apply hs
    have := hB _ ht
    rwa [mul_div_cancel₀ _ hL0, add_sub_cancel] at this
  refine ⟨fun s => key 0 s (h.d0 _), fun s => key 1 s (h.d1 _), ?_, fun s hs => key 2 s (h.d2 _ (hnot s hs)),
    ?_, ?_, ?_⟩
  · show Continuous fun s => J 2 ((s - a) / L) / L ^ 2
    exact (h.c2.comp (by fun_prop : Continuous fun s : ℝ => (s - a) / L)).div_const _
  · intro s hs
    show ContinuousAt (fun s => J 3 ((s - a) / L) / L ^ 3) s
    exact ((h.c3 _ (hnot s hs)).comp (f := fun s : ℝ => (s - a) / L)
      (by fun_prop : Continuous fun s : ℝ => (s - a) / L).continuousAt).div_const _
  · show Measurable fun s => J 3 ((s - a) / L) / L ^ 3
    exact (h.m3.comp (by fun_prop : Measurable fun s : ℝ => (s - a) / L)).div_const _
  · intro c d
    obtain ⟨M, hM0, hM⟩ := h.b3 ((c - a) / L) ((d - a) / L)
    refine ⟨M / L ^ 3, by positivity, fun s hs => ?_⟩
    simp only [affineJ, abs_div, abs_pow, abs_of_pos hL]
    refine div_le_div_of_nonneg_right (hM _ ⟨?_, ?_⟩) (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith [hs.1]) hL.le
    · exact div_le_div_of_nonneg_right (by linarith [hs.2]) hL.le

/-! ### Smooth functions -/

/-- The jets of a `C³` function: its iterated derivatives. -/
def smoothJ (T : ℝ → ℝ) : ℕ → ℝ → ℝ := fun m => iteratedDeriv m T

theorem IsJ3.smooth {T : ℝ → ℝ} (hT : ContDiff ℝ 3 T) (B : Finset ℝ) : IsJ3 (smoothJ T) B := by
  have hd : ∀ m : ℕ, m < 3 → ∀ s, HasDerivAt (iteratedDeriv m T) (iteratedDeriv (m + 1) T s) s := by
    intro m hm s
    have := ((hT.differentiable_iteratedDeriv m (by exact_mod_cast hm)) s).hasDerivAt
    rwa [← iteratedDeriv_succ] at this
  have c3 : Continuous (iteratedDeriv 3 T) := hT.continuous_iteratedDeriv 3 le_rfl
  exact ⟨hd 0 (by norm_num), hd 1 (by norm_num), hT.continuous_iteratedDeriv 2 (by norm_num),
    fun s _ => hd 2 (by norm_num) s, fun s _ => c3.continuousAt, c3.measurable,
    fun a b => BddOn.of_continuous c3 a b⟩

/-! ### The smoothstep `S` with its third derivative -/

/-- `S, S′, S″, S‴` (`S‴ = Cut.sstep3`, the indicator of `(0,1)` times `60(1 − 6σ + 6σ²)`); `0` beyond. -/
def sJ : ℕ → ℝ → ℝ
  | 0 => LemmaO.sstep
  | 1 => LemmaO.sstep1
  | 2 => LemmaO.sstep2
  | 3 => Cut.sstep3
  | _ + 4 => fun _ => 0

theorem continuousAt_sstep3 {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ ≠ 1) : ContinuousAt Cut.sstep3 σ := by
  rcases lt_or_gt_of_ne h0 with hn | hp
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact (Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.2 (le_of_lt hy))) _).symm
  rcases lt_or_gt_of_ne h1 with hl | hg
  · refine Cut.continuous_sPoly3.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hp hl] with y hy
    exact (Set.indicator_of_mem hy _).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds hg] with y hy
    exact (Set.indicator_of_notMem (fun h => absurd h.2 (not_lt.2 (le_of_lt hy))) _).symm

/-- **The smoothstep jets** have break set `{0, 1}`. -/
theorem isJ3_sJ : IsJ3 sJ {0, 1} where
  d0 := LemmaO.hasDerivAt_sstep
  d1 := LemmaO.hasDerivAt_sstep1
  c2 := LemmaO.continuous_sstep2
  d2 s hs := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact Cut.hasDerivAt_sstep2_off hs.1 hs.2
  c3 s hs := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    exact continuousAt_sstep3 hs.1 hs.2
  m3 := Cut.measurable_sstep3
  b3 a b := ⟨60, by norm_num, fun s _ => Cut.abs_sstep3_le s⟩

theorem sJ_le_zero {σ : ℝ} (h : σ ≤ 0) : ∀ k, sJ k σ = 0 := by
  intro k
  match k with
  | 0 => exact Cut.sstep_le_zero h
  | 1 => exact Cut.sstep1_le_zero h
  | 2 => exact Cut.sstep2_le_zero h
  | 3 => exact Set.indicator_of_notMem (fun hm => absurd hm.1 (not_lt.2 h)) _
  | _ + 4 => rfl

theorem sJ_ge_one {σ : ℝ} (h : 1 ≤ σ) : sJ 0 σ = 1 ∧ ∀ k, 1 ≤ k → sJ k σ = 0 := by
  refine ⟨Cut.sstep_ge_one h, fun k hk => ?_⟩
  match k with
  | 0 => omega
  | 1 => exact Cut.sstep1_ge_one h
  | 2 => exact Cut.sstep2_ge_one h
  | 3 => exact Set.indicator_of_notMem (fun hm => absurd hm.2 (not_lt.2 h)) _
  | _ + 4 => rfl

/-! ### Products with a vanishing or trivial factor -/

theorem mulJ_zero_left {f g : ℕ → ℝ → ℝ} {s : ℝ} (h : ∀ k ≤ 3, f k s = 0) : ∀ m, mulJ f g m s = 0 := by
  intro m
  match m with
  | 0 => simp [mulJ, h 0 (by norm_num)]
  | 1 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num)]
  | 2 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]
  | 3 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  | _ + 4 => rfl

theorem mulJ_zero_right {f g : ℕ → ℝ → ℝ} {s : ℝ} (h : ∀ k ≤ 3, g k s = 0) : ∀ m, mulJ f g m s = 0 := by
  intro m
  match m with
  | 0 => simp [mulJ, h 0 (by norm_num)]
  | 1 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num)]
  | 2 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]
  | 3 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  | _ + 4 => rfl

/-- A factor with jets `(1, 0, 0, 0)` at `s` acts as the identity on jets of order `≤ 3`. -/
theorem mulJ_one_left {f g : ℕ → ℝ → ℝ} {s : ℝ} (h0 : f 0 s = 1) (h : ∀ k, 1 ≤ k → k ≤ 3 → f k s = 0) :
    ∀ m ≤ 3, mulJ f g m s = g m s := by
  intro m hm
  interval_cases m
  · simp [mulJ, h0]
  · simp [mulJ, h0, h 1 (by norm_num) (by norm_num)]
  · simp [mulJ, h0, h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num)]
  · simp [mulJ, h0, h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num),
      h 3 (by norm_num) (by norm_num)]

theorem mulJ_one_right {f g : ℕ → ℝ → ℝ} {s : ℝ} (h0 : g 0 s = 1) (h : ∀ k, 1 ≤ k → k ≤ 3 → g k s = 0) :
    ∀ m ≤ 3, mulJ f g m s = f m s := by
  intro m hm
  interval_cases m
  · simp [mulJ, h0]
  · simp [mulJ, h0, h 1 (by norm_num) (by norm_num)]
  · simp [mulJ, h0, h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num)]
  · simp [mulJ, h0, h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num),
      h 3 (by norm_num) (by norm_num)]

/-! ### Jets agree with `iteratedDeriv` where the rules hold -/

/-- If `f = J 0` on an open set `U` and `D J_l = J_{l+1}` on `U` for `l < n`, then `f^{(l)} = J_l` on `U`, `l ≤ n`. -/
theorem iteratedDeriv_eq_jet {f : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (n : ℕ)
    (h0 : ∀ x ∈ U, f x = J 0 x) (hd : ∀ l < n, ∀ x ∈ U, HasDerivAt (J l) (J (l + 1) x) x) :
    ∀ l ≤ n, ∀ x ∈ U, iteratedDeriv l f x = J l x := by
  intro l
  induction l with
  | zero => intro _ x hx; simpa using h0 x hx
  | succ l ih =>
    intro hl x hx
    have hev : iteratedDeriv l f =ᶠ[𝓝 x] J l :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => ih (by omega) y hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (hd l (by omega) x hx).deriv

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.IsJ3.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsJ3.mul

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.IsJ3.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsJ3.affine

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.IsJ3.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IsJ3.smooth

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.isJ3_sJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isJ3_sJ

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.iteratedDeriv_eq_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms iteratedDeriv_eq_jet

end CWFlow.Hairclip.Step3.LemmaU.WJ
