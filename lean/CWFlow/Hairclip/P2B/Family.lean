import CWFlow.Hairclip.P2K.Spline
import CWFlow.Hairclip.P2.TimeDer

/-!
# P2B: families of piecewise smooth functions and their time derivative (unit T of `TAKEOVER/P2KL/BASE_LINK.md`)

`Fam n U f fT`: `f s j` is the `j`-th `x`-derivative (`j ≤ n+1`), `fT s j = ∂ₛ f s j` (`j ≤ n`), all jointly continuous on `U × ℝ`, and `∂ₓ fT s j = fT s (j+1)`.
Closed under: gluing along a moving knot `c(s)` where the two families agree to order `n+1` (`Fam.glue`), reflection at a moving point (`Fam.rf`),
polynomials with moving coefficients (`Fam.poly`), primitives from `0` (`Fam.prim`).
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.P2 (JetR)

structure Fam (n : ℕ) (U : Set ℝ) (f fT : ℝ → ℕ → ℝ → ℝ) : Prop where
  cont : ∀ j ≤ n + 1, ContinuousOn (fun q : ℝ × ℝ => f q.1 j q.2) (U ×ˢ univ)
  dx : ∀ s ∈ U, ∀ j < n + 1, ∀ x, HasDerivAt (f s j) (f s (j + 1) x) x
  ds : ∀ s ∈ U, ∀ j ≤ n, ∀ x, HasDerivAt (fun r => f r j x) (fT s j x) s
  contT : ∀ j ≤ n, ContinuousOn (fun q : ℝ × ℝ => fT q.1 j q.2) (U ×ˢ univ)
  dxT : ∀ s ∈ U, ∀ j < n, ∀ x, HasDerivAt (fT s j) (fT s (j + 1) x) x

section
variable {n : ℕ} {U : Set ℝ} {f fT g gT : ℝ → ℕ → ℝ → ℝ} {c cT : ℝ → ℝ}

theorem slice_cont {F : ℝ → ℝ → ℝ} (h : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (U ×ˢ univ)) {s : ℝ} (hs : s ∈ U) : Continuous (F s) := by
  have := h.comp (f := fun x : ℝ => (s, x)) (s := univ) (by fun_prop) fun x _ => ⟨hs, mem_univ _⟩
  exact continuousOn_univ.1 this

theorem Fam.jet (h : Fam n U f fT) {s : ℝ} (hs : s ∈ U) : JetR (n + 1) (f s) := ⟨h.dx s hs, slice_cont (F := fun s => f s (n + 1)) (h.cont (n + 1) le_rfl) hs⟩
theorem Fam.jetT (h : Fam n U f fT) {s : ℝ} (hs : s ∈ U) : JetR n (fT s) := ⟨h.dxT s hs, slice_cont (F := fun s => fT s n) (h.contT n le_rfl) hs⟩

/-- Chain rule along a moving point. -/
theorem Fam.chain (h : Fam n U f fT) (hU : IsOpen U) {s : ℝ} (hs : s ∈ U) {j : ℕ} (hj : j ≤ n) {y : ℝ → ℝ} {y' : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun r => f r j (y r)) (fT s j (y s) + y' * f s (j + 1) (y s)) s := by
  have nb : U ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, y s) := (hU.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩
  have S := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (s, y s)) (f := fun r x => f r j x)
    (f₁ := fun r x => ContinuousLinearMap.toSpanSingleton ℝ (fT r j x)) (f₂ := fun r x => ContinuousLinearMap.toSpanSingleton ℝ (f r (j + 1) x))
    (by filter_upwards [nb] with v hv; exact (h.ds v.1 hv.1 j hj v.2).hasFDerivAt)
    (by filter_upwards [nb] with v hv; exact (h.dx v.1 hv.1 j (by omega) v.2).hasFDerivAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt).comp ((h.contT j hj).continuousAt nb))
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt).comp ((h.cont (j + 1) (by omega)).continuousAt nb))
  have := S.hasFDerivAt.comp_hasDerivAt (f := fun r => (r, y r)) s ((hasDerivAt_id s).prodMk hy)
  refine this.congr_deriv ?_
  show (1 : ℝ) • fT s j (y s) + y' • f s (j + 1) (y s) = _
  simp

theorem Fam.congr (h : Fam n U f fT) (hU : IsOpen U) (e : ∀ s ∈ U, ∀ j ≤ n + 1, f s j = g s j) : Fam n U g fT where
  cont j hj := (h.cont j hj).congr fun q hq => by simp only [e q.1 hq.1 j hj]
  dx s hs j hj x := by rw [← e s hs j (by omega), ← e s hs (j + 1) (by omega)]; exact h.dx s hs j hj x
  ds s hs j hj x := (h.ds s hs j hj x).congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hs] with r hr; rw [e r hr j (by omega)])
  contT := h.contT
  dxT := h.dxT

/-- The second component is determined: it is the derivative in `s`. -/
theorem Fam.deriv (h : Fam n U f fT) : Fam n U f (fun s j x => deriv (fun r => f r j x) s) where
  cont := h.cont
  dx := h.dx
  ds s hs j hj x := (h.ds s hs j hj x).differentiableAt.hasDerivAt
  contT j hj := (h.contT j hj).congr fun q hq => (h.ds q.1 hq.1 j hj q.2).deriv
  dxT s hs j hj x := by
    have e : ∀ i ≤ n, (fun x => _root_.deriv (fun r => f r i x) s) = fT s i := fun i hi => funext fun x => (h.ds s hs i hi x).deriv
    rw [e j hj.le, show _root_.deriv (fun r => f r (j + 1) x) s = fT s (j + 1) x from (h.ds s hs (j + 1) hj x).deriv]
    exact h.dxT s hs j hj x

theorem cont_pw {A B : ℝ × ℝ → ℝ} (hA : ContinuousOn A (U ×ˢ univ)) (hB : ContinuousOn B (U ×ˢ univ)) (hc : ContinuousOn c U)
    (e : ∀ s ∈ U, A (s, c s) = B (s, c s)) : ContinuousOn (fun q : ℝ × ℝ => if q.2 < c q.1 then A q else B q) (U ×ˢ univ) := by
  rintro ⟨s, x⟩ hq
  have cc : ContinuousWithinAt (fun q : ℝ × ℝ => c q.1) (U ×ˢ univ) (s, x) :=
    ContinuousWithinAt.comp (t := U) (hc s hq.1) continuousWithinAt_fst fun q hq => hq.1
  have cx : ContinuousWithinAt (fun q : ℝ × ℝ => q.2) (U ×ˢ univ) (s, x) := continuousWithinAt_snd
  rcases lt_trichotomy x (c s) with h | h | h
  · refine (hA _ hq).congr_of_eventuallyEq ?_ (if_pos h)
    filter_upwards [cx.eventually_lt cc h] with q hq using if_pos hq
  · subst h
    have a := hA _ hq
    have b := hB _ hq
    unfold ContinuousWithinAt at a b ⊢
    show Tendsto _ _ (𝓝 (if c s < c s then A (s, c s) else B (s, c s)))
    rw [if_neg (lt_irrefl _)]
    rw [e s hq.1] at a
    exact Tendsto.if' a b
  · refine (hB _ hq).congr_of_eventuallyEq ?_ (if_neg (not_lt.2 h.le))
    filter_upwards [cc.eventually_lt cx h] with q hq using if_neg (not_lt.2 (le_of_lt hq))

theorem ds_pw {A B : ℝ → ℝ} {d x s : ℝ} (hA : HasDerivAt A d s) (hB : HasDerivAt B d s) (e : A s = B s) :
    HasDerivAt (fun r => if x < c r then A r else B r) d s := by
  have a : HasDerivWithinAt (fun r => if x < c r then A r else B r) d {r | x < c r} s := by
    refine hA.hasDerivWithinAt.congr (fun r hr => if_pos hr) ?_
    split_ifs; exacts [rfl, e.symm]
  have b : HasDerivWithinAt (fun r => if x < c r then A r else B r) d {r | x < c r}ᶜ s := by
    refine hB.hasDerivWithinAt.congr (fun r hr => if_neg hr) ?_
    split_ifs; exacts [e, rfl]
  have := a.union b
  rwa [union_compl_self, hasDerivWithinAt_univ] at this

/-- At a moving knot where two families agree to order `n+1`, their time derivatives agree to order `n`. -/
theorem Fam.knot (hf : Fam n U f fT) (hg : Fam n U g gT) (hU : IsOpen U) (hc : ∀ s ∈ U, HasDerivAt c (cT s) s)
    (e : ∀ s ∈ U, ∀ j ≤ n + 1, f s j (c s) = g s j (c s)) : ∀ s ∈ U, ∀ j ≤ n, fT s j (c s) = gT s j (c s) := fun s hs j hj => by
  have a := hf.chain hU hs hj (hc s hs)
  have b := (hg.chain hU hs hj (hc s hs)).congr_of_eventuallyEq (f₁ := fun r => f r j (c r)) (by
    filter_upwards [hU.mem_nhds hs] with r hr using e r hr j (by omega))
  have := a.unique b
  rw [e s hs (j + 1) (by omega)] at this
  linarith

theorem Fam.glue (hf : Fam n U f fT) (hg : Fam n U g gT) (hU : IsOpen U) (hc : ∀ s ∈ U, HasDerivAt c (cT s) s)
    (e : ∀ s ∈ U, ∀ j ≤ n + 1, f s j (c s) = g s j (c s)) :
    Fam n U (fun s => P2K.glue (c s) (f s) (g s)) (fun s => P2K.glue (c s) (fT s) (gT s)) := by
  have eT := hf.knot hg hU hc e
  have cc : ContinuousOn c U := fun s hs => (hc s hs).continuousAt.continuousWithinAt
  exact
    { cont := fun j hj => cont_pw (hf.cont j hj) (hg.cont j hj) cc fun s hs => e s hs j hj
      dx := fun s hs => (glue_jet (hf.jet hs) (hg.jet hs) (e s hs)).der
      ds := fun s hs j hj x => by
        show HasDerivAt (fun r => if x < c r then f r j x else g r j x) (if x < c s then fT s j x else gT s j x) s
        rcases lt_trichotomy x (c s) with h | h | h
        · rw [if_pos h]
          refine (hf.ds s hs j hj x).congr_of_eventuallyEq ?_
          filter_upwards [(hc s hs).continuousAt.eventually_const_lt h] with r hr using if_pos hr
        · rw [if_neg (by rw [h]; exact lt_irrefl _)]
          have a := hf.ds s hs j hj x
          have q := eT s hs j hj
          have q0 := e s hs j (by omega)
          rw [← h] at q q0
          rw [q] at a
          exact ds_pw a (hg.ds s hs j hj x) q0
        · rw [if_neg (not_lt.2 h.le)]
          refine (hg.ds s hs j hj x).congr_of_eventuallyEq ?_
          filter_upwards [(hc s hs).continuousAt.eventually_lt_const h] with r hr using if_neg (not_lt.2 (le_of_lt hr))
      contT := fun j hj => cont_pw (hf.contT j hj) (hg.contT j hj) cc fun s hs => eT s hs j hj
      dxT := fun s hs => (glue_jet (hf.jetT hs) (hg.jetT hs) (eT s hs)).der }

/-- Reflection at a moving point. -/
theorem Fam.rf (hf : Fam n U f fT) (hU : IsOpen U) (hc : ∀ s ∈ U, HasDerivAt c (cT s) s) (hcT : ContinuousOn cT U) :
    Fam n U (fun s => P2K.rf (c s) (f s)) (fun s j x => (-1) ^ j * (fT s j (2 * c s - x) + 2 * cT s * f s (j + 1) (2 * c s - x))) := by
  have cc : ContinuousOn c U := fun s hs => (hc s hs).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (fun q : ℝ × ℝ => c q.1) (U ×ˢ univ) := cc.comp continuousOn_fst fun q hq => hq.1
  have c2 : ContinuousOn (fun q : ℝ × ℝ => cT q.1) (U ×ˢ univ) := hcT.comp continuousOn_fst fun q hq => hq.1
  have m : ContinuousOn (fun q : ℝ × ℝ => (q.1, 2 * c q.1 - q.2)) (U ×ˢ univ) :=
    continuousOn_fst.prodMk ((continuousOn_const.mul c1).sub continuousOn_snd)
  have mt : MapsTo (fun q : ℝ × ℝ => (q.1, 2 * c q.1 - q.2)) (U ×ˢ univ) (U ×ˢ univ) := fun q hq => ⟨hq.1, mem_univ _⟩
  have d : ∀ s x : ℝ, HasDerivAt (fun y => 2 * c s - y) (-1) x := fun s x => (hasDerivAt_id x).const_sub _
  exact
    { cont := fun j hj => continuousOn_const.mul ((hf.cont j hj).comp m mt)
      dx := fun s hs => (rf_jet (hf.jet hs)).der
      ds := fun s hs j hj x =>
        ((hf.chain hU hs hj (((hc s hs).const_mul 2).sub_const x)).const_mul ((-1 : ℝ) ^ j)).congr_deriv (by ring)
      contT := fun j hj => continuousOn_const.mul (((hf.contT j hj).comp m mt).add
        ((continuousOn_const.mul c2).mul ((hf.cont (j + 1) (by omega)).comp m mt)))
      dxT := fun s hs j hj x =>
        ((((hf.dxT s hs j hj (2 * c s - x)).comp x (d s x)).add
          (((hf.dx s hs (j + 1) (by omega) (2 * c s - x)).comp x (d s x)).const_mul (2 * cT s))).const_mul ((-1 : ℝ) ^ j)).congr_deriv (by ring) }

/-- Polynomials with moving coefficients. -/
theorem Fam.poly {A AT : ℕ → ℝ → ℝ} (hA : ∀ i < 12, ∀ s ∈ U, HasDerivAt (A i) (AT i s) s) (hT : ∀ i < 12, ContinuousOn (AT i) U) :
    Fam n U (fun s => ej fun i => A i s) (fun s => ej fun i => AT i s) := by
  have c : ∀ {B : ℕ → ℝ → ℝ} (_ : ∀ i < 12, ContinuousOn (B i) U) (j : ℕ), ContinuousOn (fun q : ℝ × ℝ => ej (fun i => B i q.1) j q.2) (U ×ˢ univ) :=
    fun hB j => by
      unfold ej
      refine continuousOn_finsetSum _ fun i hi => ?_
      exact (((hB i (Finset.mem_range.1 hi)).comp continuousOn_fst fun q hq => hq.1).mul continuousOn_const).mul (continuousOn_snd.pow _)
  exact
    { cont := fun j _ => c (fun i hi s hs => (hA i hi s hs).continuousAt.continuousWithinAt) j
      dx := fun s _ j _ x => ej_der _ j x
      ds := fun s hs j _ x => by
        unfold ej
        exact HasDerivAt.fun_sum fun i hi => ((hA i (Finset.mem_range.1 hi) s hs).mul_const _).mul_const _
      contT := fun j _ => c hT j
      dxT := fun s _ j _ x => ej_der _ j x }

/-! ### Primitives from `0` -/

/-- A jet with a primitive in front. -/
def pr (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun y => ∫ t in (0 : ℝ)..y, f 0 t
  | j + 1 => f j

theorem prim_scale (F : ℝ → ℝ) (y : ℝ) : ∫ t in (0 : ℝ)..y, F t = y * ∫ t in (0 : ℝ)..1, F (y * t) := by
  have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := F) (c := y)
  rw [mul_zero, mul_one] at this
  exact this.symm

theorem prim_cont2 (hU : IsOpen U) {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (U ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × ℝ => ∫ t in (0 : ℝ)..q.2, F q.1 t) (U ×ˢ univ) := by
  rintro ⟨s, x⟩ hq
  obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 hU s hq.1
  have sub : Icc (s - d / 2) (s + d / 2) ⊆ U := fun r hr => hd (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have le : s - d / 2 ≤ s + d / 2 := by linarith
  have cl : Continuous (Function.uncurry fun r t : ℝ => F (projIcc _ _ le r) t) := by
    refine hF.comp_continuous (f := fun q : ℝ × ℝ => (((projIcc _ _ le q.1 : Icc _ _) : ℝ), q.2)) ?_ fun q => ⟨sub (projIcc _ _ le q.1).2, mem_univ _⟩
    exact (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) cl
  refine (this.continuousAt (x := (s, x))).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have : Ioo (s - d / 2) (s + d / 2) ×ˢ (univ : Set ℝ) ∈ 𝓝 (s, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with q hq
    simp only [projIcc_of_mem le (Ioo_subset_Icc_self hq.1)]
  · simp only [projIcc_of_mem le (show s ∈ Icc _ _ from ⟨by linarith, by linarith⟩)]

theorem Fam.prim (h : Fam n U f fT) (hU : IsOpen U) : Fam (n + 1) U (fun s => pr (f s)) (fun s => pr (fT s)) where
  cont j hj := match j with
    | 0 => prim_cont2 (F := fun s => f s 0) hU (h.cont 0 (by omega))
    | j + 1 => h.cont j (by omega)
  dx s hs j hj x := match j with
    | 0 => by
      have c := slice_cont (F := fun s => f s 0) (h.cont 0 (by omega)) hs
      exact integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
    | j + 1 => h.dx s hs j (by omega) x
  ds s hs j hj x := match j with
    | 0 => by
      show HasDerivAt (fun r => ∫ t in (0 : ℝ)..x, f r 0 t) (∫ t in (0 : ℝ)..x, fT s 0 t) s
      obtain ⟨d, d0, hd⟩ := Metric.isOpen_iff.1 hU s hs
      have sub : Icc (s - d / 2) (s + d / 2) ⊆ U := fun r hr => hd (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
      have m : ContinuousOn (fun q : ℝ × ℝ => (q.1, x * q.2)) (Icc (s - d / 2) (s + d / 2) ×ˢ Icc 0 1) := by fun_prop
      have mt : MapsTo (fun q : ℝ × ℝ => (q.1, x * q.2)) (Icc (s - d / 2) (s + d / 2) ×ˢ Icc 0 1) (U ×ˢ univ) := fun q hq => ⟨sub hq.1, mem_univ _⟩
      have := P2.param_int (a := s - d / 2) (b := s + d / 2) (X := 1) zero_le_one (F := fun r t => f r 0 (x * t)) (F' := fun r t => fT r 0 (x * t))
        ((h.cont 0 (by omega)).comp m mt) ((h.contT 0 (by omega)).comp m mt)
        (fun r hr t _ => h.ds r (sub (Ioo_subset_Icc_self hr)) 0 (by omega) (x * t)) (τ := s) ⟨by linarith, by linarith⟩
      have q := this.const_mul x
      rw [← prim_scale] at q
      exact q.congr_of_eventuallyEq (Eventually.of_forall fun r => prim_scale _ _)
    | j + 1 => h.ds s hs j (by omega) x
  contT j hj := match j with
    | 0 => prim_cont2 (F := fun s => fT s 0) hU (h.contT 0 (by omega))
    | j + 1 => h.contT j (by omega)
  dxT s hs j hj x := match j with
    | 0 => by
      have c := slice_cont (F := fun s => fT s 0) (h.contT 0 (by omega)) hs
      exact integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
    | j + 1 => h.dxT s hs j (by omega) x

end

/-- info: 'CWFlow.Hairclip.P2K.Fam.prim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fam.prim
/-- info: 'CWFlow.Hairclip.P2K.Fam.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fam.glue

end CWFlow.Hairclip.P2K
