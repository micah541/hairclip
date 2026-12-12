import CWFlow.Hairclip.LemmaU.PUTerms

/-!
# Lemma U, unit M4b (part 1): generic tools for the energy identity

Records `s1spec/writeup/lean_wp/TAKEOVER/LU_M4B/`. New file; nothing existing is edited.

* `iteratedDeriv` on an open set where `f` is `C^∞`: `contDiffOn_iteratedDeriv_open`, `hasDerivAt_iteratedDeriv_open`,
  `iteratedDeriv_iteratedDeriv'` (`∂^m ∂^n = ∂^{m+n}`, no hypotheses).
* slice jets of a `C^∞` function of two variables: `iteratedDeriv_slice_eq` (`∂_s^j F(t, ·) = (∂_s)^j F` on an open
  set), `contDiffOn_pS_iter`.
* `hasDerivAt_integral_const_bound`: differentiation under a fixed-limit interval integral with a constant bound.
* `iteratedDeriv_epsU`: `∂^k e^{−4s} = (−4)^k e^{−4s}`.
* `czSum` (the divergence-form quadratic form of `PUTerms`): `czSum_congr` (it reads `X` only at `m ≤ 3`, R_PUT F-2(a)),
  `czSum_lin` (linear in the weight jets), `czSum_coef_continuousOn`, `czSum_intervalIntegrable` (R_PUT F-2(b)).
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.PUE

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.PU

/-! ### `iteratedDeriv` on open sets -/

theorem iteratedDeriv_iteratedDeriv' (m n : ℕ) :
    ∀ f : ℝ → ℝ, iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [iteratedDeriv_succ', ih (deriv f), ← iteratedDeriv_succ']
    rfl

theorem contDiffOn_iteratedDeriv_open {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv n f) O := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen hO (by exact_mod_cast le_top)

theorem contDiffAt_iteratedDeriv_open {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) {s : ℝ} (hs : s ∈ O) : ContDiffAt ℝ ∞ (iteratedDeriv n f) s :=
  (contDiffOn_iteratedDeriv_open hO hf n).contDiffAt (hO.mem_nhds hs)

theorem hasDerivAt_iteratedDeriv_open {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) {s : ℝ} (hs : s ∈ O) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f s) s := by
  have h := contDiffAt_iteratedDeriv_open hO hf n hs
  rw [iteratedDeriv_succ]
  exact (h.differentiableAt (by simp)).hasDerivAt

theorem continuousOn_iteratedDeriv_open {f : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (n : ℕ) : ContinuousOn (iteratedDeriv n f) O :=
  (contDiffOn_iteratedDeriv_open hO hf n).continuousOn

/-! ### Slice jets -/

theorem contDiffOn_pS_iter {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    ∀ (j : ℕ) {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F O → ContDiffOn ℝ ∞ (VJ.pS^[j] F) O
  | 0, _, h => h
  | j + 1, _, h => by
    rw [Function.iterate_succ_apply]
    exact contDiffOn_pS_iter hO j (VJ.contDiffOn_pS hO h)

/-- `∂_s^j F(t, ·)(x) = ((∂_s)^j F)(t, x)` on an open set where `F` is `C^∞`. -/
theorem iteratedDeriv_slice_eq {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    ∀ (j : ℕ) {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F O → ∀ {t x : ℝ}, (t, x) ∈ O →
      iteratedDeriv j (fun y => F (t, y)) x = (VJ.pS^[j] F) (t, x)
  | 0, _, _, _, _, _ => by simp
  | j + 1, F, hF, t, x, hq => by
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      (VJ.deriv_slice_eventually hO hF hq).iteratedDeriv_eq j]
    exact iteratedDeriv_slice_eq hO j (VJ.contDiffOn_pS hO hF) hq

/-! ### Differentiation under the integral sign (fixed limits, constant bound) -/

theorem hasDerivAt_integral_const_bound {H H' : ℝ → ℝ → ℝ} {a b t0 ε C : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hc : ∀ t ∈ Metric.ball t0 ε, ContinuousOn (H t) (Icc a b))
    (hc' : ContinuousOn (H' t0) (Icc a b))
    (hbd : ∀ t ∈ Metric.ball t0 ε, ∀ s ∈ Icc a b, |H' t s| ≤ C)
    (hd : ∀ t ∈ Metric.ball t0 ε, ∀ s ∈ Icc a b, HasDerivAt (fun t => H t s) (H' t s) t) :
    HasDerivAt (fun t => ∫ s in a..b, H t s) (∫ s in a..b, H' t0 s) t0 := by
  have hI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) := by
    intro f hf
    rw [uIoc_of_le hab]
    exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hIoc : ∀ {s : ℝ}, s ∈ Set.uIoc a b → s ∈ Icc a b := fun hs => by
    rw [uIoc_of_le hab] at hs; exact ⟨hs.1.le, hs.2⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := b)
    (F := H) (F' := H') (x₀ := t0) (s := Metric.ball t0 ε) (bound := fun _ => C) (Metric.ball_mem_nhds t0 hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t0 hε) fun t ht => hI (hc t ht))
    ((hc t0 (Metric.mem_ball_self hε)).intervalIntegrable_of_Icc hab) (hI hc')
    (ae_of_all _ fun s hs t ht => by rw [Real.norm_eq_abs]; exact hbd t ht s (hIoc hs))
    intervalIntegrable_const (ae_of_all _ fun s hs t ht => hd t ht s (hIoc hs))
  exact key.2

/-! ### `ε = e^{−4s}` -/

theorem hasDerivAt_epsU (s : ℝ) : HasDerivAt epsU (-4 * epsU s) s := by
  have := ((hasDerivAt_id s).const_mul 4).neg.exp
  refine this.congr_deriv ?_
  simp [epsU]; ring

theorem contDiff_epsU : ContDiff ℝ ∞ epsU := by unfold epsU; fun_prop

theorem iteratedDeriv_epsU (k : ℕ) : iteratedDeriv k epsU = fun s => (-4 : ℝ) ^ k * epsU s := by
  induction k with
  | zero => funext s; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]; funext s
    rw [((hasDerivAt_epsU s).const_mul ((-4 : ℝ) ^ k)).deriv]; ring

/-! ### The divergence-form quadratic form `czSum` -/

/-- `czSum` reads the weight jets only at `m ≤ 3` (R_PUT F-2(a)). -/
theorem czSum_congr (j : ℕ) (e : ℝ) {X X' : ℕ → ℝ} (h : ∀ m ≤ 3, X m = X' m) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) :
    czSum j e X a z = czSum j e X' a z := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  rcases j with _ | _ | j <;>
    simp only [czSum, SA.D1.Div.CZ_0_0, SA.D1.Div.CZ_0_1, SA.D1.Div.CZ_0_2, SA.D1.Div.CZ_1_0,
      SA.D1.Div.CZ_1_1, SA.D1.Div.CZ_1_2, SA.D1.Div.CZ_2_0, SA.D1.Div.CZ_2_1, SA.D1.Div.CZ_2_2, h0, h1, h2, h3]

/-- The unit weight jet `δ_m`. -/
def ind (m : ℕ) : ℕ → ℝ := fun k => if k = m then 1 else 0

/-- `czSum` is linear in the weight jets: `czSum(X) = Σ_{m ≤ 3} X_m · czSum(δ_m)`. -/
theorem czSum_lin (j : ℕ) (e : ℝ) (X : ℕ → ℝ) (a : ℕ → ℕ → ℝ) (z : ℕ → ℝ) :
    czSum j e X a z = X 0 * czSum j e (ind 0) a z + X 1 * czSum j e (ind 1) a z
      + X 2 * czSum j e (ind 2) a z + X 3 * czSum j e (ind 3) a z := by
  rcases j with _ | _ | j <;>
    simp only [czSum, SA.D1.Div.CZ_0_0, SA.D1.Div.CZ_0_1, SA.D1.Div.CZ_0_2, SA.D1.Div.CZ_1_0,
      SA.D1.Div.CZ_1_1, SA.D1.Div.CZ_1_2, SA.D1.Div.CZ_2_0, SA.D1.Div.CZ_2_1, SA.D1.Div.CZ_2_2, ind] <;>
    norm_num <;> ring

/-- The coefficient of `X_m` in `czSum` is continuous where the coefficient and `z` jets are. -/
theorem czSum_coef_continuousOn {S : Set ℝ} (j : ℕ) (c : ℕ → ℝ) {e : ℝ → ℝ} {a : ℕ → ℕ → ℝ → ℝ}
    {z : ℕ → ℝ → ℝ} (he : ContinuousOn e S) (ha : ∀ i r, ContinuousOn (a i r) S)
    (hz : ∀ k, ContinuousOn (z k) S) :
    ContinuousOn (fun s => czSum j (e s) c (fun i r => a i r s) (fun k => z k s)) S := by
  have a00 := ha 0 0; have a01 := ha 0 1; have a02 := ha 0 2; have a03 := ha 0 3
  have a10 := ha 1 0; have a11 := ha 1 1; have a12 := ha 1 2; have a13 := ha 1 3
  have a20 := ha 2 0; have a21 := ha 2 1; have a22 := ha 2 2; have a23 := ha 2 3
  have z0 := hz 0; have z1 := hz 1; have z2 := hz 2; have z3 := hz 3; have z4 := hz 4
  rcases j with _ | _ | j <;>
    simp only [czSum, SA.D1.Div.CZ_0_0, SA.D1.Div.CZ_0_1, SA.D1.Div.CZ_0_2, SA.D1.Div.CZ_1_0,
      SA.D1.Div.CZ_1_1, SA.D1.Div.CZ_1_2, SA.D1.Div.CZ_2_0, SA.D1.Div.CZ_2_1, SA.D1.Div.CZ_2_2] <;>
    fun_prop

/-- **Integrability of the `czSum` integrand** (R_PUT F-2(b)): weight jets integrable on `[lo, hi]`, coefficient and
`z` jets continuous there. -/
theorem czSum_intervalIntegrable {lo hi : ℝ} (hlh : lo ≤ hi) (j : ℕ) {e : ℝ → ℝ} {X : ℕ → ℝ → ℝ}
    {a : ℕ → ℕ → ℝ → ℝ} {z : ℕ → ℝ → ℝ} (he : ContinuousOn e (Icc lo hi))
    (ha : ∀ i r, ContinuousOn (a i r) (Icc lo hi)) (hz : ∀ k, ContinuousOn (z k) (Icc lo hi))
    (hX : ∀ m ≤ 3, IntegrableOn (X m) (Icc lo hi)) :
    IntervalIntegrable (fun s => czSum j (e s) (fun m => X m s) (fun i r => a i r s) (fun k => z k s))
      volume lo hi := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
  have hk : IsCompact (Icc lo hi) := isCompact_Icc
  have t : ∀ m ≤ 3, IntegrableOn (fun s => X m s * czSum j (e s) (ind m) (fun i r => a i r s) (fun k => z k s))
      (Icc lo hi) := fun m hm =>
    (hX m hm).mul_continuousOn (czSum_coef_continuousOn j (ind m) he ha hz) hk
  have e1 : (fun s => czSum j (e s) (fun m => X m s) (fun i r => a i r s) (fun k => z k s)) =
      fun s => X 0 s * czSum j (e s) (ind 0) (fun i r => a i r s) (fun k => z k s)
        + X 1 s * czSum j (e s) (ind 1) (fun i r => a i r s) (fun k => z k s)
        + X 2 s * czSum j (e s) (ind 2) (fun i r => a i r s) (fun k => z k s)
        + X 3 s * czSum j (e s) (ind 3) (fun i r => a i r s) (fun k => z k s) :=
    funext fun s => czSum_lin j (e s) (fun m => X m s) _ _
  rw [e1]
  exact (((t 0 (by norm_num)).add (t 1 (by norm_num))).add (t 2 (by norm_num))).add (t 3 (by norm_num))

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.iteratedDeriv_slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms iteratedDeriv_slice_eq
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.hasDerivAt_integral_const_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_integral_const_bound
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.iteratedDeriv_epsU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms iteratedDeriv_epsU
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.czSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms czSum_congr
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.PUE.czSum_intervalIntegrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms czSum_intervalIntegrable

end CWFlow.Hairclip.Step3.LemmaU.PUE
