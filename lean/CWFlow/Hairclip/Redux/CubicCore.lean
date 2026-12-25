import CWFlow.Hairclip.Redux.Cubic

/-!
# REDUX, review R_LEAN23 F-2: `NumE0T.cf` from bounds of partial derivatives

`G = g₀ + g₁h₂ + g₂h₂²` with `g_l = (1/l!)∂₂ˡG|_{h₂=0}` functions of `(h₀, h₁)`. For each `l` the parts of `g_l` of degree
`< 3 − l` are the ones that `R3` removes; the lower remaining ones are bounded at `h = 0`, the cubic remainder by
`T₀ + 0.01 T₁ t` on the segment (`T₀ ≥ |∂³g_l(0)|`, `T₁ ≥ |∂₀∂³g_l| + |∂₁∂³g_l|` on the box): `(T₀ + 0.0025 T₁)/6`.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.E02S.NlJ

/-! ### Functions independent of `h₂` -/

/-- `F` does not depend on `h₂`. -/
def Ind (F : (Fin 3 → ℝ) → ℝ) : Prop := ∀ h t, F (Function.update h 2 t) = F h

theorem Ind.pdv2 {F : (Fin 3 → ℝ) → ℝ} (hF : Ind F) : pdv 2 F = fun _ => 0 := by
  funext h; unfold pdv; simp [hF h]

theorem Ind.pdv {F : (Fin 3 → ℝ) → ℝ} (hF : Ind F) (i : Fin 3) : Ind (pdv i F) := by
  by_cases hi : i = 2
  · subst hi; intro h t; rw [hF.pdv2]
  · intro h t
    unfold Redux.pdv
    rw [Function.update_of_ne hi]
    congr 1; funext s
    rw [Function.update_comm (Ne.symm hi), hF]

theorem Ind.zero_of {F : (Fin 3 → ℝ) → ℝ} (hF : Ind F) {i j l : Fin 3} (h : i = 2 ∨ j = 2 ∨ l = 2) (y : Fin 3 → ℝ) :
    Redux.pdv l (Redux.pdv j (Redux.pdv i F)) y = 0 := by
  have z : ∀ m, Redux.pdv m (fun _ : Fin 3 → ℝ => (0 : ℝ)) = fun _ => 0 := fun m => by funext h; simp [Redux.pdv]
  rcases h with rfl | rfl | rfl
  · simp [hF.pdv2, z]
  · simp [(hF.pdv i).pdv2, z]
  · simp [((hF.pdv i).pdv j).pdv2]

/-- `g₀, g₁, g₂`. -/
def gl (G : (Fin 3 → ℝ) → ℝ) (l : Fin 3) (h : Fin 3 → ℝ) : ℝ :=
  if l = 0 then G (Function.update h 2 0) else if l = 1 then pdv 2 G (Function.update h 2 0)
  else pdv 2 (pdv 2 G) (Function.update h 2 0) / 2

theorem gl_ind (G : (Fin 3 → ℝ) → ℝ) (l : Fin 3) : Ind (gl G l) := by
  intro h t; simp [gl]

/-- Bounds of one function `g` of `(h₀, h₁)`: first and second derivatives at `0`, third ones on the box. Entries with an index
`2` are not asked for. -/
structure PB (g : (Fin 3 → ℝ) → ℝ) (r : ℝ) (K1 : Fin 3 → ℝ) (K2 : Fin 3 → Fin 3 → ℝ) (T0 T1 : Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop where
  k1 : ∀ i, i ≠ 2 → |pdv i g 0| ≤ K1 i
  k2 : ∀ i j, i ≠ 2 → j ≠ 2 → |pdv j (pdv i g) 0| ≤ K2 i j
  t0 : ∀ i j l, i ≠ 2 → j ≠ 2 → l ≠ 2 → |pdv l (pdv j (pdv i g)) 0| ≤ T0 i j l
  t1 : ∀ i j l, i ≠ 2 → j ≠ 2 → l ≠ 2 → ∀ y : Fin 3 → ℝ, |y 0| ≤ r → |y 1| ≤ r →
    |pdv 0 (pdv l (pdv j (pdv i g))) y| + |pdv 1 (pdv l (pdv j (pdv i g))) y| ≤ T1 i j l

/-- The remainder sum. -/
def rem3 (a0 a1 r : ℝ) (T0 T1 : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ![a0, a1, 0] i * ∑ j, ![a0, a1, 0] j * ∑ l, ![a0, a1, 0] l * ((T0 i j l + r / 4 * T1 i j l) / 6)

variable {g : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 3 → ℝ)} {h : Fin 3 → ℝ} {r : ℝ} {K1 : Fin 3 → ℝ} {K2 : Fin 3 → Fin 3 → ℝ}
  {T0 T1 : Fin 3 → Fin 3 → Fin 3 → ℝ}

/-- Taylor of `g` along the segment, `h₂ = 0`. -/
theorem PB.taylor (hP : PB g r K1 K2 T0 T1) (hg : Ind g) (hU : IsOpen U) (cg : ContDiffOn ℝ 4 g U)
    (hs : ∀ y : Fin 3 → ℝ, |y 0| ≤ r → y ∈ U) (h0 : |h 0| ≤ r) (h1 : |h 1| ≤ r) :
    |g h - g 0 - (∑ i, h i * pdv i g 0) - (∑ i, h i * ∑ j, h j * pdv j (pdv i g) 0) / 2| ≤ rem3 |h 0| |h 1| r T0 T1 := by
  -- `h` may be replaced by `(h₀, h₁, 0)`
  set z : Fin 3 → ℝ := ![h 0, h 1, 0] with hz
  have r0 : 0 ≤ r := (abs_nonneg _).trans h0
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, |(t • z) 0| ≤ r ∧ |(t • z) 1| ≤ r := fun t ht => by
    simp only [hz, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_of_nonneg ht.1]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h0, (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h1⟩
  have c3 : ∀ i j l, ContDiffOn ℝ 1 (pdv l (pdv j (pdv i g))) U := fun i j l =>
    cd_pdv (n := 1) hU (cd_pdv (n := 2) hU (cd_pdv (n := 3) hU cg i) j) l
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j l, |pdv l (pdv j (pdv i g)) (t • z)|
      ≤ (if i ≠ 2 ∧ j ≠ 2 ∧ l ≠ 2 then T0 i j l else 0) + (if i ≠ 2 ∧ j ≠ 2 ∧ l ≠ 2 then r * T1 i j l else 0) * t := by
    intro t ht i j l
    by_cases q : i ≠ 2 ∧ j ≠ 2 ∧ l ≠ 2
    swap
    · rw [if_neg q, if_neg q, hg.zero_of (by tauto)]; simp
    rw [if_pos q, if_pos q]
    set F := pdv l (pdv j (pdv i g)) with hF
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (s • z)) (∑ m, z m * pdv m F (s • z)) s := fun s hs' =>
      hasDerivAt_line (((c3 i j l).contDiffAt (hU.mem_nhds (hs _ (hseg s hs').1))).differentiableAt (by norm_num))
    have := abs_le_of_deriv_le (f := fun s : ℝ => F (s • z) - F 0) (g := fun s => r * T1 i j l * s) (by simp) (by simp)
      (fun s hs' => (hd s hs').sub_const _) (fun s _ => by simpa using (hasDerivAt_id' s).const_mul (r * T1 i j l))
      (fun s hs' => by
        have b := hP.t1 i j l q.1 q.2.1 q.2.2 (s • z) (hseg s hs').1 (hseg s hs').2
        rw [← hF] at b
        rw [Fin.sum_univ_three]
        simp only [hz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          zero_mul, add_zero]
        rw [← hz]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have p0 := mul_le_mul_of_nonneg_right h0 (abs_nonneg (pdv 0 F (s • z)))
        have p1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (pdv 1 F (s • z)))
        have p2 := mul_le_mul_of_nonneg_left b r0
        linarith) t ht
    have a := hP.t0 i j l q.1 q.2.1 q.2.2
    rw [← hF] at a
    have e := abs_add_le (F (t • z) - F 0) (F 0)
    rw [sub_add_cancel] at e
    linarith
  have key := taylor3_line hU (cg.of_le (by norm_num)) (fun t ht => hs _ (hseg t ht).1) hb
  -- back to `h`
  have ez : g z = g h := by
    have : z = Function.update h 2 0 := by funext i; fin_cases i <;> simp [hz]
    rw [this, hg]
  have s1 : ∑ i, z i * pdv i g 0 = ∑ i, h i * pdv i g 0 := by
    simp [Fin.sum_univ_three, hz, hg.pdv2]
  have s2 : ∑ i, z i * ∑ j, z j * pdv j (pdv i g) 0 = ∑ i, h i * ∑ j, h j * pdv j (pdv i g) 0 := by
    have q : ∀ m, pdv m (fun _ : Fin 3 → ℝ => (0 : ℝ)) 0 = 0 := fun m => by simp [pdv]
    simp [Fin.sum_univ_three, hz, hg.pdv2, (hg.pdv _).pdv2, q]
  rw [ez, s1, s2] at key
  refine key.trans (le_of_eq ?_)
  simp only [rem3, Fin.sum_univ_three, hz]
  simp
  ring

/-- The bound of the first and second order parts at `0`. -/
theorem PB.low1 (hP : PB g r K1 K2 T0 T1) (hg : Ind g) : |∑ i, h i * pdv i g 0| ≤ |h 0| * K1 0 + |h 1| * K1 1 := by
  rw [Fin.sum_univ_three, hg.pdv2, mul_zero, add_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hP.k1 0 (by decide)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hP.k1 1 (by decide)) (abs_nonneg _))

theorem PB.low2 (hP : PB g r K1 K2 T0 T1) (hg : Ind g) :
    |(∑ i, h i * ∑ j, h j * pdv j (pdv i g) 0) / 2|
      ≤ (|h 0| * (|h 0| * K2 0 0 + |h 1| * K2 0 1) + |h 1| * (|h 0| * K2 1 0 + |h 1| * K2 1 1)) / 2 := by
  have q : ∀ m, pdv m (fun _ : Fin 3 → ℝ => (0 : ℝ)) 0 = 0 := fun m => by simp [pdv]
  have e : ∑ i, h i * ∑ j, h j * pdv j (pdv i g) 0
      = h 0 * (h 0 * pdv 0 (pdv 0 g) 0 + h 1 * pdv 1 (pdv 0 g) 0) + h 1 * (h 0 * pdv 0 (pdv 1 g) 0 + h 1 * pdv 1 (pdv 1 g) 0) := by
    simp [Fin.sum_univ_three, hg.pdv2, (hg.pdv _).pdv2, q]
  have b : ∀ (c d A B : ℝ), |c| ≤ A → |d| ≤ B → |h 0 * c + h 1 * d| ≤ |h 0| * A + |h 1| * B := fun c d A B hc hd => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
  rw [e, abs_div, abs_two]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact b _ _ _ _ (b _ _ _ _ (hP.k2 0 0 (by decide) (by decide)) (hP.k2 0 1 (by decide) (by decide)))
    (b _ _ _ _ (hP.k2 1 0 (by decide) (by decide)) (hP.k2 1 1 (by decide) (by decide)))

/-! ### The field -/

variable (S : Shrinker) (D : SlowData)

theorem gl_cd (X X1 X2 x U0 U1 U2 : ℝ) (l : Fin 3) : ContDiffOn ℝ 4 (gl (Gc S X X1 X2 x U0 U1 U2) l) (Ual S x U0) := by
  set G := Gc S X X1 X2 x U0 U1 U2 with hG
  have c : ∀ t : ℝ, ContDiffOn ℝ 4 (fun h => G (Function.update h 2 t)) (Ual S x U0) := fun t => by
    have hu : ContDiff ℝ 4 (fun h : Fin 3 → ℝ => Function.update h 2 t) := by
      refine contDiff_pi.2 fun i => ?_
      by_cases hi : i = 2
      · subst hi; simpa using contDiff_const
      · simpa [Function.update_of_ne hi] using contDiff_apply ℝ ℝ i
    exact (cdG S X X1 X2 x U0 U1 U2 (n := 4)).comp hu.contDiffOn (fun h hh => by simpa [Ual] using hh)
  by_cases l0 : l = 0
  · refine (c 0).congr fun h _ => by simp [gl, l0]
  by_cases l1 : l = 1
  · refine (((c 1).sub (c (-1))).div_const 2).congr fun h hh => ?_
    simp only [gl, if_neg l0, if_pos l1]; exact (pdv222 S X X1 X2 x U0 U1 U2 hh).1
  · refine ((((c 1).add (c (-1))).div_const 2).sub (c 0)).congr fun h hh => ?_
    simp only [gl, if_neg l0, if_neg l1]; rw [(pdv222 S X X1 X2 x U0 U1 U2 hh).2.1]; ring

theorem G_split (X X1 X2 x U0 U1 U2 : ℝ) {h : Fin 3 → ℝ} (hh : h ∈ Ual S x U0) :
    Gc S X X1 X2 x U0 U1 U2 h = gl (Gc S X X1 X2 x U0 U1 U2) 0 h + gl (Gc S X X1 X2 x U0 U1 U2) 1 h * h 2
      + gl (Gc S X X1 X2 x U0 U1 U2) 2 h * h 2 ^ 2 := by
  obtain ⟨e1, e2, -⟩ := pdv222 S X X1 X2 x U0 U1 U2 hh
  have q := Gc_quad S X X1 X2 x U0 U1 U2 hh (h 2)
  rw [Function.update_eq_self] at q
  rw [q]
  simp only [gl, if_true, show ((1 : Fin 3) = 0) = False by simp, show ((2 : Fin 3) = 0) = False by simp,
    show ((2 : Fin 3) = 1) = False by simp, if_false, e1, e2]
  ring

/-- `R3` as the three Taylor remainders. -/
theorem R3_split (X X1 X2 α x : ℝ) (h : Fin 3 → ℝ) (h0 : (0 : Fin 3 → ℝ) ∈ Ual S x (u0d D α x 0))
    (hh : h ∈ Ual S x (u0d D α x 0)) (g : Fin 3 → (Fin 3 → ℝ) → ℝ) (hg : g = gl (Gu S D X X1 X2 α x)) :
    R3 S D X X1 X2 α x (h 0) (h 1) (h 2)
      = (g 0 h - g 0 0 - (∑ i, h i * pdv i (g 0) 0) - (∑ i, h i * ∑ j, h j * pdv j (pdv i (g 0)) 0) / 2)
        + (g 1 h - g 1 0 - ∑ i, h i * pdv i (g 1) 0) * h 2 + (g 2 h - g 2 0) * h 2 ^ 2 := by
  set U := Ual S x (u0d D α x 0)
  have hU : IsOpen U := isOpen_Ual S x _
  set G := Gu S D X X1 X2 α x with hG
  have cg : ∀ l, ContDiffOn ℝ 4 (g l) U := fun l => by rw [hg]; exact gl_cd S X X1 X2 x _ _ _ l
  rw [R3_eq S D X X1 X2 α x h h0, ← hG]
  have d : ∀ l, ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => g l (s • h)) (deriv (fun s : ℝ => g l (s • h)) t) t := fun l =>
    (seg_ev hU h0 h).mono fun t ht =>
      ((hasDerivAt_line (((cg l).contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num))).differentiableAt).hasDerivAt
  have cl : ∀ l, ContDiffAt ℝ 2 (fun s : ℝ => g l (s • h)) 0 := fun l => by
    have h1 := ((cg l).contDiffAt (hU.mem_nhds h0)).of_le (show (2 : WithTop ℕ∞) ≤ 4 by norm_num)
    exact ContDiffAt.comp (0 : ℝ) (by simpa using h1) (by fun_prop)
  have dd : ∀ l, HasDerivAt (deriv fun s : ℝ => g l (s • h)) (deriv (deriv fun s : ℝ => g l (s • h)) 0) 0 := fun l => by
    have h := ((cl l).fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact ((h.congr_of_eventuallyEq (Eventually.of_forall fun y => (fderiv_apply_one_eq_deriv).symm)).differentiableAt
      (by norm_num)).hasDerivAt
  have eG : (fun t : ℝ => G (t • h)) =ᶠ[𝓝 0] fun t => g 0 (t • h) + t * (g 1 (t • h) * h 2) + t ^ 2 * (g 2 (t • h) * h 2 ^ 2) := by
    filter_upwards [seg_ev hU h0 h] with t ht
    have := G_split S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) ht
    rw [hG, Gu, this, hg]; simp only [Pi.smul_apply, smul_eq_mul]; rw [← Gu, ← hG]; ring
  set ψ : Fin 3 → ℝ → ℝ := fun l t => deriv (fun s : ℝ => g l (s • h)) t with hψ
  have d1 : ∀ᶠ t : ℝ in 𝓝 0, deriv (fun t : ℝ => g 0 (t • h) + t * (g 1 (t • h) * h 2) + t ^ 2 * (g 2 (t • h) * h 2 ^ 2)) t
      = ψ 0 t + (g 1 (t • h) * h 2 + t * (ψ 1 t * h 2)) + (2 * t * (g 2 (t • h) * h 2 ^ 2) + t ^ 2 * (ψ 2 t * h 2 ^ 2)) := by
    filter_upwards [d 0, d 1, d 2] with t a b c
    have := ((a.add ((hasDerivAt_id' t).mul (b.mul_const (h 2)))).add ((hasDerivAt_pow 2 t).mul (c.mul_const (h 2 ^ 2))))
    refine (this.congr_deriv ?_).deriv
    simp only [hψ]; push_cast; ring
  have v1 : deriv (fun t : ℝ => G (t • h)) 0 = ψ 0 0 + g 1 0 * h 2 := by
    rw [eG.deriv_eq, d1.self_of_nhds]; simp
  have v2 : deriv (deriv fun t : ℝ => G (t • h)) 0
      = deriv (ψ 0) 0 + 2 * (ψ 1 0 * h 2) + 2 * (g 2 0 * h 2 ^ 2) := by
    rw [(eG.deriv).deriv_eq, Filter.EventuallyEq.deriv_eq d1]
    have b := (d 1).self_of_nhds.mul_const (h 2)
    have c := (d 2).self_of_nhds.mul_const (h 2 ^ 2)
    have := ((dd 0).add (b.add ((hasDerivAt_id' (0 : ℝ)).mul ((dd 1).mul_const (h 2))))).add
      ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul c).add ((hasDerivAt_pow 2 (0 : ℝ)).mul ((dd 2).mul_const (h 2 ^ 2))))
    refine (this.congr_deriv ?_).deriv
    simp only [hψ, zero_smul]; push_cast; ring
  have w := fun l => line_deriv0 hU h0 ((cg l).of_le (by norm_num)) h
  have hs := G_split S X X1 X2 x (u0d D α x 0) (u0d D α x 1) (u0d D α x 2) hh
  rw [← Gu, ← hG, ← hg] at hs
  have g00 : g 0 0 = 0 := by
    have : (Function.update (0 : Fin 3 → ℝ) 2 0) = 0 := by funext i; fin_cases i <;> simp
    simp [hg, gl, this, hG, Gu, Gc, TcXat]
  rw [v1, v2, hs]
  simp only [hψ]
  rw [(w 0).1, (w 0).2, (w 1).1, g00]
  ring

/-- **`NumE0T.cf`, one region, from partial derivative bounds and one polynomial inequality.**
The bounds may depend on `x` (step functions: one set of bounds and one polynomial inequality for each cell). -/
theorem cf_of_partials {C : E02C} {q : Fin 7} {K1 : ℝ → Fin 3 → Fin 3 → ℝ} {K2 : ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {T0 T1 : ℝ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hk : ∀ x ∈ Icc (cfLo q) (cfHi S q), ∀ α : ℝ, |α| ≤ 1e-3 → |S.k x| * (|u0d D α x 0| + 0.01) < 1)
    (hb : ∀ x ∈ Icc (cfLo q) (cfHi S q), ∀ α : ℝ, |α| ≤ 1e-3 → ∀ l, PB (gl (Gu S D 1 0 0 α x) l) 0.01 (K1 x l) (K2 x l) (T0 x l) (T1 x l))
    (hC : ∀ x ∈ Icc (cfLo q) (cfHi S q), ∀ a0 a1 a2 : ℝ, 0 ≤ a0 → a0 ≤ 0.01 → 0 ≤ a1 → a1 ≤ 0.01 → 0 ≤ a2 →
      rem3 a0 a1 0.01 (T0 x 0) (T1 x 0)
        + (rem3 a0 a1 0.01 (T0 x 1) (T1 x 1) + (a0 * (a0 * K2 x 1 0 0 + a1 * K2 x 1 0 1) + a1 * (a0 * K2 x 1 1 0 + a1 * K2 x 1 1 1)) / 2) * a2
        + (rem3 a0 a1 0.01 (T0 x 2) (T1 x 2) + (a0 * (a0 * K2 x 2 0 0 + a1 * K2 x 2 0 1) + a1 * (a0 * K2 x 2 1 0 + a1 * K2 x 2 1 1)) / 2
            + (a0 * K1 x 2 0 + a1 * K1 x 2 1)) * a2 ^ 2
        ≤ 1 / 2 * cfSum C q a0 a1 a2) :
    ∀ x ∈ Icc (cfLo q) (cfHi S q), ∀ α h0 h1 h2 : ℝ, |α| ≤ 1e-3 → |h0| ≤ 0.01 → |h1| ≤ 0.01 →
      |R3 S D 1 0 0 α x h0 h1 h2| ≤ 1 / 2 * cfSum C q h0 h1 h2 := by
  intro x hx α h0 h1 h2 hα b0 b1
  set h : Fin 3 → ℝ := ![h0, h1, h2] with hh
  set U := Ual S x (u0d D α x 0)
  have hmem : ∀ y : Fin 3 → ℝ, |y 0| ≤ 0.01 → y ∈ U := fun y hy => mem_Ual S (hk x hx α hα) hy
  have hU : IsOpen U := isOpen_Ual S x _
  have h00 : (0 : Fin 3 → ℝ) ∈ U := hmem 0 (by norm_num)
  set g := gl (Gu S D 1 0 0 α x) with hg
  have e := R3_split S D 1 0 0 α x h h00 (hmem h b0) g hg
  have P := hb x hx α hα
  have I := fun l => gl_ind (Gu S D 1 0 0 α x) l
  have cg : ∀ l, ContDiffOn ℝ 4 (g l) U := fun l => gl_cd S 1 0 0 x _ _ _ l
  have t := fun l => (P l).taylor (I l) hU (cg l) hmem (h := h) b0 b1
  have l1 := (P 2).low1 (I 2) (h := h)
  have l2 := fun l => (P l).low2 (I l) (h := h)
  have hc := hC x hx |h0| |h1| |h2| (abs_nonneg _) b0 (abs_nonneg _) b1 (abs_nonneg _)
  have ecf : cfSum C q |h0| |h1| |h2| = cfSum C q h0 h1 h2 := by
    fin_cases q <;> simp [cfSum, cfSum0, cfSum1, cfSum2, cfSum3, cfSum4, cfSum5, cfSum6, abs_abs]
  rw [ecf] at hc
  show |R3 S D 1 0 0 α x (h 0) (h 1) (h 2)| ≤ _
  rw [e]
  refine le_trans ?_ hc
  have eh0 : h 0 = h0 := rfl
  have eh1 : h 1 = h1 := rfl
  have eh2 : h 2 = h2 := rfl
  have T1b : |g 1 h - g 1 0 - ∑ i, h i * pdv i (g 1) 0| ≤ rem3 |h0| |h1| 0.01 (T0 x 1) (T1 x 1)
      + (|h0| * (|h0| * K2 x 1 0 0 + |h1| * K2 x 1 0 1) + |h1| * (|h0| * K2 x 1 1 0 + |h1| * K2 x 1 1 1)) / 2 := by
    have := (abs_add_le _ _).trans (add_le_add (t 1) (l2 1))
    rwa [sub_add_cancel] at this
  have T2b : |g 2 h - g 2 0| ≤ rem3 |h0| |h1| 0.01 (T0 x 2) (T1 x 2)
      + (|h0| * (|h0| * K2 x 2 0 0 + |h1| * K2 x 2 0 1) + |h1| * (|h0| * K2 x 2 1 0 + |h1| * K2 x 2 1 1)) / 2
      + (|h0| * K1 x 2 0 + |h1| * K1 x 2 1) := by
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (t 2) (l2 2))) l1)
    rwa [sub_add_cancel, sub_add_cancel] at this
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (t 0) ?_) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right T1b (abs_nonneg _)
  · rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right T2b (by positivity)

/-- info: 'CWFlow.Hairclip.Redux.cf_of_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cf_of_partials

end CWFlow.Hairclip.Redux
