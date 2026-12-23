import CWFlow.Hairclip.Prelude

/-!
# S1Ex: the profile system, and the interface between the far field and the finite part

Design: `s1spec/writeup/lean_wp/TAKEOVER/S1EX/DESIGN.md` with the changes of `…/R_S1EX/REVIEW.md` (F-1, F-2);
records `…/S1EX_L/`. With `T = Γ′`, `ν = iT`, `k = curv Γ`, `m = k′`, `p = ⟨Γ, ν⟩`, `q = ⟨Γ, T⟩` the profile equation
`k″ = ¼⟨Γ, ν⟩` is

  `k′ = m,  m′ = p/4,  p′ = −kq,  q′ = 1 + kp`   (Sys).

* `F`: the right side of (Sys); `G M`: the same with every coordinate clamped to `[−M, M]` (bounded, Lipschitz);
* `exists_sol`: a bounded Lipschitz field has a solution on every compact interval;
* `TailFamily`, `TailHyp`: **the far field, an explicit hypothesis**, in the truncated form of the review (F-2).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.S1Ex

/-- The state `(k, m, p, q)`, with the sup norm. -/
abbrev E4 := Fin 4 → ℝ

/-- The right side of (Sys). -/
def F (u : E4) : E4 := ![u 1, u 2 / 4, -(u 0 * u 3), 1 + u 0 * u 2]

@[simp] theorem F_0 (u : E4) : F u 0 = u 1 := rfl
@[simp] theorem F_1 (u : E4) : F u 1 = u 2 / 4 := rfl
@[simp] theorem F_2 (u : E4) : F u 2 = -(u 0 * u 3) := rfl
@[simp] theorem F_3 (u : E4) : F u 3 = 1 + u 0 * u 2 := rfl

/-! ### The clamped field -/

/-- The clamp to `[−M, M]`. -/
def cl (M x : ℝ) : ℝ := max (-M) (min M x)

theorem cl_eq {M x : ℝ} (h : |x| ≤ M) : cl M x = x := by
  have := abs_le.1 h
  rw [cl, min_eq_right this.2, max_eq_right this.1]

theorem abs_cl_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |cl M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_cl_sub_le (M x y : ℝ) : |cl M x - cl M y| ≤ |x - y| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

/-- (Sys) with arguments clamped to `[−M, M]`. -/
def G (M : ℝ) (u : E4) : E4 := F fun j => cl M (u j)

theorem G_eq {M : ℝ} {u : E4} (h : ∀ j, |u j| ≤ M) : G M u = F u := by
  rw [G]; congr 1; funext j; exact cl_eq (h j)

theorem norm_G_le {M : ℝ} (hM : 0 ≤ M) (u : E4) : ‖G M u‖ ≤ M ^ 2 + M + 1 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h := fun j => abs_cl_le hM (u j)
  have hp : ∀ i j, |cl M (u i) * cl M (u j)| ≤ M ^ 2 := fun i j => by
    rw [abs_mul]
    calc |cl M (u i)| * |cl M (u j)| ≤ M * M := by gcongr <;> exact h _
      _ = M ^ 2 := by ring
  rw [Real.norm_eq_abs, abs_le]
  have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2)
  have h3 := abs_le.1 (hp 0 3); have h4 := abs_le.1 (hp 0 2)
  have h5 := sq_nonneg M
  fin_cases j <;> simp [G] <;> constructor <;> linarith

/-- A Lipschitz constant of `G M`. -/
def KG (M : ℝ) : NNReal := Real.toNNReal (2 * M + 1)

theorem lipschitz_G {M : ℝ} (hM : 0 ≤ M) : LipschitzWith (KG M) (G M) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  have hK : ((KG M : NNReal) : ℝ) = 2 * M + 1 := Real.coe_toNNReal _ (by linarith)
  rw [hK, dist_pi_le_iff (by positivity)]
  intro j
  have h0 : 0 ≤ dist u v := dist_nonneg
  have hd : ∀ i, |cl M (u i) - cl M (v i)| ≤ dist u v := fun i =>
    (abs_cl_sub_le _ _ _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist u v i)
  have hp : ∀ i j, |cl M (u i) * cl M (u j) - cl M (v i) * cl M (v j)| ≤ 2 * M * dist u v := fun i j => by
    have e : cl M (u i) * cl M (u j) - cl M (v i) * cl M (v j) =
        cl M (u i) * (cl M (u j) - cl M (v j)) + (cl M (u i) - cl M (v i)) * cl M (v j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 : |cl M (u i)| * |cl M (u j) - cl M (v j)| ≤ M * dist u v := by
      gcongr
      · exact abs_cl_le hM _
      · exact hd j
    have a2 : |cl M (u i) - cl M (v i)| * |cl M (v j)| ≤ dist u v * M := by
      gcongr
      · exact hd i
      · exact abs_cl_le hM _
    linarith
  have hm : 0 ≤ M * dist u v := by positivity
  rw [Real.dist_eq, abs_le]
  have h1 := abs_le.1 (hd 1); have h2 := abs_le.1 (hd 2)
  have h3 := abs_le.1 (hp 0 3); have h4 := abs_le.1 (hp 0 2)
  fin_cases j <;> simp [G] <;> constructor <;> linarith

/-- **Global existence** for a bounded Lipschitz field, from the left end of a compact interval. -/
theorem exists_sol {v : E4 → E4} {K : NNReal} {C : ℝ} (hv : LipschitzWith K v) (hC : ∀ y, ‖v y‖ ≤ C) {a b : ℝ}
    (hab : a ≤ b) (y₀ : E4) :
    ∃ w : ℝ → E4, w a = y₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt w (v (w t)) (Icc a b) t := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hP : IsPicardLindelof (fun _ => v) (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) y₀ (Real.toNNReal (C * (b - a))) 0
      (Real.toNNReal C) K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => ?_) hv.lipschitzOnWith ?_
    · rw [Real.coe_toNNReal _ hC0]; exact hC x
    · rw [Real.coe_toNNReal _ hC0, Real.coe_toNNReal _ (mul_nonneg hC0 (by linarith))]
      simp [hab]
  obtain ⟨w, h0, hw⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨w, h0, hw⟩

/-! ### Constants (`S1EX_L/out/cert_trunc.json`) -/

/-- The matching point `S = 4 (15/8)³ = 26.3671875`. -/
def Sx : ℝ := 3375 / 128

/-- Lower end of the parameter interval (`≈ 1.5563 · 10⁻¹⁷`). -/
def em : ℝ := 6105606205293600204391713415802236730583 / 392318858461667547739736838950479151006397215279002157056
/-- Upper end of the parameter interval, `em (1 + ≈ 2^{−49})`. -/
def ep : ℝ := 24422424821174444200508219494833265960659 / 1569275433846670190958947355801916604025588861116008628224

/-- The state of the ansatz at `S`, per unit `ε`: `sc_j Σ_{n ≤ 22} a_{n,j} s₀^{−n}`, `sc = (1, 15/8, 225/16)`,
`s₀ = 3 (15/8)⁴`, rounded to the nearest multiple of `2^{−200}`. -/
def Yq : E4 := ![1600713642310821621686083406799311936495776493531133704395131 / 2 ^ 200,
  -3021264255976236209018565162627696674236585332338579168532467 / 2 ^ 200,
  22661110878639086521011544811407113532965910420107562611154913 / 2 ^ 200, 0]

/-- Start error at `S`: `(α + 2ζ) sc_j + ep · 2^{−200}` for `k, m, p`, and `ϱ` for `q − S`, rounded up;
`α = 2.6111·10⁻³⁹`, `ζ = 8.7034·10⁻³⁹`, `ϱ = 9.2469·10⁻³⁴`. -/
def eS : E4 := ![28570176 / 2 ^ 150, 53569080 / 2 ^ 150, 401768097 / 2 ^ 150, 1319758017643 / 2 ^ 150]

/-- **The far field on `[S, L]` (hypothesis, unit U1′ of `R_S1EX/REVIEW.md` §2).** A family `U ε`, `ε ∈ [em, ep]`, of
solutions of (Sys) on `[S, L]`, obtained by solving backward from the rational ansatz at `σ = L`, such that

* `cont`: the state at `S` is continuous in `ε`;
* `start`, `start_q`: at `S` it is `ε Yq` (and `q = S`) up to the errors `eS`;
* `hk`–`hq`: explicit exponential bounds of `k, m, p, q − σ` on `[S, L]`, with constants independent of `L`;
* `mem`: `(ε, σ, U ε σ) ∈ 𝒞`, for a closed set `𝒞` chosen by the far-field unit (any further closed enclosure, for example
  the explicit ansatz with its error; `𝒞 = univ` is allowed). It passes to the limit solution on `[S, ∞)`. -/
structure TailFamily (𝒞 : Set (ℝ × ℝ × E4)) (L : ℝ) (U : ℝ → ℝ → E4) : Prop where
  ode : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, HasDerivWithinAt (U ε) (F (U ε σ)) (Icc Sx L) σ
  cont : ContinuousOn (fun ε => U ε Sx) (Icc em ep)
  start : ∀ ε ∈ Icc em ep, ∀ j : Fin 3, |U ε Sx j.castSucc - ε * Yq j.castSucc| ≤ eS j.castSucc
  start_q : ∀ ε ∈ Icc em ep, |U ε Sx 3 - Sx| ≤ eS 3
  hk : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, |U ε σ 0| ≤ 1.57e-17 * Real.exp (-(σ - Sx))
  hm : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, |U ε σ 1| ≤ 2.94e-17 * Real.exp (-(σ - Sx))
  hp : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, |U ε σ 2| ≤ 2.21e-16 * Real.exp (-(σ - Sx))
  hq : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, |U ε σ 3 - σ| ≤ 9.3e-34 * Real.exp (-(σ - Sx))
  mem : ∀ ε ∈ Icc em ep, ∀ σ ∈ Icc Sx L, (ε, σ, U ε σ) ∈ 𝒞

/-- **The far-field hypothesis of `exists_S1_of_tail`**: for every large `L` a family as in `TailFamily`. The family may
depend on `L`; all constants are independent of `L`. Nothing in the finite part proves this. -/
def TailHyp (𝒞 : Set (ℝ × ℝ × E4)) : Prop :=
  IsClosed 𝒞 ∧ ∃ L₀ : ℝ, ∀ L ≥ L₀, ∃ U : ℝ → ℝ → E4, TailFamily 𝒞 L U

end CWFlow.Hairclip.S1Ex

/-- info: 'CWFlow.Hairclip.S1Ex.lipschitz_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.lipschitz_G
/-- info: 'CWFlow.Hairclip.S1Ex.exists_sol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CWFlow.Hairclip.S1Ex.exists_sol
