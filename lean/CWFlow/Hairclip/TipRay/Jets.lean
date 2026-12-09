import CWFlow.Hairclip.TipRay.CE
import CWFlow.Hairclip.TipRay.Transport

/-!
# TipRay A4 (`DESIGN1.md` §2.2): the chart identity `Topᵏ Fx`, `Dᵏ b`, `Topᵏ U(Y)`, `k ≤ 4`, atomised

Generic part (no shrinker): a `ChartSys O` is a family of functions of the parameter `σ` on an open set `O`
(the atoms of DESIGN1 §2.1 / gate A0)

`Y, rY, rH, u, k i, b i` with `Y′ = (1 − k₀u) rY − b₀ rH =: Yp ≠ 0`, `rY′ = −k₀ rH`, `rH′ = k₀ rY`, `u′ = b₀`,
`k_i′ = k_{i+1}`, `b_i′ = b_{i+1}`,

and `Fx = ((1 − k₀u) rH + b₀ rY) / Yp`. (`JetsShrinker.lean` builds one from a shrinker and a smooth tip chart.)

Atomised objects (gate A0, `GATES_REPORT.md` §A.1):
* level 1 (base atoms): `NJ i = Nᶦ`, `PJ i = Ypᶦ` as iterated total derivatives (`CE.d`) of `N = (1−k₀u) rH + b₀ rY`
  and of `Yp`;
* level 2 (mid atoms `Y, iq = 1/Yp, N_i, P_i`, rules `Y′ = P₀`, `iq′ = −iq² P₁`, `N_i′ = N_{i+1}`, `P_i′ = P_{i+1}`):
  `FXJ j = Fx⁽ʲ⁾`, `RJ j = r⁽ʲ⁾`, `r = Y·iq = Y/Y′`;
* level 3: `ECE k = Σ_j c_kj(r, r′, r″, r‴) Fx⁽ʲ⁾` (the r-form of A3, `Ttop_iter_*`).

Every derivative fact is *definitional* (`hasDerivAt_eval`); nothing is expanded. Main results, for `σ ∈ O`:
* `top_iter_Fx` : `(Top Y)^[k] Fx σ = (ECE k).eval (menv σ)`, `k ≤ 4`;
* `D_iter_b` : `(σ d/dσ)ᵏ b₀ = Σ_m S(k, m) σᵐ b_m` (Stirling numbers), `k ≤ 4`;
* `top_iter_U` : `(Top Y)^[k] (U(α, Y)) = pᵏ U(α, Y)` (if `Y > 0` on `O`);
* `top_iter_eq_E` : `(Top Y)^[k] (Fx − U(α, Y)) σ = (ECE k).eval (menv σ) − pᵏ U(α, Y σ)`, `k ≤ 4`;
* `chart_id` : `(Top Y)^[k] Fx σ − (σ d/dσ)ᵏ b₀ σ = (ECE k).eval (menv σ) − Dat k σ (b · σ)`.
The gate-A0 polynomial forms of `NJ`, `PJ`, `FXJ`, `RJ` (Faà di Bruno in `iq`, `P`) are in `JetsSimp.lean`.

Records `writeup/lean_wp/TAKEOVER/W1A/` (A4 section).
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip.Step3 CE

/-- Base atoms. -/
inductive BA where
  | Y | rY | rH | u
  | k (i : ℕ)
  | b (i : ℕ)

/-- Mid atoms: `Y`, `iq = 1/Yp`, `N_i = Nᶦ`, `P_i = Ypᶦ`. -/
inductive MA where
  | Y | iq
  | N (i : ℕ)
  | P (i : ℕ)

/-- **A chart jet system on `O`.** -/
structure ChartSys (O : Set ℝ) where
  Y : ℝ → ℝ
  rY : ℝ → ℝ
  rH : ℝ → ℝ
  u : ℝ → ℝ
  k : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  hY : ∀ σ ∈ O, HasDerivAt Y ((1 - k 0 σ * u σ) * rY σ - b 0 σ * rH σ) σ
  hrY : ∀ σ ∈ O, HasDerivAt rY (-(k 0 σ * rH σ)) σ
  hrH : ∀ σ ∈ O, HasDerivAt rH (k 0 σ * rY σ) σ
  hu : ∀ σ ∈ O, HasDerivAt u (b 0 σ) σ
  hk : ∀ i, ∀ σ ∈ O, HasDerivAt (k i) (k (i + 1) σ) σ
  hb : ∀ i, ∀ σ ∈ O, HasDerivAt (b i) (b (i + 1) σ) σ
  hYp : ∀ σ ∈ O, (1 - k 0 σ * u σ) * rY σ - b 0 σ * rH σ ≠ 0

/-! ### Level 1: base atoms -/

/-- `α_g = 1 − k₀ u`. -/
def alE : CE BA := sub (const 1) (mul (atom (.k 0)) (atom .u))

/-- The atom rules (DESIGN1 §2.1). -/
def RB : BA → CE BA
  | .Y => sub (mul alE (atom .rY)) (mul (atom (.b 0)) (atom .rH))
  | .rY => neg (mul (atom (.k 0)) (atom .rH))
  | .rH => mul (atom (.k 0)) (atom .rY)
  | .u => atom (.b 0)
  | .k i => atom (.k (i + 1))
  | .b i => atom (.b (i + 1))

/-- `N = α_g rH + b₀ rY` (numerator of `Fx`). -/
def N0E : CE BA := add (mul alE (atom .rH)) (mul (atom (.b 0)) (atom .rY))

/-- `Nᶦ` (iterated total derivative). -/
def NJ : ℕ → CE BA
  | 0 => N0E
  | n + 1 => (NJ n).d RB

/-- `Ypᶦ`, `Yp = Y′ = α_g rY − b₀ rH`. -/
def PJ : ℕ → CE BA
  | 0 => RB .Y
  | n + 1 => (PJ n).d RB

/-! ### Level 2: mid atoms -/

/-- The mid-atom rules: `Y′ = P₀`, `iq′ = −iq² P₁`, `N_i′ = N_{i+1}`, `P_i′ = P_{i+1}`. -/
def RM : MA → CE MA
  | .Y => atom (.P 0)
  | .iq => neg (mul (mul (atom .iq) (atom .iq)) (atom (.P 1)))
  | .N i => atom (.N (i + 1))
  | .P i => atom (.P (i + 1))

/-- `Fx⁽ʲ⁾`, `Fx = N₀·iq`. -/
def FXJ : ℕ → CE MA
  | 0 => mul (atom (.N 0)) (atom .iq)
  | n + 1 => (FXJ n).d RM

/-- `r⁽ʲ⁾`, `r = Y·iq = Y/Y′`. -/
def RJ : ℕ → CE MA
  | 0 => mul (atom .Y) (atom .iq)
  | n + 1 => (RJ n).d RM

/-! ### Level 3: `Topᵏ Fx = Σ_j c_kj(r-jets) Fx⁽ʲ⁾` -/

/-- The atomised `Topᵏ Fx`, `k ≤ 4` (r-form of `Ttop_iter_two/three/four`). -/
def ECE : ℕ → CE MA
  | 0 => FXJ 0
  | 1 => mul (RJ 0) (FXJ 1)
  | 2 => add (mul (mul (RJ 0) (RJ 0)) (FXJ 2)) (mul (mul (RJ 0) (RJ 1)) (FXJ 1))
  | 3 => add (add (mul (mul (mul (RJ 0) (RJ 0)) (RJ 0)) (FXJ 3))
      (mul (mul (const 3) (mul (mul (RJ 0) (RJ 0)) (RJ 1))) (FXJ 2)))
      (mul (add (mul (mul (RJ 0) (RJ 0)) (RJ 2)) (mul (mul (RJ 0) (RJ 1)) (RJ 1))) (FXJ 1))
  | 4 => add (add (add (mul (mul (mul (mul (RJ 0) (RJ 0)) (RJ 0)) (RJ 0)) (FXJ 4))
      (mul (mul (const 6) (mul (mul (mul (RJ 0) (RJ 0)) (RJ 0)) (RJ 1))) (FXJ 3)))
      (mul (add (mul (const 4) (mul (mul (mul (RJ 0) (RJ 0)) (RJ 0)) (RJ 2)))
        (mul (const 7) (mul (mul (mul (RJ 0) (RJ 0)) (RJ 1)) (RJ 1)))) (FXJ 2)))
      (mul (add (add (mul (mul (mul (RJ 0) (RJ 0)) (RJ 0)) (RJ 3))
        (mul (const 4) (mul (mul (mul (RJ 0) (RJ 0)) (RJ 1)) (RJ 2))))
        (mul (mul (mul (RJ 0) (RJ 1)) (RJ 1)) (RJ 1))) (FXJ 1))
  | _ => const 0

section readable
variable (v : MA → ℝ)

theorem ECE_eval_two : (ECE 2).eval v =
    (RJ 0).eval v ^ 2 * (FXJ 2).eval v + (RJ 0).eval v * (RJ 1).eval v * (FXJ 1).eval v := by
  simp only [ECE, eval_add, eval_mul]; ring

theorem ECE_eval_three : (ECE 3).eval v =
    (RJ 0).eval v ^ 3 * (FXJ 3).eval v + 3 * (RJ 0).eval v ^ 2 * (RJ 1).eval v * (FXJ 2).eval v +
      ((RJ 0).eval v ^ 2 * (RJ 2).eval v + (RJ 0).eval v * (RJ 1).eval v ^ 2) * (FXJ 1).eval v := by
  simp only [ECE, eval_add, eval_mul, eval_const]; push_cast; ring

theorem ECE_eval_four : (ECE 4).eval v =
    (RJ 0).eval v ^ 4 * (FXJ 4).eval v + 6 * (RJ 0).eval v ^ 3 * (RJ 1).eval v * (FXJ 3).eval v +
      (4 * (RJ 0).eval v ^ 3 * (RJ 2).eval v + 7 * (RJ 0).eval v ^ 2 * (RJ 1).eval v ^ 2) * (FXJ 2).eval v +
      ((RJ 0).eval v ^ 3 * (RJ 3).eval v + 4 * (RJ 0).eval v ^ 2 * (RJ 1).eval v * (RJ 2).eval v +
        (RJ 0).eval v * (RJ 1).eval v ^ 3) * (FXJ 1).eval v := by
  simp only [ECE, eval_add, eval_mul, eval_const]; push_cast; ring

end readable

/-! ### Iterated derivatives from a jet family on an open set -/

theorem jets_on {O : Set ℝ} (hO : IsOpen O) {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (h0 : ∀ σ ∈ O, f σ = F 0 σ)
    (hd : ∀ j, ∀ σ ∈ O, HasDerivAt (F j) (F (j + 1) σ) σ) :
    ∀ j, ∀ σ ∈ O, deriv^[j] f =ᶠ[𝓝 σ] F j := by
  intro j
  induction j with
  | zero => intro σ hσ; exact Filter.eventually_of_mem (hO.mem_nhds hσ) fun x hx => h0 x hx
  | succ j ih =>
    intro σ hσ
    filter_upwards [hO.mem_nhds hσ] with x hx
    rw [Function.iterate_succ_apply', (ih x hx).deriv_eq]
    exact (hd j x hx).deriv

theorem jets_on_diff {O : Set ℝ} (hO : IsOpen O) {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} (h0 : ∀ σ ∈ O, f σ = F 0 σ)
    (hd : ∀ j, ∀ σ ∈ O, HasDerivAt (F j) (F (j + 1) σ) σ) :
    ∀ j, ∀ σ ∈ O, DifferentiableAt ℝ (deriv^[j] f) σ := fun j σ hσ =>
  (hd j σ hσ).differentiableAt.congr_of_eventuallyEq (jets_on hO h0 hd j σ hσ)

namespace ChartSys

variable {O : Set ℝ} (C : ChartSys O)

/-- `Yp = Y′ = (1 − k₀u) rY − b₀ rH`. -/
def Yp (σ : ℝ) : ℝ := (1 - C.k 0 σ * C.u σ) * C.rY σ - C.b 0 σ * C.rH σ

/-- `Fx = ((1 − k₀u) rH + b₀ rY) / Yp`. -/
def Fx (σ : ℝ) : ℝ := ((1 - C.k 0 σ * C.u σ) * C.rH σ + C.b 0 σ * C.rY σ) / C.Yp σ

/-- Base valuation. -/
def env (σ : ℝ) : BA → ℝ
  | .Y => C.Y σ
  | .rY => C.rY σ
  | .rH => C.rH σ
  | .u => C.u σ
  | .k i => C.k i σ
  | .b i => C.b i σ

/-- Mid valuation. -/
def menv (σ : ℝ) : MA → ℝ
  | .Y => C.Y σ
  | .iq => 1 / C.Yp σ
  | .N i => (NJ i).eval (C.env σ)
  | .P i => (PJ i).eval (C.env σ)

theorem PJ0_eval (σ : ℝ) : (PJ 0).eval (C.env σ) = C.Yp σ := by
  simp only [PJ, RB, alE, eval_sub, eval_mul, eval_const, eval_atom, env, Yp]; push_cast; ring

theorem NJ0_eval (σ : ℝ) :
    (NJ 0).eval (C.env σ) = (1 - C.k 0 σ * C.u σ) * C.rH σ + C.b 0 σ * C.rY σ := by
  simp only [NJ, N0E, alE, eval_add, eval_sub, eval_mul, eval_const, eval_atom, env]; push_cast; ring

theorem env_hasDerivAt {σ₀ : ℝ} (h : σ₀ ∈ O) :
    ∀ a, HasDerivAt (fun σ => C.env σ a) ((RB a).eval (C.env σ₀)) σ₀ := by
  intro a
  cases a with
  | Y =>
    refine (C.hY σ₀ h).congr_deriv ?_
    simp only [RB, alE, eval_sub, eval_mul, eval_const, eval_atom, env]; push_cast; ring
  | rY =>
    refine (C.hrY σ₀ h).congr_deriv ?_
    simp only [RB, eval_neg, eval_mul, eval_atom, env]
  | rH =>
    refine (C.hrH σ₀ h).congr_deriv ?_
    simp only [RB, eval_mul, eval_atom, env]
  | u => exact C.hu σ₀ h
  | k i => exact C.hk i σ₀ h
  | b i => exact C.hb i σ₀ h

theorem hasDerivAt_base {σ₀ : ℝ} (h : σ₀ ∈ O) (e : CE BA) :
    HasDerivAt (fun σ => e.eval (C.env σ)) ((e.d RB).eval (C.env σ₀)) σ₀ :=
  hasDerivAt_eval RB C.env (C.env_hasDerivAt h) e

theorem menv_hasDerivAt {σ₀ : ℝ} (h : σ₀ ∈ O) :
    ∀ a, HasDerivAt (fun σ => C.menv σ a) ((RM a).eval (C.menv σ₀)) σ₀ := by
  intro a
  cases a with
  | Y =>
    refine (C.hY σ₀ h).congr_deriv ?_
    show C.Yp σ₀ = (PJ 0).eval (C.env σ₀)
    rw [C.PJ0_eval]
  | iq =>
    have hP : HasDerivAt C.Yp ((PJ 1).eval (C.env σ₀)) σ₀ := by
      have h1 := C.hasDerivAt_base h (PJ 0)
      have e : (fun σ => (PJ 0).eval (C.env σ)) = C.Yp := funext C.PJ0_eval
      rw [e] at h1
      exact h1
    have hne : C.Yp σ₀ ≠ 0 := C.hYp σ₀ h
    have h2 := hP.inv hne
    show HasDerivAt (fun σ => 1 / C.Yp σ) _ σ₀
    simp only [one_div]
    refine h2.congr_deriv ?_
    simp only [RM, eval_neg, eval_mul, eval_atom, menv]
    field_simp
  | N i => exact C.hasDerivAt_base h (NJ i)
  | P i => exact C.hasDerivAt_base h (PJ i)

theorem hasDerivAt_mid {σ₀ : ℝ} (h : σ₀ ∈ O) (e : CE MA) :
    HasDerivAt (fun σ => e.eval (C.menv σ)) ((e.d RM).eval (C.menv σ₀)) σ₀ :=
  hasDerivAt_eval RM C.menv (C.menv_hasDerivAt h) e

/-- `Y/Y′ = r₀ = Y·iq` on `O`. -/
theorem ratio_eq {σ : ℝ} (h : σ ∈ O) : ratio C.Y σ = (RJ 0).eval (C.menv σ) := by
  show C.Y σ / deriv C.Y σ = C.Y σ * (1 / C.Yp σ)
  rw [(C.hY σ h).deriv]
  exact div_eq_mul_one_div _ _

theorem Fx_eq (σ : ℝ) : C.Fx σ = (FXJ 0).eval (C.menv σ) := by
  show _ = (NJ 0).eval (C.env σ) * (1 / C.Yp σ)
  rw [C.NJ0_eval, Fx]
  exact div_eq_mul_one_div _ _

theorem jets_ratio (hO : IsOpen O) : ∀ j, ∀ σ ∈ O,
    deriv^[j] (ratio C.Y) =ᶠ[𝓝 σ] fun σ => (RJ j).eval (C.menv σ) :=
  jets_on hO (F := fun j s => (RJ j).eval (C.menv s)) (fun _ h => C.ratio_eq h)
    (fun j _ h => C.hasDerivAt_mid h (RJ j))

theorem jets_Fx (hO : IsOpen O) : ∀ j, ∀ σ ∈ O,
    deriv^[j] C.Fx =ᶠ[𝓝 σ] fun σ => (FXJ j).eval (C.menv σ) :=
  jets_on hO (F := fun j s => (FXJ j).eval (C.menv s)) (fun σ _ => C.Fx_eq σ)
    (fun j _ h => C.hasDerivAt_mid h (FXJ j))

theorem diff_ratio (hO : IsOpen O) : ∀ j, ∀ σ ∈ O, DifferentiableAt ℝ (deriv^[j] (ratio C.Y)) σ :=
  jets_on_diff hO (F := fun j s => (RJ j).eval (C.menv s)) (fun _ h => C.ratio_eq h)
    (fun j _ h => C.hasDerivAt_mid h (RJ j))

theorem diff_Fx (hO : IsOpen O) : ∀ j, ∀ σ ∈ O, DifferentiableAt ℝ (deriv^[j] C.Fx) σ :=
  jets_on_diff hO (F := fun j s => (FXJ j).eval (C.menv s)) (fun σ _ => C.Fx_eq σ)
    (fun j _ h => C.hasDerivAt_mid h (FXJ j))

/-- **`Topᵏ Fx` in atomised form**, `k ≤ 4`. -/
theorem top_iter_Fx (hO : IsOpen O) {σ : ℝ} (hσ : σ ∈ O) :
    ∀ k ≤ 4, (Top C.Y)^[k] C.Fx σ = (ECE k).eval (C.menv σ) := by
  have Jr := C.jets_ratio hO
  have Jg := C.jets_Fx hO
  have Dr := C.diff_ratio hO
  have Dg := C.diff_Fx hO
  have r0 : ratio C.Y σ = (RJ 0).eval (C.menv σ) := (Jr 0 σ hσ).eq_of_nhds
  have r1 : deriv (ratio C.Y) σ = (RJ 1).eval (C.menv σ) := (Jr 1 σ hσ).eq_of_nhds
  have r2 : deriv (deriv (ratio C.Y)) σ = (RJ 2).eval (C.menv σ) := (Jr 2 σ hσ).eq_of_nhds
  have r3 : deriv (deriv (deriv (ratio C.Y))) σ = (RJ 3).eval (C.menv σ) := (Jr 3 σ hσ).eq_of_nhds
  have g1 : deriv C.Fx σ = (FXJ 1).eval (C.menv σ) := (Jg 1 σ hσ).eq_of_nhds
  have g2 : deriv (deriv C.Fx) σ = (FXJ 2).eval (C.menv σ) := (Jg 2 σ hσ).eq_of_nhds
  have g3 : deriv (deriv (deriv C.Fx)) σ = (FXJ 3).eval (C.menv σ) := (Jg 3 σ hσ).eq_of_nhds
  have g4 : deriv (deriv (deriv (deriv C.Fx))) σ = (FXJ 4).eval (C.menv σ) := (Jg 4 σ hσ).eq_of_nhds
  have Dr0 : ∀ x ∈ O, DifferentiableAt ℝ (ratio C.Y) x := Dr 0
  have Dr1 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (ratio C.Y)) x := Dr 1
  have Dr2 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (deriv (ratio C.Y))) x := Dr 2
  have Dg1 : ∀ x ∈ O, DifferentiableAt ℝ (deriv C.Fx) x := Dg 1
  have Dg2 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (deriv C.Fx)) x := Dg 2
  have Dg3 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (deriv (deriv C.Fx))) x := Dg 3
  intro k hk
  interval_cases k
  · exact C.Fx_eq σ
  · show ratio C.Y σ * deriv C.Fx σ = (RJ 0).eval (C.menv σ) * (FXJ 1).eval (C.menv σ)
    rw [r0, g1]
  · rw [Top_iter_two (Dr0 σ hσ) (Dg1 σ hσ), ECE_eval_two, r0, r1, g1, g2]
  · rw [Top_iter_three hO Dr0 Dr1 Dg1 Dg2 hσ, ECE_eval_three, r0, r1, r2, g1, g2, g3]
  · rw [Top_iter_four hO Dr0 Dr1 Dr2 Dg1 Dg2 Dg3 hσ, ECE_eval_four, r0, r1, r2, r3,
      g1, g2, g3, g4]

/-- Differentiability of `Topʲ Fx` on `O`, `j ≤ 4`. -/
theorem diff_top_iter_Fx (hO : IsOpen O) {j : ℕ} (hj : j ≤ 4) {σ : ℝ} (hσ : σ ∈ O) :
    DifferentiableAt ℝ ((Top C.Y)^[j] C.Fx) σ := by
  have hev : (Top C.Y)^[j] C.Fx =ᶠ[𝓝 σ] fun s => (ECE j).eval (C.menv s) :=
    Filter.eventually_of_mem (hO.mem_nhds hσ) fun x hx => C.top_iter_Fx hO hx j hj
  exact (C.hasDerivAt_mid hσ (ECE j)).differentiableAt.congr_of_eventuallyEq hev

/-! ### `Dᵏ b₀`, `D = σ d/dσ` -/

/-- `Σ_m S(k, m) σᵐ b_m` (Stirling numbers of the second kind), `k ≤ 4`. -/
def Dat (k : ℕ) (σ : ℝ) (b : ℕ → ℝ) : ℝ :=
  match k with
  | 0 => b 0
  | 1 => σ * b 1
  | 2 => σ * b 1 + σ ^ 2 * b 2
  | 3 => σ * b 1 + 3 * σ ^ 2 * b 2 + σ ^ 3 * b 3
  | 4 => σ * b 1 + 7 * σ ^ 2 * b 2 + 6 * σ ^ 3 * b 3 + σ ^ 4 * b 4
  | _ => 0

/-- The jets of `σ ↦ σ`. -/
def Fid : ℕ → ℝ → ℝ
  | 0 => fun σ => σ
  | 1 => fun _ => 1
  | _ + 2 => fun _ => 0

theorem Fid_hasDerivAt : ∀ j σ, HasDerivAt (Fid j) (Fid (j + 1) σ) σ
  | 0, σ => hasDerivAt_id' σ
  | 1, σ => hasDerivAt_const σ (1 : ℝ)
  | _ + 2, σ => hasDerivAt_const σ (0 : ℝ)

/-- **`(σ d/dσ)ᵏ b₀ = Σ_m S(k, m) σᵐ b_m`** on `O`, `k ≤ 4`. -/
theorem D_iter_b (hO : IsOpen O) {σ : ℝ} (hσ : σ ∈ O) :
    ∀ k ≤ 4, (Ttop (fun s => s))^[k] (C.b 0) σ = Dat k σ (fun m => C.b m σ) := by
  have Jb := jets_on hO (f := C.b 0) (F := C.b) (fun _ _ => rfl) C.hb
  have Db := jets_on_diff hO (f := C.b 0) (F := C.b) (fun _ _ => rfl) C.hb
  have Ji := jets_on (f := fun s : ℝ => s) (F := Fid) isOpen_univ (fun _ _ => rfl)
    (fun j σ _ => Fid_hasDerivAt j σ)
  have Di : ∀ j, ∀ x ∈ O, DifferentiableAt ℝ (deriv^[j] (fun s : ℝ => s)) x := fun j x _ =>
    jets_on_diff (f := fun s : ℝ => s) (F := Fid) isOpen_univ (fun _ _ => rfl)
      (fun j σ _ => Fid_hasDerivAt j σ) j x (mem_univ x)
  have Di0 : ∀ x ∈ O, DifferentiableAt ℝ (fun s : ℝ => s) x := Di 0
  have Di1 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (fun s : ℝ => s)) x := Di 1
  have Di2 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (deriv (fun s : ℝ => s))) x := Di 2
  have Db1 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (C.b 0)) x := Db 1
  have Db2 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (deriv (C.b 0))) x := Db 2
  have Db3 : ∀ x ∈ O, DifferentiableAt ℝ (deriv (deriv (deriv (C.b 0)))) x := Db 3
  have i1 : deriv (fun s : ℝ => s) σ = 1 := (Ji 1 σ (mem_univ σ)).eq_of_nhds
  have i2 : deriv (deriv (fun s : ℝ => s)) σ = 0 := (Ji 2 σ (mem_univ σ)).eq_of_nhds
  have i3 : deriv (deriv (deriv (fun s : ℝ => s))) σ = 0 := (Ji 3 σ (mem_univ σ)).eq_of_nhds
  have b1 : deriv (C.b 0) σ = C.b 1 σ := (Jb 1 σ hσ).eq_of_nhds
  have b2 : deriv (deriv (C.b 0)) σ = C.b 2 σ := (Jb 2 σ hσ).eq_of_nhds
  have b3 : deriv (deriv (deriv (C.b 0))) σ = C.b 3 σ := (Jb 3 σ hσ).eq_of_nhds
  have b4 : deriv (deriv (deriv (deriv (C.b 0)))) σ = C.b 4 σ := (Jb 4 σ hσ).eq_of_nhds
  intro k hk
  interval_cases k
  · rfl
  · show σ * deriv (C.b 0) σ = σ * C.b 1 σ
    rw [b1]
  · rw [Ttop_iter_two (Di0 σ hσ) (Db1 σ hσ), i1, b1, b2]
    simp only [Dat]; ring
  · rw [Ttop_iter_three hO Di0 Di1 Db1 Db2 hσ, i1, i2, b1, b2, b3]
    simp only [Dat]; ring
  · rw [Ttop_iter_four hO Di0 Di1 Di2 Db1 Db2 Db3 hσ, i1, i2, i3, b1, b2, b3, b4]
    simp only [Dat]; ring

/-- **The chart identity `Topᵏ Fx − Dᵏ b`**, `k ≤ 4`, atomised. -/
theorem chart_id (hO : IsOpen O) {σ : ℝ} (hσ : σ ∈ O) {k : ℕ} (hk : k ≤ 4) :
    (Top C.Y)^[k] C.Fx σ - (Ttop (fun s => s))^[k] (C.b 0) σ =
      (ECE k).eval (C.menv σ) - Dat k σ (fun m => C.b m σ) := by
  rw [C.top_iter_Fx hO hσ k hk, C.D_iter_b hO hσ k hk]

/-! ### The frozen profile: `Top (U ∘ Y) = p·U ∘ Y` -/

theorem hasDerivAt_Uprof' (α : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Uprof α) (cU * α * (pExp * y ^ (pExp - 1))) y :=
  (Real.hasDerivAt_rpow_const (p := pExp) (Or.inl hy.ne')).const_mul (cU * α)

/-- **`(Top Y)ᵏ (U(α, Y)) = pᵏ U(α, Y)`** on `O` (where `Y > 0`). -/
theorem top_iter_U (hO : IsOpen O) (hpos : ∀ σ ∈ O, 0 < C.Y σ) (α : ℝ) :
    ∀ k, ∀ σ ∈ O, (Top C.Y)^[k] (fun s => Uprof α (C.Y s)) σ = pExp ^ k * Uprof α (C.Y σ) := by
  intro k
  induction k with
  | zero => intro σ _; simp
  | succ k ih =>
    intro σ hσ
    have hev : (Top C.Y)^[k] (fun s => Uprof α (C.Y s)) =ᶠ[𝓝 σ] fun s => pExp ^ k * Uprof α (C.Y s) :=
      Filter.eventually_of_mem (hO.mem_nhds hσ) fun x hx => ih x hx
    have hd : HasDerivAt (fun s => pExp ^ k * Uprof α (C.Y s))
        (pExp ^ k * (cU * α * (pExp * C.Y σ ^ (pExp - 1)) * C.Yp σ)) σ :=
      ((hasDerivAt_Uprof' α (hpos σ hσ)).comp σ (C.hY σ hσ)).const_mul (pExp ^ k)
    rw [Function.iterate_succ_apply']
    show C.Y σ / deriv C.Y σ * deriv ((Top C.Y)^[k] fun s => Uprof α (C.Y s)) σ = _
    rw [hev.deriv_eq, hd.deriv, (C.hY σ hσ).deriv]
    have hY0 : C.Y σ ≠ 0 := (hpos σ hσ).ne'
    have hP : C.Yp σ ≠ 0 := C.hYp σ hσ
    rw [Real.rpow_sub_one hY0]
    unfold Uprof
    show C.Y σ / C.Yp σ * _ = _
    field_simp
    ring

/-- `Top Y (f − g) = Top Y f − Top Y g`, iterated, given differentiability of the iterates on `O`. -/
theorem top_iter_sub (Y : ℝ → ℝ) {O : Set ℝ} (hO : IsOpen O) {f g : ℝ → ℝ} (k : ℕ)
    (hf : ∀ j < k, ∀ σ ∈ O, DifferentiableAt ℝ ((Top Y)^[j] f) σ)
    (hg : ∀ j < k, ∀ σ ∈ O, DifferentiableAt ℝ ((Top Y)^[j] g) σ) :
    ∀ σ ∈ O, (Top Y)^[k] (fun s => f s - g s) σ = (Top Y)^[k] f σ - (Top Y)^[k] g σ := by
  induction k with
  | zero => intro σ _; rfl
  | succ k ih =>
    intro σ hσ
    have ih' := ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega))
    have hev : (Top Y)^[k] (fun s => f s - g s) =ᶠ[𝓝 σ] fun s => (Top Y)^[k] f s - (Top Y)^[k] g s :=
      Filter.eventually_of_mem (hO.mem_nhds hσ) fun x hx => ih' x hx
    simp only [Function.iterate_succ_apply']
    show Y σ / deriv Y σ * deriv _ σ = Y σ / deriv Y σ * deriv _ σ - Y σ / deriv Y σ * deriv _ σ
    have hd : HasDerivAt (fun s => (Top Y)^[k] f s - (Top Y)^[k] g s)
        (deriv ((Top Y)^[k] f) σ - deriv ((Top Y)^[k] g) σ) σ :=
      (hf k (by omega) σ hσ).hasDerivAt.sub (hg k (by omega) σ hσ).hasDerivAt
    rw [hev.deriv_eq, hd.deriv]
    ring

/-- **`Topᵏ (Fx − U(α, Y))`, `k ≤ 4`** (DESIGN1's `top_iter_eq_E`, atomised form). -/
theorem top_iter_eq_E (hO : IsOpen O) (hpos : ∀ σ ∈ O, 0 < C.Y σ) (α : ℝ) {σ : ℝ} (hσ : σ ∈ O)
    {k : ℕ} (hk : k ≤ 4) :
    (Top C.Y)^[k] (fun s => C.Fx s - Uprof α (C.Y s)) σ =
      (ECE k).eval (C.menv σ) - pExp ^ k * Uprof α (C.Y σ) := by
  have hU : ∀ j, ∀ x ∈ O, DifferentiableAt ℝ ((Top C.Y)^[j] fun s => Uprof α (C.Y s)) x := by
    intro j x hx
    have hev : (Top C.Y)^[j] (fun s => Uprof α (C.Y s)) =ᶠ[𝓝 x] fun s => pExp ^ j * Uprof α (C.Y s) :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => C.top_iter_U hO hpos α j y hy
    exact ((((hasDerivAt_Uprof' α (hpos x hx)).comp x (C.hY x hx)).const_mul
      (pExp ^ j)).differentiableAt).congr_of_eventuallyEq hev
  rw [top_iter_sub C.Y hO k (fun j hj x hx => C.diff_top_iter_Fx hO (by omega) hx)
    (fun j _ x hx => hU j x hx) σ hσ, C.top_iter_Fx hO hσ k hk, C.top_iter_U hO hpos α k σ hσ]

end ChartSys

/-- info: 'CWFlow.Hairclip.TipRay.ChartSys.top_iter_Fx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ChartSys.top_iter_Fx

/-- info: 'CWFlow.Hairclip.TipRay.ChartSys.D_iter_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ChartSys.D_iter_b

/-- info: 'CWFlow.Hairclip.TipRay.ChartSys.chart_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ChartSys.chart_id

/-- info: 'CWFlow.Hairclip.TipRay.ChartSys.top_iter_eq_E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ChartSys.top_iter_eq_E

end CWFlow.Hairclip.TipRay
