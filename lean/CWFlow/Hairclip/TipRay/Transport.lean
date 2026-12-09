import CWFlow.Hairclip.Defs2Far
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# TipRay A3 (`DESIGN1.md` §2.2): derivatives under a reparametrisation

Generic calculus (Mathlib only; the one Hairclip import is `sDer`, `Defs2Far.lean:78`).

* `Top Y g = (Y / Y′)·g′` is the operator `y d/dy` written in the parameter `σ` of a curve `y = Y(σ)`.
* `sDer_comp_eq`: if `v ∘ Y = G` near `σ` (`Y`, `G` smooth at `σ`, `Y′(σ) > 0`, `Y(σ) > 0`), then
  `sDer k v (log Y(σ)) = (Top Y)^[k] G (σ)`. No regularity of `v` is assumed: `v ∘ exp` equals `G ∘ Λ⁻¹` near
  `log Y(σ)` for the local inverse `Λ⁻¹` of `Λ = log ∘ Y` (1D inverse function theorem, Mathlib's
  `HasStrictFDerivAt.toOpenPartialHomeomorph`), and `(G ∘ Λ⁻¹)′ = (Top Y G) ∘ Λ⁻¹` on an open set.
* `Ttop r g = r·g′` and the universal iterate identities `Ttop_iter_two/three/four` (the "r-form":
  `(r d/dσ)^k = Σ_j c_kj(r, r′, r″, r‴) (d/dσ)^j`, the atomised stage form of gate A0, `GATES_REPORT.md` §A.1);
  `Top Y = Ttop (ratio Y)` with `ratio Y = Y/Y′` (`Top_eq_Ttop`, by `rfl`), so `Top_iter_two/three/four` follow.
* `ratio_eq_eps`: `Y/Y′ = (1 + ε)·σ` with `ε = Y/(σY′) − 1` (the `ε`/`D = σ d/dσ` reading of DESIGN1; the `ε`/`D`
  form of the iterates is the same polynomial identity with `r = (1 + ε)σ`, see the W1A report).

Provenance: `chart_lemma_body_v44.tex` C:lem:id(c),(d); `DESIGN1.md` §2.1–2.2 (A3); records
`writeup/lean_wp/TAKEOVER/W1A/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip.Step3

/-- `Top Y g = (Y / Y′)·g′`: the operator `y d/dy` in the parameter `σ`. -/
def Top (Y g : ℝ → ℝ) : ℝ → ℝ := fun σ => Y σ / deriv Y σ * deriv g σ

/-- `Ttop r g = r·g′` (the first-order operator `r d/dσ`). -/
def Ttop (r g : ℝ → ℝ) : ℝ → ℝ := fun σ => r σ * deriv g σ

/-- `ratio Y = Y / Y′`. -/
def ratio (Y : ℝ → ℝ) : ℝ → ℝ := fun σ => Y σ / deriv Y σ

/-- `ε = Y/(σ Y′) − 1`. -/
def eps (Y : ℝ → ℝ) : ℝ → ℝ := fun σ => Y σ / (σ * deriv Y σ) - 1

theorem Top_eq_Ttop (Y : ℝ → ℝ) : Top Y = Ttop (ratio Y) := rfl

/-- `Y/Y′ = (1 + ε)·σ` for `σ ≠ 0`, `Y′ ≠ 0`. -/
theorem ratio_eq_eps {Y : ℝ → ℝ} {σ : ℝ} (hσ : σ ≠ 0) (hY : deriv Y σ ≠ 0) :
    ratio Y σ = (1 + eps Y σ) * σ := by
  unfold ratio eps
  field_simp
  ring

/-! ### Regularity of `Top` and its iterates on an open set -/

theorem contDiffOn_Top {Y g : ℝ → ℝ} {N : Set ℝ} {m : ℕ} (hN : IsOpen N)
    (hY : ContDiffOn ℝ (m + 1 : ℕ) Y N) (hg : ContDiffOn ℝ (m + 1 : ℕ) g N)
    (hY' : ∀ x ∈ N, deriv Y x ≠ 0) : ContDiffOn ℝ m (Top Y g) N := by
  have hle : ((m : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by push_cast; exact le_rfl
  have h1 : ContDiffOn ℝ m (deriv Y) N := hY.deriv_of_isOpen hN hle
  have h2 : ContDiffOn ℝ m (deriv g) N := hg.deriv_of_isOpen hN hle
  have h0 : ContDiffOn ℝ m Y N := hY.of_le (by exact_mod_cast Nat.le_succ m)
  exact (h0.div h1 hY').mul h2

theorem contDiffOn_Top_iter {Y G : ℝ → ℝ} {N : Set ℝ} {k : ℕ} (hN : IsOpen N)
    (hY : ContDiffOn ℝ (k + 1 : ℕ) Y N) (hG : ContDiffOn ℝ (k + 1 : ℕ) G N)
    (hY' : ∀ x ∈ N, deriv Y x ≠ 0) :
    ∀ j m : ℕ, j + m ≤ k + 1 → ContDiffOn ℝ m ((Top Y)^[j] G) N := by
  intro j
  induction j with
  | zero =>
    intro m hm
    exact hG.of_le (by exact_mod_cast (show m ≤ k + 1 by omega))
  | succ j ih =>
    intro m hm
    rw [Function.iterate_succ_apply']
    exact contDiffOn_Top hN (hY.of_le (by exact_mod_cast (show m + 1 ≤ k + 1 by omega)))
      (ih (m + 1) (by omega)) hY'

/-! ### `sDer` of a function given along a reparametrisation -/

/-- An open neighbourhood of `σ` on which `Y`, `G` are `C^{k+1}`, `Y′ > 0`, `Y > 0` and `v ∘ Y = G`. -/
theorem exists_nbhd_comp {v Y G : ℝ → ℝ} {σ : ℝ} (k : ℕ) (hY : ContDiffAt ℝ ∞ Y σ)
    (hG : ContDiffAt ℝ ∞ G σ) (hY' : 0 < deriv Y σ) (hY0 : 0 < Y σ)
    (hvG : ∀ᶠ s in 𝓝 σ, v (Y s) = G s) :
    ∃ N : Set ℝ, IsOpen N ∧ σ ∈ N ∧ ContDiffOn ℝ (k + 1 : ℕ) Y N ∧ ContDiffOn ℝ (k + 1 : ℕ) G N ∧
      (∀ x ∈ N, 0 < deriv Y x) ∧ (∀ x ∈ N, 0 < Y x) ∧ (∀ x ∈ N, v (Y x) = G x) := by
  obtain ⟨u1, hu1, hY1⟩ := hY.contDiffOn (m := ((k + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top)
    (by simp)
  obtain ⟨u2, hu2, hG2⟩ := hG.contDiffOn (m := ((k + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast le_top)
    (by simp)
  obtain ⟨t1, ht1u, ht1o, hσt1⟩ := mem_nhds_iff.1 hu1
  have hdc : ContinuousAt (deriv Y) σ :=
    ((hY1.mono ht1u).continuousOn_deriv_of_isOpen ht1o (by exact_mod_cast Nat.le_add_left 1 k)).continuousAt
      (ht1o.mem_nhds hσt1)
  have hd0 : ∀ᶠ x in 𝓝 σ, 0 < deriv Y x := continuousAt_const.eventually_lt hdc hY'
  have hY00 : ∀ᶠ x in 𝓝 σ, 0 < Y x :=
    continuousAt_const.eventually_lt (hY.continuousAt) hY0
  have hall : {x | 0 < deriv Y x ∧ 0 < Y x ∧ v (Y x) = G x} ∩ (u1 ∩ u2) ∈ 𝓝 σ :=
    Filter.inter_mem ((hd0.and (hY00.and hvG))) (Filter.inter_mem hu1 hu2)
  obtain ⟨N, hNs, hNo, hσN⟩ := mem_nhds_iff.1 hall
  refine ⟨N, hNo, hσN, hY1.mono fun x hx => (hNs hx).2.1, hG2.mono fun x hx => (hNs hx).2.2,
    fun x hx => (hNs hx).1.1, fun x hx => (hNs hx).1.2.1, fun x hx => (hNs hx).1.2.2⟩

/-- **`sDer` along a reparametrisation.** If `v ∘ Y = G` near `σ` (`Y`, `G` smooth at `σ`, `Y′(σ) > 0`,
`Y(σ) > 0`), then `sDer k v (log Y(σ)) = (Top Y)^[k] G σ`. No smoothness of `v` is assumed. -/
theorem sDer_comp_eq {v Y G : ℝ → ℝ} {σ : ℝ} (k : ℕ) (hY : ContDiffAt ℝ ∞ Y σ)
    (hG : ContDiffAt ℝ ∞ G σ) (hY' : 0 < deriv Y σ) (hY0 : 0 < Y σ)
    (hvG : ∀ᶠ s in 𝓝 σ, v (Y s) = G s) :
    sDer k v (Real.log (Y σ)) = (Top Y)^[k] G σ := by
  obtain ⟨N, hNo, hσN, hYN, hGN, hY'N, hY0N, hvN⟩ := exists_nbhd_comp k hY hG hY' hY0 hvG
  -- `Λ = log ∘ Y` and its derivative on `N`
  set Λ : ℝ → ℝ := fun s => Real.log (Y s) with hΛdef
  have hYd : ∀ x ∈ N, DifferentiableAt ℝ Y x := fun x hx =>
    (hYN.differentiableOn (by exact_mod_cast Nat.succ_ne_zero k) x hx).differentiableAt (hNo.mem_nhds hx)
  have hΛd : ∀ x ∈ N, HasDerivAt Λ (deriv Y x / Y x) x := fun x hx =>
    (hYd x hx).hasDerivAt.log (hY0N x hx).ne'
  have hΛ0 : ∀ x ∈ N, deriv Y x / Y x ≠ 0 := fun x hx => (div_pos (hY'N x hx) (hY0N x hx)).ne'
  -- the strict derivative at `σ` and the open partial homeomorphism
  have hYs : HasStrictDerivAt Y (deriv Y σ) σ := hY.hasStrictDerivAt (by simp)
  have hΛs : HasStrictDerivAt Λ (deriv Y σ / Y σ) σ := hYs.log hY0.ne'
  set e := (hΛs.hasStrictFDerivAt_equiv (hΛ0 σ hσN)).toOpenPartialHomeomorph Λ with he
  have hecoe : (e : ℝ → ℝ) = Λ := rfl
  have hσs : σ ∈ e.source := (hΛs.hasStrictFDerivAt_equiv (hΛ0 σ hσN)).mem_toOpenPartialHomeomorph_source
  set V : Set ℝ := e.target ∩ e.symm ⁻¹' N with hVdef
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm hNo
  have hs0 : Λ σ ∈ V := by
    refine ⟨?_, ?_⟩
    · have := e.map_source hσs; rwa [hecoe] at this
    · show e.symm (Λ σ) ∈ N
      have := e.left_inv hσs; rw [hecoe] at this; rw [this]; exact hσN
  have hsymm : e.symm (Λ σ) = σ := by have := e.left_inv hσs; rwa [hecoe] at this
  -- on `V`: `Λ (e.symm s) = s`, and `v (exp s) = G (e.symm s)`
  have hright : ∀ s ∈ V, Λ (e.symm s) = s := fun s hs => by
    have := e.right_inv hs.1; rwa [hecoe] at this
  have hφ : ∀ s ∈ V, v (Real.exp s) = G (e.symm s) := by
    intro s hs
    have h1 : Real.exp s = Y (e.symm s) := by
      have h2 : Real.exp (Λ (e.symm s)) = Y (e.symm s) := Real.exp_log (hY0N _ hs.2)
      rwa [hright s hs] at h2
    rw [h1]; exact hvN _ hs.2
  -- derivative of `e.symm` on `V`
  have hsd : ∀ s ∈ V, HasDerivAt e.symm (Y (e.symm s) / deriv Y (e.symm s)) s := by
    intro s hs
    have h1 : HasDerivAt e (deriv Y (e.symm s) / Y (e.symm s)) (e.symm s) := by
      rw [hecoe]; exact hΛd _ hs.2
    have h2 := e.hasDerivAt_symm hs.1 (hΛ0 _ hs.2) h1
    rwa [inv_div] at h2
  -- regularity of the iterates on `N`
  have hreg := contDiffOn_Top_iter hNo hYN hGN (fun x hx => (hY'N x hx).ne')
  -- the induction: `iteratedDeriv j (v ∘ exp) = (Top Y)^[j] G ∘ e.symm` on `V`, `j ≤ k`
  have key : ∀ j, j ≤ k → ∀ s ∈ V,
      iteratedDeriv j (fun s => v (Real.exp s)) s = (Top Y)^[j] G (e.symm s) := by
    intro j
    induction j with
    | zero => intro _ s hs; rw [iteratedDeriv_zero]; exact hφ s hs
    | succ j ih =>
      intro hj s hs
      have hev : iteratedDeriv j (fun s => v (Real.exp s)) =ᶠ[𝓝 s]
          fun s' => (Top Y)^[j] G (e.symm s') :=
        Filter.eventually_of_mem (hVo.mem_nhds hs) fun s' hs' => ih (by omega) s' hs'
      have hHd : DifferentiableAt ℝ ((Top Y)^[j] G) (e.symm s) :=
        ((hreg j 1 (by omega)).differentiableOn (by simp) _ hs.2).differentiableAt (hNo.mem_nhds hs.2)
      have hcomp : HasDerivAt (fun s' => (Top Y)^[j] G (e.symm s'))
          (deriv ((Top Y)^[j] G) (e.symm s) * (Y (e.symm s) / deriv Y (e.symm s))) s :=
        hHd.hasDerivAt.comp s (hsd s hs)
      rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, Function.iterate_succ_apply']
      show _ = Y (e.symm s) / deriv Y (e.symm s) * deriv ((Top Y)^[j] G) (e.symm s)
      ring
  have := key k le_rfl (Λ σ) hs0
  rw [hsymm] at this
  exact this

/-! ### Iterates of `r d/dσ` (universal identities, r-form) -/

theorem Ttop_congr {r g₁ g₂ : ℝ → ℝ} {σ : ℝ} (h : g₁ =ᶠ[𝓝 σ] g₂) : Ttop r g₁ σ = Ttop r g₂ σ := by
  unfold Ttop; rw [h.deriv_eq]

/-- `(r d/dσ)² g = r² g″ + r r′ g′`. -/
theorem Ttop_iter_two {r g : ℝ → ℝ} {σ : ℝ} (hr : DifferentiableAt ℝ r σ)
    (hg1 : DifferentiableAt ℝ (deriv g) σ) :
    (Ttop r)^[2] g σ = r σ ^ 2 * deriv (deriv g) σ + r σ * deriv r σ * deriv g σ := by
  show Ttop r (Ttop r g) σ = _
  have h : HasDerivAt (Ttop r g) (deriv r σ * deriv g σ + r σ * deriv (deriv g) σ) σ :=
    hr.hasDerivAt.mul hg1.hasDerivAt
  unfold Ttop at h ⊢
  rw [h.deriv]
  ring

/-- `(r d/dσ)³ g = r³ g‴ + 3 r² r′ g″ + (r² r″ + r r′²) g′` (on an open set where the jets exist). -/
theorem Ttop_iter_three {r g : ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N)
    (hr : ∀ x ∈ N, DifferentiableAt ℝ r x) (hr1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv r) x)
    (hg1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv g) x)
    (hg2 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv g)) x) {σ : ℝ} (hσ : σ ∈ N) :
    (Ttop r)^[3] g σ = r σ ^ 3 * deriv (deriv (deriv g)) σ + 3 * r σ ^ 2 * deriv r σ * deriv (deriv g) σ +
      (r σ ^ 2 * deriv (deriv r) σ + r σ * deriv r σ ^ 2) * deriv g σ := by
  have hev : (Ttop r)^[2] g =ᶠ[𝓝 σ]
      fun x => r x * r x * deriv (deriv g) x + r x * deriv r x * deriv g x :=
    Filter.eventually_of_mem (hN.mem_nhds hσ) fun x hx => by
      rw [Ttop_iter_two (hr x hx) (hg1 x hx)]; ring
  have hd : HasDerivAt (fun x => r x * r x * deriv (deriv g) x + r x * deriv r x * deriv g x)
      ((deriv r σ * r σ + r σ * deriv r σ) * deriv (deriv g) σ + r σ * r σ * deriv (deriv (deriv g)) σ +
        ((deriv r σ * deriv r σ + r σ * deriv (deriv r) σ) * deriv g σ +
          r σ * deriv r σ * deriv (deriv g) σ)) σ := by
    have a := (hr σ hσ).hasDerivAt
    have b := (hr1 σ hσ).hasDerivAt
    have c := (hg1 σ hσ).hasDerivAt
    have d := (hg2 σ hσ).hasDerivAt
    exact ((a.mul a).mul d).add ((a.mul b).mul c)
  rw [Function.iterate_succ_apply', Ttop_congr hev]
  unfold Ttop
  rw [hd.deriv]
  ring

/-- `(r d/dσ)⁴ g = r⁴ g⁗ + 6 r³ r′ g‴ + (4 r³ r″ + 7 r² r′²) g″ + (r³ r‴ + 4 r² r′ r″ + r r′³) g′`. -/
theorem Ttop_iter_four {r g : ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N)
    (hr : ∀ x ∈ N, DifferentiableAt ℝ r x) (hr1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv r) x)
    (hr2 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv r)) x)
    (hg1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv g) x)
    (hg2 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv g)) x)
    (hg3 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv (deriv g))) x) {σ : ℝ} (hσ : σ ∈ N) :
    (Ttop r)^[4] g σ = r σ ^ 4 * deriv (deriv (deriv (deriv g))) σ +
      6 * r σ ^ 3 * deriv r σ * deriv (deriv (deriv g)) σ +
      (4 * r σ ^ 3 * deriv (deriv r) σ + 7 * r σ ^ 2 * deriv r σ ^ 2) * deriv (deriv g) σ +
      (r σ ^ 3 * deriv (deriv (deriv r)) σ + 4 * r σ ^ 2 * deriv r σ * deriv (deriv r) σ +
        r σ * deriv r σ ^ 3) * deriv g σ := by
  have hev : (Ttop r)^[3] g =ᶠ[𝓝 σ]
      fun x => r x * r x * r x * deriv (deriv (deriv g)) x + 3 * (r x * r x * deriv r x) * deriv (deriv g) x +
        (r x * r x * deriv (deriv r) x + r x * deriv r x * deriv r x) * deriv g x :=
    Filter.eventually_of_mem (hN.mem_nhds hσ) fun x hx => by
      rw [Ttop_iter_three hN hr hr1 hg1 hg2 hx]; ring
  have a := (hr σ hσ).hasDerivAt
  have b := (hr1 σ hσ).hasDerivAt
  have b2 := (hr2 σ hσ).hasDerivAt
  have c := (hg1 σ hσ).hasDerivAt
  have d := (hg2 σ hσ).hasDerivAt
  have d3 := (hg3 σ hσ).hasDerivAt
  have hd := ((((a.mul a).mul a).mul d3).add ((((a.mul a).mul b).const_mul (3 : ℝ)).mul d)).add
    ((((a.mul a).mul b2).add ((a.mul b).mul b)).mul c)
  have hd' : HasDerivAt (fun x => r x * r x * r x * deriv (deriv (deriv g)) x +
      3 * (r x * r x * deriv r x) * deriv (deriv g) x +
      (r x * r x * deriv (deriv r) x + r x * deriv r x * deriv r x) * deriv g x) _ σ := hd
  rw [Function.iterate_succ_apply', Ttop_congr hev]
  unfold Ttop
  rw [hd'.deriv]
  simp only [Pi.mul_apply, Pi.add_apply]
  ring

/-! ### The same for `Top Y = Ttop (Y/Y′)` -/

theorem Top_iter_two {Y g : ℝ → ℝ} {σ : ℝ} (hr : DifferentiableAt ℝ (ratio Y) σ)
    (hg1 : DifferentiableAt ℝ (deriv g) σ) :
    (Top Y)^[2] g σ = ratio Y σ ^ 2 * deriv (deriv g) σ + ratio Y σ * deriv (ratio Y) σ * deriv g σ := by
  rw [Top_eq_Ttop]; exact Ttop_iter_two hr hg1

theorem Top_iter_three {Y g : ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N)
    (hr : ∀ x ∈ N, DifferentiableAt ℝ (ratio Y) x) (hr1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (ratio Y)) x)
    (hg1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv g) x)
    (hg2 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv g)) x) {σ : ℝ} (hσ : σ ∈ N) :
    (Top Y)^[3] g σ = ratio Y σ ^ 3 * deriv (deriv (deriv g)) σ +
      3 * ratio Y σ ^ 2 * deriv (ratio Y) σ * deriv (deriv g) σ +
      (ratio Y σ ^ 2 * deriv (deriv (ratio Y)) σ + ratio Y σ * deriv (ratio Y) σ ^ 2) * deriv g σ := by
  rw [Top_eq_Ttop]; exact Ttop_iter_three hN hr hr1 hg1 hg2 hσ

theorem Top_iter_four {Y g : ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N)
    (hr : ∀ x ∈ N, DifferentiableAt ℝ (ratio Y) x) (hr1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (ratio Y)) x)
    (hr2 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv (ratio Y))) x)
    (hg1 : ∀ x ∈ N, DifferentiableAt ℝ (deriv g) x)
    (hg2 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv g)) x)
    (hg3 : ∀ x ∈ N, DifferentiableAt ℝ (deriv (deriv (deriv g))) x) {σ : ℝ} (hσ : σ ∈ N) :
    (Top Y)^[4] g σ = ratio Y σ ^ 4 * deriv (deriv (deriv (deriv g))) σ +
      6 * ratio Y σ ^ 3 * deriv (ratio Y) σ * deriv (deriv (deriv g)) σ +
      (4 * ratio Y σ ^ 3 * deriv (deriv (ratio Y)) σ + 7 * ratio Y σ ^ 2 * deriv (ratio Y) σ ^ 2) *
        deriv (deriv g) σ +
      (ratio Y σ ^ 3 * deriv (deriv (deriv (ratio Y))) σ +
        4 * ratio Y σ ^ 2 * deriv (ratio Y) σ * deriv (deriv (ratio Y)) σ + ratio Y σ * deriv (ratio Y) σ ^ 3) *
        deriv g σ := by
  rw [Top_eq_Ttop]; exact Ttop_iter_four hN hr hr1 hr2 hg1 hg2 hg3 hσ

/-! ### Supplying the jet hypotheses from `C^n` on an open set -/

/-- `C^{j+1}` on an open set gives differentiability of `deriv^[j]` there. -/
theorem differentiableAt_iterate_deriv {f : ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N) :
    ∀ j : ℕ, ContDiffOn ℝ (j + 1 : ℕ) f N → ∀ x ∈ N, DifferentiableAt ℝ (deriv^[j] f) x := by
  intro j
  induction j generalizing f with
  | zero =>
    intro hf x hx
    exact (hf.differentiableOn (by simp) x hx).differentiableAt (hN.mem_nhds hx)
  | succ j ih =>
    intro hf x hx
    have h1 : ContDiffOn ℝ (j + 1 : ℕ) (deriv f) N :=
      hf.deriv_of_isOpen hN (by push_cast; exact le_rfl)
    rw [Function.iterate_succ_apply]
    exact ih h1 x hx

/-- `ratio Y` is `C^m` on an open set where `Y` is `C^{m+1}` and `Y′ ≠ 0`. -/
theorem contDiffOn_ratio {Y : ℝ → ℝ} {N : Set ℝ} {m : ℕ} (hN : IsOpen N)
    (hY : ContDiffOn ℝ (m + 1 : ℕ) Y N) (hY' : ∀ x ∈ N, deriv Y x ≠ 0) : ContDiffOn ℝ m (ratio Y) N := by
  have hle : ((m : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by push_cast; exact le_rfl
  exact (hY.of_le (by exact_mod_cast Nat.le_succ m)).div (hY.deriv_of_isOpen hN hle) hY'

/-- info: 'CWFlow.Hairclip.TipRay.sDer_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sDer_comp_eq

/-- info: 'CWFlow.Hairclip.TipRay.Ttop_iter_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ttop_iter_four

/-- info: 'CWFlow.Hairclip.TipRay.Top_iter_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Top_iter_four

/-- info: 'CWFlow.Hairclip.TipRay.ratio_eq_eps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ratio_eq_eps

end CWFlow.Hairclip.TipRay
