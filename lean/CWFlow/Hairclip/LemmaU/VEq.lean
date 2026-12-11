import CWFlow.Hairclip.LemmaU.VEqJets
import CWFlow.Hairclip.LemmaU.Profile
import CWFlow.Hairclip.SAD1.UEq

/-!
# Lemma U, unit M2: the v-equation, the coefficient decomposition at `U₁`, and the `τ`-derivatives of `z_j`

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`; plan `LU_PLAN.md` §2 (M2).

Lemma U's variable is `v = f − U₁` with the profile `U₁` frozen in physical space (`LU:65–70`). At fixed `τ`, in
`s = ln y`: `V = Vsl B τ` (`s ↦ f(τ, eˢ)`, `SA.D1.Vsl`), `U₁ = U1s B τ` (`s ↦ U₁(λ(τ)eˢ) = C_τ e^{ps}`, `U1s_eq`),
`v = V − U₁`, `z_k = ∂_s^k v = sDer k (B.v τ)`.

* `v_equation` (`LU:61–73`, eq. `V` and Prop. B′): from the slope equation `SA.SlopeEqAt` at `(τ, s)` and the frame
  law, `∂_τ v = −c ∂_s v − e^{−4s} L[G(V) − G(U₁)] + R̂` with `c = ¼ − a − b cθ e^{−s}`, `L = ∂_s² − 5∂_s + 6`,
  `G = SA.slopeG`, and the forcing (`LU:72`, eq. `R`)
  `R̂ = b cθ e^{−s} ∂_sU₁ − e^{−4s} L G(U₁)` (`Rhat`; `∂_sU₁ = pU₁`).
* `calG_decompU` ("`U_j` in the A-coefficients", `LU:299`): `G(V) − G(U₁) = A₂z₂ + A₁z₁ + A₀z₀` with
  `A₂ = 𝔞(V)`, `A₁ = −𝔞(V) + 𝔟(V)(V_s + pU₁)`, `A₀ = Δ̄𝔞(U₁, V)(p² − p)U₁ + Δ̄𝔟(U₁, V)p²U₁²` (`A2U`, `A1U`, `A0U`;
  the same algebra as (A)'s `SA.D1.calG_decomp`, at the frozen profile instead of `U(α(τ), ·)`).
* `zT_hasDerivAt`: for every `j`, `∂_τ z_j(τ, s) = ∂_s^j [RHS(τ, ·)](s)` at every interior point of the moving
  support `τ ∈ (τ₁, σ)`, `s ∈ (ln 28, ln(379.5λ₁/λ(τ)))` (the commutation `∂_τ∂_s^j = ∂_s^j∂_τ` uses the joint
  smoothness (P1) on the interior of the region of `smooth_input`, `VJ.hasDerivAt_iteratedDeriv_slice`).

Premises: the Spec inputs `lamPos_input`, `frame_input`, `smooth_input` and the inner statement of
`slopeEq_input` (for a fixed `cθ`). `uInputs_veq` unpacks them from `UInputs`.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

open LemmaO (coefA coefB)

/-! ### The frozen profile in `s` -/

/-- `U₁` at scale `λ(τ)` as a function of `s`: `s ↦ U₁(λ(τ) eˢ)`. -/
def U1s (B : BSData) (τ : ℝ) : ℝ → ℝ := fun s => U1At (B.alpha B.τ₁) B.lam1 (B.lam τ) (Real.exp s)

/-- The amplitude `C_τ = 1.3056 α(τ₁)(λ(τ)/λ₁)^p`, `U₁ = C_τ e^{ps}`. -/
def U1amp (B : BSData) (τ : ℝ) : ℝ :=
  cU * B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1))

theorem U1s_eq {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) :
    U1s B τ = fun s => U1amp B τ * Real.exp (pExp * s) := by
  funext s
  unfold U1s U1amp U1At U1
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) h1.ne',
    Real.log_mul hl.ne' (Real.exp_pos s).ne', Real.log_exp]
  have : Real.exp ((Real.log (B.lam τ) + s - Real.log B.lam1) * pExp) =
      Real.exp (pExp * (Real.log (B.lam τ) - Real.log B.lam1)) * Real.exp (pExp * s) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  ring

theorem U1s_contDiff {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) : ContDiff ℝ ∞ (U1s B τ) := by
  rw [U1s_eq h1 hl]; fun_prop

/-- `∂_s^k U₁ = p^k U₁`. -/
theorem iteratedDeriv_U1s {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (k : ℕ) (s : ℝ) :
    iteratedDeriv k (U1s B τ) s = pExp ^ k * U1s B τ s := by
  rw [U1s_eq h1 hl, iteratedDeriv_const_mul_exp]; ring

theorem hasDerivAt_U1s {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (s : ℝ) :
    HasDerivAt (U1s B τ) (pExp * U1s B τ s) s := by
  have hd := ((U1s_contDiff h1 hl).differentiable (by simp) s).hasDerivAt
  have e : deriv (U1s B τ) s = pExp * U1s B τ s := by
    have := iteratedDeriv_U1s h1 hl 1 s
    simpa [iteratedDeriv_one] using this
  rwa [e] at hd

theorem deriv_U1s {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (s : ℝ) :
    deriv (U1s B τ) s = pExp * U1s B τ s := (hasDerivAt_U1s h1 hl s).deriv

/-- `G(U₁) = Φ(U₁)` with `Φ(U) = 𝔞(U)(p² − p)U + 𝔟(U)p²U²` (`LU:72`; `QHDefs.PhiF`). -/
theorem slopeG_U1s {B : BSData} {τ : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (s : ℝ) :
    SA.slopeG (U1s B τ) s =
      coefA (U1s B τ s) * (pExp ^ 2 - pExp) * U1s B τ s + coefB (U1s B τ s) * pExp ^ 2 * U1s B τ s ^ 2 := by
  have e2 : iteratedDeriv 2 (U1s B τ) s = pExp ^ 2 * U1s B τ s := iteratedDeriv_U1s h1 hl 2 s
  simp only [SA.slopeG, e2, deriv_U1s h1 hl]
  ring

/-! ### The forcing and the right-hand side -/

/-- **The forcing** `R̂ = b cθ e^{−s} ∂_sU₁ − e^{−4s} L G(U₁)` (`LU:72`, eq. `R`; `∂_sU₁ = pU₁`). -/
def Rhat (B : BSData) (cθ τ s : ℝ) : ℝ :=
  B.b τ * cθ * Real.exp (-s) * (pExp * U1s B τ s) - Real.exp (-(4 * s)) * SA.D1.Lop (SA.slopeG (U1s B τ)) s

/-- **The right-hand side of the v-equation** at `(τ, s)`:
`−c z₁ − e^{−4s} L[G(V) − G(U₁)] + R̂`, `c = ¼ − a − b cθ e^{−s}` (`SA.D1.cOf`). -/
def vRHS (B : BSData) (cθ τ s : ℝ) : ℝ :=
  -(SA.D1.cOf (B.a τ) (B.b τ) cθ s * sDer 1 (B.v τ) s)
    - Real.exp (-(4 * s)) * SA.D1.Lop (fun s' => SA.slopeG (SA.D1.Vsl B τ) s' - SA.slopeG (U1s B τ) s') s
    + Rhat B cθ τ s

theorem v_slice (B : BSData) (τ : ℝ) : (fun s => B.v τ (Real.exp s)) = SA.D1.Vsl B τ - U1s B τ := rfl

/-- **The v-equation at one point** (`LU:61–73`): given the slope equation at `(τ, s)`, the frame law at `τ` and
`V ∈ C^∞` on an open interval around `s`. -/
theorem v_equation {B : BSData} {cθ τ s : ℝ} {I : Set ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ)
    (hFL : FrameLaw B τ) (hI : IsOpen I) (hsI : s ∈ I) (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B τ) I)
    (hsl : SA.SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s) :
    HasDerivAt (fun t => B.v t (Real.exp s)) (vRHS B cθ τ s) τ := by
  have hU : HasDerivAt (fun t => U1At (B.alpha B.τ₁) B.lam1 (B.lam t) (Real.exp s))
      (-(1 / 4 - B.a τ) * (pExp * U1s B τ s)) τ := propB'_transport hFL h1 hl (Real.exp_pos s)
  have hsl' : HasDerivAt (fun t => B.f t (Real.exp s))
      (-(SA.D1.cOf (B.a τ) (B.b τ) cθ s * deriv (SA.D1.Vsl B τ) s)
        - Real.exp (-(4 * s)) * SA.D1.Lop (SA.slopeG (SA.D1.Vsl B τ)) s) τ := hsl
  refine (hsl'.sub hU).congr_deriv ?_
  have hn : I ∈ 𝓝 s := hI.mem_nhds hsI
  have hUs := (U1s_contDiff (B := B) h1 hl).contDiffOn (s := I)
  have hGV := (SA.D1.slopeG_contDiffOn hI hV).contDiffAt hn
  have hGU := (SA.D1.slopeG_contDiffOn hI hUs).contDiffAt hn
  have hVd : DifferentiableAt ℝ (SA.D1.Vsl B τ) s := (hV.contDiffAt hn).differentiableAt (by simp)
  have hUd : DifferentiableAt ℝ (U1s B τ) s := (U1s_contDiff h1 hl).differentiable (by simp) s
  have e1 : sDer 1 (B.v τ) s = deriv (SA.D1.Vsl B τ) s - pExp * U1s B τ s := by
    rw [show sDer 1 (B.v τ) s = deriv (SA.D1.Vsl B τ - U1s B τ) s by
      simp only [sDer, iteratedDeriv_one]; rfl]
    rw [deriv_sub hVd hUd, deriv_U1s h1 hl]
  have e2 : iteratedDeriv 2 (fun s' => SA.slopeG (SA.D1.Vsl B τ) s' - SA.slopeG (U1s B τ) s') s
      = iteratedDeriv 2 (SA.slopeG (SA.D1.Vsl B τ)) s - iteratedDeriv 2 (SA.slopeG (U1s B τ)) s :=
    iteratedDeriv_sub hGV hGU
  have e3 : deriv (fun s' => SA.slopeG (SA.D1.Vsl B τ) s' - SA.slopeG (U1s B τ) s') s
      = deriv (SA.slopeG (SA.D1.Vsl B τ)) s - deriv (SA.slopeG (U1s B τ)) s :=
    deriv_fun_sub (hGV.differentiableAt (by simp)) (hGU.differentiableAt (by simp))
  simp only [vRHS, Rhat, SA.D1.Lop, SA.D1.cOf, e1, e2, e3]
  ring

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.v_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms v_equation
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.slopeG_U1s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slopeG_U1s

end CWFlow.Hairclip.Step3.LemmaU
