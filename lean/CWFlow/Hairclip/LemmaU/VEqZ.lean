import CWFlow.Hairclip.LemmaU.VEq

/-!
# Lemma U, unit M2 (part 3): coefficients at `U₁`, the moving region, and `∂_τ z_j`

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`, line `n`; plan `LU_PLAN.md` §2 (M2).

* `A2U`, `A1U`, `A0U`, `calG_decompU` ("`U_j` in the A-coefficients", `LU:299`):
  `G(V) − G(U₁) = A₂z₂ + A₁z₁ + A₀z₀`, `A₂ = 𝔞(V)`, `A₁ = −𝔞(V) + 𝔟(V)(V_s + pU₁)`,
  `A₀ = Δ̄𝔞(U₁, V)(p² − p)U₁ + Δ̄𝔟(U₁, V)p²U₁²`; `AU_contDiffOn`: they are `C^∞` in `s` where `V` is.
* `vRHS_eq_coef`: the right-hand side with `L` applied to the coefficient form.
* `RgnU`, `rgnU_mem_nhds`: the region of (P1) is a neighbourhood of every point with `τ ∈ (τ₁, σ)`,
  `s ∈ (ln 14, ln Ymax(τ))`.
* **`zT_hasDerivAt`**: `∂_τ z_j(τ, s) = ∂_s^j vRHS(τ, ·)(s)` on the moving support
  `τ ∈ (τ₁, σ)`, `s ∈ (ln 28, ln(379.5λ₁/λ(τ)))`, every `j`; `vRHS_contDiffAt`: `vRHS(τ, ·)` is `C^∞` there.
* `zT_of_inputs`: the same from `UInputs` (with the `cθ` of `slopeEq_input`).
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU

open LemmaO (coefA coefB)

/-! ### The coefficients at the frozen profile -/

/-- `A₂ = 𝔞(V)`. -/
def A2U (B : BSData) (τ s : ℝ) : ℝ := coefA (SA.D1.Vsl B τ s)

/-- `A₁ = −𝔞(V) + 𝔟(V)(V_s + pU₁)` (`V_s = y f_y`). -/
def A1U (B : BSData) (τ s : ℝ) : ℝ :=
  -coefA (SA.D1.Vsl B τ s) + coefB (SA.D1.Vsl B τ s) * (deriv (SA.D1.Vsl B τ) s + pExp * U1s B τ s)

/-- `A₀ = Δ̄𝔞(U₁, V)(p² − p)U₁ + Δ̄𝔟(U₁, V)p²U₁²` (`SA.D1.Coef.A0pt` at the jets `U₁, pU₁, p²U₁`). -/
def A0U (B : BSData) (τ s : ℝ) : ℝ :=
  SA.D1.Coef.A0pt (U1s B τ s) (pExp * U1s B τ s) (pExp ^ 2 * U1s B τ s) (SA.D1.Vsl B τ s)

theorem sDer_v_eq (B : BSData) (τ s : ℝ) (k : ℕ) :
    sDer k (B.v τ) s = iteratedDeriv k (SA.D1.Vsl B τ - U1s B τ) s := rfl

/-- **The coefficient decomposition at `U₁`** (`LU:299`). -/
theorem calG_decompU {B : BSData} {τ s : ℝ} {I : Set ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hI : IsOpen I)
    (hsI : s ∈ I) (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B τ) I) :
    SA.slopeG (SA.D1.Vsl B τ) s - SA.slopeG (U1s B τ) s =
      A2U B τ s * sDer 2 (B.v τ) s + A1U B τ s * sDer 1 (B.v τ) s + A0U B τ s * sDer 0 (B.v τ) s := by
  have hn : I ∈ 𝓝 s := hI.mem_nhds hsI
  have hVa := hV.contDiffAt hn
  have hUa := (U1s_contDiff (B := B) h1 hl).contDiffAt (x := s)
  have e0 : sDer 0 (B.v τ) s = SA.D1.Vsl B τ s - U1s B τ s := by
    rw [sDer_v_eq, iteratedDeriv_zero]; rfl
  have e1 : sDer 1 (B.v τ) s = deriv (SA.D1.Vsl B τ) s - pExp * U1s B τ s := by
    rw [sDer_v_eq, iteratedDeriv_one, deriv_sub (hVa.differentiableAt (by simp)) (hUa.differentiableAt (by simp)),
      deriv_U1s h1 hl]
  have e2 : sDer 2 (B.v τ) s = iteratedDeriv 2 (SA.D1.Vsl B τ) s - pExp ^ 2 * U1s B τ s := by
    rw [sDer_v_eq, iteratedDeriv_sub (hVa.of_le (WithTop.coe_le_coe.2 le_top))
      (hUa.of_le (WithTop.coe_le_coe.2 le_top)), iteratedDeriv_U1s h1 hl]
  have hGU : SA.slopeG (U1s B τ) s =
      SA.D1.Coef.Gpt (U1s B τ s) (pExp * U1s B τ s) (pExp ^ 2 * U1s B τ s) := by
    simp only [SA.slopeG, SA.D1.Coef.Gpt, deriv_U1s h1 hl, iteratedDeriv_U1s h1 hl 2]
  have hGV : SA.slopeG (SA.D1.Vsl B τ) s = SA.D1.Coef.Gpt (SA.D1.Vsl B τ s) (deriv (SA.D1.Vsl B τ) s)
      (iteratedDeriv 2 (SA.D1.Vsl B τ) s) := rfl
  rw [hGV, hGU, SA.D1.Coef.slopeG_sub, e0, e1, e2]
  simp only [A2U, A1U, A0U]

/-- Generic composition (kept abstract in `U, V` so that elaboration never unfolds `U1s`, a real power). -/
theorem comp2U {F : ℝ → ℝ → ℝ} {U V : ℝ → ℝ} {I : Set ℝ}
    (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 q.2) (hU : ContDiffOn ℝ ∞ U I) (hV : ContDiffOn ℝ ∞ V I) :
    ContDiffOn ℝ ∞ (fun s => F (U s) (V s)) I :=
  hF.comp_contDiffOn (hU.prodMk hV)

/-- The coefficients are `C^∞` in `s` on an open set where `V` is. -/
theorem AU_contDiffOn {B : BSData} {τ : ℝ} {I : Set ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hI : IsOpen I)
    (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B τ) I) :
    ContDiffOn ℝ ∞ (A2U B τ) I ∧ ContDiffOn ℝ ∞ (A1U B τ) I ∧ ContDiffOn ℝ ∞ (A0U B τ) I := by
  have hU : ContDiffOn ℝ ∞ (U1s B τ) I := (U1s_contDiff h1 hl).contDiffOn
  have hA : ContDiffOn ℝ ∞ (fun s => coefA (SA.D1.Vsl B τ s)) I := SA.D1.contDiff_coefA.comp_contDiffOn hV
  have hB : ContDiffOn ℝ ∞ (fun s => coefB (SA.D1.Vsl B τ s)) I := SA.D1.contDiff_coefB.comp_contDiffOn hV
  have hd : ContDiffOn ℝ ∞ (deriv (SA.D1.Vsl B τ)) I := hV.deriv_of_isOpen hI (by exact_mod_cast le_top)
  have hq : ContDiffOn ℝ ∞ (fun s => SA.D1.Coef.dqA (U1s B τ s) (SA.D1.Vsl B τ s)) I :=
    comp2U (F := SA.D1.Coef.dqA) (SA.D1.Coef.contDiff_dqA.of_le le_top) hU hV
  have hq' : ContDiffOn ℝ ∞ (fun s => SA.D1.Coef.dqB (U1s B τ s) (SA.D1.Vsl B τ s)) I :=
    comp2U (F := SA.D1.Coef.dqB) (SA.D1.Coef.contDiff_dqB.of_le le_top) hU hV
  refine ⟨hA, hA.neg.add (hB.mul (hd.add (contDiffOn_const.mul hU))), ?_⟩
  have e : A0U B τ = fun s => SA.D1.Coef.dqA (U1s B τ s) (SA.D1.Vsl B τ s) *
      (pExp ^ 2 * U1s B τ s - pExp * U1s B τ s)
      + SA.D1.Coef.dqB (U1s B τ s) (SA.D1.Vsl B τ s) * (pExp * U1s B τ s) ^ 2 := by
    funext s; simp only [A0U, SA.D1.Coef.A0pt]
  rw [e]
  exact (hq.mul ((contDiffOn_const.mul hU).sub (contDiffOn_const.mul hU))).add
    (hq'.mul ((contDiffOn_const.mul hU).pow 2))

/-- **The v-equation's right-hand side in coefficient form**: on an open interval where `V` is `C^∞`,
`vRHS = −c z₁ − e^{−4s} L[A₂z₂ + A₁z₁ + A₀z₀] + R̂`. -/
theorem vRHS_eq_coef {B : BSData} {cθ τ s : ℝ} {I : Set ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hI : IsOpen I)
    (hsI : s ∈ I) (hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B τ) I) :
    vRHS B cθ τ s =
      -(SA.D1.cOf (B.a τ) (B.b τ) cθ s * sDer 1 (B.v τ) s)
        - Real.exp (-(4 * s)) * SA.D1.Lop (fun s' => A2U B τ s' * sDer 2 (B.v τ) s'
            + A1U B τ s' * sDer 1 (B.v τ) s' + A0U B τ s' * sDer 0 (B.v τ) s') s
        + Rhat B cθ τ s := by
  have ev : (fun s' => SA.slopeG (SA.D1.Vsl B τ) s' - SA.slopeG (U1s B τ) s') =ᶠ[𝓝 s]
      fun s' => A2U B τ s' * sDer 2 (B.v τ) s' + A1U B τ s' * sDer 1 (B.v τ) s'
        + A0U B τ s' * sDer 0 (B.v τ) s' := by
    filter_upwards [hI.mem_nhds hsI] with y hy
    exact calG_decompU h1 hl hI hy hV
  simp only [vRHS, SA.D1.Lop, ev.iteratedDeriv_eq 2, ev.deriv_eq, ev.eq_of_nhds]

/-! ### The region of (P1) -/

/-- The region `{τ ∈ [τ₁, σ], s ∈ [ln 14, ln Ymax(τ)]}` of `smooth_input`. -/
def RgnU (B : BSData) (σ : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc B.τ₁ σ ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))}

/-- `F(τ, s) = f(τ, eˢ)`. -/
def Fq (B : BSData) (q : ℝ × ℝ) : ℝ := B.f q.1 (Real.exp q.2)

theorem smooth_input_iff {B : BSData} {σ : ℝ} : smooth_input B σ ↔ ContDiffOn ℝ ∞ (Fq B) (RgnU B σ) := Iff.rfl

theorem rgnU_mem_nhds {B : BSData} {σ τ s : ℝ} (h1 : 0 < B.lam1) (hl : 0 < B.lam τ) (hFL : FrameLaw B τ)
    (hτ : τ ∈ Ioo B.τ₁ σ) (hs : s ∈ Ioo (Real.log 14) (Real.log (B.Ymax τ))) : RgnU B σ ∈ 𝓝 (τ, s) := by
  have hY : ContinuousAt (fun t => Real.log (B.Ymax t)) τ := by
    unfold BSData.Ymax
    exact (continuousAt_const.div hFL.lam_deriv.continuousAt hl.ne').log
      (ne_of_gt (div_pos (mul_pos (by norm_num) h1) hl))
  have hc := (ContinuousAt.comp (x := ((τ, s) : ℝ × ℝ)) (g := fun t => Real.log (B.Ymax t)) hY
    continuousAt_fst).sub continuousAt_snd
  have e1 := hc.eventually (Ioi_mem_nhds (show (0 : ℝ) < Real.log (B.Ymax τ) - s by linarith [hs.2]))
  have e2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, s), q.1 ∈ Ioo B.τ₁ σ :=
    continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2)
  have e3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, s), q.2 ∈ Ioi (Real.log 14) :=
    continuousAt_snd.preimage_mem_nhds (Ioi_mem_nhds hs.1)
  filter_upwards [e1, e2, e3] with q h1q h2q h3q
  have := h1q
  simp only [Pi.sub_apply, Function.comp_apply] at this
  exact ⟨Ioo_subset_Icc_self h2q, le_of_lt (Set.mem_Ioi.1 h3q), by linarith⟩

/-- The moving support `(ln 28, ln(379.5λ₁/λ))` lies in the open chart interval `(ln 14, ln Ymax)`. -/
theorem supp_subset {B : BSData} {τ : ℝ} (hl : 0 < B.lam τ) (h1 : 0 < B.lam1) :
    Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)) ⊆ Ioo (Real.log 14) (Real.log (B.Ymax τ)) := by
  intro s hs
  refine ⟨lt_trans (Real.log_lt_log (by norm_num) (by norm_num)) hs.1, lt_trans hs.2 ?_⟩
  unfold BSData.Ymax
  exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by nlinarith) hl)

/-! ### `∂_τ z_j` -/

section zT

variable {B : BSData} {σ cθ : ℝ}

/-- The inner statement of `slopeEq_input` at a fixed `cθ`. -/
def SlopeOn (B : BSData) (σ cθ : ℝ) : Prop :=
  ∀ τ ∈ Ioo B.τ₁ σ, ∀ s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)),
    SA.SlopeEqAt (B.a τ) (B.b τ) cθ (fun q : ℝ × ℝ => B.f q.1 (Real.exp q.2)) τ s

/-- Near an interior support point, `vRHS(τ, ·) = ∂_τF(τ, ·) + (¼ − a)pU₁`. -/
theorem vRHS_eventually (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hsl : SlopeOn B σ cθ) {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ σ)
    (hs : s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    (τ, s) ∈ interior (RgnU B σ) ∧
    vRHS B cθ τ =ᶠ[𝓝 s] fun y => VJ.pT (Fq B) (τ, y) + (1 / 4 - B.a τ) * pExp * U1s B τ y := by
  have hτI : τ ∈ Icc B.τ₁ σ := Ioo_subset_Icc_self hτ
  have h1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hτI.1.trans hτI.2⟩
  have hl := hpos τ hτI
  have hFL := hF τ hτI
  have hOo : IsOpen (interior (RgnU B σ)) := isOpen_interior
  have hFO : ContDiffOn ℝ ∞ (Fq B) (interior (RgnU B σ)) := hsm.mono interior_subset
  have hq : (τ, s) ∈ interior (RgnU B σ) :=
    mem_interior_iff_mem_nhds.2 (rgnU_mem_nhds h1 hl hFL hτ (supp_subset hl h1 hs))
  refine ⟨hq, ?_⟩
  have hIo : IsOpen (Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)) ∩
      {y | (τ, y) ∈ interior (RgnU B σ)}) :=
    isOpen_Ioo.inter (hOo.preimage (by fun_prop))
  have hV : ContDiffOn ℝ ∞ (SA.D1.Vsl B τ) (Ioo (Real.log 14) (Real.log (B.Ymax τ))) :=
    (fexp_contDiffOn hsm hτI).mono Ioo_subset_Icc_self
  filter_upwards [hIo.mem_nhds ⟨hs, hq⟩] with y hy
  have h1' := v_equation h1 hl hFL isOpen_Ioo (supp_subset hl h1 hy.1) hV (hsl τ hτ y hy.1)
  have h2' : HasDerivAt (fun t => B.v t (Real.exp y))
      (VJ.pT (Fq B) (τ, y) - (-(1 / 4 - B.a τ) * (pExp * U1s B τ y))) τ :=
    (VJ.hasDerivAt_slice_t hOo hFO hy.2).sub (propB'_transport hFL h1 hl (Real.exp_pos y))
  rw [h1'.unique h2']; ring

/-- `vRHS(τ, ·)` is `C^∞` at interior support points. -/
theorem vRHS_contDiffAt (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hsl : SlopeOn B σ cθ) {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ σ)
    (hs : s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    ContDiffAt ℝ ∞ (vRHS B cθ τ) s := by
  have hτI : τ ∈ Icc B.τ₁ σ := Ioo_subset_Icc_self hτ
  have h1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hτI.1.trans hτI.2⟩
  have hl := hpos τ hτI
  obtain ⟨hq, ev⟩ := vRHS_eventually hpos hF hsm hsl hτ hs
  have hc1 := VJ.pT_slice_contDiffAt isOpen_interior (hsm.mono interior_subset) hq
  have hc2 : ContDiffAt ℝ ∞ (fun y => (1 / 4 - B.a τ) * pExp * U1s B τ y) s :=
    (contDiff_const.mul (U1s_contDiff h1 hl)).contDiffAt
  exact (hc1.add hc2).congr_of_eventuallyEq ev

/-- **`∂_τ z_j = ∂_s^j vRHS`** on the moving support (`LU:281–283`, Step 0). -/
theorem zT_hasDerivAt (hpos : lamPos_input B σ) (hF : frame_input B σ) (hsm : smooth_input B σ)
    (hsl : SlopeOn B σ cθ) (j : ℕ) {τ s : ℝ} (hτ : τ ∈ Ioo B.τ₁ σ)
    (hs : s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ))) :
    HasDerivAt (fun t => sDer j (B.v t) s) (iteratedDeriv j (vRHS B cθ τ) s) τ := by
  have hτI : τ ∈ Icc B.τ₁ σ := Ioo_subset_Icc_self hτ
  have h1 : 0 < B.lam1 := hpos B.τ₁ ⟨le_rfl, hτI.1.trans hτI.2⟩
  have hl := hpos τ hτI
  have hFL := hF τ hτI
  obtain ⟨hq, eR⟩ := vRHS_eventually hpos hF hsm hsl hτ hs
  have hOo : IsOpen (interior (RgnU B σ)) := isOpen_interior
  have hFO : ContDiffOn ℝ ∞ (Fq B) (interior (RgnU B σ)) := hsm.mono interior_subset
  have eL : (fun t => sDer j (B.v t) s) =ᶠ[𝓝 τ]
      fun t => iteratedDeriv j (fun y => Fq B (t, y)) s - pExp ^ j * U1s B t s := by
    filter_upwards [VJ.sliceT_mem_nhds hOo hq] with t ht
    have htR : (t, s) ∈ RgnU B σ := interior_subset ht
    have hlt := hpos t htR.1
    have hc1 : ContDiffAt ℝ j (fun y => Fq B (t, y)) s :=
      (VJ.slice_contDiffAt hOo hFO ht).of_le (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℝ j (U1s B t) s := (U1s_contDiff h1 hlt).contDiffAt.of_le (by exact_mod_cast le_top)
    show iteratedDeriv j ((fun y => Fq B (t, y)) - U1s B t) s = _
    rw [iteratedDeriv_sub hc1 hc2, iteratedDeriv_U1s h1 hlt]
  have hA := VJ.hasDerivAt_iteratedDeriv_slice j hFO hOo hq
  have hB : HasDerivAt (fun t => pExp ^ j * U1s B t s)
      (pExp ^ j * (-(1 / 4 - B.a τ) * (pExp * U1s B τ s))) τ :=
    (propB'_transport hFL h1 hl (Real.exp_pos s)).const_mul _
  refine ((hA.sub hB).congr_of_eventuallyEq eL).congr_deriv ?_
  rw [eR.iteratedDeriv_eq j]
  have hc1 : ContDiffAt ℝ j (fun y => VJ.pT (Fq B) (τ, y)) s :=
    (VJ.pT_slice_contDiffAt hOo hFO hq).of_le (by exact_mod_cast le_top)
  have hc2 : ContDiffAt ℝ j (fun y => (1 / 4 - B.a τ) * pExp * U1s B τ y) s :=
    (contDiff_const.mul (U1s_contDiff h1 hl)).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_fun_add hc1 hc2, iteratedDeriv_const_mul_field, iteratedDeriv_U1s h1 hl]
  ring

/-- `slopeEq_input` provides a `cθ` with `|cθ| ≤ 1` and `SlopeOn`. -/
theorem slopeOn_of_input (h : slopeEq_input B σ) : ∃ cθ : ℝ, |cθ| ≤ 1 ∧ SlopeOn B σ cθ := h

/-- **`∂_τ z_j = ∂_s^j vRHS` from `UInputs`.** -/
theorem zT_of_inputs {K : BSConsts} (hIn : UInputs B K σ) :
    ∃ cθ : ℝ, |cθ| ≤ 1 ∧ ∀ j : ℕ, ∀ τ ∈ Ioo B.τ₁ σ,
      ∀ s ∈ Ioo (Real.log 28) (Real.log (379.5 * B.lam1 / B.lam τ)),
        HasDerivAt (fun t => sDer j (B.v t) s) (iteratedDeriv j (vRHS B cθ τ) s) τ := by
  obtain ⟨-, -, -, -, hpos, hF, -, -, hsm, hsl, -⟩ := hIn
  obtain ⟨cθ, hc, hS⟩ := slopeOn_of_input hsl
  exact ⟨cθ, hc, fun j τ hτ s hs => zT_hasDerivAt hpos hF hsm hS j hτ hs⟩

end zT

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.calG_decompU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms calG_decompU
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.vRHS_eq_coef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vRHS_eq_coef
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.zT_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zT_hasDerivAt
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.zT_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zT_of_inputs
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.vRHS_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vRHS_contDiffAt

end CWFlow.Hairclip.Step3.LemmaU
