import CWFlow.Hairclip.Glue.ModSharp
import CWFlow.Hairclip.Traj.AlphaODE
import CWFlow.Hairclip.Glue.BootstrapInst
import CWFlow.Hairclip.SAD1.HypT

/-!
# A1: the consumer forms of the sharp modulation sups and of the `.b1c` IR row (`bsCanon`, windows)

Track A1 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.2–2.3. Inputs: `Glue/ModSharp.lean`.

* Consumer shapes (checked by `example`s against the committed structures): `SAHypT.ab` has the type of
  `LemmaU.modAB_input`; `SAHypT.alpha_mod` has the type of the third conjunct of `LemmaU.alphaMod_input`.
* `qF2_le_of_ab`: row `.f2` of `improve` (`qF2 ≤ 0.5`) from `|a|, |b| ≤ ā` (`ā/10⁻⁶ = 0.214`).
* `b1c_ir_supR_rep`: the `[10.25, 16.25]` row of `qB1c` as a clipped supremum, `≤ 0.9` (representative form,
  any `τ`, in particular `τ₁`).
* `bsCanon_ab_of_le`: `(a, b)(τ) = (𝒜₀, 𝒜₁)(P τ)` for `τ ≥ τ₁`.
* `modSharp_bsCanon` (one `τ` in a window with the U-1 chart; the premises of `Traj.modBoundsR2_wSl` plus
  `NumEIW`, `Λ ≤ peak²`, `|α| ≤ α₁`): `|𝒜₂(P τ)| ≤ β̄`, `|a(τ)|, |b(τ)| ≤ ā`.
* `b1c_ir_supR_bsCanon`: the `.b1c` IR row at `τ` in the window.
* `modSharp_window_bsCanon` (window `[τ₁, σ]`, premises of `Traj.alphaODE_wSl` plus `Λ ≤ peak²`, `|α| ≤ α₁` on the
  window): `SAHypT.ab`/`modAB_input`, the `SAHypT.alpha_mod` clause (with `lt = λ̃`, the law `α′ = λ̃α + 𝒜₂(P)` of the
  modulation solution clause), and `qF2 ≤ 0.5` on the window. `LemmaU.alphaMod_input` then needs only the
  smoothness of `α` (`alphaMod_input_bsCanon`).

The window statements need `U1ConclX` on `[τ₁, σ]` (`Traj.pathChart_bsCanon`, `τ₁ < σ`); at `σ = τ₁` use the
representative forms of `ModSharp.lean` with the hand-off representative (rule R1).

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number premise.
Records `writeup/lean_wp/TAKEOVER/A1/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.ModSharp

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

/-! ### Consumer shapes -/

example {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ} (h : SA.D1.SAHypT S D B τ' N2) :
    LemmaU.modAB_input B τ' := h.ab

example {S : Shrinker} {D : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ} (h : SA.D1.SAHypT S D B τ' N2) :
    ∃ lt : ℝ, |lt + pExp / 4| ≤ SA.DL ∧ ∀ τ ∈ Ioo B.τ₁ τ', |deriv B.alpha τ - lt * B.alpha τ| ≤ SA.betabar :=
  h.alpha_mod

/-! ### Row `.f2` and the `.b1c` IR row (any `BSData`) -/

/-- **Row `.f2`**: `qF2 ≤ 0.5` from `|a|, |b| ≤ ā`. -/
theorem qF2_le_of_ab {B : BSData} {τ : ℝ} (h : |B.a τ| ≤ SA.abar ∧ |B.b τ| ≤ SA.abar) : qF2 B τ ≤ 0.5 := by
  have e : SA.abar = 2.140390000000001e-7 := rfl
  rw [e] at h
  unfold qF2
  refine max_le ?_ ?_ <;> rw [div_le_iff₀ (by norm_num)]
  · linarith [h.1]
  · linarith [h.2]

/-- **The `[10.25, 16.25]` row of `qB1c` at ratio `0.9`** (clipped supremum; representative form). -/
theorem b1c_ir_supR_rep {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {B : BSData} {τ : ℝ} {w : ℝ → ℝ}
    (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
    (hw : EqOn w (B.w D τ) (Icc (-XS) XS)) (hpk : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2) :
    supR (Icc (10.25 : ℝ) 16.25) (fun x => max |B.w D τ x| |wD1 (B.w D τ) x| / 1e-3) ≤ 0.9 :=
  (supR_le_iff (by norm_num) (by norm_num)).2 (b1c_ir_rep hN htip hr hw hpk)

/-! ### `bsCanon` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- `(a, b)(τ) = (𝒜₀, 𝒜₁)(P τ)` for `τ ≥ τ₁`. -/
theorem bsCanon_ab_of_le {τ : ℝ} (hτ : τ₁ ≤ τ) :
    (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ = AMod S D.toSlowData γ θtip (P τ) 0 ∧
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).b τ = AMod S D.toSlowData γ θtip (P τ) 1 := by
  constructor
  · show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 0 = _
    rw [extPath_of_le hτ]
  · show AMod S D.toSlowData γ θtip (extPath τ₁ (modField S D.toSlowData γ θtip) P τ) 1 = _
    rw [extPath_of_le hτ]

/-- **Sharp modulation sups at `τ` for `bsCanon`** (premises of `Traj.modBoundsR2_wSl`, plus `NumEIW`,
`Λ ≤ peak²`, `|α| ≤ α₁` at `τ`). -/
theorem modSharp_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts} {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ)
    (hM : Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ)
    (hj : Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    (hpk : LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2)
    (hal : |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1) :
    |AMod S D.toSlowData γ θtip (P τ) 2| ≤ SA.betabar ∧
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).a τ| ≤ SA.abar ∧
      |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).b τ| ≤ SA.abar := by
  have hR2 := modBoundsR2_wSl hγ hsym htip hτm hsol hE02 hSpec hMH hP H hσ hU hu hα hτ hM hj
  have hreg : EIReg D.toSlowData (BU1 S) (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) :=
    eiReg_of_U1ConclX hU hτ
  have hL : Lam S (U1P.wSl D.toSlowData (fun τ => (P τ).2.2.2) uC τ) ≤ SA.peak ^ 2 := by
    rw [← lamOf_eq_Lam_wSl htip hu hα hτ]; exact hpk
  have hal' : |(P τ).2.2.2| ≤ alpha1 := by rw [← hα τ hτ]; exact hal
  obtain ⟨hb, ha, hb'⟩ := modSharp_of_R2 hNE htip hreg hL hal' hR2
  obtain ⟨ea, eb⟩ := bsCanon_ab_of_le (S := S) (D := D) (γ := γ) (θtip := θtip) (P := P) (u := u) (θ := θ)
    (h := h) (ϑ := ϑ) (θend := θend) hτ.1
  refine ⟨hb, ?_, ?_⟩
  · rw [ea]; exact ha
  · rw [eb, ← abs_neg]; exact hb'

/-- **The `.b1c` IR row at `τ` for `bsCanon`** (window chart representative). -/
theorem b1c_ir_supR_bsCanon (htip : SigmaTipBox S) (hNE : NumEIW S eiC)
    {σ : ℝ} {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {τ : ℝ} (hτ : τ ∈ Icc τ₁ σ)
    (hpk : LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2) :
    supR (Icc (10.25 : ℝ) 16.25) (fun x =>
      max |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ x|
        |wD1 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) x| / 1e-3) ≤ 0.9 :=
  b1c_ir_supR_rep hNE htip (eiReg_of_U1ConclX hU hτ) (wSl_eqOn hu hα hτ) hpk

/-- **The window forms** on `[τ₁, σ]`: `SAHypT.ab` (= `LemmaU.modAB_input`), the `SAHypT.alpha_mod` clause, and
`qF2 ≤ 0.5`. Premises: those of `Traj.alphaODE_wSl`, plus `Λ ≤ peak²` and `|α| ≤ α₁` on the window. -/
theorem modSharp_window_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts}
    (hMJ : ∀ τ ∈ Icc τ₁ σ,
      Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ ∧
        Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    (hpk : ∀ τ ∈ Icc τ₁ σ,
      LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
        ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2)
    (hal : ∀ τ ∈ Icc τ₁ σ, |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1) :
    LemmaU.modAB_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ ∧
      (∃ lt : ℝ, |lt + pExp / 4| ≤ SA.DL ∧ ∀ τ ∈ Ioo τ₁ σ,
        |deriv (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ
          - lt * (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ SA.betabar) ∧
      (∀ τ ∈ Icc τ₁ σ, qF2 (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ ≤ 0.5) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hS : ∀ τ ∈ Icc τ₁ σ, |AMod S D.toSlowData γ θtip (P τ) 2| ≤ SA.betabar ∧ |B.a τ| ≤ SA.abar ∧
      |B.b τ| ≤ SA.abar := fun τ hτ =>
    modSharp_bsCanon hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hσ hU hu hα hτ (hMJ τ hτ).1 (hMJ τ hτ).2
      (hpk τ hτ) (hal τ hτ)
  have hAB : LemmaU.modAB_input B σ := fun τ hτ => (hS τ hτ).2
  refine ⟨hAB, ?_, fun τ hτ => qF2_le_of_ab (hAB τ hτ)⟩
  -- the law `α′ = λ̃α + 𝒜₂(P)` within `Ici τ₁` at interior points
  have hBa : ∀ s, τ₁ ≤ s → B.alpha s = (P s).2.2.2 := fun s hs => by
    have hBP : B.P s = toFP (P s) := bsOfMod_P_of_le hs
    show (B.P s).alpha = _
    rw [hBP]; rfl
  have hd : ∀ τ ∈ Ioo B.τ₁ σ, HasDerivWithinAt B.alpha
      (D.toSlowData.lamt * B.alpha τ + AMod S D.toSlowData γ θtip (P τ) 2) (Ici B.τ₁) τ := by
    intro τ hτo
    have hτ : τ ∈ Icc τ₁ σ := Ioo_subset_Icc_self hτo
    have hd := (hsol_window (D := D) hτm hsol hσ τ hτ).2
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4' : HasDerivWithinAt (fun s => (P s).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Ici τ₁) τ := e4
    have hατ : B.alpha τ = (P τ).2.2.2 := hBa τ hτ.1
    rw [hατ]
    exact e4'.congr (fun s hs => hBa s hs) hατ
  have hβ : ∀ τ ∈ Ioo B.τ₁ σ, |AMod S D.toSlowData γ θtip (P τ) 2| ≤ SA.betabar := fun τ hτo =>
    (hS τ (Ioo_subset_Icc_self hτo)).1
  exact alphaMod_of_law (β := fun τ => AMod S D.toSlowData γ θtip (P τ) 2) hSpec.lamt hd hβ

/-- **`LemmaU.alphaMod_input` for `bsCanon`** on the window (adds only the smoothness of `α`, from
`U1P.sa_smooth_of_modulation`/WP-19). -/
theorem alphaMod_input_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm) {W : Set (ℝ × ℝ)} {uC : ℝ × ℝ → ℝ}
    (hU : U1ConclX S D.toSlowData5 γ θtip (fun Q => AMod S D.toSlowData γ θtip Q 0)
      (fun Q => AMod S D.toSlowData γ θtip Q 1) (fun Q => AMod S D.toSlowData γ θtip Q 2)
      (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ W uC)
    (hu : ∀ p ∈ U1.rect τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).u p = uC p)
    (hα : ∀ τ ∈ Icc τ₁ σ, (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ = (P τ).2.2.2)
    {K : BSConsts}
    (hMJ : ∀ τ ∈ Icc τ₁ σ,
      Cells.MemOthers S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K τ ∧
        Jet810 ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ))
    (hpk : ∀ τ ∈ Icc τ₁ σ,
      LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ)
        ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ) ≤ SA.peak ^ 2)
    (hal : ∀ τ ∈ Icc τ₁ σ, |(bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ| ≤ alpha1)
    (hsm : ContDiffOn ℝ ∞ (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha (Icc τ₁ σ)) :
    LemmaU.alphaMod_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ :=
  ⟨hsm, hal, (modSharp_window_bsCanon hγ hsym htip hτm hsol hNE hE02 hSpec hMH hP H hσ hU hu hα hMJ hpk hal).2.1⟩

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.qF2_le_of_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qF2_le_of_ab

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.b1c_ir_supR_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b1c_ir_supR_rep

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.modSharp_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modSharp_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.b1c_ir_supR_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b1c_ir_supR_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.modSharp_window_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modSharp_window_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.alphaMod_input_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alphaMod_input_bsCanon

end CWFlow.Hairclip.Glue.ModSharp
