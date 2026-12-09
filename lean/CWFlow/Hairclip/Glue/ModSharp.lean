import CWFlow.Hairclip.Glue.ModSharpNum
import CWFlow.Hairclip.TipRay.RampBoxFeed
import CWFlow.Hairclip.Glue.TipBoxLam
import CWFlow.Hairclip.ModM.Const
import CWFlow.Hairclip.ModM.TipCongr
import CWFlow.Hairclip.E02S.LamtLink
import CWFlow.Hairclip.LemmaU.Spec

/-!
# A1: sharp modulation sups `ā`, `β̄` and the `.b1c` IR row at ratio `0.9` (state and `BSData` level)

Track A1 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.2–2.3 (gate `TAKEOVER/G_ELL`). Numerals: `Glue/ModSharpNum.lean`.

**One state** (any representative `w` of the `E_I` regularity class, `NumEIW S eiC`, `SigmaTipBox S`, `Λ(w) ≤ peak²`;
no time, no window, so rule R1 (`σ = τ₁`) holds trivially):
* `ell_of_Lam`: `A, W₁, B ≥ 0`, `W₁² ≤ AB + c₁A²` (`EI.interp_statement_proof`), `A² + εB² ≤ peak²`
  (`TipRay.rb_ellipses`);
* `abRHS_le`, `betaRHS_le`: the two right-hand sides of `ModM.modBoundsR2_2_statement` (named `abRHS`, `betaRHS`
  here, definitionally equal) are `≤ SA.abar`, `≤ SA.betabar` for `|α| ≤ α₁`;
* `modSharp_of_R2`: the conclusion of `modBoundsR2_2` gives `|β| ≤ β̄`, `|a|, |b| ≤ ā`;
* `b1c_ir_of_Lam`: `|w|, |w′| ≤ 9·10⁻⁴` on `[10.25, 16.25]` (IR `ρ`-sups `S0r`, `S1r` of
  `EI.derivedSups_statement_proof` with `sset0_num09`, `sset1_num09`, `K_ρ(16.25) ≤ 30300`).

**`BSData` level, pointwise in `τ`** (representative form of rule R1: a regular `w̄` with `w̄ = w(τ)` on
`[−60, 60]`; at `τ₁` this is the hand-off representative): `modSharp_rep`, `b1c_ir_rep` (normalised row of `qB1c`).
**Windows:** `ab_window` (= the type of `SAHypT.ab` and of `LemmaU.modAB_input`), `modAB_input_of_rep`.

**The modulation-law glue** (`α′ = λ̃α + β` ⟹ `SAHypT.alpha_mod`, `LemmaU.alphaMod_input`):
* `deriv_law`: a derivative within `Ici a` at interior points is the derivative, so `|α′ − λ̃α| = |β|`;
* `lamt_DL`: `|λ̃ + p/4| ≤ D_L` from `λ̃ = −LAMTabs` (`NumSpectral.lamt`) — exact double, room `1·10⁻¹⁸`;
* `alphaMod_of_law` (the `∃ lt` clause, `lt = λ̃`), `alphaMod_input_of_law`.
At `σ = τ₁` the `Ioo` clauses are vacuous and the `∃ lt` clause still holds (`lt = λ̃`).

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number premise.
Records `writeup/lean_wp/TAKEOVER/A1/`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.ModSharp

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.K6 CWFlow.Hairclip.EIS CWFlow.Hairclip.Toolkit CWFlow.Hairclip.EI
  CWFlow.Hairclip.TipRay

/-! ### The two right-hand sides of `modBoundsR2_2` -/

/-- The `(a, b)` right-hand side of `ModM.modBoundsR2_2_statement`. -/
def abRHS (N : EINorms) (al : ℝ) : ℝ :=
  (eiC.CAB0 + eiC.CAB0_dlead + eiC.MAB * al) * N.A + eiC.QAB * Qs N + eiC.PHIAB * Fn eiC al + ModM.modC.stripABR2

/-- The `β` right-hand side of `ModM.modBoundsR2_2_statement`. -/
def betaRHS (N : EINorms) (al : ℝ) : ℝ :=
  (eiC.BETA0 + eiC.BETA0_dlead + eiC.BETA1 * al) * N.A + eiC.QB * Qs N + eiC.BETAF * Fn eiC al + ModM.modC.stripBR2

theorem alpha1_eq : alpha1 = 3 / 20000 := rfl

/-- `abRHS ≤ ā` on the ellipse. -/
theorem abRHS_le {N : EINorms} {al : ℝ} (hA : 0 ≤ N.A) (hW : 0 ≤ N.W1) (hB : 0 ≤ N.B)
    (hI : N.W1 ^ 2 ≤ N.A * N.B + 0.5804000000000001 * N.A ^ 2)
    (hE : N.A ^ 2 + 1 / 100000 * N.B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) (hal : |al| ≤ alpha1) :
    abRHS N |al| ≤ SA.abar := by
  rw [alpha1_eq] at hal
  have e : abRHS N |al| = (3.7082570984670693 + 3.755800455235845e-9 + 622.3776876536726 * |al|) * N.A
        + 51.33973980536242 * (N.A + N.W1 + N.B) ^ 2
        + 3.840305712393176 * (7.932501281596601e-7 * |al| + 2.7693212788311077e-6 * |al| ^ 2
          + 12.104385241866114 * |al| ^ 3)
        + 4.2271317801911515446e-10 := rfl
  rw [e]
  exact ab_sharp_num hA hW hB (abs_nonneg _) hal hI hE

/-- `betaRHS ≤ β̄` on the ellipse. -/
theorem betaRHS_le {N : EINorms} {al : ℝ} (hA : 0 ≤ N.A) (hW : 0 ≤ N.W1) (hB : 0 ≤ N.B)
    (hI : N.W1 ^ 2 ≤ N.A * N.B + 0.5804000000000001 * N.A ^ 2)
    (hE : N.A ^ 2 + 1 / 100000 * N.B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2) (hal : |al| ≤ alpha1) :
    betaRHS N |al| ≤ SA.betabar := by
  rw [alpha1_eq] at hal
  have e : betaRHS N |al| = (0.0024397688740427663 + 7.100283929173144e-10 + 66.52383270616748 * |al|) * N.A
        + 5.526373957889095 * (N.A + N.W1 + N.B) ^ 2
        + 0.6565275306344319 * (7.932501281596601e-7 * |al| + 2.7693212788311077e-6 * |al| ^ 2
          + 12.104385241866114 * |al| ^ 3)
        + 7.7866336896566245e-11 := rfl
  rw [e]
  exact beta_sharp_num hA hW hB (abs_nonneg _) hal hI hE

/-! ### One state -/

section state

variable {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {w : ℝ → ℝ}

/-- **The ellipse data of a state with `Λ ≤ peak²`.** -/
theorem ell_of_Lam (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
    (hL : Lam S w ≤ SA.peak ^ 2) :
    0 ≤ (normsOf S w).A ∧ 0 ≤ (normsOf S w).W1 ∧ 0 ≤ (normsOf S w).B ∧
      (normsOf S w).W1 ^ 2 ≤ (normsOf S w).A * (normsOf S w).B + 0.5804000000000001 * (normsOf S w).A ^ 2 ∧
      (normsOf S w).A ^ 2 + 1 / 100000 * (normsOf S w).B ^ 2 ≤ (5.3085e-8 : ℝ) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := htip
  have hσ : S.sigmaTip ≤ 32 := by linarith
  obtain ⟨hE1, -⟩ := rb_ellipses hσ hL
  set N := normsOf S w with hNdef
  have hA0 : 0 ≤ N.A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ N.W1 := Real.sqrt_nonneg _
  have hB0 : 0 ≤ N.B := Real.sqrt_nonneg _
  obtain ⟨hW, -⟩ := EI.interp_statement_proof S D Bk eiC w hN hr hlo hhi
  have hc1 : eiC.c1 = 0.5804000000000001 := rfl
  have hWI : N.W1 ^ 2 ≤ N.A * N.B + 0.5804000000000001 * N.A ^ 2 := by
    have hq : 0 ≤ N.A * (N.B + eiC.c1 * N.A) := by rw [hc1]; positivity
    have := pow_le_pow_left₀ hW0 hW 2
    rw [Real.sq_sqrt hq, hc1] at this
    linarith
  exact ⟨hA0, hW0, hB0, hWI, hE1⟩

/-- **Sharp modulation sups at one state**: the `modBoundsR2_2` conclusion, `Λ ≤ peak²` and `|α| ≤ α₁` give
`|β| ≤ β̄` and `|a|, |b| ≤ ā` (through `√(a² + b²)`). -/
theorem modSharp_of_R2 (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
    (hL : Lam S w ≤ SA.peak ^ 2) {al a b β : ℝ} (hal : |al| ≤ alpha1)
    (hR2 : |β| ≤ betaRHS (normsOf S w) |al| ∧ Real.sqrt (a ^ 2 + b ^ 2) ≤ abRHS (normsOf S w) |al|) :
    |β| ≤ SA.betabar ∧ |a| ≤ SA.abar ∧ |b| ≤ SA.abar := by
  obtain ⟨hA, hW, hB, hI, hE⟩ := ell_of_Lam hN htip hr hL
  have hab := hR2.2.trans (abRHS_le hA hW hB hI hE hal)
  refine ⟨hR2.1.trans (betaRHS_le hA hW hB hI hE hal), ?_, ?_⟩
  · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg b])).trans hab
  · exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg a])).trans hab

/-- **The `.b1c` IR row at the peak**: `|w|, |w′| ≤ 9·10⁻⁴` on `[10.25, 16.25]`. -/
theorem b1c_ir_of_Lam (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
    (hL : Lam S w ≤ SA.peak ^ 2) : ∀ x ∈ Icc (10.25 : ℝ) 16.25, |w x| ≤ 9e-4 ∧ |wD1 w x| ≤ 9e-4 := by
  intro x hx
  have hsup := EI.derivedSups_statement_proof S D Bk eiC w hN hr htip.1 htip.2
  obtain ⟨hA0, hW0, hB0, hWI, hE1⟩ := ell_of_Lam hN htip hr hL
  set N := normsOf S w with hNdef
  have hPHX : eiC.PHX = 1.0830000000000002 := rfl
  have hK12 : eiC.K12 = 992.4000000000001 := rfl
  have hKR := Glue.tipNum_KR16_le
  have hKR0 := Glue.tipNum_KR16_nonneg
  have s0 : ∀ K : ℝ, 0 ≤ K → K ≤ 30300 → sset0 eiC N K ≤ 9e-4 := fun K h0 h1 => by
    unfold sset0; rw [hPHX]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sset0_num09 hA0 hW0 h0 h1 hWI hE1⟩
  have s1 : ∀ K : ℝ, 0 ≤ K → K ≤ 30300 → sset1 eiC N K ≤ 9e-4 := fun K h0 h1 => by
    unfold sset1; rw [hPHX]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, sset1_num09 hA0 hW0 hB0 h0 h1 hWI hE1⟩
  have n0 : max (sset0 eiC N eiC.K12) (sset0 eiC N KR16) ≤ 9e-4 :=
    max_le (s0 _ (by rw [hK12]; norm_num) (by rw [hK12]; norm_num)) (s0 _ hKR0 hKR)
  have n1 : max (sset1 eiC N eiC.K12) (sset1 eiC N KR16) ≤ 9e-4 :=
    max_le (s1 _ (by rw [hK12]; norm_num) (by rw [hK12]; norm_num)) (s1 _ hKR0 hKR)
  have hI : x ∈ Icc xIR0 xIR1 := ⟨by unfold xIR0; linarith [hx.1], by unfold xIR1; linarith [hx.2]⟩
  refine ⟨(hsup.S0r x hI).trans n0, ?_⟩
  rw [E02S.wD1_eq_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  exact (hsup.S1r x hI).trans n1

end state

/-! ### `BSData`, pointwise in `τ` (representative form) -/

section rep

variable {S : Shrinker} {D : SlowData} {Bk : Finset ℝ} {B : BSData} {τ : ℝ} {w : ℝ → ℝ}

/-- `Λ` of a representative is the `Λ` of the data. -/
theorem lam_rep (htip : U1.SigmaTipBox S) (hw : EqOn w (B.w D τ) (Icc (-XS) XS)) :
    Lam S w = LamOf S D (B.alpha τ) (B.uAt τ) :=
  Glue.Lam_congr_XS htip.1 htip.2 hw

/-- **Sharp modulation sups at `τ`**, representative form (any `τ`, in particular `τ = τ₁`). -/
theorem modSharp_rep (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
    (hw : EqOn w (B.w D τ) (Icc (-XS) XS)) (hpk : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2)
    (hal : |B.alpha τ| ≤ alpha1) {β : ℝ}
    (hR2 : |β| ≤ betaRHS (normsOf S w) |B.alpha τ| ∧
      Real.sqrt (B.a τ ^ 2 + B.b τ ^ 2) ≤ abRHS (normsOf S w) |B.alpha τ|) :
    |β| ≤ SA.betabar ∧ |B.a τ| ≤ SA.abar ∧ |B.b τ| ≤ SA.abar :=
  modSharp_of_R2 hN htip hr ((lam_rep htip hw).trans_le hpk) hal hR2

/-- **The `.b1c` IR row of `qB1c` at `τ`, normalised, at ratio `0.9`** (representative form). -/
theorem b1c_ir_rep (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) (hr : EIReg D Bk w)
    (hw : EqOn w (B.w D τ) (Icc (-XS) XS)) (hpk : LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2) :
    ∀ x ∈ Icc (10.25 : ℝ) 16.25, max |B.w D τ x| |wD1 (B.w D τ) x| / 1e-3 ≤ 0.9 := by
  intro x hx
  have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  obtain ⟨h0, h1⟩ := b1c_ir_of_Lam hN htip hr ((lam_rep htip hw).trans_le hpk) x hx
  rw [← hw hxs, ← ModM.wD1_congr_XS hw hxs]
  rw [div_le_iff₀ (by norm_num)]
  exact (max_le h0 h1).trans (by norm_num)

/-- **The window forms of `ā`** (`SAHypT.ab`, `LemmaU.modAB_input`), from the pointwise representative data. -/
theorem ab_window (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) {σ : ℝ}
    (h : ∀ τ ∈ Icc B.τ₁ σ, ∃ (Bk : Finset ℝ) (w : ℝ → ℝ) (β : ℝ), EIReg D Bk w ∧
      EqOn w (B.w D τ) (Icc (-XS) XS) ∧ LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2 ∧
      |B.alpha τ| ≤ alpha1 ∧ |β| ≤ betaRHS (normsOf S w) |B.alpha τ| ∧
      Real.sqrt (B.a τ ^ 2 + B.b τ ^ 2) ≤ abRHS (normsOf S w) |B.alpha τ|) :
    ∀ τ ∈ Icc B.τ₁ σ, |B.a τ| ≤ SA.abar ∧ |B.b τ| ≤ SA.abar := by
  intro τ hτ
  obtain ⟨Bk, w, β, hr, hw, hpk, hal, hβ, hab⟩ := h τ hτ
  exact (modSharp_rep hN htip hr hw hpk hal ⟨hβ, hab⟩).2

theorem modAB_input_of_rep (hN : NumEIW S eiC) (htip : U1.SigmaTipBox S) {σ : ℝ}
    (h : ∀ τ ∈ Icc B.τ₁ σ, ∃ (Bk : Finset ℝ) (w : ℝ → ℝ) (β : ℝ), EIReg D Bk w ∧
      EqOn w (B.w D τ) (Icc (-XS) XS) ∧ LamOf S D (B.alpha τ) (B.uAt τ) ≤ SA.peak ^ 2 ∧
      |B.alpha τ| ≤ alpha1 ∧ |β| ≤ betaRHS (normsOf S w) |B.alpha τ| ∧
      Real.sqrt (B.a τ ^ 2 + B.b τ ^ 2) ≤ abRHS (normsOf S w) |B.alpha τ|) :
    LemmaU.modAB_input B σ :=
  ab_window hN htip h

end rep

/-! ### The modulation-law glue `α′ = λ̃α + β` -/

/-- **At interior points the derivative is the law**: `|f′ − λ̃f| = |β| ≤ b̄`. -/
theorem deriv_law {f β : ℝ → ℝ} {lt a σ bb : ℝ}
    (hd : ∀ τ ∈ Ioo a σ, HasDerivWithinAt f (lt * f τ + β τ) (Ici a) τ)
    (hβ : ∀ τ ∈ Ioo a σ, |β τ| ≤ bb) : ∀ τ ∈ Ioo a σ, |deriv f τ - lt * f τ| ≤ bb := by
  intro τ hτ
  have h := (hd τ hτ).hasDerivAt (Ici_mem_nhds hτ.1)
  rw [h.deriv, add_sub_cancel_left]
  exact hβ τ hτ

/-- **`|λ̃ + p/4| ≤ D_L`** from `λ̃ = −LAMTabs` (`NumSpectral.lamt`). -/
theorem lamt_DL {D : SlowData} (h : D.lamt = -E02S.e02C.LAMTabs) : |D.lamt + pExp / 4| ≤ SA.DL := by
  rw [h, E02S.LAMTabs_eq_exact, abs_le]
  constructor <;> norm_num [pExp, SA.DL]

/-- **The `∃ lt` clause of `SAHypT.alpha_mod`** from the law with `|β| ≤ β̄` (`lt = λ̃`). -/
theorem alphaMod_of_law {D : SlowData} {B : BSData} {σ : ℝ} {β : ℝ → ℝ}
    (hlamt : D.lamt = -E02S.e02C.LAMTabs)
    (hd : ∀ τ ∈ Ioo B.τ₁ σ, HasDerivWithinAt B.alpha (D.lamt * B.alpha τ + β τ) (Ici B.τ₁) τ)
    (hβ : ∀ τ ∈ Ioo B.τ₁ σ, |β τ| ≤ SA.betabar) :
    ∃ lt : ℝ, |lt + pExp / 4| ≤ SA.DL ∧ ∀ τ ∈ Ioo B.τ₁ σ, |deriv B.alpha τ - lt * B.alpha τ| ≤ SA.betabar :=
  ⟨D.lamt, lamt_DL hlamt, deriv_law hd hβ⟩

/-- **`LemmaU.alphaMod_input`** from smoothness, `|α| ≤ α₁` and the law. -/
theorem alphaMod_input_of_law {D : SlowData} {B : BSData} {σ : ℝ} {β : ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ B.alpha (Icc B.τ₁ σ)) (hle : ∀ τ ∈ Icc B.τ₁ σ, |B.alpha τ| ≤ alpha1)
    (hlamt : D.lamt = -E02S.e02C.LAMTabs)
    (hd : ∀ τ ∈ Ioo B.τ₁ σ, HasDerivWithinAt B.alpha (D.lamt * B.alpha τ + β τ) (Ici B.τ₁) τ)
    (hβ : ∀ τ ∈ Ioo B.τ₁ σ, |β τ| ≤ SA.betabar) : LemmaU.alphaMod_input B σ :=
  ⟨hs, hle, alphaMod_of_law hlamt hd hβ⟩

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.modSharp_of_R2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modSharp_of_R2

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.b1c_ir_of_Lam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b1c_ir_of_Lam

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.b1c_ir_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b1c_ir_rep

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.modAB_input_of_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms modAB_input_of_rep

/-- info: 'CWFlow.Hairclip.Glue.ModSharp.alphaMod_input_of_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alphaMod_input_of_law

end CWFlow.Hairclip.Glue.ModSharp
