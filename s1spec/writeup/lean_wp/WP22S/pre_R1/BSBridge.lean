import CWFlow.Hairclip.Cells.Statement
import CWFlow.Hairclip.EIS.Defs

/-!
# WP-22-S, bridge: the cell barriers as the B1 members of `BS` and as WP-10's `first_touch`

`BSMembers.lean` leaves the B1 barriers abstract (`BSConsts.alphaBar`, `BSConsts.Lbar`, `BSConsts.twoC`). Here they
are instantiated by a cell table (`bsConsts`), the verifier's state of a remainder `w` is identified
(`stateOf`, `lyap_stateOf`: `Lyap(x) = Λ`), and the field `first_touch` of WP-10's `BootstrapHyp` is reduced to
`cells_B1_statement` plus the trajectory obligation `TrajObligation` ("the members other than B1(a,b) on `[τ₁, σ]`
give the trajectory hypotheses on `[τ₁, σ]`": U-1, E_I, E0/E2, flux, modulation; WP-19/20/21/24/28).

`bootstrap_v44.tex:46, 100–102`: B1(a,b) are re-derived on `[τ₁, σ]` by first touch "from the other members only".
-/

open Set Real MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Cells

open CWFlow.Hairclip.Step3

/-- The verifier's state of the norms `(A, W₁, B, W₃, D₄, V₀, …, V₄)`: the six independent variables. -/
def stateOf (N : EIS.EINorms) : VState := ⟨N.A, N.B, N.D4, N.V0, N.V2, N.V4⟩

theorem stateOf_nonneg (S : Shrinker) (w : ℝ → ℝ) : (stateOf (EIS.normsOf S w)).Nonneg :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    Real.sqrt_nonneg _⟩

/-- **`Lyap(x(w)) = Λ(w)`**: the verifier's `Lyap = A² + εB² + μ(V₀² + ε_I V₂²)` of the true norms is WP-8's `Λ`. -/
theorem lyap_stateOf (S : Shrinker) (hσ : S.sigmaTip ≤ 32) (w : ℝ → ℝ) :
    lyap (stateOf (EIS.normsOf S w)) = Lam S w := by
  simp only [lyap, stateOf, EIS.normsOf, Lam, energyE, energyEI, epsQ, muQ, epsIQ, epsE, muL, epsI]
  unfold shapeRhoSq
  rw [Real.sq_sqrt (normRhoSq_nonneg S hσ _), Real.sq_sqrt (normRhoSq_nonneg S hσ _),
    Real.sq_sqrt (VSq_nonneg w 0), Real.sq_sqrt (VSq_nonneg w 2)]
  push_cast
  ring

/-- The `BSConsts` with the B1 barriers of a cell table (march starts at `τ₁`); the other constants from `K`. -/
def bsConsts (T : Table) (τ₁ : ℝ) (K : BSConsts) : BSConsts :=
  { K with alphaBar := T.abar τ₁, Lbar := T.Lbar τ₁, twoC := (T.twoC : ℝ) }

/-- The comparison trajectory of the bootstrap data: `Λ(τ)`, `α(τ)`, the norms of `w(τ)`, and a flux remainder `φ`. -/
def trajOf (S : Shrinker) (D : SlowData) (B : BSData) (φ : ℝ → ℝ) : Traj where
  Λ := fun τ => LamOf S D (B.alpha τ) (B.uAt τ)
  al := B.alpha
  x := fun τ => stateOf (EIS.normsOf S (B.w D τ))
  φ := φ

/-- All members of `BS` except B1(a,b) at `τ` (WP-10's `Others`). -/
def MemOthers (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts) (τ : ℝ) : Prop :=
  MemReg S γ θ₀ B τ ∧ MemScalar S D γ B K τ ∧ MemLate B K τ

/-- **The trajectory obligation** (for WP-19/20/21/24/28): whenever the members other than B1(a,b) hold on
`[τ₁, σ]`, `σ < τ_mod`, the trajectory hypotheses of the table hold on `[τ₁, σ]` for some flux remainder `φ`, slack
`s`, and window constants `C′, S′`. -/
def TrajObligation (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) (T : Table) (totS : Rhs) : Prop :=
  ∀ σ : ℝ, (σ : WithTop ℝ) < τmod → (∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) →
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), TrajHyp T totS B.τ₁ σ s Cp Sp (trajOf S D B φ)

/-- **First touch for the bootstrap** (WP-10's `BootstrapHyp.first_touch`, Step3 form): cells ⇒ B1, the table
check, the certificates and the trajectory obligation give B1(a,b) on `[τ₁, σ]` whenever the other members hold
there. -/
theorem firstTouch_of_cells {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τmod : WithTop ℝ} {T : Table} {totS : Rhs} (hB1 : cells_B1_statement T) (hT : T.tableCheck = true)
    (hC : CellsCert totS T) (hJ : JointScaling totS) (hO : TrajObligation S D γ θ₀ B K τmod T totS)
    (σ : ℝ) (hσ : (σ : WithTop ℝ) < τmod)
    (hoth : ∀ τ ∈ Icc B.τ₁ σ, MemOthers S D γ θ₀ B (bsConsts T B.τ₁ K) τ) :
    ∀ τ ∈ Icc B.τ₁ σ, MemNoGap S D B (bsConsts T B.τ₁ K) τ := by
  obtain ⟨φ, s, Cp, Sp, h⟩ := hO σ hσ hoth
  intro τ hτ
  obtain ⟨ha, hb⟩ := hB1 hT totS hC hJ B.τ₁ σ s Cp Sp _ h τ hτ
  exact ⟨ha, B1b_twoC h.Cp_le hb⟩

/-- info: 'CWFlow.Hairclip.Cells.firstTouch_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms firstTouch_of_cells

/-- info: 'CWFlow.Hairclip.Cells.lyap_stateOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lyap_stateOf

end CWFlow.Hairclip.Cells
