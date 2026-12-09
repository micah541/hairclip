import CWFlow.Hairclip.Flux3.ShellNum
import CWFlow.Hairclip.Flux2.Consts
import CWFlow.Hairclip.U1P.U1CStatement
import CWFlow.Hairclip.EIS.Hyp
import CWFlow.Hairclip.EIS.Const

/-!
# W1C (TAKEOVER wave 1): one-time hypotheses and statements of flux lemma v2 (a), (b)

Replaces the FALSE generic `Flux2.NumFlux2.k0_le` / `k2_le` (GATES §C: with only `Flux2Standing`, `K₀^OR` is
unbounded under oscillation, and the level-2 bound fails asymptotically). The certificate (`flux2_coef.py`,
`flux2_assemble.py`) uses, besides the boxes of `Flux2Standing`:
* the box (B-e) on `OR`: `|g| = |w′| ≤ S^V_0 = 0.0153`, `|g′| = |w″| ≤ s₁ = S^V_1/54.75 = 0.6/54.75`;
* the pointwise data (`F:lem:data` (a)) `N_l ≤ N̄_l`, `l ≤ 2`.
These are the fields of `FluxPtHyp`, at ONE time and for ONE function `w` (no quantifier over states).

Statements (proofs: units F5, F6 of DESIGN1 §4.3):
* `k0_of_pt_statement`: `FluxShellNum → FluxPtHyp → K0Arith FC → K₀^OR ≤ FC.K0bar` (`F:lem:flux` (a));
* `k2_of_pt_statement`: `FluxShellNum → FluxPtHyp → K2Arith FC →
  |K₂^OR| ≤ (FC.Dpt + (N₄ + FC.a3 N₃)) (FC.Xpt + (FC.x3 N₃ + FC.d110 N̄₂ s₂))` (`F:lem:flux` (b)).
`K0Arith`, `K2Arith` are closed rational arithmetic on `FC` (the certificate's assembly `flux2_assemble.py:65–71`
with the `FluxShellNum` literals); at the ConstsR literals both hold with rooms `1.69e-6` (`K0bar`), `6.4e-6`
(`Dpt`), `3.3e-6` (`Xpt`) [exact rational, `W1C/tools/gen_shellnum.py`].

Deviation from the certificate (safe side): the modulation pair enters componentwise (`|a|, |b| ≤ ā`), so the
`(E_A′, E_B′)` terms carry `2ā·EA1` where the certificate has `ā·EA1` (Euclidean `|(a, b)| ≤ ā`); these terms are
`≈ 2e-69` in `K̄₀`.
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.Flux2

/-- **One-time hypotheses of flux lemma v2 (a), (b)** for the state `(α, a, b, w)` (GATES §C). -/
structure FluxPtHyp (S : Shrinker) (D : SlowData) (B : Finset ℝ) (FC : Flux2Consts) (α a b : ℝ)
    (w : ℝ → ℝ) : Prop where
  /-- (B-a)–(B-d), (B-f) -/
  box : EIBox S α w
  /-- `F2`: the graph-equation modulation parameters -/
  ab : |a| ≤ 1e-6 ∧ |b| ≤ 1e-6
  /-- (B-e) on `OR` (`Be0`, `MemB2.s1` with `y ≥ 54.75`). Only the second half (`|w″| ≤ s₁`) is consumed by (a)
  and (b); the first half (`|w′| ≤ S^V_0`) is kept because the trajectory supplies it (review R_W1BC P-2). -/
  be : ∀ x ∈ Icc xOR0 xOR1, |deriv w x| ≤ 0.0153 ∧ |iteratedDeriv 2 w x| ≤ s1F
  /-- `F:lem:data` (a) -/
  nbar : U1P.NOR w 0 ≤ FC.N0bar ∧ U1P.NOR w 1 ≤ FC.N1bar ∧ U1P.NOR w 2 ≤ FC.N2bar
  /-- the regularity class of the `E_I` lemma (`eiReg_of_U1ConclX` for the U-1 slice) -/
  reg : EIReg D B w

/-- (B-e) on `OR` from the `E_I`-lemma box `BeBox eiC` (`y = x − 2.2490776515 ≥ 54.75` for `x ≥ 57`). -/
theorem be_of_BeBox {w : ℝ → ℝ} (h : BeBox eiC w) :
    ∀ x ∈ Icc xOR0 xOR1, |deriv w x| ≤ 0.0153 ∧ |iteratedDeriv 2 w x| ≤ s1F := by
  intro x hx
  have hx' : x ∈ Icc (34.25 : ℝ) xOR1 := ⟨le_trans (by norm_num [xOR0]) hx.1, hx.2⟩
  obtain ⟨h1, h2⟩ := h x hx'
  have hS0 : eiC.S0V = 0.0153 := rfl
  have hS1 : eiC.S1V = 0.6 := rfl
  rw [hS0] at h1
  rw [hS1] at h2
  refine ⟨h1, ?_⟩
  have hy : (54.75 : ℝ) ≤ yOf x := by
    have := hx.1
    simp only [xOR0] at this
    unfold yOf yShift
    linarith
  have hy0 : (0 : ℝ) < yOf x := by linarith
  rw [abs_mul, abs_of_pos hy0] at h2
  unfold s1F
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 54.75)]
  calc |iteratedDeriv 2 w x| * 54.75 ≤ |iteratedDeriv 2 w x| * yOf x :=
        mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    _ = yOf x * |iteratedDeriv 2 w x| := mul_comm _ _
    _ ≤ 0.6 := h2

/-! ### Closed arithmetic (the certificate's assembly) -/

/-- `κ⁽⁰⁾` from the pair sups with the fixed AM–GM weights `λ₁₀ = λ₂₀ = 3/4`, `λ₂₁ = 1/2` (`flux2_coef.py:247–256`). -/
def kap0F : ℕ → ℝ
  | 0 => FSL.G00 + FSL.G10 / (2 * (3 / 4)) + FSL.G20 / (2 * (3 / 4))
  | 1 => FSL.G10 * (3 / 4) / 2 + FSL.G21 / (2 * (1 / 2))
  | _ => FSL.G20 * (3 / 4) / 2 + FSL.G21 * (1 / 2) / 2

/-- `K̄₀` as a function of `N̄` (`flux2_assemble.py:62–67`; `w̄ = ½`; `2ā` in the `(E_A′, E_B′)` term). -/
def K0form (FC : Flux2Consts) : ℝ :=
  kap0F 0 * FC.N0bar ^ 2 + kap0F 1 * FC.N1bar ^ 2 + kap0F 2 * FC.N2bar ^ 2
    + (FC.N1bar + FSL.kap2 * FC.N0bar) *
        ((FSL.t_d010 + FSL.t_d110 * s1F) * FC.N2bar
          + (FSL.t_d100 + FSL.t_d200 * s1F + FSL.t_d300 * s1F ^ 2) * FC.N1bar
          + FSL.t_A1 * FC.N0bar + FSL.t_A0 * (1 / 2) * FSL.omW)
    + FC.N0bar * (1 / 2) * FSL.omW * (FSL.c0p + 2 * 1e-6 * FSL.t_EA1)

/-- `𝔇_pt = 𝔞₂N̄₂ + 𝔞₁N̄₁ + 𝔞₀N̄₀` (`flux2_assemble.py:69`). -/
def Dform (FC : Flux2Consts) : ℝ := FSL.fa2 * FC.N2bar + FSL.fa1 * FC.N1bar + FSL.fa0 * FC.N0bar

/-- `𝔛_pt`, the pointwise rows of Table `F:tab:X` (`flux2_coef.py:342–349`; `j̄ = 1 + c̄`, `2ā` in the `w` row). -/
def Xform (FC : Flux2Consts) : ℝ :=
  ((1 + FSL.t_c) * 6 * FSL.z2 + c1F * 3 * FSL.z1 + (FSL.t_d010_a + FSL.t_d010_b * s1F + FSL.t_d100)
      + 2 * FSL.t_d200 * s1F + (FSL.t_d110_a + FSL.t_d110_b * s1F) * s1F + 3 * FSL.t_d300 * s1F ^ 2) * FC.N2bar
    + ((1 + FSL.t_c) * 4 * FSL.z3 + c1F * 3 * FSL.z2 + FSL.k2 * 2 * FSL.z1
      + (FSL.t_d100_a + FSL.t_d100_b * s1F) + (FSL.t_d200_a + FSL.t_d200_b * s1F) * s1F
      + (FSL.t_d300_a + FSL.t_d300_b * s1F) * s1F ^ 2 + FSL.t_A1) * FC.N1bar
    + (FSL.X0lin + c1F * FSL.z3 + FSL.k2 * FSL.z2 + FSL.t_B1) * FC.N0bar
    + (FSL.t_B0 + FSL.c0p + 2 * 1e-6 * FSL.t_EA1) * (1 / 2) * FSL.omW

/-- `x₃ = 4z₁j̄ + d₀₁₀ + d₁₁₀s₁` (`flux2_coef.py:350`). -/
def x3form : ℝ := 4 * FSL.z1 * (1 + FSL.t_c) + FSL.t_d010 + FSL.t_d110 * s1F

/-- Closed arithmetic for (a). -/
def K0Arith (FC : Flux2Consts) : Prop :=
  0 ≤ FC.N0bar ∧ 0 ≤ FC.N1bar ∧ 0 ≤ FC.N2bar ∧ K0form FC ≤ FC.K0bar

/-- Closed arithmetic for (b). -/
def K2Arith (FC : Flux2Consts) : Prop :=
  0 ≤ FC.N0bar ∧ 0 ≤ FC.N1bar ∧ 0 ≤ FC.N2bar ∧
    Dform FC ≤ FC.Dpt ∧ Xform FC ≤ FC.Xpt ∧ FSL.fa3 ≤ FC.a3 ∧ x3form ≤ FC.x3 ∧ FSL.t_d110 ≤ FC.d110

/-- Literal facts used by the proofs (no `FC`): `ω_W2 ≤ ω_W²`, `ω_W ≥ 0`, `kU < 1`. -/
theorem fsl_facts : FSL.omW2 ≤ FSL.omW ^ 2 ∧ 0 ≤ FSL.omW ∧ FSL.t_kU < 1 := by
  unfold FSL.omW2 FSL.omW FSL.t_kU
  norm_num

/-! ### The statements -/

/-- **Flux lemma v2 (a), one time** (DESIGN1 F5 `k0_of_pt`). -/
def k0_of_pt_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (FC : Flux2Consts) (α a b : ℝ) (w : ℝ → ℝ),
    FluxShellNum S D B → FluxPtHyp S D B FC α a b w → K0Arith FC →
      K0OR S D α a b w ≤ FC.K0bar

/-- **Flux lemma v2 (b), one time** (DESIGN1 F6 `k2_of_pt`). -/
def k2_of_pt_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B : Finset ℝ) (FC : Flux2Consts) (α a b : ℝ) (w : ℝ → ℝ),
    FluxShellNum S D B → FluxPtHyp S D B FC α a b w → K2Arith FC →
      |K2OR S D α a b w| ≤
        (FC.Dpt + (U1P.NOR w 4 + FC.a3 * U1P.NOR w 3)) *
          (FC.Xpt + (FC.x3 * U1P.NOR w 3 + FC.d110 * FC.N2bar * U1P.s2OR w))

/-- info: 'CWFlow.Hairclip.Flux3.be_of_BeBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms be_of_BeBox
/-- info: 'CWFlow.Hairclip.Flux3.fsl_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fsl_facts

end CWFlow.Hairclip.Flux3
