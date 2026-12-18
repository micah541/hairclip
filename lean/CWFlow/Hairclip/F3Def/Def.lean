import CWFlow.Hairclip.F3Def.Bump
import CWFlow.Hairclip.ModM.NlPairF3
import CWFlow.Hairclip.ModM.NlPairBD
import CWFlow.Hairclip.EI.SupsCut
import CWFlow.Hairclip.U1.Defs

/-!
# F3DEF unit 3: the concrete third constraint function `f₃` and `F3Reg` from its definition

Records: `writeup/lean_wp/TAKEOVER/F3DEF/` (REPORT.md: fidelity, premise ledger). Route F-a of
`TAKEOVER/SCOPE_CERTA/SCOPE.md` §2.

**The object** (`step3_proof_v32.tex:124`; verifier `step3nl_v4c/agent_mod/lemma/lyap_copy.py:87–99, 201–203`,
`agent_mod/ibp/ibp_boxes.py:1–75`, inputs `step3/gen_hs3.py:19–23`):
`f₃ = χF − aη₁ − bη₃` on `x ≥ 0`, taken as the even extension, where
* `x = X = σ − σ_tip` (the verifier's `Xv = sig − st`), `χ = S.chi = S₇((32 − σ)/3)` (the verifier's `dSm`);
* `F = e^φ w*` is the verifier's CAPD solution (jets `ws_j`); it has **no Lean definition**: it enters only
  through the premise that it is `C⁴` on an open interval around `[0, 32 − σ_tip]` (`IsF3Def`);
* `c = (8 − σ_tip)/T₀`, `T₀ = gen_hs3.T0 = 8.0 − ST_MID` (an exact double, `= 2884857583980813/2⁴⁸`),
  `L = c·LB`, `LB = 4`, `η₁ = LB s ζ`, `η₃ = LB³ s³ ζ/6`, `ζ = (1 − s²)⁴`, `s = x/L` (`F3Def/Bump.lean`);
* `a = c·F′(0)`, `b = c³F‴(0) + c·F′(0)·24/LB²`: `lyap_copy.py:203` (`a_ = cc·ws1`,
  `b_ = cc³(ws3 + ws1) + cc·ws1·24/LB²`) with `ws1 = F′(0)`, `ws3 + ws1 = F‴(0)` at `X = 0` (exact, since
  `φ = (1 + X²)^{2/3}/4` is even with `φ″(0) = 1/3`; sympy, `F3DEF/LOG.md`). They cancel `f₃′(0)`, `f₃‴(0)`
  exactly (`f3Half_d1`, `f3Half_d3`).

**Result.** `f3Reg_of_def`: under the tip box and `IsF3Def S D.f3`, `F3Reg D (BfOf S)` with
`BfOf S = {0, ±L, ±x_{χ0}, ±x_{χ1}}`; `f3_cont_of_def`: `Continuous D.f3`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.F3Def

open CWFlow.Hairclip Step3 ModM ModM.BDf

/-- `T₀ = gen_hs3.T0 = 8.0 − ST_MID`, the exact double `10.249073…` (`gen_hs3.py:22`). -/
def T0 : ℝ := 2884857583980813 / 281474976710656

/-- `c = (8 − σ_tip)/T₀` (`gen_hs3.py:22`, `lyap_copy.py:133, 202`). -/
def cF (S : Shrinker) : ℝ := (8 - S.sigmaTip) / T0

/-- `L = c·LB`, `LB = 4`: the bump support in `x`. -/
def LF (S : Shrinker) : ℝ := cF S * 4

/-- `a = c·F′(0)` (`lyap_copy.py:203`: `a_ = cc·ws1`). -/
def aOf (S : Shrinker) (F : ℝ → ℝ) : ℝ := cF S * deriv F 0

/-- `b = c³F‴(0) + c·F′(0)·24/LB²` (`lyap_copy.py:203`: `b_ = cc³(ws3 + ws1) + cc·ws1·24/LB²`). -/
def bOf (S : Shrinker) (F : ℝ → ℝ) : ℝ := cF S ^ 3 * iteratedDeriv 3 F 0 + cF S * deriv F 0 * 24 / 4 ^ 2

/-- `χF − aη₁ − bη₃` (used on `x ≥ 0`). -/
def f3Half (S : Shrinker) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  S.chi x * F x - aOf S F * eta1 (LF S) x - bOf S F * eta3 (LF S) x

/-- **`f₃`**: the even extension of `χF − aη₁ − bη₃`. -/
def f3Of (S : Shrinker) (F : ℝ → ℝ) (x : ℝ) : ℝ := f3Half S F |x|

/-- The break set: `0`, the bump ends `±L`, the ends `±x_{χ0}, ±x_{χ1}` of the `χ` ramp. -/
def BfOf (S : Shrinker) : Finset ℝ := {0, LF S, -LF S, S.xChi0, -S.xChi0, S.xChi1, -S.xChi1}

/-- **Definitional premise**: there exists `F`, `C⁴` on an open interval around `[0, 32 − σ_tip]`, with `f3 = f3Of S F`.
`F` is not otherwise constrained in Lean; that the actual profile (the CAPD adjoint solution, a linear ODE with smooth
coefficients) is `C⁴` there is a hand step. -/
def IsF3Def (S : Shrinker) (f3 : ℝ → ℝ) : Prop :=
  ∃ (F : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiffOn ℝ 4 F (Ioo (-ε) (S.xChi1 + ε)) ∧ f3 = f3Of S F

/-! ### Numbers from the tip box -/

section tip

set_option linter.unusedSectionVars false

variable {S : Shrinker} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
include hlo hhi

theorem cF_pos : 0 < cF S := by
  unfold cF T0; apply div_pos <;> norm_num; linarith

theorem LF_pos : 0 < LF S := by
  unfold LF; have := cF_pos hlo hhi; positivity

theorem LF_lt_xChi0 : LF S < S.xChi0 := by
  unfold LF cF Shrinker.xChi0
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num [T0])]
  norm_num [T0]; nlinarith

theorem LF_lt_xChi1 : LF S < S.xChi1 := by
  have := LF_lt_xChi0 hlo hhi; unfold Shrinker.xChi0 at this; unfold Shrinker.xChi1; linarith

theorem xChi0_lt_xChi1 : S.xChi0 < S.xChi1 := by unfold Shrinker.xChi0 Shrinker.xChi1; linarith

theorem xChi1_pos : 0 < S.xChi1 := by unfold Shrinker.xChi1; linarith

end tip

/-! ### Regularity of the half function -/

section half

variable {S : Shrinker} {F : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hF : ContDiffOn ℝ 4 F (Ioo (-ε) (S.xChi1 + ε)))
include hε hF

theorem contDiffAt_chiF {y : ℝ} (hy : -ε < y) {k : ℕ} (hk : k ≤ 4) (hχ : ContDiffAt ℝ k S.chi y) :
    ContDiffAt ℝ k (fun x => S.chi x * F x) y := by
  rcases lt_or_ge y (S.xChi1 + ε) with h | h
  · exact hχ.mul ((hF.contDiffAt (isOpen_Ioo.mem_nhds ⟨hy, h⟩)).of_le (by exact_mod_cast hk))
  · have hy1 : S.xChi1 < y := by linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy1] with z hz
    rw [S.chi_of_ge (le_of_lt hz), zero_mul]

theorem contDiffAt3_f3Half {y : ℝ} (hy : -ε < y) : ContDiffAt ℝ 3 (f3Half S F) y := by
  show ContDiffAt ℝ 3 (fun x => S.chi x * F x - aOf S F * eta1 (LF S) x - bOf S F * eta3 (LF S) x) y
  exact ((contDiffAt_chiF hε hF hy (by norm_num) (EI.contDiff_chi S).contDiffAt).sub
    (contDiffAt_const.mul contDiff_eta1.contDiffAt)).sub (contDiffAt_const.mul contDiff_eta3.contDiffAt)

theorem contDiffAt4_f3Half (hL : 0 < LF S) {y : ℝ} (hy : -ε < y) (h1 : y ≠ LF S) (h2 : y ≠ -LF S)
    (h3 : y ≠ S.xChi0) (h4 : y ≠ S.xChi1) : ContDiffAt ℝ 4 (f3Half S F) y := by
  show ContDiffAt ℝ 4 (fun x => S.chi x * F x - aOf S F * eta1 (LF S) x - bOf S F * eta3 (LF S) x) y
  exact ((contDiffAt_chiF hε hF hy le_rfl (EI.contDiffAt_chi S h3 h4 4)).sub
    (contDiffAt_const.mul (contDiffAt_eta1 hL h1 h2 4))).sub
    (contDiffAt_const.mul (contDiffAt_eta3 hL h1 h2 4))

omit hε hF in
theorem f3Half_of_gt (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {y : ℝ} (hy : S.xChi1 < y) :
    f3Half S F y = 0 := by
  have hL := LF_pos hlo hhi
  have hy' : LF S < |y| := by
    rw [abs_of_pos (by linarith [xChi1_pos hlo hhi])]; linarith [LF_lt_xChi1 hlo hhi]
  simp [f3Half, S.chi_of_ge (le_of_lt hy), eta1_of_gt hL hy', eta3_of_gt hL hy']

/-- The jets of `f3Half` at `0`, `k ≤ 3`: `χ = 1` near `0`. -/
theorem f3Half_jet (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k (f3Half S F) 0 = iteratedDeriv k F 0 - aOf S F * iteratedDeriv k (eta1 (LF S)) 0
      - bOf S F * iteratedDeriv k (eta3 (LF S)) 0 := by
  have hX0 := LF_lt_xChi0 hlo hhi
  have hL := LF_pos hlo hhi
  have hev : f3Half S F =ᶠ[𝓝 0] fun x => F x - aOf S F * eta1 (LF S) x - bOf S F * eta3 (LF S) x := by
    filter_upwards [Iio_mem_nhds hL] with y hy
    have hy' : y ≤ S.xChi0 := by linarith [show y < LF S from hy]
    simp only [f3Half]
    rw [S.chi_of_le hy', one_mul]
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (S.xChi1 + ε) := ⟨by linarith, by linarith [xChi1_pos hlo hhi]⟩
  have hFk : ContDiffAt ℝ k F 0 :=
    (hF.contDiffAt (isOpen_Ioo.mem_nhds h0)).of_le (by exact_mod_cast (hk.trans (by norm_num)))
  have he1 : ContDiffAt ℝ k (fun x => aOf S F * eta1 (LF S) x) 0 :=
    contDiffAt_const.mul (contDiff_eta1.contDiffAt.of_le (by exact_mod_cast hk))
  have he3 : ContDiffAt ℝ k (fun x => bOf S F * eta3 (LF S) x) 0 :=
    contDiffAt_const.mul (contDiff_eta3.contDiffAt.of_le (by exact_mod_cast hk))
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_fun_sub (hFk.sub he1) he3, iteratedDeriv_fun_sub hFk he1,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

theorem f3Half_d1 (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) :
    iteratedDeriv 1 (f3Half S F) 0 = 0 := by
  have hL := LF_pos hlo hhi
  have hc := cF_pos hlo hhi
  rw [f3Half_jet hε hF hlo hhi (by norm_num), eta1_d1 hL, eta3_d1 hL, iteratedDeriv_one]
  unfold aOf LF
  field_simp
  ring

theorem f3Half_d3 (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) :
    iteratedDeriv 3 (f3Half S F) 0 = 0 := by
  have hL := LF_pos hlo hhi
  have hc := cF_pos hlo hhi
  rw [f3Half_jet hε hF hlo hhi le_rfl, eta1_d3 hL, eta3_d3 hL]
  unfold aOf bOf LF
  field_simp
  ring

end half

/-! ### `F3Reg` -/

theorem f3Of_eventuallyEq_pos {S : Shrinker} {F : ℝ → ℝ} {x : ℝ} (hx : 0 < x) : f3Of S F =ᶠ[𝓝 x] f3Half S F := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [f3Of, abs_of_pos (show 0 < y from hy)]

theorem f3Of_eventuallyEq_neg {S : Shrinker} {F : ℝ → ℝ} {x : ℝ} (hx : x < 0) : f3Of S F =ᶠ[𝓝 x] fun y => f3Half S F (-y) := by
  filter_upwards [Iio_mem_nhds hx] with y hy
  simp [f3Of, abs_of_neg (show y < 0 from hy)]

theorem mem_BfOf_iff {S : Shrinker} {x : ℝ} :
    x ∉ BfOf S ↔ x ≠ 0 ∧ x ≠ LF S ∧ x ≠ -LF S ∧ x ≠ S.xChi0 ∧ x ≠ -S.xChi0 ∧ x ≠ S.xChi1 ∧ x ≠ -S.xChi1 := by
  simp [BfOf]


section reg

variable {S : Shrinker} {F : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hF : ContDiffOn ℝ 4 F (Ioo (-ε) (S.xChi1 + ε)))
  (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
include hε hF hlo hhi

theorem contDiffAt3_f3Of (x : ℝ) : ContDiffAt ℝ 3 (f3Of S F) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · refine (((contDiffAt3_f3Half hε hF (y := -x) (by linarith)).comp x
      (contDiff_neg.contDiffAt))).congr_of_eventuallyEq ?_
    exact f3Of_eventuallyEq_neg h
  · subst h
    have hg : ContDiffOn ℝ (3 : ℕ) (f3Half S F) (Ioo (-ε) ε) := fun y hy =>
      (contDiffAt3_f3Half hε hF hy.1).contDiffWithinAt
    have hv : ∀ k ≤ 3, (Even k ↔ true = false) → iteratedDeriv k (f3Half S F) 0 = 0 := by
      intro k hk hpar
      interval_cases k
      · simp at hpar
      · exact f3Half_d1 hε hF hlo hhi
      · simp at hpar
      · exact f3Half_d3 hε hF hlo hhi
    have he := contDiffOn_ext 3 true (f3Half S F) hg hv
    rw [ext_true_eq] at he
    exact he.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩)
  · exact (contDiffAt3_f3Half hε hF (y := x) (by linarith)).congr_of_eventuallyEq
      (f3Of_eventuallyEq_pos h)

theorem contDiffAt4_f3Of {x : ℝ} (hx : x ∉ BfOf S) : ContDiffAt ℝ 4 (f3Of S F) x := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := (mem_BfOf_iff).1 hx
  have hL := LF_pos hlo hhi
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ((contDiffAt4_f3Half hε hF hL (y := -x) (by linarith) (by intro e; apply h2; linarith)
      (by intro e; apply h1; linarith) (by intro e; apply h4; linarith) (by intro e; apply h6; linarith)).comp x
      (contDiff_neg.contDiffAt)).congr_of_eventuallyEq ?_
    exact f3Of_eventuallyEq_neg h
  · exact (contDiffAt4_f3Half hε hF hL (y := x) (by linarith) h1 h2 h3 h5).congr_of_eventuallyEq
      (f3Of_eventuallyEq_pos h)

theorem f3Of_jet4_bound : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ BfOf S → |iteratedDeriv 4 (f3Of S F) x| ≤ M := by
  have hL := LF_pos hlo hhi
  set O : Set ℝ := Ioo (-ε) (S.xChi1 + ε) with hOdef
  have hO : IsOpen O := isOpen_Ioo
  have hK : Icc 0 S.xChi1 ⊆ O := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have c4 : ((3 : ℕ) : WithTop ℕ∞) + 1 = 4 := by norm_num
  have hχ : BD O 0 S.xChi1 (BfOf S) 4 S.chi := by
    obtain ⟨Z, hZ⟩ := EI.chi_jet_bound S 4
    refine bd_of_reg hO hK 3 (EI.contDiff_chi S).contDiffOn ?_ ⟨Z, fun y _ hy => ?_⟩
    · rw [c4]
      intro y hy
      obtain ⟨-, -, -, h3, -, h5, -⟩ := (mem_BfOf_iff).1 (by simpa using hy.2)
      exact (EI.contDiffAt_chi S h3 h5 4).contDiffWithinAt
    · obtain ⟨-, -, -, h3, -, h5, -⟩ := (mem_BfOf_iff).1 hy
      exact hZ y h3 h5
  have hFb : BD O 0 S.xChi1 (BfOf S) 4 F := bd_of_contDiffOn hO hK 4 (by exact_mod_cast hF)
  have he1 : BD O 0 S.xChi1 (BfOf S) 4 (eta1 (LF S)) := by
    obtain ⟨Z, hZ⟩ := eta1_jet_bound hL 4
    refine bd_of_reg hO hK 3 contDiff_eta1.contDiffOn ?_ ⟨Z, fun y _ hy => ?_⟩
    · rw [c4]
      intro y hy
      obtain ⟨-, h1, h2, -, -, -, -⟩ := (mem_BfOf_iff).1 (by simpa using hy.2)
      exact (contDiffAt_eta1 hL h1 h2 4).contDiffWithinAt
    · obtain ⟨-, h1, h2, -, -, -, -⟩ := (mem_BfOf_iff).1 hy
      exact hZ y h1 h2
  have he3 : BD O 0 S.xChi1 (BfOf S) 4 (eta3 (LF S)) := by
    obtain ⟨Z, hZ⟩ := eta3_jet_bound hL 4
    refine bd_of_reg hO hK 3 contDiff_eta3.contDiffOn ?_ ⟨Z, fun y _ hy => ?_⟩
    · rw [c4]
      intro y hy
      obtain ⟨-, h1, h2, -, -, -, -⟩ := (mem_BfOf_iff).1 (by simpa using hy.2)
      exact (contDiffAt_eta3 hL h1 h2 4).contDiffWithinAt
    · obtain ⟨-, h1, h2, -, -, -, -⟩ := (mem_BfOf_iff).1 hy
      exact hZ y h1 h2
  have hg : BD O 0 S.xChi1 (BfOf S) 4 (f3Half S F) :=
    bd_sub hO hK 4 (bd_sub hO hK 4 (bd_mul hO hK 4 hχ hFb) (bd_const_mul hO hK 4 _ he1))
      (bd_const_mul hO hK 4 _ he3)
  obtain ⟨M, hM⟩ := bd_top hg
  refine ⟨max M 0, fun x hx hxB => ?_⟩
  have h0 : x ≠ 0 := ((mem_BfOf_iff).1 hxB).1
  have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
  rw [(f3Of_eventuallyEq_pos hpos).iteratedDeriv_eq 4]
  rcases le_or_gt x S.xChi1 with h | h
  · exact (hM x ⟨hx.1, h⟩ hxB).trans (le_max_left _ _)
  · rw [Filter.EventuallyEq.iteratedDeriv_eq 4 (g := fun _ => (0 : ℝ)) ?_]
    · simp
    filter_upwards [Ioi_mem_nhds h] with y hy using f3Half_of_gt hlo hhi hy

theorem continuous_f3Of : Continuous (f3Of S F) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (contDiffAt3_f3Of hε hF hlo hhi x).continuousAt

/-- `F3Reg` for the constructed function. -/
theorem f3Reg_f3Of {D : SlowData} (hD : D.f3 = f3Of S F) : F3Reg D (BfOf S) where
  even x _ := by rw [hD]; simp [f3Of, abs_neg]
  c3 := by
    rw [hD]; exact fun x _ => (contDiffAt3_f3Of hε hF hlo hhi x).contDiffWithinAt
  c4 x _ hx := by rw [hD]; exact contDiffAt4_f3Of hε hF hlo hhi hx
  c4b := by rw [hD]; exact f3Of_jet4_bound hε hF hlo hhi

end reg

/-- **`F3Reg` from the definition of `f₃`** (the constructor for `Cert1.hF3R`): tip box and the
definitional premise `IsF3Def S D.f3` ⇒ `F3Reg D (BfOf S)`. -/
theorem f3Reg_of_def {S : Shrinker} {D : SlowData} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : IsF3Def S D.f3) : F3Reg D (BfOf S) := by
  obtain ⟨F, ε, hε, hF, hD⟩ := h
  exact f3Reg_f3Of hε hF hlo hhi hD

/-- The same with the tip box as `U1.SigmaTipBox`. -/
theorem f3Reg_of_def' {S : Shrinker} {D : SlowData} (htip : U1.SigmaTipBox S) (h : IsF3Def S D.f3) :
    F3Reg D (BfOf S) := f3Reg_of_def htip.1 htip.2 h

/-- `Continuous D.f3` (the `SlowData6.f3_cont` content) from the definition of `f₃`. -/
theorem f3_cont_of_def {S : Shrinker} {f3 : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (h : IsF3Def S f3) : Continuous f3 := by
  obtain ⟨F, ε, hε, hF, hD⟩ := h
  rw [hD]; exact continuous_f3Of hε hF hlo hhi

end CWFlow.Hairclip.F3Def
