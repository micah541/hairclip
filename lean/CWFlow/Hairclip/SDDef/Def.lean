import CWFlow.Hairclip.SDDef.Spline
import CWFlow.Hairclip.SDDef.Pieces
import CWFlow.Hairclip.SDDef.Data
import CWFlow.Hairclip.F3Def.EvenExt
import CWFlow.Hairclip.U1P.Misc

/-!
# SDDEF unit Def: the concrete `ψ̂₃`, `ĥ₂` of `c4fun.py` and the `SlowData` constructors

Records: `s1spec/writeup/lean_wp/TAKEOVER/SDDEF/`.

* `psi3C`, `h2C`: the `C⁴` functions `PSI`, `H2` of `step3nl_v4c/agent_int/v3/c4fun.py`: on `x ≥ 0` the spline `spl`
  (`Spline.lean`) of the 20 raw Chebyshev pieces of `psi3fun.py` / `h2fun.py` (`Data.lean`, exact doubles) with the
  degree-9 Hermite corrections and the far-field extension (`Pieces.lean`, `extF`) on `[28, ∞)`; even reflection on
  `x < 0`. `h2` uses `LAM = 2 LAMT` (`h2fun.py:18`).
* `psi3C_contDiff`, `psi3C_even`, `psi3C_piece` (and `h2C_*`): the fields of `Step3.SlowData` and `U1.SlowData5`.
* `slowDataC`, `slowData5C`, `slowData6C`: constructors. `lamt` and `f3` remain parameters (the certificates fix
  them; `f3` is the object of `F3Def`), and `f3_cont` is an argument of `slowData6C`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.SDDef

open CWFlow.Hairclip

/-- The breakpoints of `c4fun.py` (`U1.slowBreaksPos`; the piece endpoints of both JSON files, checked by the
generator). -/
def slowBr (e : ℕ) : ℝ := U1.slowBreaksPos.getD e 0

theorem slowBr_zero : slowBr 0 = 0 := rfl

theorem slowBr_20 : slowBr 20 = 28 := rfl

theorem slowBr_lt : ∀ e < 20, slowBr e < slowBr (e + 1) := by
  intro e he
  interval_cases e <;> norm_num [slowBr, U1.slowBreaksPos]

theorem slowPieces_eq : U1.slowPieces = (List.range 20).map (fun e => Icc (slowBr e) (slowBr (e + 1))) ++ [Ici 28] :=
  rfl

/-! ### Generic: even `C⁴` function from the half-line spline -/

theorem evenC4 {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) (h1 : iteratedDeriv 1 g 0 = 0) (h3 : iteratedDeriv 3 g 0 = 0) :
    ContDiff ℝ 4 (fun x => g |x|) := by
  rw [← F3Def.ext_true_eq, contDiff_iff_contDiffAt]
  intro x
  have hx : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hv : ∀ k ≤ 4, (Even k ↔ true = false) → iteratedDeriv k g 0 = 0 := by
    intro k hk hpar
    interval_cases k
    · exact absurd hpar (by decide)
    · exact h1
    · exact absurd hpar (by decide)
    · exact h3
    · exact absurd hpar (by decide)
  have := F3Def.contDiffOn_ext (r := |x| + 1) 4 true g (by exact_mod_cast hg.contDiffOn) hv
  exact_mod_cast this.contDiffAt (isOpen_Ioo.mem_nhds hx)

section Generic

variable {P : ℕ → ℝ → ℝ} {E : ℝ → ℝ} {aE : ℝ} (hP : ∀ e, ContDiff ℝ ∞ (P e)) (hE : ContDiffOn ℝ ∞ E (Ioi aE))
  (haE : aE < 27)
include hP hE haE

omit hP hE in
theorem slow_aE : aE < slowBr 20 := by rw [slowBr_20]; linarith

theorem slow_contDiff : ContDiff ℝ 4 (fun x => spl 20 slowBr P E 0 |x|) := by
  have h1 := spl_d1 hP hE (slow_aE haE) slowBr_lt (by norm_num)
  have h3 := spl_d3 hP hE (slow_aE haE) slowBr_lt (by norm_num)
  rw [slowBr_zero] at h1 h3
  exact evenC4 (spl_contDiff hP hE (slow_aE haE) slowBr_lt (by norm_num)) h1 h3

theorem slow_piece : ∀ J ∈ U1.slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
    EqOn (fun x => spl 20 slowBr P E 0 |x|) g J := by
  intro J hJ
  rw [slowPieces_eq, List.mem_append, List.mem_map, List.mem_singleton] at hJ
  rcases hJ with ⟨e, he, rfl⟩ | rfl
  · have he' : e < 20 := List.mem_range.1 he
    refine ⟨univ, Q 20 slowBr P E e, isOpen_univ, subset_univ _, (contDiff_Q hP e).contDiffOn, ?_⟩
    intro x hx
    have h0 : 0 ≤ x := le_trans (by rw [← slowBr_zero]; exact br_mono slowBr_lt (Nat.zero_le e) he'.le) hx.1
    simp only [abs_of_nonneg h0]
    exact spl_eq_Q hP hE (slow_aE haE) slowBr_lt he' hx
  · refine ⟨Ioi 27, E, isOpen_Ioi, fun x hx => lt_of_lt_of_le (by norm_num) (mem_Ici.1 hx), ?_, ?_⟩
    · exact hE.mono fun x hx => lt_trans haE hx
    · intro x hx
      have h0 : 0 ≤ x := le_trans (by norm_num) (mem_Ici.1 hx)
      simp only [abs_of_nonneg h0]
      exact spl_eq_E hP hE (slow_aE haE) slowBr_lt (by rw [slowBr_20]; exact hx)

end Generic

theorem even_abs (g : ℝ → ℝ) (x : ℝ) : (fun x => g |x|) (-x) = (fun x => g |x|) x := by simp

/-! ### `ψ̂₃` -/

/-- Raw piece `e` of `psi3fun.py`. -/
def psiP (e : ℕ) : ℝ → ℝ := chebPiece (fun k => (psiCoefL.getD e []).getD k 0) (slowBr e) (slowBr (e + 1))

/-- The far-field extension of `psi3fun.py` (`LAM = LAMT`). -/
def psiE : ℝ → ℝ := extF slowLAMT psiSTIP psiXC psiC1 psiC2

/-- **`ψ̂₃` of `c4fun.py`** (`PSI = C4(psi3fun)`), even. -/
def psi3C (x : ℝ) : ℝ := spl 20 slowBr psiP psiE 0 |x|

theorem psiP_contDiff : ∀ e, ContDiff ℝ ∞ (psiP e) := fun _ => contDiff_chebPiece _ _ _

theorem psiE_contDiffOn : ContDiffOn ℝ ∞ psiE (Ioi (-psiSTIP)) := contDiffOn_extF _ _ _ _ _

theorem psiSTIP_lt : -psiSTIP < 27 := by norm_num [psiSTIP]

theorem psi3C_contDiff : ContDiff ℝ 4 psi3C := slow_contDiff psiP_contDiff psiE_contDiffOn psiSTIP_lt

theorem psi3C_even (x : ℝ) : psi3C (-x) = psi3C x := by simp [psi3C]

theorem psi3C_piece : ∀ J ∈ U1.slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
    EqOn psi3C g J := slow_piece psiP_contDiff psiE_contDiffOn psiSTIP_lt

/-! ### `ĥ₂` -/

/-- Raw piece `e` of `h2fun.py`. -/
def h2P (e : ℕ) : ℝ → ℝ := chebPiece (fun k => (h2CoefL.getD e []).getD k 0) (slowBr e) (slowBr (e + 1))

/-- The far-field extension of `h2fun.py` (`LAM = 2 LAMT`, `h2fun.py:18`). -/
def h2E : ℝ → ℝ := extF (2 * slowLAMT) h2STIP h2XC h2C1 h2C2

/-- **`ĥ₂` of `c4fun.py`** (`H2 = C4(h2fun)`), even. -/
def h2C (x : ℝ) : ℝ := spl 20 slowBr h2P h2E 0 |x|

theorem h2P_contDiff : ∀ e, ContDiff ℝ ∞ (h2P e) := fun _ => contDiff_chebPiece _ _ _

theorem h2E_contDiffOn : ContDiffOn ℝ ∞ h2E (Ioi (-h2STIP)) := contDiffOn_extF _ _ _ _ _

theorem h2STIP_lt : -h2STIP < 27 := by norm_num [h2STIP]

theorem h2C_contDiff : ContDiff ℝ 4 h2C := slow_contDiff h2P_contDiff h2E_contDiffOn h2STIP_lt

theorem h2C_even (x : ℝ) : h2C (-x) = h2C x := by simp [h2C]

theorem h2C_piece : ∀ J ∈ U1.slowPieces, ∃ (O : Set ℝ) (g : ℝ → ℝ), IsOpen O ∧ J ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
    EqOn h2C g J := slow_piece h2P_contDiff h2E_contDiffOn h2STIP_lt

/-! ### Constructors -/

/-- **`Step3.SlowData` with the concrete `ψ̂₃, ĥ₂`**: all four regularity/evenness fields are proved. -/
def slowDataC (lamt : ℝ) (f3 : ℝ → ℝ) : Step3.SlowData where
  psi3 := psi3C
  h2 := h2C
  lamt := lamt
  f3 := f3
  psi3_contDiff := psi3C_contDiff
  h2_contDiff := h2C_contDiff
  psi3_even := psi3C_even
  h2_even := h2C_even

/-- **`U1.SlowData5` with the concrete `ψ̂₃, ĥ₂`** (piecewise `C^∞` fields proved). -/
def slowData5C (lamt : ℝ) (f3 : ℝ → ℝ) : U1.SlowData5 where
  toSlowData := slowDataC lamt f3
  psi3_piece := psi3C_piece
  h2_piece := h2C_piece

/-- **`U1P.SlowData6` with the concrete `ψ̂₃, ĥ₂`**; `f3_cont` is the one remaining argument. -/
def slowData6C (lamt : ℝ) (f3 : ℝ → ℝ) (hf3 : Continuous f3) : U1P.SlowData6 where
  toSlowData5 := slowData5C lamt f3
  f3_cont := hf3

@[simp] theorem slowData6C_psi3 (lamt : ℝ) (f3 : ℝ → ℝ) (hf3 : Continuous f3) :
    (slowData6C lamt f3 hf3).psi3 = psi3C := rfl
@[simp] theorem slowData6C_h2 (lamt : ℝ) (f3 : ℝ → ℝ) (hf3 : Continuous f3) :
    (slowData6C lamt f3 hf3).h2 = h2C := rfl
@[simp] theorem slowData6C_lamt (lamt : ℝ) (f3 : ℝ → ℝ) (hf3 : Continuous f3) :
    (slowData6C lamt f3 hf3).lamt = lamt := rfl
@[simp] theorem slowData6C_f3 (lamt : ℝ) (f3 : ℝ → ℝ) (hf3 : Continuous f3) :
    (slowData6C lamt f3 hf3).f3 = f3 := rfl

/-- info: 'CWFlow.Hairclip.SDDef.psi3C_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psi3C_contDiff
/-- info: 'CWFlow.Hairclip.SDDef.psi3C_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psi3C_piece
/-- info: 'CWFlow.Hairclip.SDDef.h2C_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h2C_contDiff
/-- info: 'CWFlow.Hairclip.SDDef.h2C_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms h2C_piece
/-- info: 'CWFlow.Hairclip.SDDef.slowData6C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slowData6C

end CWFlow.Hairclip.SDDef
