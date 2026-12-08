import CWFlow.Hairclip.M1FrameLaw
import CWFlow.Hairclip.BootstrapStatement
import CWFlow.Hairclip.U1P.ContSetMod

/-!
# G5a: interval-end conversions `EReal ↔ ℝ≥0∞ ↔ WithTop ℝ`

`GAPS.md`, gap G5 (item G5a). Three encodings of the end of the modulation interval are in use:

* `U1P.modulation_bc` (`U1P/ContSetMod.lean:95`): `τm : EReal` with `↑τ₁ < τm`; the domain is
  `{τ | τ₁ ≤ τ ∧ ↑τ < τm}` and the end clause is stated for `τm = ↑τr` on `Ico τ₁ τr`;
* `M1.modDom` / `M1.P2cEnd` (`M1FrameLaw.lean:44, 260`): a duration `Dm : ℝ≥0∞`, `J = [τ₁, τ₁ + Dm)`;
* `BootstrapData.τmod : WithTop ℝ` (`BootstrapStatement.lean:47`).

This file gives the canonical conversions `durOf τ₁ τm : ℝ≥0∞` and `toWithTop τm : WithTop ℝ` and the membership
lemmas between the three domains (finite and `⊤` cases), plus the physical-time interval `Iend t₀ ↑Tmax` in the
`ENNReal.ofReal t < Tmax` form of `M1.trappedL_of_BS`. Pure re-encoding: no statement about the trajectory.
The end clause of `modulation_bc` is *not* converted to `P2cEnd` here (that needs analysis; see `GAPS.md` G5).
-/

open Set
open scoped ENNReal

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip.M1

/-! ### `EReal` end → duration in `ℝ≥0∞` -/

open Classical in
/-- The duration `Dm = τm − τ₁ ∈ (0, ∞]` of the modulation interval `[τ₁, τm)` (meaningful when `↑τ₁ < τm`). -/
def durOf (τ₁ : ℝ) (τm : EReal) : ℝ≥0∞ :=
  if τm = ⊤ then ⊤ else ENNReal.ofReal (τm.toReal - τ₁)

theorem durOf_coe (τ₁ r : ℝ) : durOf τ₁ (r : EReal) = ENNReal.ofReal (r - τ₁) := by
  unfold durOf
  rw [if_neg (EReal.coe_ne_top r), EReal.toReal_coe]

theorem durOf_top (τ₁ : ℝ) : durOf τ₁ ⊤ = ⊤ := by
  unfold durOf
  exact if_pos rfl

theorem mem_modDom_iff {τ₁ τ : ℝ} {Dm : ℝ≥0∞} :
    τ ∈ modDom τ₁ Dm ↔ τ₁ ≤ τ ∧ ENNReal.ofReal (τ - τ₁) < Dm :=
  Iff.rfl

/-- **Domain conversion** `modDom ↔ EReal`: `τ ∈ J ↔ τ₁ ≤ τ ∧ ↑τ < τm`. -/
theorem mem_modDom_durOf {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) (τ : ℝ) :
    τ ∈ modDom τ₁ (durOf τ₁ τm) ↔ τ₁ ≤ τ ∧ (τ : EReal) < τm := by
  rw [mem_modDom_iff]
  revert h
  induction τm with
  | bot => intro h; exact (not_lt_bot h).elim
  | coe r =>
    intro h
    have hr : τ₁ < r := EReal.coe_lt_coe_iff.1 h
    rw [durOf_coe, EReal.coe_lt_coe_iff]
    refine and_congr_right fun _ => ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    constructor
    · intro h2; linarith
    · intro h2; linarith
  | top =>
    intro _
    rw [durOf_top]
    exact and_congr_right fun _ => iff_of_true ENNReal.ofReal_lt_top (EReal.coe_lt_top τ)

theorem modDom_durOf {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) :
    modDom τ₁ (durOf τ₁ τm) = {τ : ℝ | τ₁ ≤ τ ∧ (τ : EReal) < τm} := by
  ext τ
  exact mem_modDom_durOf h τ

theorem modDom_durOf_coe {τ₁ r : ℝ} (hr : τ₁ < r) : modDom τ₁ (durOf τ₁ (r : EReal)) = Ico τ₁ r := by
  ext τ
  rw [mem_modDom_durOf (EReal.coe_lt_coe_iff.2 hr), EReal.coe_lt_coe_iff]
  exact Set.mem_Ico.symm

theorem modDom_durOf_top (τ₁ : ℝ) : modDom τ₁ (durOf τ₁ ⊤) = Ici τ₁ := by
  ext τ
  rw [mem_modDom_iff, durOf_top, Set.mem_Ici]
  exact ⟨fun h => h.1, fun h => ⟨h, ENNReal.ofReal_lt_top⟩⟩

theorem durOf_pos {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) : 0 < durOf τ₁ τm := by
  revert h
  induction τm with
  | bot => intro h; exact (not_lt_bot h).elim
  | coe r =>
    intro h
    have hr : τ₁ < r := EReal.coe_lt_coe_iff.1 h
    rw [durOf_coe]
    exact ENNReal.ofReal_pos.2 (by linarith)
  | top => intro _; rw [durOf_top]; exact ENNReal.zero_lt_top

theorem durOf_eq_top_iff {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) : durOf τ₁ τm = ⊤ ↔ τm = ⊤ := by
  revert h
  induction τm with
  | bot => intro h; exact (not_lt_bot h).elim
  | coe r => intro _; rw [durOf_coe]; exact iff_of_false ENNReal.ofReal_ne_top (EReal.coe_ne_top r)
  | top => intro _; exact iff_of_true (durOf_top τ₁) rfl

/-- **The finite case** (the hypothesis `Dm ≠ ⊤` of `P2cEnd`, in the form of the end clause of `modulation_bc`):
`τm = ↑τr` and `J = Ico τ₁ τr`. -/
theorem exists_coe_of_durOf_ne_top {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) (hD : durOf τ₁ τm ≠ ⊤) :
    ∃ τr : ℝ, τ₁ < τr ∧ τm = (τr : EReal) ∧ durOf τ₁ τm = ENNReal.ofReal (τr - τ₁) ∧
      modDom τ₁ (durOf τ₁ τm) = Ico τ₁ τr := by
  revert h hD
  induction τm with
  | bot => intro h _; exact (not_lt_bot h).elim
  | coe r =>
    intro h _
    have hr : τ₁ < r := EReal.coe_lt_coe_iff.1 h
    exact ⟨r, hr, rfl, durOf_coe τ₁ r, modDom_durOf_coe hr⟩
  | top => intro _ hD; exact (hD (durOf_top τ₁)).elim

/-! ### `EReal` end → `WithTop ℝ` (`BootstrapData.τmod`) -/

open Classical in
/-- `τ_mod` as an element of `WithTop ℝ` (meaningful when `τm ≠ ⊥`). -/
def toWithTop (τm : EReal) : WithTop ℝ :=
  if τm = ⊤ then ⊤ else ((τm.toReal : ℝ) : WithTop ℝ)

theorem toWithTop_coe (r : ℝ) : toWithTop (r : EReal) = (r : WithTop ℝ) := by
  unfold toWithTop
  rw [if_neg (EReal.coe_ne_top r), EReal.toReal_coe]

theorem toWithTop_top : toWithTop ⊤ = ⊤ := by
  unfold toWithTop
  exact if_pos rfl

theorem coe_lt_toWithTop_iff {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) (τ : ℝ) :
    (τ : WithTop ℝ) < toWithTop τm ↔ (τ : EReal) < τm := by
  revert h
  induction τm with
  | bot => intro h; exact (not_lt_bot h).elim
  | coe r => intro _; rw [toWithTop_coe, WithTop.coe_lt_coe, EReal.coe_lt_coe_iff]
  | top => intro _; rw [toWithTop_top]; exact iff_of_true (WithTop.coe_lt_top τ) (EReal.coe_lt_top τ)

/-- `BootstrapHyp.start` in `WithTop ℝ` from `↑τ₁ < τm`. -/
theorem coe_lt_toWithTop {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) :
    (τ₁ : WithTop ℝ) < toWithTop τm :=
  (coe_lt_toWithTop_iff h τ₁).2 h

/-- **Domain conversion** `modDom ↔ WithTop ℝ`. -/
theorem mem_modDom_durOf_iff_withTop {τ₁ : ℝ} {τm : EReal} (h : (τ₁ : EReal) < τm) (τ : ℝ) :
    τ ∈ modDom τ₁ (durOf τ₁ τm) ↔ τ₁ ≤ τ ∧ (τ : WithTop ℝ) < toWithTop τm := by
  rw [mem_modDom_durOf h, coe_lt_toWithTop_iff h]

theorem start_of_eq {ι : Type*} (D : BootstrapData ι) {τ₁' : ℝ} {τm : EReal} (h1 : D.τ₁ = τ₁')
    (hτ : D.τmod = toWithTop τm) (h : (τ₁' : EReal) < τm) : (D.τ₁ : WithTop ℝ) < D.τmod := by
  rw [hτ, h1]
  exact coe_lt_toWithTop h

/-! ### The physical-time interval `Iend t₀ ↑Tmax` -/

/-- `t ∈ (t₀, Tmax)` in the `EReal` form of `U1P.Iend` ↔ the `ENNReal.ofReal t < Tmax` form of `M1`. -/
theorem mem_Iend_coe_ennreal_iff {t₀ t : ℝ} {Tmax : ℝ≥0∞} (ht₀ : 0 ≤ t₀) :
    t ∈ U1P.Iend t₀ (Tmax : EReal) ↔ t₀ < t ∧ ENNReal.ofReal t < Tmax := by
  show (t₀ < t ∧ (t : EReal) < (Tmax : EReal)) ↔ _
  refine and_congr_right fun ht => ?_
  have h0 : 0 ≤ t := by linarith
  have e : ((ENNReal.ofReal t : ℝ≥0∞) : EReal) = (t : EReal) := by
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h0]
  rw [← e, EReal.coe_ennreal_lt_coe_ennreal_iff]

/-- info: 'CWFlow.Hairclip.Glue.mem_modDom_durOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_modDom_durOf

/-- info: 'CWFlow.Hairclip.Glue.exists_coe_of_durOf_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_coe_of_durOf_ne_top

/-- info: 'CWFlow.Hairclip.Glue.mem_modDom_durOf_iff_withTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_modDom_durOf_iff_withTop

end CWFlow.Hairclip.Glue
