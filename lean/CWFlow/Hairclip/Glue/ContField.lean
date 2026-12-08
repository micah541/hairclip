import CWFlow.Hairclip.Glue.BootstrapInst
import CWFlow.Hairclip.Glue.ContRay
import CWFlow.Hairclip.Glue.ChartReg

/-!
# B7: the bootstrap fields `cont_left` / `cont_right` for modulation-built bootstrap data

`SCOPE_REG_CONT_SLOPE.md` part B, row B7; `PROGRESS_LOG.md` §27, §28 (per-index lemmas) and §29 (this module).

For `B = bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend` (any chart parameters, so also `bsOfHandOff` and `bsCanon`),
`τmod = toWithTop τm`, `Ds = D.toSlowData`, `θ₀ = θtip` and any constants `K`, we prove
`cont_left_statement` and `cont_right_statement` (`Glue/BootstrapInst.lean`) **exactly as defined**, by casing on
`i : BSIdx`:
* `.b1c`, `.f2` — `contLeft_tip_bsOfMod` / `contRight_tip_bsOfMod` (`Glue/ContTip.lean`, §27);
* `.b2core`, `.b2E j`, `.b3bc` — `contLeft_ray_bsOfMod` / `contRight_ray_bsOfMod` (`Glue/ContRay.lean`, §28).

The per-index premises are discharged as follows:
* `hsol` on the closed window `[τ₁, σ]` (left) / `[τ₁, ρ]` (right): from the global solution clause `hsol` below
  and `σ < τmod` / `ρ < τmod` (`coe_lt_toWithTop_iff`, needs `↑τ₁ < τm`);
* `ha` (F2): left — `a ≤ ¼` on `[τ₁, σ)` from `Step3.Mem` there (`a_le_quarter_of_F2`); right — `a < ¼` on
  `[τ₁, σ]` from `Step3.BS σ` (`a_lt_quarter_of_F2`);
* `hreg`: the `MemReg` premise of the statement itself.

## Standing premises (all global, none about continuity of any `Q i`)
* `hN : Num.TipS S`, `htip : SigmaTipBox S` — shrinker numerics (table facts);
* `hγ : IsCDF I γ`, `hsym : SymAbout I γ θtip` — flow facts (GAPS G6a; `flowIend_of_maxCDF` /
  `flowIend_of_gamma0`, with `I = Iend t₀ Tend`);
* `hτm : ↑τ₁ < τm` and `hsol` — the output of `U1P.modulation_bc` (first two conjuncts of its solution clause,
  exactly the `hsol'` built inside `exists_bsOfMod` and the premise of `frameLaw_bsOfMod`; GAPS G4/G5).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-- The closed-window solution clause from the global one, for windows ending below `τmod = toWithTop τm`. -/
theorem hsol_window {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
    {P : ℝ → P4} (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    {ρ : ℝ} (hρ : (ρ : WithTop ℝ) < toWithTop τm) :
    ∀ τ ∈ Icc τ₁ ρ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ := by
  intro τ hτ
  have hρ' : (ρ : EReal) < τm := (coe_lt_toWithTop_iff hτm ρ).1 hρ
  exact hsol τ hτ.1 (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hτ.2) hρ')

/-- **B7, `cont_left` field** for modulation-built bootstrap data. Premises: `hN`, `htip` — shrinker numerics;
`hγ`, `hsym` — flow facts (G6a); `hτm`, `hsol` — `U1P.modulation_bc` (G4/G5). -/
theorem contLeft_field_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    cont_left_statement S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K
      (toWithTop τm) := by
  intro σ hlt hσ hM hR i
  have hs := hsol_window hτm hsol hσ
  have ha : ∀ τ ∈ Ico τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4 :=
    fun τ hτ => a_le_quarter_of_F2 (hM τ hτ).2.1.2.1
  have hT := contLeft_tip_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P hlt.le hs hR
  have hY := contLeft_ray_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hlt hs ha hR
  rcases i with _ | _ | _ | j | _
  · exact hT.1
  · exact hT.2.1
  · exact hY.1
  · exact hY.2.1 j
  · exact hY.2.2

/-- **B7, `cont_right` field** for modulation-built bootstrap data. Same premises as `contLeft_field_bsOfMod`. -/
theorem contRight_field_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ hy ϑ : ℝ × ℝ → ℝ) (ϑ₁ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    cont_right_statement S D.toSlowData γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K
      (toWithTop τm) := by
  intro σ ρ h0 h1 hρ hBS hR i
  have hs := hsol_window hτm hsol hρ
  have ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ < 1 / 4 :=
    fun τ hτ => a_lt_quarter_of_F2 (hBS τ hτ).2.1.2.1
  have hT := contRight_tip_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ ρ P h0 h1 hs hR
  have hY := contRight_ray_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ ρ P h0 h1 hs ha hR
  rcases i with _ | _ | _ | j | _
  · exact hT.1
  · exact hT.2.1
  · exact hY.1
  · exact hY.2.1 j
  · exact hY.2.2

/-- **`bsCanon` corollary (`cont_left`).** `bsCanon` is `bsOfMod` with specific chart parameters. -/
theorem contLeft_field_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    cont_left_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) :=
  contLeft_field_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ τm P _ _ _ _ ϑ θend K hτm hsol

/-- **`bsCanon` corollary (`cont_right`).** -/
theorem contRight_field_bsCanon (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ : ℝ) (τm : EReal) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ) (θend : ℝ) (K : BSConsts)
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ) :
    cont_right_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K
      (toWithTop τm) :=
  contRight_field_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ τm P _ _ _ _ ϑ θend K hτm hsol

/-- info: 'CWFlow.Hairclip.Glue.contLeft_field_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contLeft_field_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contRight_field_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contRight_field_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.contLeft_field_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contLeft_field_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.contRight_field_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contRight_field_bsCanon

end CWFlow.Hairclip.Glue
