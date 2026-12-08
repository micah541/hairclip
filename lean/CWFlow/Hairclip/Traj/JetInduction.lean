import CWFlow.Hairclip.Glue.EndgameCanon
import CWFlow.Hairclip.Glue.ContTip
import CWFlow.Hairclip.Glue.ContField
import CWFlow.Hairclip.Cells.CellsB1
import CWFlow.Hairclip.E02S.B1c16

/-!
# Traj T2: the nested first touch for the `[8, 10.25]` jet ("jet induction")

**STATUS: compiled 2026-12-08 (user build, first attempt, no repairs).** `PROGRESS_LOG.md` §60.

`CHECK_TRAJ_DEFECTS.md` §1.4 (b); `PROGRESS_LOG.md` §60. Second step toward producing `Cells.TrajObligation`.

## The problem
Inside the producer of `Cells.TrajObligation` only `MemOthers` (members WITHOUT B1(a,b)) is available on `[τ₁, σ]`.
On `(8, 10.25)` it gives only `|w| ≤ 0.02`, while `JetBox16`/`EBox` (inputs of `Traj.pairings_le_totS_d2a`) need
`|w|, |w′| ≤ 10⁻³` there. The tree gets those rows only from B1(b) (`Glue.jet812_of_peak`).

## The argument (non-circular)
`Jet810 w` := `|w|, |wD1 w| ≤ 10⁻³` on `[8, 10.25]`; `jetQ D B τ` := the clipped sup of `1000·max(|w|, |wD1 w|)`
over `[8, 10.25]` at time `τ` (so `Jet810 ↔ jetQ ≤ 1`).

* `TrajObligationJ` is `TrajObligation` with `Jet810` ADDED to the antecedent on `[τ₁, σ]`. It is strictly weaker than
  the conclusion (it never restates it): it is what the remaining producer modules (T3–T9 + `TrajCanon`) prove,
  with `JetBox16` assembled from `B1cBox.tip` + `Jet810` + `B1cBox.ir` (`jetBox16_of_B1c`).
* Improvement: if `Jet810` holds on `[τ₁, t]` (and `MemOthers`), `TrajObligationJ` gives `TrajHyp` on `[τ₁, t]`;
  `Cells.cells_B1` (proved, any table) gives `Λ ≤ L̄ + 2C′ ≤ L̄ + twoC ≤ (5.3085e-8)²` (`LbarPeak`);
  `jet812_of_peak` on the regular representative gives `|w|, |w′| ≤ 2·10⁻⁴`, i.e. `jetQ ≤ 0.2 < 1`.
* Base: `Λ(τ₁) ≤ (5.3085e-8)²` (hand-off datum) and `jet812_of_peak` give `jetQ(τ₁) ≤ 0.2`.
* Continuity of `jetQ` in `τ` (`contOn_jetQ_bsOfMod`: U-1 conclusion + `supR_tip_continuousOn`) and the real
  first-touch lemma `first_touch_real` close the argument: `Jet810` on all of `[τ₁, σ]`.

Every jet row of `JetBox16` on `[8, 10.25]` (orders 0 and 1 only) has the margin `2·10⁻⁴ < 10⁻³`.

## Also here
`d2a_deriv` — the `wD1 ↔ deriv` bridge for `B1cBox.d2a` (form wanted by `pairings_le_totS_d2a`, §59 open item);
`jetBox16_of_B1c` — `B1cBox` + `Jet810` ⇒ `JetBox16`.

No sorry/admit/axiom/native_decide; no new `structure …Hyp`; no new fixed-number fact.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-! ### The `[8, 10.25]` jet predicate and its clipped sup -/

/-- The missing jet row: `|w|, |w′| ≤ 10⁻³` on `[8, 10.25]` (`w′` = `wD1`, the chart derivative). -/
def Jet810 (w : ℝ → ℝ) : Prop := ∀ x ∈ Icc (8 : ℝ) 10.25, |w x| ≤ 1e-3 ∧ |wD1 w x| ≤ 1e-3

/-- `1000·sup_{[8, 10.25]} max(|w|, |wD1 w|)`, clipped at `2` (`Glue.supR`). -/
def jetQw (w : ℝ → ℝ) : ℝ := supR (Icc (8 : ℝ) 10.25) fun x => max |w x| |wD1 w x| * 1000

/-- The quantity along bootstrap data. -/
def jetQ (D : SlowData) (B : BSData) (τ : ℝ) : ℝ := jetQw (B.w D τ)

theorem jetQw_le_one_iff {w : ℝ → ℝ} : jetQw w ≤ 1 ↔ Jet810 w := by
  unfold jetQw Jet810
  rw [supR_le_one]
  constructor
  · intro h x hx
    have h0 := h x hx
    have h1 := le_max_left |w x| |wD1 w x|
    have h2 := le_max_right |w x| |wD1 w x|
    constructor <;> linarith
  · intro h x hx
    obtain ⟨h1, h2⟩ := h x hx
    have := max_le h1 h2
    linarith

theorem jetQw_le_of {w : ℝ → ℝ} (h : ∀ x ∈ Icc (8 : ℝ) 10.25, |w x| ≤ 2e-4 ∧ |wD1 w x| ≤ 2e-4) :
    jetQw w ≤ 0.2 := by
  unfold jetQw
  rw [supR_le_iff (by norm_num) (by norm_num)]
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  have := max_le h1 h2
  linarith

/-! ### The trajectory obligation with the jet row in the antecedent -/

/-- **`TrajObligation` with `Jet810` added to the antecedent.** Weaker than `Cells.TrajObligation` (stronger
antecedent); it is the form the remaining producer modules (T3–T9, `Traj/TrajCanon.lean`) discharge: with
`Jet810` on `[τ₁, σ]`, `JetBox16` follows from B1(c) (`jetBox16_of_B1c`), so `pairings_le_totS_d2a` applies. -/
def TrajObligationJ (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) (T : Cells.Table) (totS : Cells.Rhs) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc B.τ₁ σ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ ∧ Jet810 (B.w D τ)) →
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS B.τ₁ σ s Cp Sp (Cells.trajOf S D B φ)

/-! ### Real first touch -/

/-- **First touch for a continuous scalar.** If `q` is continuous on `[τ₁, σ]`, `q(τ₁) < b`, and `q ≤ b` on any
initial segment `[τ₁, t]` improves to `q ≤ a < b` there, then `q ≤ b` on `[τ₁, σ]`. -/
theorem first_touch_real {q : ℝ → ℝ} {τ₁ σ a b : ℝ} (hab : a < b) (hq : ContinuousOn q (Icc τ₁ σ))
    (h0 : q τ₁ < b)
    (himp : ∀ t ∈ Icc τ₁ σ, (∀ τ ∈ Icc τ₁ t, q τ ≤ b) → ∀ τ ∈ Icc τ₁ t, q τ ≤ a) :
    ∀ τ ∈ Icc τ₁ σ, q τ ≤ b := by
  by_contra hne
  push_neg at hne
  obtain ⟨τb, hτb, hqb⟩ := hne
  have hZc : IsClosed (Icc τ₁ σ ∩ q ⁻¹' Ici b) :=
    hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hZne : (Icc τ₁ σ ∩ q ⁻¹' Ici b).Nonempty := ⟨τb, hτb, hqb.le⟩
  have hZbdd : BddBelow (Icc τ₁ σ ∩ q ⁻¹' Ici b) := ⟨τ₁, fun z hz => hz.1.1⟩
  have ht₀ := hZc.csInf_mem hZne hZbdd
  set t₀ := sInf (Icc τ₁ σ ∩ q ⁻¹' Ici b) with ht₀def
  have hqt₀ : b ≤ q t₀ := ht₀.2
  have hlow : ∀ τ ∈ Icc τ₁ σ, τ < t₀ → q τ < b := by
    intro τ hτ hlt
    by_contra hc
    push_neg at hc
    exact absurd (csInf_le hZbdd ⟨hτ, hc⟩) (not_le.2 hlt)
  have hτ₁t : τ₁ < t₀ := by
    rcases ht₀.1.1.eq_or_lt with h | h
    · exfalso
      rw [← h] at hqt₀
      linarith
    · exact h
  have hIco : ∀ τ ∈ Ico τ₁ t₀, q τ ≤ a := by
    intro τ hτ
    have hτσ : τ ∈ Icc τ₁ σ := ⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩
    exact himp τ hτσ (fun τ' hτ' => (hlow τ' ⟨hτ'.1, hτ'.2.trans hτσ.2⟩
      (lt_of_le_of_lt hτ'.2 hτ.2)).le) τ ⟨hτ.1, le_rfl⟩
  have hA : IsClosed (Icc τ₁ σ ∩ q ⁻¹' Iic a) :=
    hq.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ico τ₁ t₀ ⊆ Icc τ₁ σ ∩ q ⁻¹' Iic a :=
    fun τ hτ => ⟨⟨hτ.1, hτ.2.le.trans ht₀.1.2⟩, hIco τ hτ⟩
  have hcl : t₀ ∈ closure (Ico τ₁ t₀) := by
    rw [closure_Ico hτ₁t.ne]
    exact ⟨hτ₁t.le, le_rfl⟩
  have hmem := closure_minimal hsub hA hcl
  have h1 : q t₀ ≤ a := hmem.2
  linarith

/-! ### One time: the peak bound gives the strict jet bound -/

/-- **`Λ ≤ (5.3085e-8)²` ⇒ `jetQ ≤ 0.2`** at one time, through a regular representative `wb = w` on `[−60, 60]`
(`jet812_of_peak`: `|wb|, |wb′| ≤ 2·10⁻⁴` on `[8, 12]`). -/
theorem jetQw_le_of_peak {S : Shrinker} {D : SlowData} {w : ℝ → ℝ} (hNE : NumEIW S eiC)
    (htip : SigmaTipBox S)
    (hrep : ∃ (Bf : Finset ℝ) (wb : ℝ → ℝ), EIReg D Bf wb ∧ E02Tip wb ∧ EqOn wb w (Icc (-XS) XS))
    (hL : Lam S w ≤ (5.3085e-8 : ℝ) ^ 2) : jetQw w ≤ 0.2 := by
  obtain ⟨Bf, wb, hr, ht, hEq⟩ := hrep
  have hLwb : Lam S wb ≤ (5.3085e-8 : ℝ) ^ 2 := by
    rw [Lam_congr_XS htip.1 htip.2 hEq]; exact hL
  have hj := jet812_of_peak hNE htip hr ht hLwb
  refine jetQw_le_of fun x hx => ?_
  have hxs : x ∈ Icc (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have hxo : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
  have hd : wD1 w x = deriv w x := E02S.wD1_eq_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hd, ← hEq hxs, ← ModM.deriv_congr_XS hEq hxo]
  exact hj x ⟨hx.1, by linarith [hx.2]⟩

/-! ### The generic jet induction -/

/-- **Jet induction ⇒ `TrajObligation`** (generic `BSData`). Premises:
* `hT`, `hC`, `hJ`, `hLP`, `hNE`, `htip` — fixed-number premises already in `endgame_handOff'`;
* `hrep` — at each time with `MemOthers`, a regular representative of `w(τ)` (for `bsCanon`: `exists_regular_wAt`
  + member GS, `hrep_bsCanon`);
* `hcont` — continuity of `jetQ` on windows with `MemOthers` (for `bsCanon`: `contOn_jetQ_bsOfMod`);
* `hinit` — `Λ(τ₁) ≤ (5.3085e-8)²` (a `τ₁` datum: hand-off `Λ ≤ (5e-8)²`);
* `hOJ` — the weaker obligation `TrajObligationJ` (later modules).
No premise mentions `TrajObligation` or B1(a,b). -/
theorem trajObligation_of_jet {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData}
    {K : BSConsts} {τmod : WithTop ℝ} {T : Cells.Table} {totS : Cells.Rhs}
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hLP : LbarPeak T) (hNE : NumEIW S eiC) (htip : SigmaTipBox S)
    (hrep : ∀ τ : ℝ, B.τ₁ ≤ τ → (τ : WithTop ℝ) < τmod →
      Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ →
      ∃ (Bf : Finset ℝ) (wb : ℝ → ℝ), EIReg D Bf wb ∧ E02Tip wb ∧ EqOn wb (B.w D τ) (Icc (-XS) XS))
    (hcont : ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
      (∀ τ ∈ Icc B.τ₁ σ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ) →
      ContinuousOn (jetQ D B) (Icc B.τ₁ σ))
    (hinit : LamOf S D (B.alpha B.τ₁) (B.uAt B.τ₁) ≤ (5.3085e-8 : ℝ) ^ 2)
    (hOJ : TrajObligationJ S D γ θ₀ B K τmod T totS) :
    Cells.TrajObligation S D γ θ₀ B K τmod T totS := by
  intro σ h1σ hσ hM
  have hlt : ∀ t, t ≤ σ → (t : WithTop ℝ) < τmod := fun t ht =>
    lt_of_le_of_lt (WithTop.coe_le_coe.2 ht) hσ
  -- improvement: `Jet810` on `[τ₁, t]` ⇒ `jetQ ≤ 0.2` on `[τ₁, t]`
  have himp : ∀ t ∈ Icc B.τ₁ σ, (∀ τ ∈ Icc B.τ₁ t, jetQ D B τ ≤ 1) →
      ∀ τ ∈ Icc B.τ₁ t, jetQ D B τ ≤ 0.2 := by
    intro t ht hJt
    obtain ⟨φ, s, Cp, Sp, hTr⟩ := hOJ t ht.1 (hlt t ht.2) fun τ hτ =>
      ⟨hM τ ⟨hτ.1, hτ.2.trans ht.2⟩, jetQw_le_one_iff.1 (hJt τ hτ)⟩
    intro τ hτ
    have hb : Lam S (B.w D τ) ≤ T.Lbar B.τ₁ τ + 2 * Cp :=
      (Cells.cells_B1 T hT totS hC hJ B.τ₁ t s Cp Sp _ hTr τ hτ).2
    have hCp := hTr.Cp_le
    have hP := hLP B.τ₁ τ hτ.1
    have hτσ : τ ≤ σ := hτ.2.trans ht.2
    exact jetQw_le_of_peak hNE htip (hrep τ hτ.1 (hlt τ hτσ) (hM τ ⟨hτ.1, hτσ⟩)) (by linarith)
  have h0 : jetQ D B B.τ₁ ≤ 0.2 :=
    jetQw_le_of_peak hNE htip (hrep B.τ₁ le_rfl (hlt B.τ₁ h1σ) (hM B.τ₁ ⟨le_rfl, h1σ⟩)) hinit
  have hall := first_touch_real (by norm_num : (0.2 : ℝ) < 1) (hcont σ h1σ hσ hM)
    (lt_of_le_of_lt h0 (by norm_num)) himp
  exact hOJ σ h1σ hσ fun τ hτ => ⟨hM τ hτ, jetQw_le_one_iff.1 (hall τ hτ)⟩

/-! ### Continuity of `jetQ` along the modulation path -/

/-- **`jetQ` is continuous on `[τ₁, σ]`** for modulation-built data (so for `bsCanon`). Same premises and the same
U-1 route as `Glue.contOn_tip_bsOfMod` (`U1_holds` + `supR_tip_continuousOn` with
`Φ = 1000·max(|w|, |w′|)` on `[8, 10.25] ⊆ [−60, 60]`). -/
theorem contOn_jetQ_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousOn (jetQ D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend)) (Icc τ₁ σ) := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  rcases le_or_gt σ τ₁ with hle | hlt
  · have hs : (Icc τ₁ σ).Subsingleton := fun a ha b hb =>
      le_antisymm (ha.2.trans (hle.trans hb.1)) (hb.2.trans (hle.trans ha.1))
    exact hs.continuousOn _
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  have hf3 := D.f3_cont
  have hpath : ∀ τ ∈ Icc τ₁ σ, K5.framePt4 (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1)
      (fun τ => (P τ).2.2.2) τ ∈ OMod S D.toSlowData I γ θtip ∧ (P τ).1 ∈ I ∧ 0 < (P τ).2.1 ∧
      HasDerivWithinAt (fun τ => (P τ).1) ((P τ).2.1 ^ 4) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.1)
        (-(1 / 4 - AMod S D.toSlowData γ θtip (P τ) 0) * (P τ).2.1) (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.1) (-((P τ).2.1 * AMod S D.toSlowData γ θtip (P τ) 1))
        (Icc τ₁ σ) τ ∧
      HasDerivWithinAt (fun τ => (P τ).2.2.2)
        (D.toSlowData.lamt * (P τ).2.2.2 + AMod S D.toSlowData γ θtip (P τ) 2) (Icc τ₁ σ) τ := by
    intro τ hτ
    obtain ⟨hO, hd⟩ := hsol τ hτ
    have hd' : HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Icc τ₁ σ) τ :=
      hd.mono fun z hz => hz.1
    have e1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd'
    have e2 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have hd3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ hd2
    have e3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    have e4 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd3
    exact ⟨hO, hO.1.1, hO.1.2.1, e1, e2, e3, e4⟩
  have hGS : ∀ τ ∈ Icc τ₁ σ, GSoAt S γ θtip ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := by
    intro τ hτ
    have hg := hreg τ hτ
    unfold MemGS at hg
    rw [hP τ hτ] at hg
    exact ⟨_, _, hg.1, hg.2.1, fun x hx => (hg.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hg.2.2.2 x hx).trans_lt (by norm_num)⟩
  obtain ⟨W, uC, hU⟩ := U1_holds S D.toSlowData5 I γ θtip hγ hsym htip (OMod S D.toSlowData I γ θtip) _ _ _
    (OMod_open S D.toSlowData hγ hsym htip hf3) (AMod_smooth S D.toSlowData hγ hsym htip hf3 0)
    (AMod_smooth S D.toSlowData hγ hsym htip hf3 1) (AMod_smooth S D.toSlowData hγ hsym htip hf3 2)
    (fun τ => (P τ).1) (fun τ => (P τ).2.1) (fun τ => (P τ).2.2.1) (fun τ => (P τ).2.2.2) τ₁ σ hlt hpath hGS
  have hu : ∀ p ∈ U1.rect τ₁ σ, B.u p = uC p := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    have hg := hreg τ hτ
    unfold MemGS at hg
    rw [hP τ hτ] at hg
    exact hU.u_chart τ hτ (B.uAt τ) (fun x => B.θ (τ, x)) hg.1 hg.2.1
      (fun x hx => (hg.2.2.1 x hx).trans_lt (by norm_num)) x hx
  have hα : ∀ τ ∈ Icc τ₁ σ, B.alpha τ = (P τ).2.2.2 := fun τ hτ => by
    show (B.P τ).alpha = _; rw [hP τ hτ]
  have hcd : Icc (8 : ℝ) 10.25 ⊆ Icc (-XS) XS :=
    Icc_subset_Icc (by unfold XS; norm_num) (by unfold XS; norm_num)
  exact supR_tip_continuousOn (B := B) hU hu hα hcd (fun _ a b _ => max |a| |b| * 1000) (by fun_prop)

/-! ### The `bsCanon` discharges of `hrep`, `hcont` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **A regular representative of `w(τ)`** for `bsCanon` at a time with the modulation solution clause and member
GS (template: `Glue.mem_BmodM_of_mem`). -/
theorem hrep_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) {τ : ℝ} (hτ : τ₁ ≤ τ)
    (hO : P τ ∈ OMod S D.toSlowData I γ θtip)
    (hGS : MemGS S γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ) :
    ∃ (Bf : Finset ℝ) (wb : ℝ → ℝ), EIReg D.toSlowData Bf wb ∧ E02Tip wb ∧
      EqOn wb ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).w D.toSlowData τ) (Icc (-XS) XS) := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hG : GSOf S ((B.P τ).curve γ) θtip (1 / 2) 1 (B.uAt τ) (fun x => B.θ (τ, x)) := hGS
  have hBP : B.P τ = toFP (P τ) := bsOfMod_P_of_le hτ
  have ha : B.alpha τ = (P τ).2.2.2 := by
    show (B.P τ).alpha = _; rw [hBP]; rfl
  have hQ : tlx (P τ) ∈ OGS S I γ θtip := hO.1
  obtain ⟨wb, hr, hT, hEq⟩ := exists_regular_wAt S D.toSlowData5 hγ hsym hQ
  have hGSo : GSoAt S γ θtip (B.P τ) :=
    ⟨_, _, hG.1, hG.2.1, fun x hx => (hG.2.2.1 x hx).trans_lt (by norm_num),
      fun x hx => (hG.2.2.2 x hx).trans_lt (by norm_num)⟩
  have hU := eq_gsU hGSo hG.1 hG.2.1
  have hWA : EqOn (ModM.wAt S D.toSlowData γ θtip (P τ)) (wOf D.toSlowData (P τ).2.2.2 (B.uAt τ))
      (Icc (-XS) XS) := by
    intro x hx
    show wOf D.toSlowData (P τ).2.2.2 (gsU S γ θtip (toFP (P τ))) x =
      wOf D.toSlowData (P τ).2.2.2 (B.uAt τ) x
    simp only [wOf]
    rw [hU x hx, hBP]
  refine ⟨BU1 S, wb, hr, hT, fun x hx => ?_⟩
  show wb x = wOf D.toSlowData (B.alpha τ) (B.uAt τ) x
  rw [ha]
  exact (hEq hx).trans (hWA hx)

/-- **Jet induction for `bsCanon`: `TrajObligationJ` ⇒ `TrajObligation`.** Premises: flow (`hγ`, `hsym`), shrinker
table (`htip`, `hNE`), the modulation solution clause (`hτm`, `hsol`; `exists_modSol_bsCanon`), the cell
certificates (`hT`, `hC`, `hJ`, `hLP`; premises of `endgame_handOff'`), the `τ₁` datum `hinit`
(hand-off `Λ(τ₁) ≤ (5e-8)²`), and the weaker obligation `hOJ` (later modules). -/
theorem trajObligation_bsCanon_of_jet (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hNE : NumEIW S eiC) {K₀ : BSConsts} {T : Cells.Table} {totS : Cells.Rhs}
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hLP : LbarPeak T)
    (hinit : LamOf S D.toSlowData ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).alpha τ₁)
      ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).uAt τ₁) ≤ (5.3085e-8 : ℝ) ^ 2)
    (hOJ : TrajObligationJ S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS) :
    Cells.TrajObligation S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS := by
  refine trajObligation_of_jet hT hC hJ hLP hNE htip ?_ ?_ hinit hOJ
  · intro τ hτ hτm' hM
    have hτ' : (τ : EReal) < τm := (coe_lt_toWithTop_iff hτm τ).1 hτm'
    exact hrep_bsCanon hγ hsym hτ (hsol τ hτ hτ').1 hM.1.1
  · intro σ _ hσ hM
    have hs := hsol_window (D := D) hτm hsol hσ
    exact contOn_jetQ_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P hs fun τ hτ => (hM τ hτ).1.1

end canon

/-! ### Bridges for the later producer -/

/-- **`B1cBox.d2a` in the `deriv` form** wanted by `pairings_le_totS_d2a` (`wD1 = deriv` on `[0, 34.25]`). -/
theorem d2a_deriv {S : Shrinker} {α : ℝ} {w : ℝ → ℝ} (hb : B1cBox S α w) :
    (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3 := by
  refine ⟨fun x hx => ?_, hb.d2a.2⟩
  have h' := hb.d2a.1 x hx
  rwa [E02S.wD1_eq_deriv ⟨by linarith [hx.1], by linarith [hx.2]⟩] at h'

/-- **`JetBox16` from B1(c) and the `[8, 10.25]` jet**: `tip` on `[0, 8]`, `Jet810` on `[8, 10.25]`, `ir` on
`[10.25, 16.25]`. -/
theorem jetBox16_of_B1c {S : Shrinker} {α : ℝ} {w : ℝ → ℝ} (hb : B1cBox S α w) (hj : Jet810 w) :
    JetBox16 w := by
  intro x hx
  have hd : wD1 w x = deriv w x := E02S.wD1_eq_deriv ⟨hx.1, by linarith [hx.2]⟩
  rcases le_or_gt x 8 with h8 | h8
  · have h' := hb.tip x ⟨hx.1, h8⟩
    rw [hd] at h'
    exact ⟨h'.1.trans (by norm_num), h'.2.trans (by norm_num)⟩
  rcases le_or_gt x 10.25 with h10 | h10
  · have h' := hj x ⟨h8.le, h10⟩
    rw [hd] at h'
    exact h'
  · have h' := hb.ir x ⟨h10.le, hx.2⟩
    rw [hd] at h'
    exact h'

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.first_touch_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_touch_real

/-- info: 'CWFlow.Hairclip.Traj.jetQw_le_of_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jetQw_le_of_peak

/-- info: 'CWFlow.Hairclip.Traj.trajObligation_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajObligation_of_jet

/-- info: 'CWFlow.Hairclip.Traj.contOn_jetQ_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_jetQ_bsOfMod

/-- info: 'CWFlow.Hairclip.Traj.hrep_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hrep_bsCanon

/-- info: 'CWFlow.Hairclip.Traj.trajObligation_bsCanon_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajObligation_bsCanon_of_jet

/-- info: 'CWFlow.Hairclip.Traj.d2a_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d2a_deriv

/-- info: 'CWFlow.Hairclip.Traj.jetBox16_of_B1c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jetBox16_of_B1c

end CWFlow.Hairclip.Traj
