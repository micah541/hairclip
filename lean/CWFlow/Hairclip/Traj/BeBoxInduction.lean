import CWFlow.Hairclip.Traj.JetInduction
import CWFlow.Hairclip.TipRay.Crude
import CWFlow.Hairclip.U1P.U1DGlue

/-!
# Traj (i): the BeBox row by a nested first touch through `improve` (TAKEOVER DESIGN1 §3.2 (i), decision D1; wave 1D)

## The problem
The pairing bound (`Traj.lamRate_le`) needs the BeBox row `|w′| ≤ S^V_0 = 0.0153` on `[34.25, 60]` (`Be0`). It is
not a member of `BS`, and B1(c) gives only `|w′| ≤ 0.02` there. Audit R1 / DESIGN1 D1: it is produced by a nested
first touch from the member B2′ core (`s0`: `sup|v_A| + sup_core|d| ≤ 0.0153`) through the crude level-0 tip↔ray
transfer `TipRay.be0_of_s0` (`|w′| ≤ r·0.0153 + 1.1·10⁻⁵` from `s0` at level `r`), with the improvement of `s0` to
level `c′ = bsC′ .b2core = 0.6` supplied by `improve_statement`.

## The argument (non-circular)
`TrajObligationJB` is `TrajObligation` with `Jet810` and `Be0` added to the antecedent (strictly weaker than
`TrajObligationJ`, which only has `Jet810`). On a window `[τ₁, σ]` with `MemOthers ∧ Jet810`, let `q := beQ D B`
(`= sup_{[34.25,60]} |w′|/0.0153`, clipped):
1. **Improvement.** If `q ≤ 1` on `[τ₁, t]`, `TrajObligationJB` gives `TrajHyp` on `[τ₁, t]`, `Cells.cells_B1` gives
   B1(a,b) there, so `BS(t)`; `improve` gives `qB2core ≤ c′ ≤ r` on `[τ₁, t]`, i.e. `s0` at level `r`; the chart
   transfer gives `|w′| ≤ r·0.0153 + 1.1·10⁻⁵ ≤ (r + 10⁻³)·0.0153`, i.e. `q ≤ r + 10⁻³ < 1`.
2. **Base.** The `σ = τ₁` `TrajHyp` (`hinit`, from hand-off data only: `Traj.exists_trajHyp_τ₁_A15`) gives `BS(τ₁)`
   and step 1's tail gives `q(τ₁) ≤ r + 10⁻³`.
3. `first_touch_real` (continuity of `q`) gives `q ≤ 1`, i.e. `Be0`, on `[τ₁, σ]`; then `TrajObligationJB σ`.
`improve_statement` assumes `BS`, never `TrajObligation`; inside `endgame_handOff'` both are antecedents.

## Contents
* `Be0`, `beQw`, `beQ`, `beQw_le_one_iff`, `beQw_le_of`; `TrajObligationJB`.
* `trajObligationJ_of_be` — generic `BSData` (pattern of `trajObligation_of_jet`). Deviation from the DESIGN1 text
  (its own [check]): the chart premise `hchart` receives the whole window `∀ τ' ∈ [τ₁, τ], MemOthers τ'` instead of
  the single time (needed for `700 ≤ Ymax τ`); this weakens a premise, so the theorem is stronger.
* `contOn_beQ_bsOfMod` — continuity of `q` along the modulation path (copy of `contOn_jetQ_bsOfMod`).
* `ymax_ge_700_window_bsOfMod`, `be0_window_bsOfMod` — the chart premise for modulation-built data from
  `TipRay.be0_of_s0` (`λ(τ) ≤ λ₁` on the window from (F2) `|a| ≤ 10⁻⁶`).
* `trajObligationJ_bsCanon_of_be` — the `bsCanon` form: `TrajObligationJB → improve → TrajObligationJ`.

No sorry/admit/axiom/native_decide; no new fixed-number fact (the arithmetic `0.6 + 10⁻³ < 1`,
`1.1·10⁻⁵ ≤ 10⁻³·0.0153` is checked by `norm_num`/`linarith`).
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Traj

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue

/-! ### The BeBox row and its clipped sup -/

/-- The BeBox row: `|w′| ≤ S^V_0 = 0.0153` on `[34.25, 60]` (`w′` = `wD1`, the chart derivative). -/
def Be0 (w : ℝ → ℝ) : Prop := ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 w x| ≤ 0.0153

/-- `sup_{[34.25, 60]} |w′| / 0.0153`, clipped at `2` (`Glue.supR`). -/
def beQw (w : ℝ → ℝ) : ℝ := supR (Icc (34.25 : ℝ) 60) fun x => |wD1 w x| / 0.0153

/-- The quantity along bootstrap data. -/
def beQ (D : SlowData) (B : BSData) (τ : ℝ) : ℝ := beQw (B.w D τ)

theorem beQw_le_one_iff {w : ℝ → ℝ} : beQw w ≤ 1 ↔ Be0 w := by
  unfold beQw Be0
  rw [supR_le_one]
  refine forall₂_congr fun x _ => ?_
  rw [div_le_one (by norm_num)]

theorem beQw_le_of {w : ℝ → ℝ} {c : ℝ} (h0 : 0 ≤ c) (h2 : c < 2)
    (h : ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 w x| ≤ c * 0.0153) : beQw w ≤ c := by
  unfold beQw
  rw [supR_le_iff h0 h2]
  intro x hx
  rw [div_le_iff₀ (by norm_num)]
  exact h x hx

/-! ### The trajectory obligation with `Jet810` and `Be0` in the antecedent -/

/-- **`TrajObligation` with `Jet810` and `Be0` added to the antecedent** (DESIGN1 §3.1). Weaker than
`TrajObligationJ` (stronger antecedent); it is what `TrajCanon` discharges (the pairing bound needs `BeBox`). -/
def TrajObligationJB (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (B : BSData) (K : BSConsts)
    (τmod : WithTop ℝ) (T : Cells.Table) (totS : Cells.Rhs) : Prop :=
  ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
    (∀ τ ∈ Icc B.τ₁ σ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ ∧ Jet810 (B.w D τ) ∧
      Be0 (B.w D τ)) →
    ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS B.τ₁ σ s Cp Sp (Cells.trajOf S D B φ)

/-! ### The generic BeBox induction -/

/-- `TrajHyp` on `[τ₁, t]` and the members other than B1(a,b) on `[τ₁, t]` give `BS(t)` (cells ⇒ B1). -/
theorem bs_of_trajHyp {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {T : Cells.Table} {totS : Cells.Rhs} (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T)
    (hJ : Cells.JointScaling totS) {t : ℝ}
    (hTr : ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS B.τ₁ t s Cp Sp (Cells.trajOf S D B φ))
    (hM : ∀ τ ∈ Icc B.τ₁ t, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ) :
    Step3.BS S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) t := by
  obtain ⟨φ, s, Cp, Sp, h⟩ := hTr
  intro τ hτ
  obtain ⟨ha, hb⟩ := Cells.cells_B1 T hT totS hC hJ B.τ₁ t s Cp Sp _ h τ hτ
  obtain ⟨hR, hS, hL⟩ := hM τ hτ
  exact ⟨hR, hS, hL, ha, Cells.B1b_twoC h.Cp_le hb⟩

/-- **`TrajObligationJB` ⇒ `TrajObligationJ`** (generic `BSData`; pattern of `trajObligation_of_jet`). Premises:
* `hT`, `hC`, `hJ` — the cell table (premises of `endgame_handOff'`);
* `hcont` — continuity of `beQ` on windows with `MemOthers` (`contOn_beQ_bsOfMod`);
* `hchart` — the crude level-0 transfer `s0` at level `r` ⇒ `|w′| ≤ r·0.0153 + 1.1·10⁻⁵` on `[34.25, 60]`, at
  times `τ` ending a window with `MemOthers` (`be0_window_bsOfMod`);
* `hinit` — a `TrajHyp` on `[τ₁, τ₁]` (hand-off data, `exists_trajHyp_τ₁_A15`);
* `himp` — `improve_statement` (used at the index `.b2core` only), `hr'` — its level `c′ ≤ r`, `hr` — `r + 10⁻³ < 1`;
* `hOJB` — the weaker obligation `TrajObligationJB`. -/
theorem trajObligationJ_of_be {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {K : BSConsts}
    {τmod : WithTop ℝ} {T : Cells.Table} {totS : Cells.Rhs} {r : ℝ} (hr : r + 1e-3 < 1)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hcont : ∀ σ : ℝ, B.τ₁ ≤ σ → (σ : WithTop ℝ) < τmod →
      (∀ τ ∈ Icc B.τ₁ σ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ) →
      ContinuousOn (beQ D B) (Icc B.τ₁ σ))
    (hchart : ∀ τ : ℝ, B.τ₁ ≤ τ → (τ : WithTop ℝ) < τmod →
      (∀ τ' ∈ Icc B.τ₁ τ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ') →
      (∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60, |B.vA τ y| + |dProf D (B.alpha τ) y'| ≤ r * 0.0153) →
      ∀ x ∈ Icc (34.25 : ℝ) 60, |wD1 (B.w D τ) x| ≤ r * 0.0153 + 1.1e-5)
    (hinit : ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS B.τ₁ B.τ₁ s Cp Sp (Cells.trajOf S D B φ))
    (himp : improve_statement S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τmod)
    (hr' : bsC' (Cells.bsConsts T B.τ₁ K) .b2core ≤ r)
    (hOJB : TrajObligationJB S D γ θ₀ B K τmod T totS) :
    TrajObligationJ S D γ θ₀ B K τmod T totS := by
  intro σ h1σ hσ hM
  have hlt : ∀ t, t ≤ σ → (t : WithTop ℝ) < τmod := fun t ht =>
    lt_of_le_of_lt (WithTop.coe_le_coe.2 ht) hσ
  have hr6 : (0.6 : ℝ) ≤ r := hr'
  have hr0 : 0 ≤ r := by linarith
  have hr2 : r < 2 := by linarith
  -- core: `BS(t)` ⇒ `q ≤ r + 10⁻³` on `[τ₁, t]`
  have hcore : ∀ t ∈ Icc B.τ₁ σ, Step3.BS S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) t →
      ∀ τ ∈ Icc B.τ₁ t, beQ D B τ ≤ r + 1e-3 := by
    intro t ht hbs τ hτ
    have hτσ : τ ≤ σ := hτ.2.trans ht.2
    have hq : qB2core D B τ ≤ r := (himp t (hlt t ht.2) hbs .b2core τ hτ).trans hr'
    unfold qB2core at hq
    have h1 := (le_max_left _ _).trans hq
    rw [supR_le_iff hr0 hr2] at h1
    have hs0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60,
        |B.vA τ y| + |dProf D (B.alpha τ) y'| ≤ r * 0.0153 := by
      intro y hy y' hy'
      have := h1 (y, y') ⟨hy, hy'⟩
      rwa [div_le_iff₀ (by norm_num)] at this
    have hwin : ∀ τ' ∈ Icc B.τ₁ τ, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ' :=
      fun τ' hτ' => (hM τ' ⟨hτ'.1, hτ'.2.trans hτσ⟩).1
    have hb := hchart τ hτ.1 (hlt τ hτσ) hwin hs0
    exact beQw_le_of (by linarith) (by linarith) fun x hx => by linarith [hb x hx]
  -- improvement: `q ≤ 1` on `[τ₁, t]` ⇒ `q ≤ r + 10⁻³` on `[τ₁, t]`
  have himpq : ∀ t ∈ Icc B.τ₁ σ, (∀ τ ∈ Icc B.τ₁ t, beQ D B τ ≤ 1) →
      ∀ τ ∈ Icc B.τ₁ t, beQ D B τ ≤ r + 1e-3 := by
    intro t ht hq
    have hMt : ∀ τ ∈ Icc B.τ₁ t, Cells.MemOthers S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) τ :=
      fun τ hτ => (hM τ ⟨hτ.1, hτ.2.trans ht.2⟩).1
    have hTr := hOJB t ht.1 (hlt t ht.2) fun τ hτ =>
      ⟨hMt τ hτ, (hM τ ⟨hτ.1, hτ.2.trans ht.2⟩).2, beQw_le_one_iff.1 (hq τ hτ)⟩
    exact hcore t ht (bs_of_trajHyp hT hC hJ hTr hMt)
  -- base: `q(τ₁) ≤ r + 10⁻³ < 1`
  have h1mem : B.τ₁ ∈ Icc B.τ₁ σ := ⟨le_rfl, h1σ⟩
  have hbs1 : Step3.BS S D γ θ₀ B (Cells.bsConsts T B.τ₁ K) B.τ₁ :=
    bs_of_trajHyp hT hC hJ hinit fun τ hτ => (hM τ ⟨hτ.1, hτ.2.trans h1σ⟩).1
  have h0 : beQ D B B.τ₁ ≤ r + 1e-3 := hcore B.τ₁ h1mem hbs1 B.τ₁ ⟨le_rfl, le_rfl⟩
  have hall := first_touch_real hr (hcont σ h1σ hσ fun τ hτ => (hM τ hτ).1) (lt_of_le_of_lt h0 hr) himpq
  exact hOJB σ h1σ hσ fun τ hτ => ⟨(hM τ hτ).1, (hM τ hτ).2, beQw_le_one_iff.1 (hall τ hτ)⟩

/-! ### Continuity of `beQ` along the modulation path -/

/-- **`beQ` is continuous on `[τ₁, σ]`** for modulation-built data (so for `bsCanon`). Same premises and route as
`contOn_jetQ_bsOfMod` (`U1_holds` + `supR_tip_continuousOn` with `Φ = |w′|/0.0153` on `[34.25, 60] ⊆ [−60, 60]`). -/
theorem contOn_beQ_bsOfMod (S : Shrinker) (D : SlowData6) (I : Set ℝ) (γ : ℝ × ℝ → ℂ) (θtip : ℝ)
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (τ₁ σ : ℝ) (P : ℝ → P4)
    {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ}
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemGS S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    ContinuousOn (beQ D.toSlowData (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend)) (Icc τ₁ σ) := by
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
  have hcd : Icc (34.25 : ℝ) 60 ⊆ Icc (-XS) XS :=
    Icc_subset_Icc (by unfold XS; norm_num) (by unfold XS; norm_num)
  exact supR_tip_continuousOn (B := B) hU hu hα hcd (fun _ _ b _ => |b| / 0.0153) (by fun_prop)

/-! ### The chart premise for modulation-built data -/

/-- **`700 ≤ Ymax(τ)`** at the end of a window `[τ₁, τ]` of the modulation path on which (F2) `|a| ≤ 10⁻⁶` holds
(`λ′ = −(¼ − a)λ ≤ 0`, `lam_le_of_path`). -/
theorem ymax_ge_700_window_bsOfMod {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ}
    {P : ℝ → P4} {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend τ : ℝ}
    (hsol : ∀ τ' ∈ Icc τ₁ τ, P τ' ∈ OMod S D I γ θtip ∧
      HasDerivWithinAt P (modField S D γ θtip (P τ')) (Ici τ₁) τ')
    (hF2 : ∀ τ' ∈ Icc τ₁ τ, MemF2 (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ') (hτ : τ₁ ≤ τ) :
    700 ≤ (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).Ymax τ := by
  set B := bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hd : ∀ τ' ∈ Icc τ₁ τ, HasDerivWithinAt (fun τ => (P τ).2.1)
      (-(1 / 4 - AMod S D γ θtip (P τ') 0) * (P τ').2.1) (Icc τ₁ τ) τ' := by
    intro τ' hτ'
    have hd' : HasDerivWithinAt P (modField S D γ θtip (P τ')) (Icc τ₁ τ) τ' :=
      (hsol τ' hτ').2.mono fun z hz => hz.1
    have hd2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ' hd'
    exact (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt τ' hd2
  have hpos : ∀ τ' ∈ Icc τ₁ τ, 0 < (P τ').2.1 := fun τ' hτ' => (hsol τ' hτ').1.1.2.1
  have hA : ∀ τ' ∈ Icc τ₁ τ, AMod S D γ θtip (P τ') 0 ≤ 1 / 4 := by
    intro τ' hτ'
    have h1 := (hF2 τ' hτ').1
    have e : B.a τ' = AMod S D γ θtip (P τ') 0 := by
      show AMod S D γ θtip (extPath τ₁ (modField S D γ θtip) P τ') 0 = _
      rw [extPath_of_le hτ'.1]
    rw [e] at h1
    linarith [(abs_le.1 h1).2]
  have hBlam : ∀ τ' ∈ Icc τ₁ τ, B.lam τ' = (P τ').2.1 := fun τ' hτ' => by
    show (B.P τ').lam = _; rw [bsOfMod_P_of_le hτ'.1]; try rfl
  have hmem : τ ∈ Icc τ₁ τ := ⟨hτ, le_rfl⟩
  have h1mem : τ₁ ∈ Icc τ₁ τ := ⟨le_rfl, hτ⟩
  have hl := lam_le_of_path hd hpos hA τ hmem
  refine ymax_ge_of_lam_le ?_ ?_
  · rw [hBlam τ hmem]; exact hpos τ hmem
  · show B.lam τ ≤ B.lam τ₁
    rw [hBlam τ hmem, hBlam τ₁ h1mem]; exact hl

/-- **The chart premise of `trajObligationJ_of_be` for modulation-built data** (`TipRay.be0_of_s0` at the end of a
window with `MemOthers`). -/
theorem be0_window_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {P : ℝ → P4} {u θ hy ϑ : ℝ × ℝ → ℝ}
    {ϑ₁ : ℝ → ℝ} {θend : ℝ} {K : BSConsts} (hγ : IsCDF I γ) {τ r : ℝ} (hτ : τ₁ ≤ τ)
    (hsol : ∀ τ' ∈ Icc τ₁ τ, P τ' ∈ OMod S D I γ θtip ∧
      HasDerivWithinAt P (modField S D γ θtip (P τ')) (Ici τ₁) τ')
    (hwin : ∀ τ' ∈ Icc τ₁ τ, Cells.MemOthers S D γ θtip (bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) K τ')
    (hs0 : ∀ y ∈ Icc (28 : ℝ) 60, ∀ y' ∈ Icc (28 : ℝ) 60,
      |(bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).vA τ y| +
        |dProf D ((bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).alpha τ) y'| ≤ r * 0.0153) :
    ∀ x ∈ Icc (34.25 : ℝ) 60,
      |wD1 ((bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).w D τ) x| ≤ r * 0.0153 + 1.1e-5 := by
  set B := bsOfMod S D γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hmem : τ ∈ Icc τ₁ τ := ⟨hτ, le_rfl⟩
  obtain ⟨⟨hGS, hG⟩, ⟨hB1c, -, hB2, -⟩, -⟩ := hwin τ hmem
  have ht : (B.P τ).t ∈ I := by
    rw [bsOfMod_P_of_le hτ]; exact (hsol τ hmem).1.1.1
  have hYm : 700 ≤ B.Ymax τ :=
    ymax_ge_700_window_bsOfMod hsol (fun τ' hτ' => (hwin τ' hτ').2.1.2.1) hτ
  exact TipRay.be0_of_s0 S hN hR hCo hγ ht hGS hG hYm hB1c.alpha hB2.f0 hs0

/-! ### The `bsCanon` form -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- **BeBox induction for `bsCanon`: `TrajObligationJB` ⇒ `TrajObligationJ`**, given `improve_statement` (DESIGN1
D1). Premises: flow (`hγ`, `hsym`), shrinker numbers (`htip`, `hN`, `hR`, `hCo`), the modulation solution clause
(`hτm`, `hsol`), the cell table (`hT`, `hC`, `hJ`), the `τ₁` datum `hinit` (`exists_trajHyp_τ₁_A15` for `A15`),
`improve`, and the weaker obligation. The level is `r = c′ = 0.6` (`bsC′ .b2core`). -/
theorem trajObligationJ_bsCanon_of_be (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hCo : ArmCoreS S)
    {K₀ : BSConsts} {T : Cells.Table} {totS : Cells.Rhs}
    (hτm : (τ₁ : EReal) < τm)
    (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
      P τ ∈ OMod S D.toSlowData I γ θtip ∧
        HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (hT : T.tableCheck = true) (hC : Cells.CellsCert totS T) (hJ : Cells.JointScaling totS)
    (hinit : ∃ (φ : ℝ → ℝ) (s Cp Sp : ℝ), Cells.TrajHyp T totS τ₁ τ₁ s Cp Sp
      (Cells.trajOf S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) φ))
    (himp : improve_statement S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend)
      (Cells.bsConsts T τ₁ K₀) (toWithTop τm))
    (hOJB : TrajObligationJB S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS) :
    TrajObligationJ S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K₀
      (toWithTop τm) T totS := by
  refine trajObligationJ_of_be (r := 0.6) (by norm_num) hT hC hJ ?_ ?_ hinit himp le_rfl hOJB
  · intro σ _ hσ hM
    have hs := hsol_window (D := D) hτm hsol hσ
    exact contOn_beQ_bsOfMod S D I γ θtip hγ hsym htip τ₁ σ P hs fun τ hτ => (hM τ hτ).1.1
  · intro τ hτ hτm' hwin hs0
    have hs := hsol_window (D := D) hτm hsol hτm'
    exact be0_window_bsOfMod S hN hR hCo hγ hτ hs hwin hs0

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Traj.beQw_le_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beQw_le_one_iff

/-- info: 'CWFlow.Hairclip.Traj.bs_of_trajHyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bs_of_trajHyp

/-- info: 'CWFlow.Hairclip.Traj.trajObligationJ_of_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajObligationJ_of_be

/-- info: 'CWFlow.Hairclip.Traj.contOn_beQ_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contOn_beQ_bsOfMod

/-- info: 'CWFlow.Hairclip.Traj.ymax_ge_700_window_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ymax_ge_700_window_bsOfMod

/-- info: 'CWFlow.Hairclip.Traj.be0_window_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms be0_window_bsOfMod

/-- info: 'CWFlow.Hairclip.Traj.trajObligationJ_bsCanon_of_be' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trajObligationJ_bsCanon_of_be

end CWFlow.Hairclip.Traj
