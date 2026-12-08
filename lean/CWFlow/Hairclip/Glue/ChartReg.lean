import CWFlow.Hairclip.Glue.HandOffInst
import CWFlow.Hairclip.U1P.U1DV
import CWFlow.Hairclip.Toolkit2.WindowSobolev

/-!
# Chart regularity: `smooth_input`, the canonical chart family, and the `τ₁` residuals of G6b

`GAPS.md`, "Lemma U open inputs" (`smooth_input`) and the `τ₁` residuals of `Glue/HandOffInst.lean`.

## 1. The later chart family
`bsOfMod`/`bsOfHandOff` take the chart functions `u, θ, h, ϑ` for `τ ≠ τ₁` as free parameters. No existing
construction produces them from the path alone without a (G)/(GS) hypothesis at `τ` (that existence is
Lemma G / GS-2, i.e. the bootstrap member `Reg`). What *is* canonical:
* **`bsCanon`**: the hand-off witnesses at `τ₁` and, for `τ ≠ τ₁`, a `Classical.epsilon` choice of a (GS)+(G)
  witness (`RegWit`) at the frame `B.P τ`, top `B.Ymax τ` (both depend on the path only). Then
  `MemReg (bsCanon …) τ` follows from the existence of any witness plus the chart-free `OMembersAt`
  (`memReg_bsCanon_of_wit`), in particular from `MemReg` for **any** other chart family on the same path
  (`memReg_bsCanon_of_bsOfMod`). At `τ₁` it is the hand-off (`handOffId_bsCanon`; `gsU_eq_of_handOff`).
* The slope `B.f` on the region `14 ≤ y ≤ Ymax` does not depend on the choice at all: U-1 (d) (`U1dVConcl.unique`)
  identifies `h(τ, ·)` with the U-1 family `H(τ, ·)` for every (G)-witness.

## 2. `smooth_input`
`smooth_input_bsOfMod`: for `B = bsOfMod … P …` (any chart parameters, so also `bsOfHandOff`, `bsCanon`) and
`τ₁ ≤ σ`, from `Num.TipS`, `IsCDF I γ`, `SymAbout I γ θtip`, `SigmaTipBox S`, the `modulation_bc` solution clause on
`[τ₁, σ]`, `B.a ≤ ¼` (e.g. from F2) and `MemReg` on `[τ₁, σ]`. The case `σ = τ₁` is the time slice
(`fexp_slice_of_memG`, via WP-19e `rayChart_familyV` on the constant family; no path needed).

## 3. The `τ₁` residuals of G6b (from the hand-off and `IsCDF`, `t₁ ∈ I` only)
`smooth_input_τ₁_of_handOff`; integrability `hint` of `memB2_energy_τ₁` (`shell_integrable_τ₁`); the 1D Sobolev step
`sup_{[14,700]} |f(τ₁) − U(α₁, ·)| ≤ 0.02` from (H2)+(H2f), `j = 0, 1` (`sup_v_τ₁`; true value ≈ 0.0114), hence
`|f(τ₁)| ≤ ½` and `init_reg_statement` (`init_reg_of_handOff_flow`), `memB2_energy_τ₁_flow`,
`init_late_of_handOff_launch_flow`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1

/-! ### Generic 1D facts -/

theorem iteratedDerivWithin_Icc_eq {g : ℝ → ℝ} {a b x : ℝ} (n : ℕ) (hx : x ∈ Ioo a b) :
    iteratedDerivWithin n g (Icc a b) x = iteratedDeriv n g x := by
  have e : iteratedDerivWithin n g (Icc a b) x = iteratedDerivWithin n g (Icc a b ∩ Ioo a b) x := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_inter_open isOpen_Ioo hx]
  rw [e, inter_eq_right.2 Ioo_subset_Icc_self]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

theorem intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : EqOn f g (Ioo a b)) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo] at hf ⊢
  exact hf.congr_fun h measurableSet_Ioo

/-- The `(28/y)`-weighted integrand of every level is integrable when `v ∘ exp` is smooth on the closed interval
(the endpoint values of `sDer j v` are junk, the integrand agrees a.e. with a continuous one). -/
theorem shell_integrable {v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc a b)) (j : ℕ) :
    IntervalIntegrable (fun s => 28 / Real.exp s * sDer j v s ^ 2) volume a b := by
  have hc : ContinuousOn (fun s => 28 / Real.exp s *
      iteratedDerivWithin j (fun s => v (Real.exp s)) (Icc a b) s ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (continuousOn_const.div Real.continuous_exp.continuousOn fun s _ => (Real.exp_pos s).ne').mul
      ((hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)).pow 2)
  refine intervalIntegrable_congr_Ioo hab.le hc.intervalIntegrable fun s hs => ?_
  simp only [sDer, iteratedDerivWithin_Icc_eq j hs]

/-! ### Smoothness of a slope from a ray chart of a smooth curve (time slice) -/

/-- The flow curve in a frame with `t ∈ I` is smooth. -/
theorem curve_contDiff {I : Set ℝ} {γ : ℝ × ℝ → ℂ} (hγ : IsCDF I γ) {P : FramePt} (ht : P.t ∈ I) :
    ContDiff ℝ ∞ (P.curve γ) := by
  have h1 : ContDiff ℝ ∞ (fun θ => γ (P.t, θ)) := contDiff_iff_contDiffAt.2 fun θ =>
    (hγ.smooth.contDiffAt ((hγ.isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ θ⟩)).comp θ
      (contDiffAt_const.prodMk contDiffAt_id : ContDiffAt ℝ ∞ (fun θ : ℝ => (P.t, θ)) θ)
  show ContDiff ℝ ∞ (fun θ => (γ (P.t, θ) - (P.xi : ℂ)) / (P.lam : ℂ))
  exact (h1.sub contDiff_const).div_const _

/-- A ray chart of a smooth curve extends to a smooth function on an open set around `{0} × [14, Y]`
(WP-19e `rayChart_familyV` for the constant family; both orientations via `rayChart_reflect`). -/
theorem ray_slice_family {S : Shrinker} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {Y : ℝ} {h ϑ : ℝ → ℝ}
    (hY : yG0 < Y) (hr : IsRayChart S c yG0 Y h ϑ) :
    ∃ (W : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ), IsOpen W ∧ ContDiffOn ℝ ∞ H W ∧
      ∀ y ∈ Icc yG0 Y, ((0 : ℝ), y) ∈ W ∧ H (0, y) = h y := by
  have key : ∀ (c' : ℝ → ℂ) (ϑ' : ℝ → ℝ), ContDiff ℝ ∞ c' → IsRayChart S c' yG0 Y h ϑ' →
      MonotoneOn ϑ' (Icc yG0 Y) → ∃ (W : Set (ℝ × ℝ)) (H : ℝ × ℝ → ℝ), IsOpen W ∧ ContDiffOn ℝ ∞ H W ∧
        ∀ y ∈ Icc yG0 Y, ((0 : ℝ), y) ∈ W ∧ H (0, y) = h y := by
    intro c' ϑ' hc' hr' hm
    obtain ⟨W, Θ, H, hWo, hKW, -, hH, -, hEq⟩ := rayChart_familyV (S := S) (Γ := fun p => c' p.2)
      (U := univ) (Y₀ := yG0) (ta := 0) (tb := 0) (h := fun p => h p.2) (ϑ := fun p => ϑ' p.2)
      (Yt := fun _ => Y) isOpen_univ (hc'.comp contDiff_snd).contDiffOn (fun _ _ => hY) continuousOn_const
      le_rfl (fun _ _ => hr') (fun _ _ => mem_univ _) (fun _ _ => hm)
      (continuousOn_const : ContinuousOn (fun _ : ℝ => ϑ' yG0) _)
    exact ⟨W, H, hWo, hH, fun y hy =>
      ⟨hKW ⟨⟨le_rfl, le_rfl⟩, hy⟩, (hEq ((0 : ℝ), y) ⟨⟨le_rfl, le_rfl⟩, hy⟩).2⟩⟩
  rcases hr.ϑ_contDiffOn.continuousOn.strictMonoOn_of_injOn_Icc' hY.le hr.ϑ_injOn with hm | ha
  · exact key c ϑ hc hr hm.monotoneOn
  · exact key (fun z => c (-z)) (fun y => -ϑ y) (hc.comp contDiff_neg) (rayChart_reflect hr)
      fun a ha' b hb hab => neg_le_neg (ha.antitoneOn ha' hb hab)

theorem exp_mem_Icc_of_log {Y s : ℝ} (hY : 0 < Y) (hs : s ∈ Icc (Real.log 14) (Real.log Y)) :
    Real.exp s ∈ Icc yG0 Y := by
  refine ⟨?_, ?_⟩
  · have := Real.exp_le_exp.2 hs.1; rwa [Real.exp_log (by norm_num)] at this
  · have := Real.exp_le_exp.2 hs.2; rwa [Real.exp_log hY] at this

/-- **The slope of a ray chart of a smooth curve is smooth in `s = ln y`** on the closed chart range. -/
theorem slope_exp_contDiffOn {S : Shrinker} {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) {Y : ℝ} {h ϑ : ℝ → ℝ}
    (hY : yG0 < Y) (hr : IsRayChart S c yG0 Y h ϑ) :
    ContDiffOn ℝ ∞ (fun s => slopeOf Y h (Real.exp s)) (Icc (Real.log 14) (Real.log Y)) := by
  obtain ⟨W, H, hWo, hH, hyW⟩ := ray_slice_family hc hY hr
  have hY0 : (0 : ℝ) < Y := lt_trans (by norm_num [yG0]) hY
  have hfeq : ∀ y ∈ Icc yG0 Y, slopeOf Y h y = pθ H (0, y) := by
    intro y hy
    have hd : DifferentiableAt ℝ H (0, y) :=
      (hH.contDiffAt (hWo.mem_nhds (hyW y hy).1)).differentiableAt (by simp)
    have h1 : HasDerivWithinAt h (pθ H (0, y)) (Icc yG0 Y) y :=
      (hasDerivAt_pθ hd).hasDerivWithinAt.congr_of_mem (fun z hz => (hyW z hz).2.symm) hy
    exact h1.derivWithin (uniqueDiffOn_Icc hY y hy)
  have hmaps : MapsTo (fun s => ((0 : ℝ), Real.exp s)) (Icc (Real.log 14) (Real.log Y)) W :=
    fun s hs => (hyW _ (exp_mem_Icc_of_log hY0 hs)).1
  exact ((contDiffOn_pθ hWo hH).comp (contDiff_const.prodMk Real.contDiff_exp).contDiffOn hmaps).congr
    fun s hs => hfeq _ (exp_mem_Icc_of_log hY0 hs)

/-- **Time slice**: member G at `τ` and `t(τ) ∈ I` give `f(τ) ∘ exp` smooth on `[ln 14, ln Ymax(τ)]`. -/
theorem fexp_slice_of_memG {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ : ℝ}
    (hγ : IsCDF I γ) (ht : (B.P τ).t ∈ I) (hY : yG0 < B.Ymax τ) (hG : MemG S γ θ₀ B τ) :
    ContDiffOn ℝ ∞ (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log (B.Ymax τ))) :=
  slope_exp_contDiffOn (curve_contDiff hγ ht) hY hG.1.ray

/-- `smooth_input` at `τ₁` is the time slice at `τ₁`. -/
theorem smooth_input_τ₁_of_slice {B : BSData}
    (hs : ContDiffOn ℝ ∞ (fun s => B.f B.τ₁ (Real.exp s)) (Icc (Real.log 14) (Real.log (B.Ymax B.τ₁)))) :
    LemmaU.smooth_input B B.τ₁ := by
  unfold LemmaU.smooth_input
  have key : ∀ q ∈ {q : ℝ × ℝ | q.1 ∈ Icc B.τ₁ B.τ₁ ∧ q.2 ∈ Icc (Real.log 14) (Real.log (B.Ymax q.1))},
      q.1 = B.τ₁ := fun q hq => le_antisymm hq.1.2 hq.1.1
  refine (hs.comp contDiff_snd.contDiffOn fun q hq => ?_).congr fun q hq => ?_
  · have := hq.2; rw [key q hq] at this; exact this
  · simp only [Function.comp, key q hq]

theorem smooth_input_mono {B : BSData} {σ σ' : ℝ} (h : LemmaU.smooth_input B σ') (hσ : σ ≤ σ') :
    LemmaU.smooth_input B σ :=
  h.mono fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans hσ⟩, hq.2⟩

/-! ### 2. `smooth_input` along the modulation path -/

/-- **Lemma U input `smooth_input`** for bootstrap data built on the modulation path (any chart parameters). -/
theorem smooth_input_bsOfMod (S : Shrinker) (hN : Hairclip.Num.TipS S) (D : SlowData6) (I : Set ℝ)
    (γ : ℝ × ℝ → ℂ) (θtip : ℝ) (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S)
    (τ₁ σ : ℝ) (P : ℝ → P4) {u θ hy ϑ : ℝ × ℝ → ℝ} {ϑ₁ : ℝ → ℝ} {θend : ℝ} (hle : τ₁ ≤ σ)
    (hsol : ∀ τ ∈ Icc τ₁ σ, P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)
    (ha : ∀ τ ∈ Icc τ₁ σ, (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend).a τ ≤ 1 / 4)
    (hreg : ∀ τ ∈ Icc τ₁ σ, MemReg S γ θtip (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) τ) :
    LemmaU.smooth_input (bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend) σ := by
  set B := bsOfMod S D.toSlowData γ θtip τ₁ P u θ hy ϑ ϑ₁ θend with hB
  have hP : ∀ τ ∈ Icc τ₁ σ, B.P τ = ⟨(P τ).1, (P τ).2.1, (P τ).2.2.1, (P τ).2.2.2⟩ := fun τ hτ => by
    show toFP (extPath τ₁ _ P τ) = _; rw [extPath_of_le hτ.1]; rfl
  rcases hle.lt_or_eq with hlt | heq
  · have ha' : ∀ τ ∈ Icc τ₁ σ, AMod S D.toSlowData γ θtip (P τ) 0 ≤ 1 / 4 := fun τ hτ => by
      have := ha τ hτ
      simp only [hB, bsOfMod] at this
      rwa [extPath_of_le hτ.1] at this
    exact (f_smoothV_of_modulation S hN D I γ θtip hγ hsym htip P τ₁ σ hlt hsol ha' rfl hP hreg).2
  · subst heq
    have hτ : τ₁ ∈ Icc τ₁ τ₁ := ⟨le_rfl, le_rfl⟩
    have hO := (hsol τ₁ hτ).1
    have hl : B.lam B.τ₁ ≠ 0 := by
      show (B.P τ₁).lam ≠ 0; rw [hP τ₁ hτ]; exact hO.1.2.1.ne'
    have hY : B.Ymax B.τ₁ = 700 := by
      show 700 * B.lam B.τ₁ / B.lam B.τ₁ = 700; field_simp
    refine smooth_input_τ₁_of_slice (fexp_slice_of_memG hγ ?_ (by rw [hY]; norm_num [yG0]) (hreg τ₁ hτ).2)
    show (B.P τ₁).t ∈ I; rw [hP τ₁ hτ]; exact hO.1.1

/-- The premise `ha` from member (F2) (`|a| ≤ 10⁻⁶`, part of `BS`). -/
theorem a_le_quarter_of_F2 {B : BSData} {τ : ℝ} (h : MemF2 B τ) : B.a τ ≤ 1 / 4 :=
  (abs_le.1 h.1).2.trans (by norm_num)

/-! ### 1. The canonical chart family -/

/-- A (GS) + (G) witness at the frame `Q` with top `Y` (the chart part of `MemReg`). -/
def RegWit (S : Shrinker) (γ : ℝ × ℝ → ℂ) (θ₀ : ℝ) (Q : FramePt) (Y : ℝ)
    (w : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  GSOf S (Q.curve γ) θ₀ (1 / 2) 1 w.1 w.2.1 ∧ IsCharts S (Q.curve γ) θ₀ Y w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
    ∀ y ∈ Icc yG0 Y, |slopeOf Y w.2.2.1 y| ≤ 1 / 2

/-- The chosen witness at time `τ` (frame and top of the modulation path; independent of any chart choice). -/
def canonWit (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ τ₁ : ℝ) (P : ℝ → P4) (τ : ℝ) :
    (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  Classical.epsilon (RegWit S γ θ₀ ((bsOfMod S D γ θ₀ τ₁ P 0 0 0 0 0 0).P τ)
    ((bsOfMod S D γ θ₀ τ₁ P 0 0 0 0 0 0).Ymax τ))

/-- **The canonical bootstrap data**: hand-off witnesses at `τ₁`, the chosen (GS)+(G) witness for `τ ≠ τ₁`. -/
def bsCanon (S : Shrinker) (D : SlowData) (γ : ℝ × ℝ → ℂ) (θ₀ τ₁ : ℝ) (P : ℝ → P4) (u θ h ϑ : ℝ → ℝ)
    (θend : ℝ) : BSData :=
  bsOfHandOff S D γ θ₀ τ₁ P (fun p => (canonWit S D γ θ₀ τ₁ P p.1).1 p.2)
    (fun p => (canonWit S D γ θ₀ τ₁ P p.1).2.1 p.2) (fun p => (canonWit S D γ θ₀ τ₁ P p.1).2.2.1 p.2)
    (fun p => (canonWit S D γ θ₀ τ₁ P p.1).2.2.2 p.2) u θ h ϑ θend

section canon

variable {S : Shrinker} {D : SlowData} {γ : ℝ × ℝ → ℂ} {θ₀ τ₁ : ℝ} {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

theorem handOffId_bsCanon {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) :
    HandOffId (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend) P₁ u θ h ϑ θend :=
  handOffId_bsOfHandOff hP

/-- **`MemReg` for the canonical data at `τ ≠ τ₁`** from the mere existence of a witness at the path frame and the
chart-free `OMembersAt`. -/
theorem memReg_bsCanon_of_wit {τ : ℝ} (hτ : τ ≠ τ₁)
    (hw : ∃ w, RegWit S γ θ₀ ((bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).P τ)
      ((bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).Ymax τ) w)
    (hO : OMembersAt γ (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).t1 (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).lam1
      (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).ϑ₁ (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).θend
      ((bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend).P τ).t) :
    MemReg S γ θ₀ (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend) τ := by
  set B := bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend
  have hs : RegWit S γ θ₀ (B.P τ) (B.Ymax τ) (canonWit S D γ θ₀ τ₁ P τ) := Classical.epsilon_spec hw
  have e1 : B.uAt τ = (canonWit S D γ θ₀ τ₁ P τ).1 := funext fun x =>
    spliceAt_of_ne hτ u (fun p : ℝ × ℝ => (canonWit S D γ θ₀ τ₁ P p.1).1 p.2) x
  have e2 : (fun x => B.θ (τ, x)) = (canonWit S D γ θ₀ τ₁ P τ).2.1 := funext fun x =>
    spliceAt_of_ne hτ θ (fun p : ℝ × ℝ => (canonWit S D γ θ₀ τ₁ P p.1).2.1 p.2) x
  have e3 : (fun y => B.h (τ, y)) = (canonWit S D γ θ₀ τ₁ P τ).2.2.1 := funext fun x =>
    spliceAt_of_ne hτ h (fun p : ℝ × ℝ => (canonWit S D γ θ₀ τ₁ P p.1).2.2.1 p.2) x
  have e4 : (fun y => B.ϑ (τ, y)) = (canonWit S D γ θ₀ τ₁ P τ).2.2.2 := funext fun x =>
    spliceAt_of_ne hτ ϑ (fun p : ℝ × ℝ => (canonWit S D γ θ₀ τ₁ P p.1).2.2.2 p.2) x
  refine ⟨?_, ?_, fun y hy => ?_, hO⟩
  · unfold MemGS; rw [e1, e2]; exact hs.1
  · show IsCharts S ((B.P τ).curve γ) θ₀ (B.Ymax τ) (B.uAt τ) (fun x => B.θ (τ, x)) (fun y => B.h (τ, y))
      (fun y => B.ϑ (τ, y))
    rw [e1, e2, e3, e4]; exact hs.2.1
  · show |slopeOf (B.Ymax τ) (fun y => B.h (τ, y)) y| ≤ 1 / 2
    rw [e3]; exact hs.2.2 y hy

/-- **The canonical choice is at least as good as any other**: `MemReg` at `τ ≠ τ₁` for any chart family on the
same path (and the same `(H5)` data) gives `MemReg` for `bsCanon`. -/
theorem memReg_bsCanon_of_bsOfMod {τ : ℝ} (hτ : τ ≠ τ₁) {U Θ Hy Th : ℝ × ℝ → ℝ}
    (hreg : MemReg S γ θ₀ (bsOfMod S D γ θ₀ τ₁ P U Θ Hy Th ϑ θend) τ) :
    MemReg S γ θ₀ (bsCanon S D γ θ₀ τ₁ P u θ h ϑ θend) τ :=
  memReg_bsCanon_of_wit hτ ⟨((bsOfMod S D γ θ₀ τ₁ P U Θ Hy Th ϑ θend).uAt τ, fun x => Θ (τ, x),
    fun y => Hy (τ, y), fun y => Th (τ, y)), hreg.1, hreg.2.1, hreg.2.2.1⟩ hreg.2.2.2

end canon

/-! ### 3. The `τ₁` residuals of G6b -/

section tau1

variable {S : Shrinker} {D : SlowData} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {P₁ : FramePt}
  {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

/-- `v(τ₁) ∘ exp = (f(τ₁) − U(α₁, ·)) ∘ exp` is smooth on `[ln 14, ln 700]`. -/
theorem vexp_τ₁_contDiffOn (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    ContDiffOn ℝ ∞ (fun s => (fun y => slopeOf 700 h y - Uprof P₁.alpha y) (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) := by
  have hU : ContDiff ℝ ∞ (fun s => Uprof P₁.alpha (Real.exp s)) := by
    unfold Uprof
    exact contDiff_const.mul (Real.contDiff_exp.rpow contDiff_const fun s => (Real.exp_pos s).ne')
  exact (slope_exp_contDiffOn (curve_contDiff hγ ht) (by norm_num [yG0]) H.charts.ray).sub hU.contDiffOn

/-- **Residual `hint` of `memB2_energy_τ₁`** (all levels `j`). -/
theorem shell_integrable_τ₁ (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (j : ℕ) : IntervalIntegrable (fun s => 28 / Real.exp s *
      sDer j (fun y => slopeOf 700 h y - Uprof P₁.alpha y) s ^ 2) volume (Real.log 14) (Real.log 700) :=
  shell_integrable (Real.log_lt_log (by norm_num) (by norm_num)) (vexp_τ₁_contDiffOn hγ ht H) j

/-- Unweighted energy on `[ln 14, ln 700]` `≤ 25 (H₂ + H₂^f)` shell energies (`28/y ≥ 1/25` for `y ≤ 700`). -/
theorem unweighted_le_shells {v : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700))) (j : ℕ) :
    ∫ s in Real.log 14..Real.log 700,
        iteratedDerivWithin j (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) s ^ 2
      ≤ 25 * (shellE v j 14 60 + shellE v j 60 700) := by
  have hab : Real.log 14 < Real.log 700 := Real.log_lt_log (by norm_num) (by norm_num)
  have h1 : Real.log 14 ≤ Real.log 60 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : Real.log 60 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have hint := shell_integrable hab hg j
  have hadd : shellE v j 14 60 + shellE v j 60 700 =
      ∫ s in Real.log 14..Real.log 700, 28 / Real.exp s * sDer j v s ^ 2 := by
    unfold shellE
    refine intervalIntegral.integral_add_adjacent_intervals (hint.mono_set ?_) (hint.mono_set ?_)
    · rw [uIcc_of_le h1, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc_right h2
    · rw [uIcc_of_le h2, uIcc_of_le (h1.trans h2)]; exact Icc_subset_Icc_left h1
  have hc : ContinuousOn (fun s => iteratedDerivWithin j (fun s => v (Real.exp s))
      (Icc (Real.log 14) (Real.log 700)) s ^ 2) (uIcc (Real.log 14) (Real.log 700)) := by
    rw [uIcc_of_le hab.le]
    exact (hg.continuousOn_iteratedDerivWithin (m := j) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)).pow 2
  rw [hadd, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hab.le hc.intervalIntegrable (hint.const_mul 25)
    fun s hs => ?_
  rw [iteratedDerivWithin_Icc_eq j hs]
  have hs7 : Real.exp s ≤ 700 := by
    have := Real.exp_le_exp.2 hs.2.le; rwa [Real.exp_log (by norm_num)] at this
  have hq : 1 ≤ 700 / Real.exp s := by rw [le_div_iff₀ (Real.exp_pos s)]; linarith
  have hX : 0 ≤ iteratedDeriv j (fun s => v (Real.exp s)) s ^ 2 := sq_nonneg _
  have e : 25 * (28 / Real.exp s * sDer j v s ^ 2) =
      700 / Real.exp s * iteratedDeriv j (fun s => v (Real.exp s)) s ^ 2 := by
    simp only [sDer]; ring
  rw [e]; nlinarith

/-- **1D Sobolev at `τ₁`**: `sup_{[14,700]} |f(τ₁) − U(α₁, ·)| ≤ 0.02` from (H2) and (H2f) at levels `j = 0, 1`
(unweighted energies `≤ 25·(10⁻⁸ + 10⁻⁶)`, `≤ 25·(10⁻⁶ + 5·10⁻⁶)` on an interval of length `ln 50 ≥ 0.98`). -/
theorem sup_v_τ₁ (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    ∀ y ∈ Icc yG0 700, |slopeOf 700 h y - Uprof P₁.alpha y| ≤ 0.02 := by
  set v : ℝ → ℝ := fun y => slopeOf 700 h y - Uprof P₁.alpha y with hv
  have hg : ContDiffOn ℝ ∞ (fun s => v (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    vexp_τ₁_contDiffOn hγ ht H
  have hE0 := unweighted_le_shells (v := v) hg 0
  have hE1 := unweighted_le_shells (v := v) hg 1
  set a := Real.log 14
  set b := Real.log 700
  have hab : a < b := Real.log_lt_log (by norm_num) (by norm_num)
  set G1 := iteratedDerivWithin 1 (fun s => v (Real.exp s)) (Icc a b)
  have hG1c : ContinuousOn G1 (Icc a b) :=
    hg.continuousOn_iteratedDerivWithin (m := 1) (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)
  have dG : ∀ z ∈ Ioo a b, HasDerivAt (fun s => v (Real.exp s)) (G1 z) z := fun z hz => by
    have hd : DifferentiableAt ℝ (fun s => v (Real.exp s)) z :=
      (hg.contDiffAt (Icc_mem_nhds hz.1 hz.2)).differentiableAt (by simp)
    show HasDerivAt _ (iteratedDerivWithin 1 _ (Icc a b) z) z
    rw [iteratedDerivWithin_Icc_eq 1 hz, iteratedDeriv_one]; exact hd.hasDerivAt
  rw [iteratedDerivWithin_zero] at hE0
  have h20 : shellE v 0 14 60 ≤ 1e-8 := H.h2 0 (by norm_num)
  have h2f0 : shellE v 0 60 700 ≤ 1e-6 := H.h2f 0 (by norm_num)
  have h21 : shellE v 1 14 60 ≤ 1e-6 := H.h2 1 (by norm_num)
  have h2f1 : shellE v 1 60 700 ≤ 5e-6 := H.h2f 1 (by norm_num)
  have hB0 : (∫ s in a..b, v (Real.exp s) ^ 2) ≤ 25 * (1e-8 + 1e-6) := by linarith
  have hB1 : (∫ s in a..b, G1 s ^ 2) ≤ 25 * (1e-6 + 5e-6) := by linarith
  have hS := Toolkit2.abs_le_of_energy hab hg.continuousOn hG1c dG hB0 hB1
  have hlen : (0.98 : ℝ) ≤ b - a := by
    have e : b - a = Real.log 50 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 50 by norm_num)
    rw [e]; norm_num at this ⊢; linarith
  have hq : 25 * (1e-8 + 1e-6) / (b - a) ≤ 3e-5 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsq : √(25 * (1e-8 + 1e-6) * (25 * (1e-6 + 5e-6))) ≤ 1e-4 := by
    rw [show (1e-4 : ℝ) = √((1e-4) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have htot : √(25 * (1e-8 + 1e-6) / (b - a) + 2 * √(25 * (1e-8 + 1e-6) * (25 * (1e-6 + 5e-6)))) ≤ 0.02 := by
    rw [show (0.02 : ℝ) = √((0.02) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  intro y hy
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num [yG0]) hy.1
  have hs : Real.log y ∈ Icc a b :=
    ⟨Real.log_le_log (by norm_num) (by have := hy.1; norm_num [yG0] at this; exact this),
      Real.log_le_log hy0 hy.2⟩
  have := (hS _ hs).trans htot
  rwa [Real.exp_log hy0] at this

/-- **`|f(τ₁)| ≤ ½` on `[14, 700]`** (the OPEN premise of `memG_τ₁_of_handOff` / `init_reg_of_handOff`). -/
theorem slope_half_τ₁ (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) :
    ∀ y ∈ Icc yG0 700, |slopeOf 700 h y| ≤ 1 / 2 :=
  slope_half_of_sup H.h1_alpha fun y hy => (sup_v_τ₁ hγ ht H y hy).trans (by norm_num)

variable {B : BSData} {K : BSConsts}

/-- **`init_reg`** from the hand-off and the flow (`IsCDF`, `t₁ ∈ I`); no further premise. -/
theorem init_reg_of_handOff_flow (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) : init_reg_statement S γ θ₀ B :=
  init_reg_of_handOff hI H (slope_half_τ₁ hγ ht H)

/-- **Lemma U input `smooth_input` at `τ₁`** from the hand-off and the flow. -/
theorem smooth_input_τ₁_of_handOff (hI : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hγ : IsCDF I γ) (ht : P₁.t ∈ I) :
    LemmaU.smooth_input B B.τ₁ := by
  refine smooth_input_τ₁_of_slice ?_
  rw [f_τ₁_of_handOff hI H, Ymax_τ₁_of_handOff hI H]
  exact slope_exp_contDiffOn (curve_contDiff hγ ht) (by norm_num [yG0]) H.charts.ray

/-- **The energy part of B2′ at `τ₁`**, residual only the (K6) numbers. -/
theorem memB2_energy_τ₁_flow (hI : HandOffId B P₁ u θ h ϑ θend) (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend)
    (hγ : IsCDF I γ) (ht : P₁.t ∈ I) (hK6 : ∀ j < 3, H2thr j + H2fthr j ≤ 2 * K.Eh j) :
    ∀ j < 3, energyA (B.vA B.τ₁) j ≤ 2 * K.Eh j :=
  memB2_energy_τ₁ hI H hK6 fun j _ => shell_integrable_τ₁ hγ ht H j

/-- **`init_late`** from `launch_statement` (G2), `NumU` and `0 ≤ C0_k`; `smooth_input` at `τ₁` discharged. -/
theorem init_late_of_handOff_launch_flow {NumU : Prop} (hI : HandOffId B P₁ u θ h ϑ θend)
    (H : HandOffWith S D γ θ₀ P₁ u θ h ϑ θend) (hγ : IsCDF I γ) (ht : P₁.t ∈ I)
    (hL : LemmaU.launch_statement NumU B K) (hNum : NumU) (hC0 : 0 ≤ K.C0 1 ∧ 0 ≤ K.C0 2) :
    init_late_statement γ B K :=
  init_late_of_handOff_launch hI H hL hNum (smooth_input_τ₁_of_handOff hI H hγ ht) hC0

end tau1

/-- info: 'CWFlow.Hairclip.Glue.slope_exp_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slope_exp_contDiffOn

/-- info: 'CWFlow.Hairclip.Glue.smooth_input_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smooth_input_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.memReg_bsCanon_of_bsOfMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memReg_bsCanon_of_bsOfMod

/-- info: 'CWFlow.Hairclip.Glue.sup_v_τ₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sup_v_τ₁

/-- info: 'CWFlow.Hairclip.Glue.init_reg_of_handOff_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_reg_of_handOff_flow

/-- info: 'CWFlow.Hairclip.Glue.smooth_input_τ₁_of_handOff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smooth_input_τ₁_of_handOff

/-- info: 'CWFlow.Hairclip.Glue.memB2_energy_τ₁_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memB2_energy_τ₁_flow

/-- info: 'CWFlow.Hairclip.Glue.init_late_of_handOff_launch_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init_late_of_handOff_launch_flow

end CWFlow.Hairclip.Glue
