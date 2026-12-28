import CWFlow.Hairclip.HJWN.Assemble
import CWFlow.Hairclip.HJW.Phi
import CWFlow.Hairclip.Cells.Statement
import CWFlow.Hairclip.Cells.TotSMono

/-!
# REDUX R11 (review R_LEAN23 F-3): `CellsCert` from a certificate on compact boxes

`CellsCert` (`Cells/Statement.lean`) quantifies over states with unbounded `D₄, V₄` (`lyap` does not contain them) and
over `0 ≤ α ≤ aup`. `CellN` is the split form, as in `HJWN/Defs.lean`: at `α = aup` only,
* `box`: the bound of the cell on the compact set `lo ≤ Λ ≤ hi`, `rad2 ≤ q² hi`;
* `rad`: on the compact set `lo ≤ Λ ≤ hi`, `rad2 = q² hi`: `H + L ≤ ½ q² hi`.
`cellsCert_of_N : CellsCertN T → CellsCert totS T` is proved for every table: monotonicity in `α` (`TotSMono`), the radial lemma
`H, L` of degree `≤ 2` in `(D₄, V₄)` (`hH_rad`, `totS_L_rad`), and the exact `½ rad2` part of `NEG`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Redux

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells CWFlow.Hairclip.HJW CWFlow.Hairclip.HJWN

/-- The cut in the unbounded directions, `rad2 ≤ q² hi`, `q = 256` (as `HJWN.qU`). -/
def qCell : ℚ := 256

/-- `rad2` at the cut. -/
def cellQ2 (c : Cell) : ℝ := (qCell : ℝ) ^ 2 * (c.hi : ℝ)

/-- **[N] One cell, compact form.** -/
structure CellN (F0 : ℝ) (c : Cell) : Prop where
  hi_pos : 0 < c.hi
  box : ∀ x : VState, x.Nonneg → (c.lo : ℝ) ≤ lyap x → lyap x ≤ (c.hi : ℝ) → rad2 x ≤ cellQ2 c →
    totS (c.aup : ℝ) x + F0 ≤ (c.U : ℝ) * lyap x
  rad : ∀ x : VState, x.Nonneg → (c.lo : ℝ) ≤ lyap x → lyap x ≤ (c.hi : ℝ) → rad2 x = cellQ2 c →
    HJWN.hH (c.aup : ℝ) x + totS_L (c.aup : ℝ) (normsOfVState x) ≤ 1 / 2 * cellQ2 c

/-- The anchor of the tail as a cell. -/
def anchorCell (t : Tail) : Cell := ⟨t.astar, t.lo, t.hi, t.Us⟩

/-- **[N] The cell certificate in compact form.** -/
structure CellsCertN (T : Table) : Prop where
  march : ∀ s ∈ T.steps, CellN (T.F0 : ℝ) s.cell
  anchor : CellN 0 (anchorCell T.tail)

theorem totS_split (a : ℝ) (x : VState) :
    totS a x = HJWN.hH a x + totS_L a (normsOfVState x) - totS_NEG (normsOfVState x) := rfl

theorem totS_NEG_radSmul (lam : ℝ) (y : VState) :
    totS_NEG (normsOfVState (radSmul lam y))
      = totS_NEG (normsOfVState y) - (1 - lam ^ 2) * (1 / 2 * rad2 y) := by
  simp only [totS_NEG, neg0, neg2, normsOfVState, radSmul, rad2]
  ring

theorem totS_L_radLow {ν a : ℝ} {N : EINorms} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (ha : 0 ≤ a) (hN : N.Nonneg) :
    ν ^ 8 * totS_L a N ≤ totS_L a (radLow ν N) := by
  have hA := cA_nonneg ha; have hD := cD_nonneg ha; have hV1 := cV1_nonneg ha
  have hV0 := cV0_nonneg ha; have hG := cG2_nonneg ha
  have ht : 0 ≤ e02C.t22 := by norm_num [e02C]
  have ht1 : 0 ≤ e02C.t12 := by norm_num [e02C]
  have hP1 : 0 ≤ eiC.two_PSI1 := by norm_num [eiC]
  have hP2 : 0 ≤ eiC.PSI2 := by norm_num [eiC]
  obtain ⟨nA, nW1, nB, nW3, nD4, nV0, nV1, nV2, nV3, nV4⟩ := hN
  rw [totS_L_eq, totS_L_eq]
  simp only [radLow_A, radLow_B, radLow_W3, radLow_D4, radLow_V0, radLow_V1, radLow_V2, radLow_V3, radLow_V4]
  have h8 : ν ^ 8 ≤ 1 := pow_le_one₀ h0 h1
  have h84 : ν ^ 8 ≤ ν ^ 4 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have h82 : ν ^ 8 ≤ ν ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  have e1 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hA nA)
  have e2 := mul_le_mul_of_nonneg_right h84 (mul_nonneg hD nD4)
  have e3 := mul_le_mul_of_nonneg_right h82 (mul_nonneg hD (mul_nonneg ht nW3))
  have e4 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hD (mul_nonneg ht1 nB))
  have e5 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hV1 nV1)
  have e6 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hV0 nV0)
  have e7 := mul_le_mul_of_nonneg_right h84 (mul_nonneg hG nV4)
  have e8 := mul_le_mul_of_nonneg_right h82 (mul_nonneg hG (mul_nonneg hP1 nV3))
  have e9 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hG (mul_nonneg hP2 nV2))
  linarith

theorem totS_L_rad {ν a : ℝ} {y : VState} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (ha : 0 ≤ a) (hy : y.Nonneg) :
    ν ^ 8 * totS_L a (normsOfVState y) ≤ totS_L a (normsOfVState (radSmul (ν ^ 4) y)) := by
  have hN := normsOfVState_nonneg hy
  exact (totS_L_radLow h0 h1 ha hN).trans
    (totS_L_mono ha le_rfl (radLow_nonneg h0 hN) (radLow_le_norms h0 h1 hy))

/-- The whole cell at `α = aup`. -/
theorem cell_all {F0 : ℝ} {c : Cell} (h : CellN F0 c) (hau : 0 ≤ (c.aup : ℝ)) {x : VState}
    (hx : x.Nonneg) (hlo : (c.lo : ℝ) ≤ lyap x) (hhi : lyap x ≤ (c.hi : ℝ)) :
    totS (c.aup : ℝ) x + F0 ≤ (c.U : ℝ) * lyap x := by
  have hc : 0 < (c.hi : ℝ) := by exact_mod_cast h.hi_pos
  have hQ : 0 < cellQ2 c := by unfold cellQ2 qCell; positivity
  by_cases hr : rad2 x ≤ cellQ2 c
  · exact h.box x hx hlo hhi hr
  push Not at hr
  have hr0 : 0 < rad2 x := hQ.trans hr
  set t := cellQ2 c / rad2 x with ht_def
  have ht0 : 0 < t := div_pos hQ hr0
  have ht1 : t < 1 := (div_lt_one hr0).2 hr
  set ν := Real.sqrt (Real.sqrt (Real.sqrt t)) with hν
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hν8 : ν ^ 8 = t := by
    have e1 : ν ^ 2 = Real.sqrt (Real.sqrt t) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e2 : (Real.sqrt (Real.sqrt t)) ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg _)
    have e3 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
    calc ν ^ 8 = ((ν ^ 2) ^ 2) ^ 2 := by ring
      _ = t := by rw [e1, e2, e3]
  have hν1 : ν ≤ 1 := by
    by_contra h'; push Not at h'
    have : 1 < ν ^ 8 := one_lt_pow₀ h' (by norm_num)
    linarith
  have hz0 : (radSmul (ν ^ 4) x).Nonneg := radSmul_nonneg (pow_nonneg hν0 4) hx
  have hrz : rad2 (radSmul (ν ^ 4) x) = cellQ2 c := by
    rw [rad2_radSmul, ← pow_mul, show 4 * 2 = 8 by rfl, hν8, ht_def]
    field_simp
  have hT := h.rad _ hz0 (by rw [lyap_radSmul]; exact hlo) (by rw [lyap_radSmul]; exact hhi) hrz
  have hH := hH_rad hν0 hν1 hau hx
  have hL := totS_L_rad hν0 hν1 hau hx
  rw [hν8] at hH hL
  have hQt : cellQ2 c = t * rad2 x := by rw [ht_def]; field_simp
  have hB := h.box _ hz0 (by rw [lyap_radSmul]; exact hlo) (by rw [lyap_radSmul]; exact hhi) hrz.le
  rw [lyap_radSmul, totS_split, totS_NEG_radSmul, show (ν ^ 4) ^ 2 = t by rw [← pow_mul]; exact hν8] at hB
  rw [totS_split]
  set G := HJWN.hH (c.aup : ℝ) x + totS_L (c.aup : ℝ) (normsOfVState x) with hG
  set G' := HJWN.hH (c.aup : ℝ) (radSmul (ν ^ 4) x) + totS_L (c.aup : ℝ) (normsOfVState (radSmul (ν ^ 4) x)) with hG'
  have hGG : t * G ≤ G' := by rw [hG, hG']; linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have h3 : t * (G - G') ≤ t * ((1 - t) * (1 / 2 * rad2 x)) := by
    have := mul_le_mul_of_nonneg_right hT h1t
    rw [hQt] at this
    nlinarith
  have := le_of_mul_le_mul_left h3 ht0
  linarith

/-- **R11 / F-3: the compact certificate implies `CellsCert`.** -/
theorem cellsCert_of_N {T : Table} (h : CellsCertN T) : CellsCert totS T := by
  refine ⟨fun s hs a x ha hau hx hlo hhi => ?_, fun a x ha hau hx hlo hhi => ?_⟩
  · have := cell_all (h.march s hs) (ha.trans hau) hx hlo hhi
    linarith [TotSMono ha hau hx]
  · have := cell_all h.anchor (c := anchorCell T.tail) (ha.trans hau) hx hlo hhi
    have h2 := TotSMono ha hau hx
    simp only [anchorCell] at this
    linarith

/-- info: 'CWFlow.Hairclip.Redux.cellsCert_of_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cellsCert_of_N

end CWFlow.Hairclip.Redux
