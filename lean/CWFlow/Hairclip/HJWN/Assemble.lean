import CWFlow.Hairclip.HJWN.Radial

/-!
# HJWN (5/6): `hjwCert_of_N : HJWCertN → HJW.HJWCert`

The three analytic steps of review R_A F-2 / SCOPE_CERTA §1, proved:
1. **Shell, radial descent** (`hPart_shell`): on `Lyap = hi`, a state with `rad2 > q*²·hi` is compared with
   `z = radSmul λ y`, `λ² = q*²·hi / rad2`: `H(y) − H(z) ≤ ½(1−δ)(1−θ)(rad2 y − q*² hi)` (radial lemma `hH_rad` +
   radial test) while `NEG_θ(y) − NEG_θ(z) ≥ ½(1−θ)(rad2 y − q*² hi)` (exact), so `hPart(y) ≤ hPart(z)`, and `z`
   is covered by the box bound.
2. **Below the shell** (`hPart_pos`): `0 < Lyap(x) ≤ hi`, `x = l·y` with `Lyap(y) = hi`, `hPart(x) ≤ l²·hPart(y)`
   (`hPart_xsmul`).
3. **`Lyap = 0`** (`hPart_zero`): then `A = 0`; `x_ε = x + ε e_A` has `0 < Lyap ≤ hi`, `H(x) ≤ H(x_ε)` (monotone),
   `NEG_θ(x_ε) − NEG_θ(x) = (ω − Π₃)ε²`; let `ε → 0`.
No sorry/axiom.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJWN

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells CWFlow.Hairclip.HJW

theorem hPart_eq (a : ℝ) (x : VState) : hPart a x = hH a x - (1 - deltaH) * negTh (normsOfVState x) := rfl

theorem lyap_radSmul (lam : ℝ) (y : VState) : lyap (radSmul lam y) = lyap y := rfl

theorem rad2_radSmul (lam : ℝ) (y : VState) : rad2 (radSmul lam y) = lam ^ 2 * rad2 y := by
  simp only [rad2, radSmul]; ring

theorem negTh_radSmul (lam : ℝ) (y : VState) :
    negTh (normsOfVState (radSmul lam y)) = negTh (normsOfVState y)
      - (1 - lam ^ 2) * ((epsQ : ℝ) * (1 / 2) * y.D4 ^ 2
        + (muQ : ℝ) * (epsIQ : ℝ) * ((1 - thetaH) * (1 / 2)) * y.V4 ^ 2) := by
  simp only [negTh, NEGV, totS_NEG, neg0, neg2, normsOfVState, radSmul]
  ring

theorem radSmul_nonneg {lam : ℝ} {y : VState} (hl : 0 ≤ lam) (hy : y.Nonneg) : (radSmul lam y).Nonneg :=
  ⟨hy.1, hy.2.1, mul_nonneg hl hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, mul_nonneg hl hy.2.2.2.2.2⟩

theorem lyap_nonneg' (x : VState) : 0 ≤ lyap x := by
  have := epsQ_nonneg; have := muQ_nonneg; have := epsIQ_nonneg
  unfold lyap; positivity

theorem rad2_nonneg (x : VState) : 0 ≤ rad2 x := by
  have := epsQ_nonneg; have := muQ_nonneg; have := epsIQ_nonneg
  unfold rad2; positivity

section Cell

variable (c : HJWCellQ)

/-- Step 1: the whole shell `Lyap = hi` (all `rad2`). -/
theorem hPart_shell (hQ : 0 < c.Q2) (hbox : HJWBoxBound c) (hrad : HJWRadialTest c)
    {a : ℝ} {y : VState} (ha : 0 ≤ a) (hau : a ≤ (c.aup : ℝ)) (hy : y.Nonneg) (hly : lyap y = (c.hi : ℝ)) :
    hPart a y ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ) := by
  by_cases hr : rad2 y ≤ c.Q2
  · exact hbox a y ha hau hy hly hr
  push Not at hr
  have hr0 : 0 < rad2 y := hQ.trans hr
  set t := c.Q2 / rad2 y with ht_def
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
    by_contra h; push Not at h
    have : 1 < ν ^ 8 := one_lt_pow₀ h (by norm_num)
    linarith
  set z := radSmul (ν ^ 4) y with hz
  have hz0 : z.Nonneg := radSmul_nonneg (pow_nonneg hν0 4) hy
  have hlz : lyap z = (c.hi : ℝ) := by rw [hz, lyap_radSmul, hly]
  have hrz : rad2 z = c.Q2 := by
    rw [hz, rad2_radSmul, ← pow_mul, show 4 * 2 = 8 by rfl, hν8, ht_def]
    field_simp
  have hHrad := hH_rad hν0 hν1 ha hy
  have hT := hrad a z ha hau hz0 hlz hrz
  have hB := hbox a z ha hau hz0 hlz hrz.le
  have hneg := negTh_radSmul (ν ^ 4) y
  rw [← hz] at hHrad hneg
  -- `t (H(y) − H(z)) ≤ t·F/2·(rad2 y − Q2)`
  have hF : (0 : ℝ) ≤ (1 - deltaH) * (1 - thetaH) / 2 := by norm_num [deltaH, thetaH]
  have hQt : c.Q2 = t * rad2 y := by rw [ht_def]; field_simp
  have hdiff : hH a y - hH a z ≤ (1 - deltaH) * (1 - thetaH) / 2 * (rad2 y - c.Q2) := by
    rw [hν8] at hHrad
    have h1 : t * (hH a y - hH a z) ≤ hH a z * (1 - t) := by nlinarith
    have h2 : hH a z * (1 - t) ≤ (1 - deltaH) * (1 - thetaH) / 2 * c.Q2 * (1 - t) :=
      mul_le_mul_of_nonneg_right hT (by linarith)
    have h3 : t * (hH a y - hH a z) ≤ t * ((1 - deltaH) * (1 - thetaH) / 2 * (rad2 y - c.Q2)) := by
      have : (1 - deltaH) * (1 - thetaH) / 2 * c.Q2 * (1 - t)
          = t * ((1 - deltaH) * (1 - thetaH) / 2 * (rad2 y - c.Q2)) := by rw [hQt]; ring
      linarith
    exact le_of_mul_le_mul_left h3 ht0
  -- negTh difference
  have hl8 : (ν ^ 4) ^ 2 = t := by rw [← pow_mul]; exact hν8
  have hngap : (1 - thetaH) / 2 * (rad2 y - c.Q2)
      ≤ negTh (normsOfVState y) - negTh (normsOfVState z) := by
    rw [hneg, hl8]
    have hQ' : rad2 y - c.Q2 = (1 - t) * rad2 y := by rw [hQt]; ring
    rw [hQ']
    simp only [rad2]
    have := epsQ_nonneg; have := muQ_nonneg; have := epsIQ_nonneg
    have h1t : 0 ≤ 1 - t := by linarith
    have hth : thetaH = 1 / 20 := rfl
    rw [hth]
    have hD : 0 ≤ (epsQ : ℝ) * y.D4 ^ 2 := by positivity
    have hV : 0 ≤ (muQ : ℝ) * (epsIQ : ℝ) * y.V4 ^ 2 := by positivity
    nlinarith [mul_nonneg h1t hD, mul_nonneg h1t hV]
  have hd : (0 : ℝ) ≤ 1 - deltaH := by norm_num [deltaH]
  rw [hPart_eq] at hB ⊢
  have := mul_le_mul_of_nonneg_left hngap hd
  nlinarith

/-- Step 2: `0 < Lyap ≤ hi`. -/
theorem hPart_pos (hQ : 0 < c.Q2) (hhi : 0 < (c.hi : ℝ)) (hbox : HJWBoxBound c) (hrad : HJWRadialTest c)
    {a : ℝ} {x : VState} (ha : 0 ≤ a) (hau : a ≤ (c.aup : ℝ)) (hx : x.Nonneg) (hl0 : 0 < lyap x)
    (hl : lyap x ≤ (c.hi : ℝ)) :
    hPart a x ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ) := by
  set l := Real.sqrt (lyap x / (c.hi : ℝ)) with hl_def
  have hq0 : 0 < lyap x / (c.hi : ℝ) := div_pos hl0 hhi
  have hq1 : lyap x / (c.hi : ℝ) ≤ 1 := (div_le_one hhi).2 hl
  have hlpos : 0 < l := Real.sqrt_pos.2 hq0
  have hl1 : l ≤ 1 := Real.sqrt_le_one.2 hq1
  have hl2 : l ^ 2 = lyap x / (c.hi : ℝ) := Real.sq_sqrt hq0.le
  set y := x.smul (1 / l) with hy_def
  have hy0 : y.Nonneg := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    have hi : 0 ≤ 1 / l := by positivity
    exact ⟨mul_nonneg hi h1, mul_nonneg hi h2, mul_nonneg hi h3, mul_nonneg hi h4, mul_nonneg hi h5,
      mul_nonneg hi h6⟩
  have hly : lyap y = (c.hi : ℝ) := by
    have e : lyap y = (1 / l) ^ 2 * lyap x := by
      simp only [hy_def, lyap, VState.smul]; ring
    rw [e, div_pow, one_pow, hl2]
    field_simp
  have hxy : y.smul l = x := by
    have hl' : l ≠ 0 := hlpos.ne'
    simp only [hy_def, VState.smul]
    cases x
    simp only [VState.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp
  have hsh := hPart_shell c hQ hbox hrad ha hau hy0 hly
  have hsc := hPart_xsmul hlpos.le hl1 ha hy0
  rw [hxy] at hsc
  have hM : 0 ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ) := mul_nonneg (le_max_right _ _) hhi.le
  have hl21 : l ^ 2 ≤ 1 := pow_le_one₀ hlpos.le hl1
  calc hPart a x ≤ l ^ 2 * hPart a y := hsc
    _ ≤ l ^ 2 * (max (c.r1 : ℝ) 0 * (c.hi : ℝ)) := mul_le_mul_of_nonneg_left hsh (sq_nonneg l)
    _ ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ) := mul_le_of_le_one_left hM hl21

/-- Step 3: `Lyap = 0`, by perturbation in `A`. -/
theorem hPart_zero (hQ : 0 < c.Q2) (hhi : 0 < (c.hi : ℝ)) (hbox : HJWBoxBound c) (hrad : HJWRadialTest c)
    {a : ℝ} {x : VState} (ha : 0 ≤ a) (hau : a ≤ (c.aup : ℝ)) (hx : x.Nonneg) (hl0 : lyap x = 0) :
    hPart a x ≤ max (c.r1 : ℝ) 0 * (c.hi : ℝ) := by
  have := epsQ_nonneg; have := muQ_nonneg; have := epsIQ_nonneg
  have hA : x.A = 0 := by
    have : x.A ^ 2 ≤ lyap x := by
      unfold lyap; nlinarith [sq_nonneg x.B, sq_nonneg x.V0, sq_nonneg x.V2,
        mul_nonneg (show (0:ℝ) ≤ (epsIQ : ℝ) by exact_mod_cast epsIQ_nonneg) (sq_nonneg x.V2)]
    nlinarith [sq_nonneg x.A]
  set M := max (c.r1 : ℝ) 0 * (c.hi : ℝ)
  set K := |e02C.thOmega - e02C.PI3|
  -- the perturbed state
  have key : ∀ ε : ℝ, 0 < ε → ε ^ 2 ≤ (c.hi : ℝ) → hPart a x ≤ M + K * ε ^ 2 := by
    intro ε hε hεhi
    set xe : VState := ⟨ε, x.B, x.D4, x.V0, x.V2, x.V4⟩ with hxe
    have hxe0 : xe.Nonneg := ⟨hε.le, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩
    have hlxe : lyap xe = ε ^ 2 := by
      have e : lyap xe = lyap x - x.A ^ 2 + ε ^ 2 := by simp only [hxe, lyap]; ring
      rw [e, hl0, hA]; ring
    have hpe := hPart_pos c hQ hhi hbox hrad ha hau hxe0 (by rw [hlxe]; positivity) (by rw [hlxe]; exact hεhi)
    have hle : x.Le xe := ⟨by rw [hA]; exact hε.le, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hN := normsOfVState_nonneg hx
    have hNle := normsOfVState_mono hx hle
    have hH : hH a x ≤ hH a xe :=
      totS_H_mono ha le_rfl hN hNle (supsV_nonneg hN) (supsV_mono hN hNle) (ssetSup_nonneg _)
        (ssetSup_mono hN hNle)
    have hneg : negTh (normsOfVState xe) = negTh (normsOfVState x) + (e02C.thOmega - e02C.PI3) * ε ^ 2 := by
      simp only [hxe, negTh, NEGV, totS_NEG, neg0, neg2, normsOfVState]
      rw [hA]; ring
    have hd : (0 : ℝ) ≤ 1 - deltaH := by norm_num [deltaH]
    have hd1 : (1 : ℝ) - deltaH ≤ 1 := by norm_num [deltaH]
    have hK : (1 - deltaH) * ((e02C.thOmega - e02C.PI3) * ε ^ 2) ≤ K * ε ^ 2 := by
      have h1 : (e02C.thOmega - e02C.PI3) * ε ^ 2 ≤ K * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg ε)
      have h2 : 0 ≤ K * ε ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg ε)
      rcases le_total 0 ((e02C.thOmega - e02C.PI3) * ε ^ 2) with h | h
      · nlinarith
      · nlinarith
    rw [hPart_eq] at hpe ⊢
    rw [hneg] at hpe
    nlinarith
  apply le_of_forall_pos_le_add
  intro η hη
  set s := min (c.hi : ℝ) (η / (K + 1)) with hs
  have hK0 : 0 ≤ K := abs_nonneg _
  have hs0 : 0 < s := lt_min hhi (div_pos hη (by linarith))
  set ε := Real.sqrt s
  have hε : 0 < ε := Real.sqrt_pos.2 hs0
  have hε2 : ε ^ 2 = s := Real.sq_sqrt hs0.le
  have h1 := key ε hε (by rw [hε2]; exact min_le_left _ _)
  have h2 : K * ε ^ 2 ≤ η := by
    rw [hε2]
    have : s ≤ η / (K + 1) := min_le_right _ _
    calc K * s ≤ K * (η / (K + 1)) := mul_le_mul_of_nonneg_left this hK0
      _ ≤ η := by
        rw [mul_div_assoc']
        rw [div_le_iff₀ (by linarith)]
        nlinarith
  linarith

/-- **Generic split**: box bound + radial test on the compact shell piece ⟹ the full `HJWCellBound`. -/
theorem hjwCellBound_of (hQ : 0 < c.Q2) (hhi : 0 < (c.hi : ℝ)) (hbox : HJWBoxBound c)
    (hrad : HJWRadialTest c) : HJWCellBound c.toHJWCell := by
  intro a x ha hau hx hl
  rcases (lyap_nonneg' x).lt_or_eq with h | h
  · exact hPart_pos c hQ hhi hbox hrad ha hau hx h hl
  · exact hPart_zero c hQ hhi hbox hrad ha hau hx h.symm

end Cell

theorem cellUQ_hi_pos : 0 < (cellUQ.hi : ℝ) := by norm_num [cellUQ, cellU, LU]
theorem cellTQ_hi_pos : 0 < (cellTQ.hi : ℝ) := by norm_num [cellTQ, cellT, HJW.LT]
theorem cellUQ_Q2_pos : 0 < cellUQ.Q2 := by norm_num [HJWCellQ.Q2, cellUQ, cellU, LU, qU]
theorem cellTQ_Q2_pos : 0 < cellTQ.Q2 := by norm_num [HJWCellQ.Q2, cellTQ, cellT, HJW.LT, qT]

/-- **The split of the H-J-W certificate**: the pure-numerics `HJWCertN` implies `HJW.HJWCert`. -/
theorem hjwCert_of_N (h : HJWCertN) : HJWCert where
  march := hjwCellBound_of cellUQ cellUQ_Q2_pos cellUQ_hi_pos h.marchBox h.marchRad
  anchor := hjwCellBound_of cellTQ cellTQ_Q2_pos cellTQ_hi_pos h.anchorBox h.anchorRad

/-- info: 'CWFlow.Hairclip.HJWN.hjwCellBound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjwCellBound_of

/-- info: 'CWFlow.Hairclip.HJWN.hjwCert_of_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hjwCert_of_N

end CWFlow.Hairclip.HJWN
