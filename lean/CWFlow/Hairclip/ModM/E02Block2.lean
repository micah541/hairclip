import CWFlow.Hairclip.ModM.E02Block
import CWFlow.Hairclip.ModM.E0Mod2

/-!
# Unit M (M3b, task 4): **the E02 hair block, proved** (version 2: with `NumModFF`, RM5 F-1)

`ModHairNum2 = ModHairNum + NumModFF S D modC`; `E02_hair_block2_statement` is `E02_hair_block_statement` with
`ModHairNum2` in place of `ModHairNum` (nothing else changed). `E02_hair_block2` proves it: the assembly of
`E02Block.E02_hair_block_of_mod` with `E0_mod_hair2` (this round) and `E2_mod_hair` (UNITM_M3).
Hypotheses of the final theorem: certified Num fields (`NumEIW`, `E02Num`, `NumMod`, `NumNl0`, `NumModE0`,
`NumEIT`, `NumModFF`, and inside `E02Common`: `NumSpectral`, `E02Arith`), structural (`F3Reg`, `Continuous D.f3`, tip
enclosure, `EIReg`, `E02Tip`) and state hypotheses (`Constraints`, `ModEq`, `ModBounds`, sups, boxes).
Records: `writeup/lean_wp/UNITM_M3b/`.
-/

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-- `ModHairNum` plus the fixed-function `E`-row fields `NumModFF` (RM5 F-1). -/
structure ModHairNum2 (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) extends ModHairNum S D B Bf : Prop where
  ff : NumModFF S D modC

/-- **The hair block statement, version 2.** -/
def E02_hair_block2_statement : Prop :=
  ∀ (S : Shrinker) (D : SlowData) (B Bf : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup),
    E02Common S D B eiC e02C α a b β w P R → NumEIW S eiC → E02Num S D e02C → E0Box α w → H8Box α w →
    E2Box α w → JetBox16 w → ModHairNum2 S D B Bf →
      pairE0 S D α a b β w
          ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
        pairE2 S D α a b β w
          ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w)

/-- **The E02 hair block, proved** (version 2). -/
theorem E02_hair_block2 : E02_hair_block2_statement := by
  intro S D B Bf α a b β w P R hC hW hN h0 h8 h2 hJ hM
  have hag : 0 < e02C.AG_MIN := hC.arith.2.2.2.2.2.2.1
  have H := modHyp_of_E02 hC hN h0 h8 hJ hM.toModHairNum
  constructor
  · rw [E0_split S D B e02C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
    have e1 := E0_lin S D B eiC e02C α a b β w P R hC
    have e2 := E0_comm S D B eiC e02C α a b β w P R hC hW hN.t
    have e3 := NlJ.E0_nl_hair S D B α a b β w P R hC hN.t h0 h8 hJ
    have e4 := E0_mod_hair2 S D B α a b β w P H hM.e0m hM.ff hC.sup hC.box
    rw [← E0_rhs_sum]; linarith
  · rw [E2_split S D B e02C α a b β w hC.tipLo hC.tipHi hC.reg hC.tip hN.t hag h0]
    have e1 := E2_lin S D B eiC e02C α a b β w P R hC hN.g
    have e2 := E2_comm S D B eiC e02C α a b β w P R hC hN.t
    have e3 := E2N.E2_nl S D B eiC e02C α a b β w P R hC hN.e2 hN.t h0 h2 hJ
    have e4 := E2_mod_hair S D B α a b β w P H hM.e0m hC.sup hC.box
    rw [← E2_rhs_sum]; linarith

/-- info: 'CWFlow.Hairclip.ModM.E02_hair_block2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E02_hair_block2

set_option pp.parens true in
#print E02_hair_block2_statement
set_option pp.parens true in
#print E0_mod_hair2_statement
#print ModHairNum2

section d2a

open Set MeasureTheory intervalIntegral CWFlow.Hairclip.E02S.NlJ CWFlow.Hairclip.Toolkit

/-- `E0_nl_hair` using only the `[16.25, 31.25]` D-2a box and `|α| ≤ 1e-3` (from `B1cBox.d2a`),
dropping the unused `H8Box.2` (`[31.25, 34.25]`, `w'' ≤ 0.02`) conjunct. -/
theorem E0_nl_hair_d2a
    (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup)
    (hc : E02Common S D B eiC e02C α a b β w P R) (hT : NumE0T S D e02C) (hE : E0Box α w)
    (hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3)
    (hJ : JetBox16 w) :
    ipRho S (pNl S D α w) (wTilde S w) ≤ rhsE0nl e02C eiC |α| (normsOf S w) P R := by
  obtain ⟨-, -, -, -, -, -, hag, -, -, -, hsg, -, -⟩ := hc.arith
  have h : NlHyp S D (B := B) e02C α (w := w) := ⟨hc.tipLo, hc.tipHi, hc.reg, hT, hag, hE⟩
  rw [h.nl_identity', ← integral_add h.f1_int h.f2_int,
    ← integral_add_adjacent_intervals (h.F_int le_rfl h.xChi0_pos.le h.xChi0_le_b)
      (h.F_int h.xChi0_pos.le h.xChi0_le_b le_rfl)]
  have cb : ∫ x in (0 : ℝ)..S.xChi0, (nlF1 S D α w x + nlF2 S D α w x)
      ≤ cubE0 e02C eiC (normsOf S w) P R + alinE0 e02C |α| (normsOf S w)
        + e02C.C_DR_CORE * |α| * (normsOf S w).A ^ 2 := by
    have hx0 := h.xChi0_pos
    have hc0lo : (16.25 : ℝ) ≤ S.xChi0 := by have := h.tipHi; unfold Shrinker.xChi0; linarith
    have hc0hi : S.xChi0 ≤ 31.25 := by have := h.tipLo; unfold Shrinker.xChi0; linarith
    have hb := h.xChi0_le_b
    have hα : |α| ≤ 1e-3 := hd2a.2
    have cfr : ∀ (r : Fin 7) (lo hi : ℝ) (c : CubC), cfLo r = lo → cfHi S r = hi →
        (∀ h0 h1 h2, cfSum e02C r h0 h1 h2 = cfGen c h0 h1 h2) →
        (∀ x ∈ Icc lo hi, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) →
        ∀ x ∈ Icc lo hi, |R3 S D 1 0 0 α x (w x) (deriv w x) (iteratedDeriv 2 w x)|
          ≤ 1 / 2 * cfGen c (w x) (deriv w x) (iteratedDeriv 2 w x) := by
      intro r lo hi c hlo hhi hcs hbx x hx
      have := h.t.cf r x (by rw [hlo, hhi]; exact hx) α (w x) (deriv w x) (iteratedDeriv 2 w x) hα
        (hbx x hx).1 (hbx x hx).2
      rwa [hcs] at this
    have jb : ∀ x ∈ Icc (0 : ℝ) 16.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01 := fun x hx =>
      ⟨(hJ x hx).1.trans (by norm_num), (hJ x hx).2.trans (by norm_num)⟩
    have jb6 : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01 := fun x hx =>
      hd2a.1 x ⟨hx.1, hx.2.trans hc0hi⟩
    have sub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 16.25 → ∀ x ∈ Icc a b, x ∈ Icc (0 : ℝ) 16.25 :=
      fun ha hb x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
    have rs : ∀ r : Fin 6, ∀ x ∈ Icc (regLo r) (regHi r),
        |w x| ≤ R.rs r 0 ∧ |deriv w x| ≤ R.rs r 1 := by
      intro r x hx
      have a := hc.rsup.rs r 0 x hx
      have b := hc.rsup.rs r 1 x hx
      simp only [Fin.val_zero, iteratedDeriv_zero, Fin.val_one, iteratedDeriv_one] at a b
      exact ⟨a, b⟩
    have rs6 : ∀ x ∈ Icc (16.25 : ℝ) S.xChi0,
        |w x| ≤ sFar eiC P 0 ∧ |deriv w x| ≤ sFar eiC P 1 := by
      intro x hx
      have hx' : x ∈ Icc xIR1 34.25 := ⟨by rw [xIR1_eq]; exact hx.1, hx.2.trans (by linarith)⟩
      have v := (EI.v_Z1 h.reg ⟨hx'.1, by norm_num [xOR0]; linarith [hx'.2]⟩).1
      refine ⟨by simpa [sFar] using hc.sup.S0s x hx', ?_⟩
      have := hc.sup.sI1r x hx'
      rw [v] at this
      simp only [sFar, Matrix.cons_val_one, Matrix.head_cons]
      exact this.trans (le_max_left _ _)
    have b0 := h.reg_full (lo := 0) (hi := 1) le_rfl (by norm_num) (by linarith) (cubC0_nonneg hsg)
      (by simpa [regLo, regHi] using rs 0) (cfr 0 0 1 (cubC0 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum0_eq]) fun x hx => jb x (sub le_rfl (by norm_num) x hx))
    have b1 := h.reg_full (lo := 1) (hi := 2) (by norm_num) (by norm_num) (by linarith) (cubC1_nonneg hsg)
      (by simpa [regLo, regHi] using rs 1) (cfr 1 1 2 (cubC1 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum1_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
    have b2 := h.reg_full (lo := 2) (hi := 4) (by norm_num) (by norm_num) (by linarith) (cubC2_nonneg hsg)
      (by simpa [regLo, regHi] using rs 2) (cfr 2 2 4 (cubC2 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum2_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
    have b3 := h.reg_full (lo := 4) (hi := 8) (by norm_num) (by norm_num) (by linarith) (cubC3_nonneg hsg)
      (by simpa [regLo, regHi] using rs 3) (cfr 3 4 8 (cubC3 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum3_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
    have b4 := h.reg_full (lo := 8) (hi := 12) (by norm_num) (by norm_num) (by linarith) (cubC4_nonneg hsg)
      (by simpa [regLo, regHi] using rs 4) (cfr 4 8 12 (cubC4 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum4_eq]) fun x hx => jb x (sub (by norm_num) (by norm_num) x hx))
    have b5 := h.reg_full (lo := 12) (hi := 16.25) (by norm_num) (by norm_num) hc0lo (cubC5_nonneg hsg)
      (by simpa [regLo, regHi] using rs 5) (cfr 5 12 16.25 (cubC5 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum5_eq]) fun x hx => jb x (sub (by norm_num) le_rfl x hx))
    have b6 := h.reg_full (lo := 16.25) (hi := S.xChi0) (by norm_num) hc0lo le_rfl (cubC6_nonneg hsg)
      rs6 (cfr 6 16.25 S.xChi0 (cubC6 e02C) (by simp [cfLo]) (by simp [cfHi])
        (fun _ _ _ => by simp [cfSum, cfSum6_eq]) jb6)
    have iF := fun a b (ha : (0 : ℝ) ≤ a) (hab : a ≤ b) (hb' : b ≤ S.xChi0) => h.F_int ha hab (hb'.trans hb)
    have iQ := fun a b (ha : (0 : ℝ) ≤ a) (hab : a ≤ b) (hb' : b ≤ S.xChi0) => h.contQ ha hab (hb'.trans hb)
    have sF : ∫ x in (0 : ℝ)..S.xChi0, (nlF1 S D α w x + nlF2 S D α w x)
        = (∫ x in (0 : ℝ)..1, (nlF1 S D α w x + nlF2 S D α w x))
          + (∫ x in (1 : ℝ)..2, (nlF1 S D α w x + nlF2 S D α w x))
          + (∫ x in (2 : ℝ)..4, (nlF1 S D α w x + nlF2 S D α w x))
          + (∫ x in (4 : ℝ)..8, (nlF1 S D α w x + nlF2 S D α w x))
          + (∫ x in (8 : ℝ)..12, (nlF1 S D α w x + nlF2 S D α w x))
          + (∫ x in (12 : ℝ)..16.25, (nlF1 S D α w x + nlF2 S D α w x))
          + ∫ x in (16.25 : ℝ)..S.xChi0, (nlF1 S D α w x + nlF2 S D α w x) := by
      rw [integral_add_adjacent_intervals (iF 0 1 le_rfl (by norm_num) (by linarith)) (iF 1 2 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iF 0 2 le_rfl (by norm_num) (by linarith)) (iF 2 4 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iF 0 4 le_rfl (by norm_num) (by linarith)) (iF 4 8 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iF 0 8 le_rfl (by norm_num) (by linarith)) (iF 8 12 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iF 0 12 le_rfl (by norm_num) (by linarith)) (iF 12 16.25 (by norm_num) (by norm_num) hc0lo),
        integral_add_adjacent_intervals (iF 0 16.25 le_rfl (by norm_num) hc0lo) (iF 16.25 S.xChi0 (by norm_num) hc0lo le_rfl)]
    have sQ : ∫ x in (0 : ℝ)..S.xChi0, nlQ e02C α w x
        = (∫ x in (0 : ℝ)..1, nlQ e02C α w x) + (∫ x in (1 : ℝ)..2, nlQ e02C α w x)
          + (∫ x in (2 : ℝ)..4, nlQ e02C α w x) + (∫ x in (4 : ℝ)..8, nlQ e02C α w x)
          + (∫ x in (8 : ℝ)..12, nlQ e02C α w x) + (∫ x in (12 : ℝ)..16.25, nlQ e02C α w x)
          + ∫ x in (16.25 : ℝ)..S.xChi0, nlQ e02C α w x := by
      rw [integral_add_adjacent_intervals (iQ 0 1 le_rfl (by norm_num) (by linarith)) (iQ 1 2 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iQ 0 2 le_rfl (by norm_num) (by linarith)) (iQ 2 4 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iQ 0 4 le_rfl (by norm_num) (by linarith)) (iQ 4 8 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iQ 0 8 le_rfl (by norm_num) (by linarith)) (iQ 8 12 (by norm_num) (by norm_num) (by linarith)),
        integral_add_adjacent_intervals (iQ 0 12 le_rfl (by norm_num) (by linarith)) (iQ 12 16.25 (by norm_num) (by norm_num) hc0lo),
        integral_add_adjacent_intervals (iQ 0 16.25 le_rfl (by norm_num) hc0lo) (iQ 16.25 S.xChi0 (by norm_num) hc0lo le_rfl)]
    have qB : ∫ x in (0 : ℝ)..S.xChi0, nlQ e02C α w x
        ≤ alinE0 e02C |α| (normsOf S w) + e02C.C_DR_CORE * |α| * (normsOf S w).A ^ 2 := by
      have c0 : ContinuousOn w (Icc 0 S.xChi0) := by simpa using h.contOn_w (j := 0) (by norm_num) le_rfl hb
      have c1 : ContinuousOn (deriv w) (Icc 0 S.xChi0) := by simpa using h.contOn_w (j := 1) (by norm_num) le_rfl hb
      have c2 : ContinuousOn (iteratedDeriv 2 w) (Icc 0 S.xChi0) := h.contOn_w (j := 2) (by norm_num) le_rfl hb
      have q := int_qf_le hx0.le (fun x _ => (rho_pos x).le) EI.continuous_rho.continuousOn c0 c1 c2 h.palin_nonneg
        (N0 := (normsOf S w).A) (N1 := (normsOf S w).W1) (N2 := (normsOf S w).B)
        (by have := h.core_norm (j := 0) (by norm_num) le_rfl hx0.le le_rfl
            rw [iteratedDeriv_zero, iteratedDeriv_zero] at this
            exact this.trans_eq (by simp [normsOf, shapeRhoSq, normRhoSq, K6.wl2]))
        (by have := h.core_norm (j := 1) (by norm_num) le_rfl hx0.le le_rfl
            rw [iteratedDeriv_one, iteratedDeriv_one] at this
            exact this.trans_eq (by simp [normsOf, shapeRhoSq, normRhoSq, K6.wl2]))
        ((h.core_norm (j := 2) (by norm_num) le_rfl hx0.le le_rfl).trans_eq
            (by simp [normsOf, shapeRhoSq, normRhoSq, K6.wl2]))
      refine q.trans (le_of_eq ?_)
      simp only [qfN, palin, alinE0]; ring
    have e0 : cubE0 e02C eiC (normsOf S w) P R
        = cubGen (cubC0 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 0 0) (R.rs 0 1)
          + cubGen (cubC1 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 1 0) (R.rs 1 1)
          + cubGen (cubC2 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 2 0) (R.rs 2 1)
          + cubGen (cubC3 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 3 0) (R.rs 3 1)
          + cubGen (cubC4 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 4 0) (R.rs 4 1)
          + cubGen (cubC5 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (R.rs 5 0) (R.rs 5 1)
          + cubGen (cubC6 e02C) (normsOf S w).A (normsOf S w).W1 (normsOf S w).B (sFar eiC P 0) (sFar eiC P 1) := by
      simp only [cubE0, cubReg0_eq, cubReg1_eq, cubReg2_eq, cubReg3_eq, cubReg4_eq, cubReg5_eq, cubReg6_eq]
    rw [sF, e0]
    linarith [b0, b1, b2, b3, b4, b5, b6, sQ, qB]
  have sb := h.strip_bound hc.sup hc.box hsg (by norm_num [e02C])
  have db := h.dq_bound hc.sup hc.arith
  simp only [rhsE0nl, R0nlAdd]
  linarith

/-- **The E02 hair block, proved** (version 2, using `B1cBox.d2a` instead of `H8Box`). -/
theorem E02_hair_block2_of_d2a
    (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b β : ℝ) (w : ℝ → ℝ) (P : EISup) (R : E02Sup)
    (hc : E02Common S D B eiC e02C α a b β w P R) (hW : NumEIW S eiC) (hN : E02Num S D e02C)
    (hm : ModHyp S D modC eiC e02C B α a b β w) (hmN : NumModE0 S D modC) (hmF : NumModFF S D modC)
    (he0 : E0Box α w)
    (hd2a : (∀ x ∈ Icc (16.25 : ℝ) 31.25, |w x| ≤ 0.01 ∧ |deriv w x| ≤ 0.01) ∧ |α| ≤ 1e-3)
    (he2 : E2Box α w) (hj : JetBox16 w) :
    pairE0 S D α a b β w
        ≤ -neg0 e02C (normsOf S w) + R0p e02C eiC |α| (normsOf S w) P R + forcE0 e02C eiC |α| (normsOf S w) ∧
      pairE2 S D α a b β w
        ≤ -neg2 (normsOf S w) + R2p e02C eiC |α| (normsOf S w) P R + forcE2 e02C eiC |α| (normsOf S w) := by
  have hag : 0 < e02C.AG_MIN := hc.arith.2.2.2.2.2.2.1
  constructor
  · rw [E0_split S D B e02C α a b β w hc.tipLo hc.tipHi hc.reg hc.tip hN.t hag he0]
    have e1 := E0_lin S D B eiC e02C α a b β w P R hc
    have e2 := E0_comm S D B eiC e02C α a b β w P R hc hW hN.t
    have e3 := E0_nl_hair_d2a S D B α a b β w P R hc hN.t he0 hd2a hj
    have e4 := E0_mod_hair2 S D B α a b β w P hm hmN hmF hc.sup hc.box
    rw [← E0_rhs_sum]; linarith
  · rw [E2_split S D B e02C α a b β w hc.tipLo hc.tipHi hc.reg hc.tip hN.t hag he0]
    have e1 := E2_lin S D B eiC e02C α a b β w P R hc hN.g
    have e2 := E2_comm S D B eiC e02C α a b β w P R hc hN.t
    have e3 := E2N.E2_nl S D B eiC e02C α a b β w P R hc hN.e2 hN.t he0 he2 hj
    have e4 := E2_mod_hair S D B α a b β w P hm hmN hc.sup hc.box
    rw [← E2_rhs_sum]; linarith

/-- info: 'CWFlow.Hairclip.ModM.E0_nl_hair_d2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E0_nl_hair_d2a

/-- info: 'CWFlow.Hairclip.ModM.E02_hair_block2_of_d2a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms E02_hair_block2_of_d2a

end d2a

end CWFlow.Hairclip.ModM
