import CWFlow.Hairclip.HJWN.Deg
import CWFlow.Hairclip.HJWN.Defs

/-!
# HJWN (3/6): the `x`-scaling at FIXED `α` (`tail_cert.py` mode `s`, `TAIL_LEMMA` Lemma `s`)

`hH a (x.smul l) ≤ l² hH a x` and `hPart a (x.smul l) ≤ l² hPart a x` for `0 ≤ l ≤ 1`, `0 ≤ a`, `x ≥ 0`
(`H/s²` nondecreasing, `NEG/s²` constant). This differs from `Cells.totS_jointScaling` (which also scales `α`):
here every `α`-factor is fixed, so `α`-only factors (`ABc`, `np3`, `u0pr`, `F_n`, …) count as constants, and the
statement holds because every monomial of `totS_H` has `x`-degree `≥ 2` (`tail_cert` mode `s`: `lo(H) = 2`).

The `α`-free building blocks reuse the committed `Cells` lemmas (`RQ_smul`, `SigmaZ_smul`, `R5_smul`, `ND_smul`,
`cubE0_smul`, …, which never involve `α`); the `α`-dependent blocks are re-proved with the `xu` combinator tactic
(`HJWN/Deg.lean`). No sorry/axiom.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJWN

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells CWFlow.Hairclip.HJW

/-! ### Projections of the scaled structures (all `rfl`) -/

theorem P_smul_S0r (l : ℝ) (P : EISup) : (P.smul l).S0r = l * P.S0r := rfl
theorem P_smul_S1r (l : ℝ) (P : EISup) : (P.smul l).S1r = l * P.S1r := rfl
theorem P_smul_sI1r (l : ℝ) (P : EISup) : (P.smul l).sI1r = l * P.sI1r := rfl
theorem P_smul_sI2r (l : ℝ) (P : EISup) : (P.smul l).sI2r = l * P.sI2r := rfl
theorem P_smul_supv2 (l : ℝ) (P : EISup) : (P.smul l).supv2 = l * P.supv2 := rfl
theorem R_smul_rs (l : ℝ) (R : E02Sup) (r : Fin 6) (j : Fin 3) : (R.smul l).rs r j = l * R.rs r j := rfl

theorem EINorms.smul_nonneg {l : ℝ} {N : EINorms} (hl0 : 0 ≤ l) (hN : N.Nonneg) : (N.smul l).Nonneg :=
  ⟨mul_nonneg hl0 hN.A, mul_nonneg hl0 hN.W1, mul_nonneg hl0 hN.B, mul_nonneg hl0 hN.W3, mul_nonneg hl0 hN.D4,
    mul_nonneg hl0 hN.V0, mul_nonneg hl0 hN.V1, mul_nonneg hl0 hN.V2, mul_nonneg hl0 hN.V3, mul_nonneg hl0 hN.V4⟩

theorem EISup.smul_nonneg {l : ℝ} {P : EISup} (hl0 : 0 ≤ l) (hP : P.Nonneg) : (P.smul l).Nonneg :=
  ⟨mul_nonneg hl0 hP.S0r, mul_nonneg hl0 hP.S1r, mul_nonneg hl0 hP.S2r, mul_nonneg hl0 hP.sI1r,
    mul_nonneg hl0 hP.sI2r, mul_nonneg hl0 hP.sw16, mul_nonneg hl0 hP.S0s, mul_nonneg hl0 hP.supv2,
    mul_nonneg hl0 hP.Sall34⟩

theorem E02Sup.smul_nonneg {l : ℝ} {R : E02Sup} (hl0 : 0 ≤ l) (hR : R.Nonneg) : (R.smul l).Nonneg :=
  ⟨fun r j => mul_nonneg hl0 (hR.rs r j), mul_nonneg hl0 hR.w2tip⟩

/-- Bring every verifier-constant sign fact into the context (as anonymous hypotheses). -/
macro "hjw_signs" : tactic => `(tactic| (
  have hs_b := eiC_signsBase; have hs_m := eiC_signsMod; have hs_i := eiC_signsIR
  have hs_za := eiC_signsZA; have hs_zb := eiC_signsZB
  have hs_e1 := e02C_signsBase1; have hs_e2 := e02C_signsBase2; have hs_ec := e02C_signsC3S
  cases hs_b; cases hs_m; cases hs_i; cases hs_za; cases hs_zb; cases hs_e1; cases hs_e2; cases hs_ec
  have := epsQ_nonneg; have := muQ_nonneg; have := epsIQ_nonneg; have := KR16_nonneg
  have := cbar_nonneg; have := sOR_nonneg))

/-- Normalise projections of `N.smul l`, `P.smul l`, `R.smul l`. -/
macro "smul_simp" : tactic => `(tactic| simp only [EINorms.smul_A, EINorms.smul_W1, EINorms.smul_B,
  EINorms.smul_W3, EINorms.smul_D4, EINorms.smul_V0, EINorms.smul_V1, EINorms.smul_V2, EINorms.smul_V3,
  EINorms.smul_V4, EISup.smul_S2r, EISup.smul_sw16, EISup.smul_S0s, EISup.smul_Sall34, P_smul_S0r, P_smul_S1r,
  P_smul_sI1r, P_smul_sI2r, P_smul_supv2, R_smul_rs, E02Sup.smul_w2tip])

namespace XU

variable {l : ℝ} {k : ℕ} {a' a : ℝ}

theorem ofEqMul (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha : 0 ≤ a) (he : a' = l * a) : XU l 1 a' a :=
  ⟨h0, h1, he ▸ mul_nonneg h0 ha, ha, by rw [he, pow_one]⟩

theorem ofEqPow (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha : 0 ≤ a) (he : a' = l ^ k * a) : XU l k a' a :=
  ⟨h0, h1, he ▸ mul_nonneg (pow_nonneg h0 _) ha, ha, he.le⟩

theorem ofLePow (h0 : 0 ≤ l) (h1 : l ≤ 1) (ha' : 0 ≤ a') (ha : 0 ≤ a) (hle : a' ≤ l ^ k * a) : XU l k a' a :=
  ⟨h0, h1, ha', ha, hle⟩

end XU

section Blocks

variable {l al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}

theorem ABs_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hP : P.Nonneg) :
    XU l 1 (ABs eiC al (P.smul l)) (ABs eiC al P) := by
  hjw_signs
  have := hP.S0s; have := hP.sI1r; have := hP.sI2r; have := hP.supv2
  unfold ABs; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem BTs_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hP : P.Nonneg) :
    XU l 1 (BTs eiC al (P.smul l)) (BTs eiC al P) := by
  hjw_signs
  have := hP.S0s; have := hP.sI1r; have := hP.sI2r; have := hP.supv2
  unfold BTs; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem Qs_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (N : EINorms) : XU l 2 (Qs (N.smul l)) (Qs N) :=
  XU.ofEqPow hl0 hl1 (Qs_nonneg N) (Qs_smul l N)

theorem ABx_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    XU l 1 (ABx eiC al (N.smul l) (P.smul l)) (ABx eiC al N P) := by
  hjw_signs
  have := hN.A
  have h1 := ABs_x hl0 hl1 hal hP
  have h2 := Qs_x hl0 hl1 N
  unfold ABx; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem BTx_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    XU l 1 (BTx eiC al (N.smul l) (P.smul l)) (BTx eiC al N P) := by
  hjw_signs
  have := hN.A
  have h1 := BTs_x hl0 hl1 hal hP
  have h2 := Qs_x hl0 hl1 N
  unfold BTx; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem AB_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    XU l 0 (AB eiC al (N.smul l) (P.smul l)) (AB eiC al N P) := by
  have h1 := ABx_x hl0 hl1 hal hN hP
  have := ABc_nonneg hal
  unfold AB
  apply XU.weaken
  · xu
  · decide

/-- Atom facts for `I₀`, `I₂` (the `α`-free ones from the committed `Cells` lemmas). -/
theorem I0_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    XU l 2 (I0 eiC al (N.smul l) (P.smul l)) (I0 eiC al N P) := by
  hjw_signs
  have hN' := EINorms.smul_nonneg hl0 hN
  have hP' := EISup.smul_nonneg hl0 hP
  have := hN.A; have := hN.W1; have := hN.B; have := hN.W3; have := hN.V0; have := hN.V1; have := hN.V2
  have := hP.sw16; have := hP.S2r
  have hAB := AB_x hl0 hl1 hal hN hP
  have hABx := ABx_x hl0 hl1 hal hN hP
  have hBTx := BTx_x hl0 hl1 hal hN hP
  have := np3_nonneg hal
  have hC1 := XU.ofLe hl0 hl1 (C1_nonneg hP') (C1_smul hl1 hP)
  have hsZ := XU.ofLe hl0 hl1 (sZ_nonneg hP') (sZ_smul hl1 hP)
  have hRQ := XU.ofLeL hl0 hl1 (RQ_nonneg hN' hP') (RQ_nonneg hN hP) (RQ_smul hl0 hl1 hN hP)
  have hC0W := XU.ofEqMul hl0 hl1 (C0W_nonneg hN hP) (C0W_smul l N P)
  have hEAt := XU.ofEqMul hl0 hl1 (EAt_nonneg hN hP) (EAt_smul l N P)
  unfold I0; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem I2_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    XU l 2 (I2 eiC al (N.smul l) (P.smul l)) (I2 eiC al N P) := by
  hjw_signs
  have hN' := EINorms.smul_nonneg hl0 hN
  have hP' := EISup.smul_nonneg hl0 hP
  have := hN.A; have := hN.W1; have := hN.B; have := hN.W3; have := hN.D4; have := hN.V0; have := hN.V1
  have := hN.V2; have := hN.V3; have := hN.V4
  have hAB := AB_x hl0 hl1 hal hN hP
  have hABx := ABx_x hl0 hl1 hal hN hP
  have hBTx := BTx_x hl0 hl1 hal hN hP
  have := np3_nonneg hal
  have hC1 := XU.ofLe hl0 hl1 (C1_nonneg hP') (C1_smul hl1 hP)
  have hRQ := XU.ofLeL hl0 hl1 (RQ_nonneg hN' hP') (RQ_nonneg hN hP) (RQ_smul hl0 hl1 hN hP)
  have hSZ := XU.ofLeL hl0 hl1 (SigmaZ_nonneg hN' hP') (SigmaZ_nonneg hN hP) (SigmaZ_smul hl0 hl1 hN hP)
  have hR5 := XU.ofLeL hl0 hl1 (R5_nonneg hN' hP') (R5_nonneg hN hP) (R5_smul hl0 hl1 hN hP)
  have hC0W := XU.ofEqMul hl0 hl1 (C0W_nonneg hN hP) (C0W_smul l N P)
  have hEAt := XU.ofEqMul hl0 hl1 (EAt_nonneg hN hP) (EAt_smul l N P)
  have hDV := XU.ofEqMul hl0 hl1 (DV_nonneg hN) (DV_smul l N)
  unfold I2; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem R0add_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) :
    XU l 2 (R0add e02C eiC al (N.smul l) (P.smul l)) (R0add e02C eiC al N P) := by
  hjw_signs
  have := hN.A; have := hN.W1; have := hN.B; have := hN.V0; have := hN.V1
  have := hP.S0s; have := hP.Sall34
  have hAB := AB_x hl0 hl1 hal hN hP
  have hABx := ABx_x hl0 hl1 hal hN hP
  have hBTx := BTx_x hl0 hl1 hal hN hP
  have hABs := ABs_x hl0 hl1 hal hP
  have hBTs := BTs_x hl0 hl1 hal hP
  have hQs := Qs_x hl0 hl1 N
  have hW1X := XU.ofEqMul hl0 hl1 (W1X_nonneg hN hP) (W1X_smul l N P)
  unfold R0add; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem E2add_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    XU l 2 (E2add e02C eiC al (N.smul l) (P.smul l) (R.smul l)) (E2add e02C eiC al N P R) := by
  hjw_signs
  have hP' := EISup.smul_nonneg hl0 hP
  have hR' := E02Sup.smul_nonneg hl0 hR
  have := hN.A; have := hN.W1; have := hN.B; have := hN.V0; have := hN.V1; have := hN.V2; have := hN.V3
  have hABx := ABx_x hl0 hl1 hal hN hP
  have hBTx := BTx_x hl0 hl1 hal hN hP
  have hABs := ABs_x hl0 hl1 hal hP
  have hQs := Qs_x hl0 hl1 N
  have := ABc_nonneg hal
  have := u0pr_nonneg hal
  have hwprt := XU.ofEqMul hl0 hl1 (wprt_nonneg hN hP) (wprt_smul l N P)
  have hwstrip := XU.ofEqMul hl0 hl1 (wstrip_nonneg hP) (wstrip_smul l P)
  have hsw2 := XU.ofLe hl0 hl1 (supw2f_nonneg hP') (supw2f_smul hl1 hP hR)
  have hDq := XU.ofEqMul hl0 hl1 (Dq_nonneg hN) (Dq_smul l N)
  unfold E2add; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem R2p_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    XU l 2 (R2p e02C eiC al (N.smul l) (P.smul l) (R.smul l)) (R2p e02C eiC al N P R) := by
  hjw_signs
  have hN' := EINorms.smul_nonneg hl0 hN
  have hP' := EISup.smul_nonneg hl0 hP
  have hR' := E02Sup.smul_nonneg hl0 hR
  have := hN.A; have := hN.W1; have := hN.B; have := hN.V0; have := hN.V1; have := hN.V2
  have hE := E2add_x hl0 hl1 hal hN hP hR
  have hND := XU.ofLeL hl0 hl1 (ND_nonneg hN' hP' hR') (ND_nonneg hN hP hR) (ND_smul hl0 hl1 hN hP hR)
  have hwstrip := XU.ofEqMul hl0 hl1 (wstrip_nonneg hP) (wstrip_smul l P)
  have hDq := XU.ofEqMul hl0 hl1 (Dq_nonneg hN) (Dq_smul l N)
  unfold R2p; smul_simp
  apply XU.weaken
  · xu
  · decide

theorem alinE0_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    alinE0 e02C al (N.smul l) ≤ l ^ 2 * alinE0 e02C al N := by
  hjw_signs
  have := hN.A; have := hN.W1; have := hN.B
  have h : XU l 2 (alinE0 e02C al (N.smul l)) (alinE0 e02C al N) := by
    unfold alinE0; smul_simp
    apply XU.weaken
    · xu
    · decide
  exact h.le_of

theorem modE0_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) :
    modE0 e02C al (N.smul l) ≤ l ^ 2 * modE0 e02C al N := by
  hjw_signs
  have := hN.A
  have h : XU l 2 (modE0 e02C al (N.smul l)) (modE0 e02C al N) := by
    unfold modE0; smul_simp
    apply XU.weaken
    · xu
    · decide
  exact h.le_of

theorem R0p_x (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    R0p e02C eiC al (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * R0p e02C eiC al N P R := by
  have ha := alinE0_x hl0 hl1 hal hN
  have hm := modE0_x hl0 hl1 hal hN
  have hc := cubE0_smul hl0 hl1 hN hP hR
  have hh := h8E0_smul hl0 hl1 hN hP
  have hs := stripE0_smul l N
  have hq := qbE0_smul hl1 hN
  have hr := (R0add_x hl0 hl1 hal hN hP).le_of
  unfold R0p
  linarith

/-- **`x`-only scaling of `totS_H`** at fixed `α ≥ 0` (`tail_cert` mode `s`, `lo(H) ≥ 2`). -/
theorem totS_H_xsmul (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg) :
    totS_H al (N.smul l) (P.smul l) (R.smul l) ≤ l ^ 2 * totS_H al N P R := by
  have hR0 := R0p_x hl0 hl1 hal hN hP hR
  have hR2 := (R2p_x hl0 hl1 hal hN hP hR).le_of
  have hI0 := (I0_x hl0 hl1 hal hN hP).le_of
  have hI2 := (I2_x hl0 hl1 hal hN hP).le_of
  have _ := epsQ_nonneg; have _ := muQ_nonneg; have _ := epsIQ_nonneg
  unfold totS_H
  calc R0p e02C eiC al (N.smul l) (P.smul l) (R.smul l)
        + (epsQ : ℝ) * R2p e02C eiC al (N.smul l) (P.smul l) (R.smul l)
        + (muQ : ℝ) * (I0 eiC al (N.smul l) (P.smul l) + (epsIQ : ℝ) * I2 eiC al (N.smul l) (P.smul l))
      ≤ l ^ 2 * R0p e02C eiC al N P R + (epsQ : ℝ) * (l ^ 2 * R2p e02C eiC al N P R)
        + (muQ : ℝ) * (l ^ 2 * I0 eiC al N P + (epsIQ : ℝ) * (l ^ 2 * I2 eiC al N P)) := by gcongr
    _ = l ^ 2 * (R0p e02C eiC al N P R + (epsQ : ℝ) * R2p e02C eiC al N P R
        + (muQ : ℝ) * (I0 eiC al N P + (epsIQ : ℝ) * I2 eiC al N P)) := by ring

end Blocks

/-! ### On `VState` -/

theorem hH_xsmul {l a : ℝ} {x : VState} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha : 0 ≤ a) (hx : x.Nonneg) :
    hH a (x.smul l) ≤ l ^ 2 * hH a x := by
  have hN := normsOfVState_nonneg hx
  have hP := supsV_nonneg hN
  have hR := ssetSup_nonneg (normsOfVState x)
  unfold hH
  simp only
  rw [normsOfVState_smul hl0, supsV_smul hl0, ssetSup_smul hl0]
  exact totS_H_xsmul hl0 hl1 ha hN hP hR

theorem negTh_smul (l : ℝ) (x : VState) :
    negTh (normsOfVState (x.smul l)) = l ^ 2 * negTh (normsOfVState x) := by
  simp only [negTh, NEGV, totS_NEG, neg0, neg2, normsOfVState, VState.smul]
  ring

/-- **`x`-scaling of the `H`-part** at fixed `α` (`H/s²` nondecreasing, `NEG/s²` constant). -/
theorem hPart_xsmul {l a : ℝ} {x : VState} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha : 0 ≤ a) (hx : x.Nonneg) :
    hPart a (x.smul l) ≤ l ^ 2 * hPart a x := by
  have h := hH_xsmul hl0 hl1 ha hx
  have hn := negTh_smul l x
  unfold hH at h
  simp only at h
  simp only [hPart]
  rw [hn]
  nlinarith [h]

/-- info: 'CWFlow.Hairclip.HJWN.hPart_xsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hPart_xsmul

end CWFlow.Hairclip.HJWN
