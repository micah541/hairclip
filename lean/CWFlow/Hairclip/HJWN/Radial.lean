import CWFlow.Hairclip.HJWN.XScale
import CWFlow.Hairclip.Cells.TotSMono

/-!
# HJWN (4/6): the radial lemma (`tail_cert.py` mode `radial`, `bb.qcut`)

For `z = radSmul (ν⁴) y` (`D₄`, `V₄` scaled by `λ = ν⁴`, `0 ≤ ν ≤ 1`):  `ν⁸·hH a y ≤ hH a z`, i.e. `H(z) ≥ λ² H(y)`.

Proof. The norms of `z` dominate `N° = radLow ν N` (`N` = norms of `y`): `W₃, V₃ ≥ ν²·`, `D₄, V₄ = ν⁴·`, rest
equal. Monotonicity (`Cells.totS_H_mono`) reduces to `totS_H` at `N°` and its derived sups. In those, the derived
sups `S₂ʳ`, `supv2`, `rs r 2`, `w2tip` are `≥ ν·` (one `√` of a degree-2 radicand), the others unchanged
(`RadRel`). Then each of the four blocks `I₀, I₂, R0p, R2p` has radial degree `≤ 8` (`rl` combinator tactic,
`HJWN/Deg.lean`); the cubic form `cubE0` does not see the radial directions at all (`cubE0_rad`). No sorry/axiom.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.HJWN

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.Cells CWFlow.Hairclip.HJW

/-- Recursive nonnegativity for constant expressions (atoms from hypotheses). -/
syntax "nnc" : tactic
macro_rules
  | `(tactic| nnc) => `(tactic| first
      | with_reducible assumption
      | (with_reducible apply add_nonneg) <;> nnc
      | (with_reducible apply mul_nonneg) <;> nnc
      | (with_reducible apply div_nonneg) <;> nnc
      | ((with_reducible apply pow_nonneg); nnc)
      | ((with_reducible apply le_max_of_le_left); nnc)
      | with_reducible exact Real.sqrt_nonneg _
      | positivity)

/-- `rl` with the stronger constant prover `nnc`. -/
syntax "rl'" : tactic
macro_rules
  | `(tactic| rl') => `(tactic| first
      | with_reducible assumption
      | ((with_reducible apply RL.pmul) <;> with_reducible assumption)
      | ((with_reducible apply RL.nmul) <;> with_reducible assumption)
      | ((with_reducible apply RL.const) <;> nnc)
      | ((with_reducible apply RL.add); rl'; rl')
      | ((with_reducible apply RL.mul); rl'; rl')
      | ((with_reducible apply RL.max); rl'; rl')
      | ((with_reducible apply RL.pow); rl')
      | ((with_reducible apply RL.sqrt); rl'))

/-- The radial lower norms: `W₃, V₃ ↦ ν²·`, `D₄, V₄ ↦ ν⁴·`. -/
def radLow (ν : ℝ) (N : EINorms) : EINorms :=
  ⟨N.A, N.W1, N.B, ν ^ 2 * N.W3, ν ^ 4 * N.D4, N.V0, N.V1, N.V2, ν ^ 2 * N.V3, ν ^ 4 * N.V4⟩

section RadLow
variable (ν : ℝ) (N : EINorms)
@[simp] theorem radLow_A : (radLow ν N).A = N.A := rfl
@[simp] theorem radLow_W1 : (radLow ν N).W1 = N.W1 := rfl
@[simp] theorem radLow_B : (radLow ν N).B = N.B := rfl
@[simp] theorem radLow_W3 : (radLow ν N).W3 = ν ^ 2 * N.W3 := rfl
@[simp] theorem radLow_D4 : (radLow ν N).D4 = ν ^ 4 * N.D4 := rfl
@[simp] theorem radLow_V0 : (radLow ν N).V0 = N.V0 := rfl
@[simp] theorem radLow_V1 : (radLow ν N).V1 = N.V1 := rfl
@[simp] theorem radLow_V2 : (radLow ν N).V2 = N.V2 := rfl
@[simp] theorem radLow_V3 : (radLow ν N).V3 = ν ^ 2 * N.V3 := rfl
@[simp] theorem radLow_V4 : (radLow ν N).V4 = ν ^ 4 * N.V4 := rfl
end RadLow

theorem radLow_nonneg {ν : ℝ} {N : EINorms} (h0 : 0 ≤ ν) (hN : N.Nonneg) : (radLow ν N).Nonneg :=
  ⟨hN.A, hN.W1, hN.B, mul_nonneg (pow_nonneg h0 _) hN.W3, mul_nonneg (pow_nonneg h0 _) hN.D4, hN.V0, hN.V1,
    hN.V2, mul_nonneg (pow_nonneg h0 _) hN.V3, mul_nonneg (pow_nonneg h0 _) hN.V4⟩

/-- Relation between the derived sups at `N°` (`P'`, `R'`) and at `N` (`P`, `R`). -/
structure RadRel (ν : ℝ) (P' P : EISup) (R' R : E02Sup) : Prop where
  S0r : P'.S0r = P.S0r
  S1r : P'.S1r = P.S1r
  sI1r : P'.sI1r = P.sI1r
  sI2r : P'.sI2r = P.sI2r
  sw16 : P'.sw16 = P.sw16
  S0s : P'.S0s = P.S0s
  Sall34 : P'.Sall34 = P.Sall34
  S2r : RL ν 1 P'.S2r P.S2r
  supv2 : RL ν 1 P'.supv2 P.supv2
  rs0 : ∀ r, R'.rs r 0 = R.rs r 0
  rs1 : ∀ r, R'.rs r 1 = R.rs r 1
  rs2 : ∀ r, RL ν 1 (R'.rs r 2) (R.rs r 2)
  w2 : RL ν 1 R'.w2tip R.w2tip

theorem radRel_sups {ν : ℝ} {N : EINorms} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hN : N.Nonneg) :
    RadRel ν (supsV eiC (radLow ν N)) (supsV eiC N) (ssetSup e02C eiC (radLow ν N)) (ssetSup e02C eiC N) := by
  hjw_signs
  have := hN.A; have := hN.W1; have := hN.B; have := hN.W3; have := hN.D4; have := hN.V0; have := hN.V1
  have := hN.V2; have := hN.V3; have := hN.V4
  have hK : ∀ r, 0 ≤ Kreg eiC r := by
    intro r; fin_cases r <;> simp only [Kreg] <;> simp <;> first | assumption | exact KR16_nonneg
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun r => rfl, fun r => rfl, ?_, ?_⟩
  · show RL ν 1 (max (sset2 eiC (radLow ν N) eiC.K12) (sset2 eiC (radLow ν N) KR16))
      (max (sset2 eiC N eiC.K12) (sset2 eiC N KR16))
    simp only [sset2, radLow_B, radLow_W3]
    apply RL.weaken
    · rl'
    · decide
  · show RL ν 1 (supv2V eiC (radLow ν N)) (supv2V eiC N)
    simp only [supv2V, radLow_V2, radLow_V3]
    apply RL.weaken
    · rl'
    · decide
  · intro r
    have := hK r
    show RL ν 1 (sset eiC (Kreg eiC r) (radLow ν N) 2) (sset eiC (Kreg eiC r) N 2)
    simp only [sset, radLow_B, radLow_W3]
    apply RL.weaken
    · rl'
    · decide
  · show RL ν 1 (max (sset eiC e02C.K2 (radLow ν N) 2) (sset eiC eiC.K12 (radLow ν N) 2))
      (max (sset eiC e02C.K2 N 2) (sset eiC eiC.K12 N 2))
    simp only [sset, radLow_B, radLow_W3]
    apply RL.weaken
    · rl'
    · decide

section Blocks

variable {ν al : ℝ} {N : EINorms} {P' P : EISup} {R' R : E02Sup}

/-- Open a `RadRel` into rewrite rules and atom facts. -/
macro "rad_intro" h:ident : tactic => `(tactic| (
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, hS2r, hsupv2, hrs0, hrs1, hrs2, hw2⟩ := $h
  have hrs2_0 := hrs2 0; have hrs2_1 := hrs2 1; have hrs2_2 := hrs2 2
  have hrs2_3 := hrs2 3; have hrs2_4 := hrs2 4; have hrs2_5 := hrs2 5))

macro "rad_simp" : tactic => `(tactic| simp only [radLow_A, radLow_W1, radLow_B, radLow_W3, radLow_D4,
  radLow_V0, radLow_V1, radLow_V2, radLow_V3, radLow_V4, *])

theorem cubE0_rad (h : RadRel ν P' P R' R) :
    cubE0 e02C eiC (radLow ν N) P' R' = cubE0 e02C eiC N P R := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, -, -, hrs0, hrs1, -, -⟩ := h
  simp only [cubE0, cubReg0, cubReg1, cubReg2, cubReg3, cubReg4, cubReg5, cubReg6, sFar,
    radLow_A, radLow_W1, radLow_B, e0, e1, e2, e3, e4, e5, e6, hrs0, hrs1,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- Common preamble: signs, the `RadRel` facts, nonnegativity of the atoms. -/
macro "rad_pre" h:ident hN:ident hP:ident hal:ident : tactic => `(tactic| (
  hjw_signs
  rad_intro $h
  have := ($hN).A; have := ($hN).W1; have := ($hN).B; have := ($hN).W3; have := ($hN).D4; have := ($hN).V0
  have := ($hN).V1; have := ($hN).V2; have := ($hN).V3; have := ($hN).V4
  have := ($hP).S0r; have := ($hP).S1r; have := ($hP).S2r; have := ($hP).sI1r; have := ($hP).sI2r
  have := ($hP).sw16; have := ($hP).S0s; have := ($hP).supv2; have := ($hP).Sall34
  have := ABc_nonneg $hal; have := np3_nonneg $hal))

macro "rl_close" : tactic => `(tactic| (apply RL.weaken; rl'; decide))

theorem I0_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (h : RadRel ν P' P R' R) :
    RL ν 8 (I0 eiC al (radLow ν N) P') (I0 eiC al N P) := by
  hjw_signs
  rad_intro h
  have := hN.A; have := hN.W1; have := hN.B; have := hN.W3; have := hN.D4; have := hN.V0; have := hN.V1
  have := hN.V2; have := hN.V3; have := hN.V4
  have := hP.S0r; have := hP.S1r; have := hP.S2r; have := hP.sI1r; have := hP.sI2r; have := hP.sw16
  have := hP.S0s; have := hP.supv2; have := hP.Sall34
  have := ABc_nonneg hal; have := np3_nonneg hal
  simp only [I0, RQ, C1, sg1, sZ, C0W, AB, ABx, ABs, BTx, BTs, Qs, EAt]
  rad_simp
  apply RL.weaken
  · rl'
  · decide

theorem ABs_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 1 (ABs eiC al P') (ABs eiC al P) := by
  rad_pre h hN hP hal
  simp only [ABs]; rad_simp; rl_close

theorem BTs_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 1 (BTs eiC al P') (BTs eiC al P) := by
  rad_pre h hN hP hal
  simp only [BTs]; rad_simp; rl_close

theorem ABx_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 1 (ABx eiC al (radLow ν N) P') (ABx eiC al N P) := by
  have hs := ABs_rad h0 h1 hal hN hP h
  rad_pre h hN hP hal
  simp only [ABx, Qs]; rad_simp; rl_close

theorem BTx_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 1 (BTx eiC al (radLow ν N) P') (BTx eiC al N P) := by
  have hs := BTs_rad h0 h1 hal hN hP h
  rad_pre h hN hP hal
  simp only [BTx, Qs]; rad_simp; rl_close

theorem AB_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 1 (AB eiC al (radLow ν N) P') (AB eiC al N P) := by
  have hs := ABx_rad h0 h1 hal hN hP h
  have := ABc_nonneg (al := al) hal
  unfold AB; rl_close

theorem C1_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 1 (C1 eiC P') (C1 eiC P) := by
  rad_pre h hN hP hal
  simp only [C1, sg1, sZ]; rad_simp; rl_close

theorem DV_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 4 (DV eiC (radLow ν N)) (DV eiC N) := by
  rad_pre h hN hP hal
  simp only [DV]; rad_simp; rl_close

theorem RQ_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 4 (RQ eiC (radLow ν N) P') (RQ eiC N P) := by
  rad_pre h hN hP hal
  simp only [RQ]; rad_simp; rl_close

theorem SigmaZ_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 4 (SigmaZ eiC (radLow ν N) P') (SigmaZ eiC N P) := by
  rad_pre h hN hP hal
  simp only [SigmaZ, sZ, sG]; rad_simp; rl_close

theorem R5_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 4 (R5 eiC (radLow ν N) P') (R5 eiC N P) := by
  rad_pre h hN hP hal
  simp only [R5, S1z, S2z]; rad_simp; rl_close

theorem EAt_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 0 (EAt eiC (radLow ν N) P') (EAt eiC N P) := by
  rad_pre h hN hP hal
  simp only [EAt]; rad_simp; rl_close

theorem C0W_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) : RL ν 0 (C0W eiC (radLow ν N) P') (C0W eiC N P) := by
  rad_pre h hN hP hal
  simp only [C0W]; rad_simp; rl_close

macro "rad_atoms" h0:ident h1:ident hal:ident hN:ident hP:ident h:ident : tactic => `(tactic| (
  have := ABs_rad $h0 $h1 $hal $hN $hP $h; have := BTs_rad $h0 $h1 $hal $hN $hP $h
  have := ABx_rad $h0 $h1 $hal $hN $hP $h; have := BTx_rad $h0 $h1 $hal $hN $hP $h
  have := AB_rad $h0 $h1 $hal $hN $hP $h; have := C1_rad $h0 $h1 $hal $hN $hP $h
  have := DV_rad $h0 $h1 $hal $hN $hP $h; have := RQ_rad $h0 $h1 $hal $hN $hP $h
  have := SigmaZ_rad $h0 $h1 $hal $hN $hP $h; have := R5_rad $h0 $h1 $hal $hN $hP $h
  have := EAt_rad $h0 $h1 $hal $hN $hP $h; have := C0W_rad $h0 $h1 $hal $hN $hP $h))

theorem I2_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (h : RadRel ν P' P R' R) :
    RL ν 8 (I2 eiC al (radLow ν N) P') (I2 eiC al N P) := by
  rad_atoms h0 h1 hal hN hP h
  rad_pre h hN hP hal
  simp only [I2]; rad_simp; rl_close

theorem R0add_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg)
    (h : RadRel ν P' P R' R) :
    RL ν 8 (R0add e02C eiC al (radLow ν N) P') (R0add e02C eiC al N P) := by
  rad_atoms h0 h1 hal hN hP h
  rad_pre h hN hP hal
  simp only [R0add, W1X, Qs]; rad_simp; rl_close

theorem R0p_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg)
    (h : RadRel ν P' P R' R) :
    RL ν 8 (R0p e02C eiC al (radLow ν N) P' R') (R0p e02C eiC al N P R) := by
  have hc := cubE0_rad (N := N) h
  have hcn : 0 ≤ cubE0 e02C eiC N P R := by
    have hs := e02C_signs
    have hr : ∀ r : Fin 6, ∀ j : Fin 3, 0 ≤ R.rs r j := fun r j => hR.rs r j
    unfold cubE0
    have := cubGen_nonneg hs.cf0 hN (hr 0 0) (hr 0 1)
    have := cubGen_nonneg hs.cf1 hN (hr 1 0) (hr 1 1)
    have := cubGen_nonneg hs.cf2 hN (hr 2 0) (hr 2 1)
    have := cubGen_nonneg hs.cf3 hN (hr 3 0) (hr 3 1)
    have := cubGen_nonneg hs.cf4 hN (hr 4 0) (hr 4 1)
    have := cubGen_nonneg hs.cf5 hN (hr 5 0) (hr 5 1)
    have := cubGen_nonneg hs.cf6 hN (sFar_nonneg hP 0) (sFar_nonneg hP 1)
    unfold cubReg0 cubReg1 cubReg2 cubReg3 cubReg4 cubReg5 cubReg6
    unfold cubGen at *
    linarith
  have hadd := R0add_rad h0 h1 hal hN hP h
  rad_pre h hN hP hal
  simp only [R0p, hc, alinE0, modE0, h8E0, stripE0, qbE0, Qs]; rad_simp; rl_close

theorem R2p_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg)
    (h : RadRel ν P' P R' R) :
    RL ν 8 (R2p e02C eiC al (radLow ν N) P' R') (R2p e02C eiC al N P R) := by
  hjw_signs
  rad_intro h
  have := hN.A; have := hN.W1; have := hN.B; have := hN.W3; have := hN.D4; have := hN.V0; have := hN.V1
  have := hN.V2; have := hN.V3; have := hN.V4
  have := hP.S0r; have := hP.S1r; have := hP.S2r; have := hP.sI1r; have := hP.sI2r; have := hP.sw16
  have := hP.S0s; have := hP.supv2; have := hP.Sall34
  have := hR.w2tip
  have := hR.rs 0 2; have := hR.rs 1 2; have := hR.rs 2 2; have := hR.rs 3 2; have := hR.rs 4 2
  have := hR.rs 5 2
  have := ABc_nonneg hal; have := np3_nonneg hal; have := u0pr_nonneg hal
  simp only [R2p, Dq, wstrip, ND, supw2f, E2add, u0pr, wprt, AB, ABx, ABs, BTx, BTs, Qs]
  rad_simp
  apply RL.weaken
  · rl'
  · decide

theorem totS_H_rad (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg)
    (h : RadRel ν P' P R' R) :
    ν ^ 8 * totS_H al N P R ≤ totS_H al (radLow ν N) P' R' := by
  have a0 := R0p_rad h0 h1 hal hN hP hR h
  have a2 := R2p_rad h0 h1 hal hN hP hR h
  have b0 := I0_rad h0 h1 hal hN hP h
  have b2 := I2_rad h0 h1 hal hN hP h
  have := epsQ_nonneg; have := muQ_nonneg; have := epsIQ_nonneg
  have hT : RL ν 8 (totS_H al (radLow ν N) P' R') (totS_H al N P R) := by
    unfold totS_H
    apply RL.weaken
    · rl'
    · decide
  exact hT.le_of

end Blocks

/-! ### On `VState` -/

theorem radLow_le_norms {ν : ℝ} {y : VState} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hy : y.Nonneg) :
    (radLow ν (normsOfVState y)).Le (normsOfVState (radSmul (ν ^ 4) y)) := by
  have hm := eiC_signsMod
  obtain ⟨hA, hB, hD4, hV0, hV2, hV4⟩ := hy
  have hl4 : ν ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have hl40 : 0 ≤ ν ^ 4 := pow_nonneg h0 4
  have key : ∀ {u d c : ℝ}, 0 ≤ u → 0 ≤ d → 0 ≤ c →
      ν ^ 2 * Real.sqrt (u * (d + c * u)) ≤ Real.sqrt (u * (ν ^ 4 * d + c * u)) := by
    intro u d c hu hd hc
    have e : ν ^ 2 * Real.sqrt (u * (d + c * u)) = Real.sqrt (ν ^ 4 * (u * (d + c * u))) := by
      rw [Real.sqrt_mul hl40, show ν ^ 4 = (ν ^ 2) ^ 2 by ring, Real.sqrt_sq (pow_nonneg h0 2)]
    rw [e]
    apply Real.sqrt_le_sqrt
    have : ν ^ 4 * (c * u) ≤ c * u := mul_le_of_le_one_left (mul_nonneg hc hu) hl4
    nlinarith [mul_le_mul_of_nonneg_left this hu]
  refine ⟨le_rfl, le_rfl, le_rfl, ?_, le_rfl, le_rfl, le_rfl, le_rfl, ?_, le_rfl⟩
  · exact key hB hD4 hm.c1
  · exact key hV2 hV4 hm.C1W

/-- **Radial lemma**: `ν⁸ H(y) ≤ H(radSmul ν⁴ y)`. -/
theorem hH_rad {ν a : ℝ} {y : VState} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (ha : 0 ≤ a) (hy : y.Nonneg) :
    ν ^ 8 * hH a y ≤ hH a (radSmul (ν ^ 4) y) := by
  set N := normsOfVState y
  have hN := normsOfVState_nonneg hy
  have hN0 := radLow_nonneg h0 hN
  have hle := radLow_le_norms h0 h1 hy
  have hrel := radRel_sups h0 h1 hN
  have step1 := totS_H_rad h0 h1 ha hN (supsV_nonneg hN) (ssetSup_nonneg N) hrel
  have step2 : totS_H a (radLow ν N) (supsV eiC (radLow ν N)) (ssetSup e02C eiC (radLow ν N))
      ≤ hH a (radSmul (ν ^ 4) y) :=
    totS_H_mono ha le_rfl hN0 hle (supsV_nonneg hN0) (supsV_mono hN0 hle) (ssetSup_nonneg _)
      (ssetSup_mono hN0 hle)
  exact step1.trans step2

/-- info: 'CWFlow.Hairclip.HJWN.hH_rad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hH_rad

end CWFlow.Hairclip.HJWN
