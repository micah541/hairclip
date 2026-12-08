import CWFlow.Hairclip.Cells.TotS
import CWFlow.Hairclip.EI.SupsInterp
import CWFlow.Hairclip.EI.SupsDerived
import CWFlow.Hairclip.E02S.ProofsSups
import CWFlow.Hairclip.ModM.E02Block2
import CWFlow.Hairclip.EI2.Level2

/-!
# WP-22 / M3b: Monotonicity of `totS` and the true-trajectory RHS bridge

Proves:
* monotonicity of `normsOfVState`, `supsV`, `ssetSup`, and every `EIS`/`E02S` building block in `(al, N, P, R)`;
* `TotSMono` (monotonicity of `totS` in `al ≥ 0` for `x.Nonneg`) and `totS_pos_mono` (monotonicity of the
  positive part `totS_H + totS_L` in `(al, x)`);
* `totSOf_normsOf_le_totS`: replacing `(normsOf S w, supsV eiC (normsOf S w), ssetSup e02C eiC (normsOf S w))`
  by `(normsOfVState (stateOf (normsOf S w)), ...)` upper-bounds `totSOf` by `totS |α| (stateOf (normsOf S w))`,
  since the six independent `VState` variables (and hence `totS_NEG`) agree identically and the interpolated norms
  upper-bound `(W₁, W₃, V₁, V₃)` by `EI.interp_statement_proof`;
* `pairings_le_totS_of_bounds` and `pairings_le_totS`: the true-trajectory RHS bridge combining
  `ModM.E02_hair_block2` and `EI2.ei_hair` with `EI.derivedSups_statement_proof`, `E02S.regSups`, and
  `totSOf_normsOf_le_totS`.
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.EIS

structure EINorms.Le (N1 N2 : EINorms) : Prop where
  A : N1.A ≤ N2.A
  W1 : N1.W1 ≤ N2.W1
  B : N1.B ≤ N2.B
  W3 : N1.W3 ≤ N2.W3
  D4 : N1.D4 ≤ N2.D4
  V0 : N1.V0 ≤ N2.V0
  V1 : N1.V1 ≤ N2.V1
  V2 : N1.V2 ≤ N2.V2
  V3 : N1.V3 ≤ N2.V3
  V4 : N1.V4 ≤ N2.V4

theorem EINorms.Le.refl (N : EINorms) : N.Le N :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩


theorem EINorms.Nonneg.mono {N1 N2 : EINorms} (h1 : N1.Nonneg) (h12 : N1.Le N2) : N2.Nonneg :=
  ⟨h1.A.trans h12.A, h1.W1.trans h12.W1, h1.B.trans h12.B, h1.W3.trans h12.W3, h1.D4.trans h12.D4,
    h1.V0.trans h12.V0, h1.V1.trans h12.V1, h1.V2.trans h12.V2, h1.V3.trans h12.V3, h1.V4.trans h12.V4⟩


structure EISup.Le (P1 P2 : EISup) : Prop where
  S0r : P1.S0r ≤ P2.S0r
  S1r : P1.S1r ≤ P2.S1r
  S2r : P1.S2r ≤ P2.S2r
  sI1r : P1.sI1r ≤ P2.sI1r
  sI2r : P1.sI2r ≤ P2.sI2r
  sw16 : P1.sw16 ≤ P2.sw16
  S0s : P1.S0s ≤ P2.S0s
  supv2 : P1.supv2 ≤ P2.supv2
  Sall34 : P1.Sall34 ≤ P2.Sall34

theorem EISup.Le.refl (P : EISup) : P.Le P :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩


theorem EISup.Nonneg.mono {P1 P2 : EISup} (h1 : P1.Nonneg) (h12 : P1.Le P2) : P2.Nonneg :=
  ⟨h1.S0r.trans h12.S0r, h1.S1r.trans h12.S1r, h1.S2r.trans h12.S2r,
    h1.sI1r.trans h12.sI1r, h1.sI2r.trans h12.sI2r, h1.sw16.trans h12.sw16,
    h1.S0s.trans h12.S0s, h1.supv2.trans h12.supv2, h1.Sall34.trans h12.Sall34⟩


end CWFlow.Hairclip.EIS

namespace CWFlow.Hairclip.E02S

structure E02Sup.Le (R1 R2 : E02Sup) : Prop where
  rs : ∀ r : Fin 6, ∀ j : Fin 3, R1.rs r j ≤ R2.rs r j
  w2tip : R1.w2tip ≤ R2.w2tip

theorem E02Sup.Le.refl (R : E02Sup) : R.Le R :=
  ⟨fun _ _ => le_rfl, le_rfl⟩


theorem E02Sup.Nonneg.mono {R1 R2 : E02Sup} (h1 : R1.Nonneg) (h12 : R1.Le R2) : R2.Nonneg :=
  ⟨fun r j => (h1.rs r j).trans (h12.rs r j), h1.w2tip.trans h12.w2tip⟩


end CWFlow.Hairclip.E02S

namespace CWFlow.Hairclip.Cells

open CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S

/-! ### Componentwise order on `VState`, `EINorms`, `EISup`, `E02Sup` -/

section Order

structure VState.Le (x1 x2 : VState) : Prop where
  A : x1.A ≤ x2.A
  B : x1.B ≤ x2.B
  D4 : x1.D4 ≤ x2.D4
  V0 : x1.V0 ≤ x2.V0
  V2 : x1.V2 ≤ x2.V2
  V4 : x1.V4 ≤ x2.V4

theorem VState.Le.refl (x : VState) : x.Le x :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩


theorem VState.Nonneg.mono {x1 x2 : VState} (h1 : x1.Nonneg) (h12 : x1.Le x2) : x2.Nonneg :=
  ⟨h1.1.trans h12.A, h1.2.1.trans h12.B, h1.2.2.1.trans h12.D4,
    h1.2.2.2.1.trans h12.V0, h1.2.2.2.2.1.trans h12.V2, h1.2.2.2.2.2.trans h12.V4⟩

private lemma sqrt_quad_mono {c a1 a2 b1 b2 : ℝ} (hc : 0 ≤ c) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    Real.sqrt (a1 * (b1 + c * a1)) ≤ Real.sqrt (a2 * (b2 + c * a2)) := by
  have ha2 : 0 ≤ a2 := ha1.trans ha
  have _ : 0 ≤ b2 + c * a2 := add_nonneg (hb1.trans hb) (mul_nonneg hc ha2)
  exact Real.sqrt_le_sqrt (by gcongr)

private lemma sqrt_k_quad_mono {K ph a1 a2 b1 b2 : ℝ} (hK : 0 ≤ K) (hph : 0 ≤ ph)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    Real.sqrt (a1 * (K * (ph * a1 + 2 * b1))) ≤ Real.sqrt (a2 * (K * (ph * a2 + 2 * b2))) := by
  have ha2 : 0 ≤ a2 := ha1.trans ha
  have _ : 0 ≤ K * (ph * a2 + 2 * b2) := mul_nonneg hK (add_nonneg (mul_nonneg hph ha2) (mul_nonneg (by norm_num) (hb1.trans hb)))
  exact Real.sqrt_le_sqrt (by gcongr)

theorem normsOfVState_mono {x1 x2 : VState} (hx1 : x1.Nonneg) (hx12 : x1.Le x2) :
    (normsOfVState x1).Le (normsOfVState x2) := by
  have hm := eiC_signsMod
  exact
    ⟨hx12.A,
     sqrt_quad_mono hm.c1 hx1.1 hx1.2.1 hx12.A hx12.B,
     hx12.B,
     sqrt_quad_mono hm.c1 hx1.2.1 hx1.2.2.1 hx12.B hx12.D4,
     hx12.D4,
     hx12.V0,
     sqrt_quad_mono hm.C1W hx1.2.2.2.1 hx1.2.2.2.2.1 hx12.V0 hx12.V2,
     hx12.V2,
     sqrt_quad_mono hm.C1W hx1.2.2.2.2.1 hx1.2.2.2.2.2 hx12.V2 hx12.V4,
     hx12.V4⟩

theorem supsV_mono {N1 N2 : EINorms} (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    (supsV eiC N1).Le (supsV eiC N2) := by
  have hm := eiC_signsMod
  have hs0 : ∀ {K : ℝ}, 0 ≤ K → sset0 eiC N1 K ≤ sset0 eiC N2 K := fun hK =>
    sqrt_k_quad_mono hK hm.PHX hN1.A hN1.W1 hN12.A hN12.W1
  have hs1 : ∀ {K : ℝ}, 0 ≤ K → sset1 eiC N1 K ≤ sset1 eiC N2 K := fun hK =>
    sqrt_k_quad_mono hK hm.PHX hN1.W1 hN1.B hN12.W1 hN12.B
  have hs2 : ∀ {K : ℝ}, 0 ≤ K → sset2 eiC N1 K ≤ sset2 eiC N2 K := fun hK =>
    sqrt_k_quad_mono hK hm.PHX hN1.B hN1.W3 hN12.B hN12.W3
  have hs0s : S0sV eiC N1 ≤ S0sV eiC N2 :=
    add_le_add (hs0 KR16_nonneg) (mul_le_mul_of_nonneg_left hN12.V0 (Real.sqrt_nonneg _))
  refine
    ⟨max_le_max (hs0 hm.K12) (hs0 KR16_nonneg),
     max_le_max (hs1 hm.K12) (hs1 KR16_nonneg),
     max_le_max (hs2 hm.K12) (hs2 KR16_nonneg),
     sqrt_k_quad_mono hm.KW hm.PSI1W hN1.V0 hN1.V1 hN12.V0 hN12.V1,
     sqrt_k_quad_mono hm.KW hm.PSI1W hN1.V1 hN1.V2 hN12.V1 hN12.V2,
     hs0 KR16_nonneg,
     hs0s,
     sqrt_k_quad_mono hm.KW hm.PSI1W hN1.V2 hN1.V3 hN12.V2 hN12.V3,
     ?_⟩
  refine max_le_max (max_le_max (max_le_max (max_le_max (max_le_max (max_le_max
    (hs0 hm.KREG01) (hs0 hm.KREG12)) (hs0 hm.KREG24)) (hs0 hm.KREG48)) (hs0 hm.KREG812))
    (hs0 KR16_nonneg)) hs0s

theorem ssetSup_mono {N1 N2 : EINorms} (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    (ssetSup e02C eiC N1).Le (ssetSup e02C eiC N2) := by
  have hm := eiC_signsMod
  have hss : ∀ {K : ℝ} (j : Fin 3), 0 ≤ K → sset eiC K N1 j ≤ sset eiC K N2 j := by
    intro K j hK
    fin_cases j
    · exact sqrt_k_quad_mono hK hm.PHX hN1.A hN1.W1 hN12.A hN12.W1
    · exact sqrt_k_quad_mono hK hm.PHX hN1.W1 hN1.B hN12.W1 hN12.B
    · exact sqrt_k_quad_mono hK hm.PHX hN1.B hN1.W3 hN12.B hN12.W3
  have hkreg : ∀ r : Fin 6, 0 ≤ Kreg eiC r := by
    intro r
    fin_cases r
    · exact hm.KREG01
    · exact hm.KREG12
    · exact hm.KREG24
    · exact hm.KREG48
    · exact hm.KREG812
    · exact KR16_nonneg
  refine ⟨fun r j => hss j (hkreg r), ?_⟩
  exact max_le_max (hss 2 e02C_signsBase1.K2) (hss 2 hm.K12)

/-- Interpolation bound from `EI.interp_statement_proof`: the true norms `normsOf S w` are
componentwise bounded above by `normsOfVState (stateOf (normsOf S w))`. -/
theorem normsOf_le_normsOfVState (S : Shrinker) (D : Step3.SlowData) (B : Finset ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) :
    (normsOf S w).Le (normsOfVState (stateOf (normsOf S w))) := by
  obtain ⟨hW1, hW3, hV1, hV3⟩ := EI.interp_statement_proof S D B eiC w hW hreg hlo hhi
  exact ⟨le_rfl, hW1, le_rfl, hW3, le_rfl, le_rfl, hV1, le_rfl, hV3, le_rfl⟩

end Order

/-! ### Monotonicity of `EIS` expressions in `(al, N, P)` -/

section EISMono

variable {al1 al2 : ℝ} {N1 N2 : EINorms} {P1 P2 : EISup}

theorem sZ_mono (hP12 : P1.Le P2) : sZ eiC P1 ≤ sZ eiC P2 :=
  max_le_max hP12.sI2r le_rfl

theorem sg1_mono (hP12 : P1.Le P2) : sg1 eiC P1 ≤ sg1 eiC P2 :=
  max_le_max (sZ_mono hP12) hP12.S2r

theorem sG_mono (hP12 : P1.Le P2) : sG eiC P1 ≤ sG eiC P2 :=
  max_le_max (max_le_max (sZ_mono hP12) le_rfl)
    (add_le_add hP12.S2r (mul_le_mul_of_nonneg_left hP12.S1r (by norm_num)))

theorem S1z_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP12 : P1.Le P2) :
    S1z eiC N1 P1 ≤ S1z eiC N2 P2 := by
  have hb := eiC_signsBase
  have _ := hN1.V1; have _ := hN1.V2
  have _ := (hN1.mono hN12).V1; have _ := (hN1.mono hN12).V2; have _ := hb.KWIR
  have _ := hN12.V1; have _ := hN12.V2
  refine add_le_add (Real.sqrt_le_sqrt (by gcongr))
    (mul_le_mul_of_nonneg_left hP12.S1r (by norm_num))

theorem S2z_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP12 : P1.Le P2) :
    S2z eiC N1 P1 ≤ S2z eiC N2 P2 := by
  have hb := eiC_signsBase
  have _ := hN1.V2; have _ := hN1.V3
  have _ := (hN1.mono hN12).V2; have _ := (hN1.mono hN12).V3; have _ := hb.KWIR
  have _ := hN12.V2; have _ := hN12.V3
  exact add_le_add (add_le_add (Real.sqrt_le_sqrt (by gcongr))
    (mul_le_mul_of_nonneg_left hP12.S2r (by norm_num)))
    (mul_le_mul_of_nonneg_left hP12.S1r hb.Z2i)

theorem DV_mono (hN12 : N1.Le N2) : DV eiC N1 ≤ DV eiC N2 := by
  have hb := eiC_signsBase
  have _ := hN12.V4; have _ := hN12.V3; have _ := hN12.V2
  have _ := hb.two_PSI1; have _ := hb.PSI2
  unfold DV; gcongr

theorem C1_mono (hP12 : P1.Le P2) : C1 eiC P1 ≤ C1 eiC P2 := by
  have hsg := sg1_mono hP12
  have hcb : 0 ≤ max (max eiC.ZA_c_b eiC.ZB_c_b) eiC.IR_c_b :=
    le_max_of_le_left (le_max_of_le_left eiC_signsZA.ZA_c_b)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsg hcb)

theorem RQ_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    RQ eiC N1 P1 ≤ RQ eiC N2 P2 := by
  have hb := eiC_signsBase; have hir := eiC_signsIR
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have _ := hN1.W1; have _ := hN1.B; have _ := hN1.W3; have _ := hN1.D4
  have _ := hN2.W1; have _ := hN2.B; have _ := hN2.W3; have _ := hN2.D4
  have _ := hN12.W1; have _ := hN12.B; have _ := hN12.W3; have _ := hN12.D4
  have _ := hP1.S2r; have _ := hP2.S2r; have _ := hP12.S2r
  have _ := hir.IR_c; have _ := hir.IR_c_a; have _ := hir.IR_c_b
  have _ := hb.k4_1; have _ := hb.k4_2; have _ := hb.k4_3; have _ := hb.k4_4
  have _ := hb.k3_1; have _ := hb.k3_2; have _ := hb.k3_3
  unfold RQ; gcongr

theorem C0W_mono (hN12 : N1.Le N2) (hP12 : P1.Le P2) : C0W eiC N1 P1 ≤ C0W eiC N2 P2 := by
  have hb := eiC_signsBase
  have _ := hN12.V0; have _ := hP12.Sall34; have _ := hb.C0P; have _ := hb.C0Hb
  unfold C0W; gcongr

theorem Fn_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) : Fn eiC al1 ≤ Fn eiC al2 := by
  have hm := eiC_signsMod
  have hsq : al1 ^ 2 ≤ al2 ^ 2 := pow_le_pow_left₀ hal1 hal12 2
  have hcu : al1 ^ 3 ≤ al2 ^ 3 := pow_le_pow_left₀ hal1 hal12 3
  have _ := hm.FN0; have _ := hm.FN1; have _ := hm.C3
  unfold Fn; gcongr

theorem FnW_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) : FnW eiC al1 ≤ FnW eiC al2 := by
  have hm := eiC_signsMod
  have hsq : al1 ^ 2 ≤ al2 ^ 2 := pow_le_pow_left₀ hal1 hal12 2
  have hcu : al1 ^ 3 ≤ al2 ^ 3 := pow_le_pow_left₀ hal1 hal12 3
  have _ := hm.FNW0; have _ := hm.FNW1; have _ := hm.FNW2
  unfold FnW; gcongr

theorem FnWd_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) : FnWd eiC al1 ≤ FnWd eiC al2 := by
  have hm := eiC_signsMod
  have hsq : al1 ^ 2 ≤ al2 ^ 2 := pow_le_pow_left₀ hal1 hal12 2
  have hcu : al1 ^ 3 ≤ al2 ^ 3 := pow_le_pow_left₀ hal1 hal12 3
  have _ := hm.FNWd0; have _ := hm.FNWd1; have _ := hm.FNWd2
  unfold FnWd; gcongr

theorem Qs_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) : Qs N1 ≤ Qs N2 := by
  have hsum : 0 ≤ N1.A + N1.W1 + N1.B := add_nonneg (add_nonneg hN1.A hN1.W1) hN1.B
  have hle : N1.A + N1.W1 + N1.B ≤ N2.A + N2.W1 + N2.B :=
    add_le_add (add_le_add hN12.A hN12.W1) hN12.B
  exact pow_le_pow_left₀ hsum hle 2

theorem ABs_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    ABs eiC al1 P1 ≤ ABs eiC al2 P2 := by
  have hm := eiC_signsMod; have hP2 := hP1.mono hP12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have _ := hP1.S0s; have _ := hP2.S0s; have _ := hP12.S0s
  have _ := hP12.sI1r; have _ := hP12.sI2r; have _ := hP12.supv2
  have _ := hm.SF_ab_0; have _ := hm.SF_ab_al; have _ := hm.SF_ab_1; have _ := hm.SF_ab_2; have _ := hm.SF_ab_3
  unfold ABs; gcongr

theorem BTs_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    BTs eiC al1 P1 ≤ BTs eiC al2 P2 := by
  have hm := eiC_signsMod; have hP2 := hP1.mono hP12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have _ := hP1.S0s; have _ := hP2.S0s; have _ := hP12.S0s
  have _ := hP12.sI1r; have _ := hP12.sI2r; have _ := hP12.supv2
  have _ := hm.SF_beta_0; have _ := hm.SF_beta_al; have _ := hm.SF_beta_1; have _ := hm.SF_beta_2; have _ := hm.SF_beta_3
  unfold BTs; gcongr

theorem ABx_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    ABx eiC al1 N1 P1 ≤ ABx eiC al2 N2 P2 := by
  have hm := eiC_signsMod; have hN2 := hN1.mono hN12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hQs := Qs_mono hN1 hN12
  have hABs := ABs_mono hal1 hal12 hP1 hP12
  have _ := hN1.A; have _ := hN2.A; have _ := hN12.A
  have _ := hm.CAB0; have _ := hm.CAB0_dlead; have _ := hm.MAB; have _ := hm.QAB
  unfold ABx; gcongr

theorem BTx_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    BTx eiC al1 N1 P1 ≤ BTx eiC al2 N2 P2 := by
  have hm := eiC_signsMod; have hN2 := hN1.mono hN12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hQs := Qs_mono hN1 hN12
  have hBTs := BTs_mono hal1 hal12 hP1 hP12
  have _ := hN1.A; have _ := hN2.A; have _ := hN12.A
  have _ := hm.BETA0; have _ := hm.BETA0_dlead; have _ := hm.BETA1; have _ := hm.QB
  unfold BTx; gcongr

theorem ABc_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) : ABc eiC al1 ≤ ABc eiC al2 :=
  mul_le_mul_of_nonneg_left (Fn_mono hal1 hal12) eiC_signsMod.PHIAB

theorem BTc_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) : BTc eiC al1 ≤ BTc eiC al2 :=
  mul_le_mul_of_nonneg_left (Fn_mono hal1 hal12) eiC_signsMod.BETAF

theorem AB_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    AB eiC al1 N1 P1 ≤ AB eiC al2 N2 P2 :=
  add_le_add (ABx_mono hal1 hal12 hN1 hN12 hP1 hP12) (ABc_mono hal1 hal12)

theorem np3_mono (hal12 : al1 ≤ al2) : np3 eiC al1 ≤ np3 eiC al2 := by
  have hb := eiC_signsBase
  have _ := hb.NH2
  unfold np3; gcongr

theorem EAt_mono (hN12 : N1.Le N2) (hP12 : P1.Le P2) : EAt eiC N1 P1 ≤ EAt eiC N2 P2 := by
  have hm := eiC_signsMod; have hir := eiC_signsIR; have hb := eiC_signsBase; have hza := eiC_signsZA
  have _ := hN12.V0; have _ := hN12.A; have _ := hP12.sw16
  have _ : 0 ≤ max (max eiC.ZA_EA0 eiC.ZB_EA0) eiC.IR_EA0 := le_max_of_le_left (le_max_of_le_left hza.ZA_EA0)
  have _ := hb.RWR; have _ := hir.IR_EA1; have _ := hm.hEA1; have _ := hm.HEA1
  unfold EAt; gcongr

theorem SigmaZ_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    SigmaZ eiC N1 P1 ≤ SigmaZ eiC N2 P2 := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hza := eiC_signsZA
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hsZ := sZ_mono hP12
  have hsZ0 : 0 ≤ sZ eiC P1 := sZ_nonneg hP1
  have _ := sZ_nonneg hP2
  have hsZ2 : sZ eiC P1 ^ 2 ≤ sZ eiC P2 ^ 2 := pow_le_pow_left₀ hsZ0 hsZ 2
  have hsZ3 : sZ eiC P1 ^ 3 ≤ sZ eiC P2 ^ 3 := pow_le_pow_left₀ hsZ0 hsZ 3
  have hsG := sG_mono hP12
  have _ := sG_nonneg hP1; have _ := sG_nonneg hP2
  have _ := hN1.V0; have _ := hN1.V1; have _ := hN1.V2; have _ := hN1.V3
  have _ := hN2.V0; have _ := hN2.V1; have _ := hN2.V2; have _ := hN2.V3
  have _ := hN12.V0; have _ := hN12.V1; have _ := hN12.V2; have _ := hN12.V3
  have _ := hP12.sw16; have _ := hm.hB0; have _ := hm.HB0; have _ := hb.PSI1
  have _ : 0 ≤ max eiC.ZA_d010 eiC.ZB_d010 := le_max_of_le_left hza.ZA_d010
  have _ : 0 ≤ max eiC.ZA_d010_a eiC.ZB_d010_a := le_max_of_le_left hza.ZA_d010_a
  have _ : 0 ≤ max eiC.ZA_d100 eiC.ZB_d100 := le_max_of_le_left hza.ZA_d100
  have _ : 0 ≤ max eiC.ZA_d010_b eiC.ZB_d010_b := le_max_of_le_left hza.ZA_d010_b
  have _ : 0 ≤ max eiC.ZA_d100_a eiC.ZB_d100_a := le_max_of_le_left hza.ZA_d100_a
  have _ : 0 ≤ max eiC.ZA_d100_b eiC.ZB_d100_b := le_max_of_le_left hza.ZA_d100_b
  have _ : 0 ≤ max eiC.ZA_d200 eiC.ZB_d200 := le_max_of_le_left hza.ZA_d200
  have _ : 0 ≤ max eiC.ZA_d200_a eiC.ZB_d200_a := le_max_of_le_left hza.ZA_d200_a
  have _ : 0 ≤ max eiC.ZA_d200_b eiC.ZB_d200_b := le_max_of_le_left hza.ZA_d200_b
  have _ : 0 ≤ max eiC.ZA_d110 eiC.ZB_d110 := le_max_of_le_left hza.ZA_d110
  have _ : 0 ≤ max eiC.ZA_d110_a eiC.ZB_d110_a := le_max_of_le_left hza.ZA_d110_a
  have _ : 0 ≤ max eiC.ZA_d110_b eiC.ZB_d110_b := le_max_of_le_left hza.ZA_d110_b
  have _ : 0 ≤ max eiC.ZA_d300 eiC.ZB_d300 := le_max_of_le_left hza.ZA_d300
  have _ : 0 ≤ max eiC.ZA_d300_a eiC.ZB_d300_a := le_max_of_le_left hza.ZA_d300_a
  have _ : 0 ≤ max eiC.ZA_d300_b eiC.ZB_d300_b := le_max_of_le_left hza.ZA_d300_b
  have _ : 0 ≤ max eiC.ZA_A1 eiC.ZB_A1 := le_max_of_le_left hza.ZA_A1
  have _ : 0 ≤ max eiC.ZA_B1 eiC.ZB_B1 := le_max_of_le_left hza.ZA_B1
  unfold SigmaZ; gcongr

theorem R5_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    R5 eiC N1 P1 ≤ R5 eiC N2 P2 := by
  have hir := eiC_signsIR
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hS1 := S1z_mono hN1 hN12 hP12
  have hS2 := S2z_mono hN1 hN12 hP12
  have _ := S1z_nonneg (N := N1) hP1; have _ := S1z_nonneg (N := N2) hP2
  have _ := S2z_nonneg (N := N1) hP1; have _ := S2z_nonneg (N := N2) hP2
  have hS2r2 : P1.S2r ^ 2 ≤ P2.S2r ^ 2 := pow_le_pow_left₀ hP1.S2r hP12.S2r 2
  have hS2r3 : P1.S2r ^ 3 ≤ P2.S2r ^ 3 := pow_le_pow_left₀ hP1.S2r hP12.S2r 3
  have _ := hN1.A; have _ := hN1.W1; have _ := hN1.B; have _ := hN1.W3; have _ := hN1.D4
  have _ := hN2.A; have _ := hN2.W1; have _ := hN2.B; have _ := hN2.W3; have _ := hN2.D4
  have _ := hN12.A; have _ := hN12.W1; have _ := hN12.B; have _ := hN12.W3; have _ := hN12.D4
  have _ := hP1.S2r; have _ := hP2.S2r; have _ := hP12.S2r
  have _ := hir.IR_d010; have _ := hir.IR_d010_a; have _ := hir.IR_d100; have _ := hir.IR_d010_b
  have _ := hir.IR_d100_a; have _ := hir.IR_d100_b; have _ := hir.IR_d200; have _ := hir.IR_d200_a
  have _ := hir.IR_d200_b; have _ := hir.IR_d110; have _ := hir.IR_d110_a; have _ := hir.IR_d110_b
  have _ := hir.IR_d300; have _ := hir.IR_d300_a; have _ := hir.IR_d300_b
  have _ := hir.IR_A1; have _ := hir.IR_B1; have _ := hir.IR_B0
  unfold R5; gcongr

theorem I0_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    I0 eiC al1 N1 P1 ≤ I0 eiC al2 N2 P2 := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hir := eiC_signsIR; have hza := eiC_signsZA
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hc1 := C1_mono hP12
  have hsz := sZ_mono hP12
  have hsz2 : sZ eiC P1 ^ 2 ≤ sZ eiC P2 ^ 2 := pow_le_pow_left₀ (sZ_nonneg hP1) hsz 2
  have hRQ := RQ_mono hN1 hN12 hP1 hP12
  have hC0W := C0W_mono hN12 hP12
  have hAB := AB_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hABx := ABx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hBTx := BTx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hnp3 := np3_mono hal12
  have hEAt := EAt_mono hN12 hP12
  have hW1_2 : N1.W1 ^ 2 ≤ N2.W1 ^ 2 := pow_le_pow_left₀ hN1.W1 hN12.W1 2
  have hB_2 : N1.B ^ 2 ≤ N2.B ^ 2 := pow_le_pow_left₀ hN1.B hN12.B 2
  have hV0_2 : N1.V0 ^ 2 ≤ N2.V0 ^ 2 := pow_le_pow_left₀ hN1.V0 hN12.V0 2
  have hV2_2 : N1.V2 ^ 2 ≤ N2.V2 ^ 2 := pow_le_pow_left₀ hN1.V2 hN12.V2 2
  have hS2r_2 : P1.S2r ^ 2 ≤ P2.S2r ^ 2 := pow_le_pow_left₀ hP1.S2r hP12.S2r 2
  have _ := hN1.A; have _ := hN1.W1; have _ := hN1.B; have _ := hN1.W3
  have _ := hN1.V0; have _ := hN1.V1; have _ := hN1.V2
  have _ := hN2.A; have _ := hN2.W1; have _ := hN2.B; have _ := hN2.W3
  have _ := hN2.V0; have _ := hN2.V1; have _ := hN2.V2
  have _ := hN12.A; have _ := hN12.W1; have _ := hN12.B; have _ := hN12.W3
  have _ := hN12.V0; have _ := hN12.V1; have _ := hN12.V2
  have _ := hP1.sw16; have _ := hP2.sw16; have _ := hP12.sw16
  have _ := hP1.S2r; have _ := hP2.S2r; have _ := hP12.S2r
  have _ := sZ_nonneg hP1; have _ := sZ_nonneg hP2
  have _ := C1_nonneg hP1; have _ := C1_nonneg hP2
  have _ := RQ_nonneg hN1 hP1; have _ := RQ_nonneg hN2 hP2
  have _ := C0W_nonneg hN1 hP1; have _ := C0W_nonneg hN2 hP2
  have _ := AB_nonneg hal1 hN1 hP1; have _ := AB_nonneg hal2 hN2 hP2
  have _ := ABx_nonneg hal1 hN1 hP1; have _ := ABx_nonneg hal2 hN2 hP2
  have _ := BTx_nonneg hal1 hN1 hP1; have _ := BTx_nonneg hal2 hN2 hP2
  have _ := np3_nonneg hal1; have _ := np3_nonneg hal2
  have _ := EAt_nonneg hN1 hP1; have _ := EAt_nonneg hN2 hP2
  have _ := hb.AF; have _ := hb.BF; have _ := cbar_nonneg; have _ := hb.two_PSI1
  have _ := hb.PSI1; have _ := hb.PSI2; have _ := hb.KAP_Z1; have _ := hb.KAP_IR; have _ := hb.RWR
  have _ := hm.hA0; have _ := hm.HA0; have _ := hb.T0; have _ := hb.TC0; have _ := hm.QUF
  have _ := hb.NAB; have _ := hb.NP12
  have _ := hir.IR_d010; have _ := hir.IR_d100; have _ := hir.IR_A1; have _ := hir.IR_A0
  have _ := hir.IR_d200; have _ := hir.IR_d110; have _ := hir.IR_d300
  have _ : 0 ≤ max eiC.ZA_d010 eiC.ZB_d010 := le_max_of_le_left hza.ZA_d010
  have _ : 0 ≤ max eiC.ZA_d100 eiC.ZB_d100 := le_max_of_le_left hza.ZA_d100
  have _ : 0 ≤ max eiC.ZA_A1 eiC.ZB_A1 := le_max_of_le_left hza.ZA_A1
  have _ : 0 ≤ max eiC.ZA_d200 eiC.ZB_d200 := le_max_of_le_left hza.ZA_d200
  have _ : 0 ≤ max eiC.ZA_d110 eiC.ZB_d110 := le_max_of_le_left hza.ZA_d110
  have _ : 0 ≤ max eiC.ZA_d300 eiC.ZB_d300 := le_max_of_le_left hza.ZA_d300
  have _ : 0 ≤ max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ0)
  have _ : 0 ≤ max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ1)
  unfold I0; gcongr

theorem I2_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    I2 eiC al1 N1 P1 ≤ I2 eiC al2 N2 P2 := by
  have hb := eiC_signsBase; have hm := eiC_signsMod; have hza := eiC_signsZA
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hDV := DV_mono hN12
  have hc1 := C1_mono hP12
  have hRQ := RQ_mono hN1 hN12 hP1 hP12
  have hSig := SigmaZ_mono hN1 hN12 hP1 hP12
  have hR5 := R5_mono hN1 hN12 hP1 hP12
  have hC0W := C0W_mono hN12 hP12
  have hAB := AB_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hABx := ABx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hBTx := BTx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hnp3 := np3_mono hal12
  have hEAt := EAt_mono hN12 hP12
  have hV2_2 : N1.V2 ^ 2 ≤ N2.V2 ^ 2 := pow_le_pow_left₀ hN1.V2 hN12.V2 2
  have _ := hN1.W1; have _ := hN1.B; have _ := hN1.W3; have _ := hN1.D4
  have _ := hN1.V0; have _ := hN1.V1; have _ := hN1.V2; have _ := hN1.V3; have _ := hN1.V4
  have _ := hN2.W1; have _ := hN2.B; have _ := hN2.W3; have _ := hN2.D4
  have _ := hN2.V0; have _ := hN2.V1; have _ := hN2.V2; have _ := hN2.V3; have _ := hN2.V4
  have _ := hN12.W1; have _ := hN12.B; have _ := hN12.W3; have _ := hN12.D4
  have _ := hN12.V0; have _ := hN12.V1; have _ := hN12.V2; have _ := hN12.V3; have _ := hN12.V4
  have _ := DV_nonneg hN1; have _ := DV_nonneg hN2
  have _ := C1_nonneg hP1; have _ := C1_nonneg hP2
  have _ := RQ_nonneg hN1 hP1; have _ := RQ_nonneg hN2 hP2
  have _ := SigmaZ_nonneg hN1 hP1; have _ := SigmaZ_nonneg hN2 hP2
  have _ := R5_nonneg hN1 hP1; have _ := R5_nonneg hN2 hP2
  have _ := C0W_nonneg hN1 hP1; have _ := C0W_nonneg hN2 hP2
  have _ := AB_nonneg hal1 hN1 hP1; have _ := AB_nonneg hal2 hN2 hP2
  have _ := ABx_nonneg hal1 hN1 hP1; have _ := ABx_nonneg hal2 hN2 hP2
  have _ := BTx_nonneg hal1 hN1 hP1; have _ := BTx_nonneg hal2 hN2 hP2
  have _ := np3_nonneg hal1; have _ := np3_nonneg hal2
  have _ := EAt_nonneg hN1 hP1; have _ := EAt_nonneg hN2 hP2
  have _ := hb.E1; have _ := hb.E0; have _ := hb.CF0; have _ := hb.CF1; have _ := hb.CF2; have _ := hb.CF3
  have _ := cbar_nonneg; have _ := hb.RWR; have _ := hb.T2; have _ := hb.Q2B; have _ := hb.PSI1
  have _ := hb.TC2; have _ := hm.QUF; have _ := hb.NAB; have _ := hb.NP12
  have _ : 0 ≤ max (max eiC.ZA_DQ0 eiC.ZB_DQ0) eiC.IR_DQ0 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ0)
  have _ : 0 ≤ max (max eiC.ZA_DQ1 eiC.ZB_DQ1) eiC.IR_DQ1 := le_max_of_le_left (le_max_of_le_left hza.ZA_DQ1)
  unfold I2; gcongr

theorem L0_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    L0 eiC al1 N1 ≤ L0 eiC al2 N2 := by
  have hb := eiC_signsBase; have hN2 := hN1.mono hN12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hFnW := FnW_mono hal1 hal12
  have hABc := ABc_mono hal1 hal12
  have hBTc := BTc_mono hal1 hal12
  have hnp3 := np3_mono hal12
  have _ := FnW_nonneg hal1; have _ := FnW_nonneg hal2
  have _ := ABc_nonneg hal1; have _ := ABc_nonneg hal2
  have _ := BTc_nonneg hal1; have _ := BTc_nonneg hal2
  have _ := np3_nonneg hal1; have _ := np3_nonneg hal2
  have _ := hN1.V0; have _ := hN1.V1; have _ := hN2.V0; have _ := hN2.V1
  have _ := hN12.V0; have _ := hN12.V1
  have _ := hb.KAP; have _ := hb.NAB; have _ := hb.NP12
  unfold L0; gcongr

theorem L2_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    L2 eiC al1 N1 ≤ L2 eiC al2 N2 := by
  have hb := eiC_signsBase; have hN2 := hN1.mono hN12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hFnWd := FnWd_mono hal1 hal12
  have hABc := ABc_mono hal1 hal12
  have hBTc := BTc_mono hal1 hal12
  have hnp3 := np3_mono hal12
  have hDV := DV_mono hN12
  have _ := FnWd_nonneg hal1; have _ := FnWd_nonneg hal2
  have _ := ABc_nonneg hal1; have _ := ABc_nonneg hal2
  have _ := BTc_nonneg hal1; have _ := BTc_nonneg hal2
  have _ := np3_nonneg hal1; have _ := np3_nonneg hal2
  have _ := DV_nonneg hN1; have _ := DV_nonneg hN2
  have _ := hb.NAB; have _ := hb.NP12
  unfold L2; gcongr

end EISMono

/-! ### Monotonicity of `E02S` expressions in `(al, N, P, R)` -/

section E02SMono

variable {al1 al2 : ℝ} {N1 N2 : EINorms} {P1 P2 : EISup} {R1 R2 : E02Sup}

theorem sFar_mono (hP12 : P1.Le P2) (j : Fin 3) : sFar eiC P1 j ≤ sFar eiC P2 j := by
  fin_cases j
  · simp [sFar, hP12.S0s]
  · simp [sFar, max_le_max hP12.sI1r le_rfl]
  · simp [sFar, max_le_max hP12.sI2r le_rfl]

theorem cubGen_mono {c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
    c201 c202 c210 c211 c212 c300 c301 c302 : ℝ}
    (hc : CubCoefs c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
      c201 c202 c210 c211 c212 c300 c301 c302)
    (hN1 : N1.Nonneg) (hN12 : N1.Le N2) {s1 s2 : Fin 3 → ℝ}
    (hs0_nn : 0 ≤ s1 0) (hs1_nn : 0 ≤ s1 1) (hs0 : s1 0 ≤ s2 0) (hs1 : s1 1 ≤ s2 1) :
    cubGen c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
      c201 c202 c210 c211 c212 c300 c301 c302 N1 s1
      ≤ cubGen c012 c021 c022 c030 c031 c032 c102 c111 c112 c120 c121 c122
          c201 c202 c210 c211 c212 c300 c301 c302 N2 s2 := by
  have hN2 := hN1.mono hN12
  have _ := hs0_nn.trans hs0; have _ := hs1_nn.trans hs1
  have _ := hN1.A; have _ := hN1.W1; have _ := hN1.B
  have _ := hN2.A; have _ := hN2.W1; have _ := hN2.B
  have _ := hN12.A; have _ := hN12.W1; have _ := hN12.B
  have _ := hc.h012; have _ := hc.h021; have _ := hc.h022; have _ := hc.h030
  have _ := hc.h031; have _ := hc.h032; have _ := hc.h102; have _ := hc.h111
  have _ := hc.h112; have _ := hc.h120; have _ := hc.h121; have _ := hc.h122
  have _ := hc.h201; have _ := hc.h202; have _ := hc.h210; have _ := hc.h211
  have _ := hc.h212; have _ := hc.h300; have _ := hc.h301; have _ := hc.h302
  unfold cubGen; gcongr

theorem cubE0_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2)
    (hR1 : R1.Nonneg) (hR12 : R1.Le R2) :
    cubE0 e02C eiC N1 P1 R1 ≤ cubE0 e02C eiC N2 P2 R2 := by
  have hs := e02C_signs
  have t0 : cubReg0 e02C N1 (R1.rs 0) ≤ cubReg0 e02C N2 (R2.rs 0) :=
    cubGen_mono hs.cf0 hN1 hN12 (hR1.rs 0 0) (hR1.rs 0 1) (hR12.rs 0 0) (hR12.rs 0 1)
  have t1 : cubReg1 e02C N1 (R1.rs 1) ≤ cubReg1 e02C N2 (R2.rs 1) :=
    cubGen_mono hs.cf1 hN1 hN12 (hR1.rs 1 0) (hR1.rs 1 1) (hR12.rs 1 0) (hR12.rs 1 1)
  have t2 : cubReg2 e02C N1 (R1.rs 2) ≤ cubReg2 e02C N2 (R2.rs 2) :=
    cubGen_mono hs.cf2 hN1 hN12 (hR1.rs 2 0) (hR1.rs 2 1) (hR12.rs 2 0) (hR12.rs 2 1)
  have t3 : cubReg3 e02C N1 (R1.rs 3) ≤ cubReg3 e02C N2 (R2.rs 3) :=
    cubGen_mono hs.cf3 hN1 hN12 (hR1.rs 3 0) (hR1.rs 3 1) (hR12.rs 3 0) (hR12.rs 3 1)
  have t4 : cubReg4 e02C N1 (R1.rs 4) ≤ cubReg4 e02C N2 (R2.rs 4) :=
    cubGen_mono hs.cf4 hN1 hN12 (hR1.rs 4 0) (hR1.rs 4 1) (hR12.rs 4 0) (hR12.rs 4 1)
  have t5 : cubReg5 e02C N1 (R1.rs 5) ≤ cubReg5 e02C N2 (R2.rs 5) :=
    cubGen_mono hs.cf5 hN1 hN12 (hR1.rs 5 0) (hR1.rs 5 1) (hR12.rs 5 0) (hR12.rs 5 1)
  have t6 : cubReg6 e02C N1 (sFar eiC P1) ≤ cubReg6 e02C N2 (sFar eiC P2) :=
    cubGen_mono hs.cf6 hN1 hN12 (sFar_nonneg hP1 0) (sFar_nonneg hP1 1)
      (sFar_mono hP12 0) (sFar_mono hP12 1)
  unfold cubE0; linarith

theorem h8E0_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    h8E0 e02C N1 P1 ≤ h8E0 e02C N2 P2 := by
  have hb1 := e02C_signsBase1; have hc := e02C_signsC3S
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hV0_2 : N1.V0 ^ 2 ≤ N2.V0 ^ 2 := pow_le_pow_left₀ hN1.V0 hN12.V0 2
  have hV1_2 : N1.V1 ^ 2 ≤ N2.V1 ^ 2 := pow_le_pow_left₀ hN1.V1 hN12.V1 2
  have hS0s_2 : P1.S0s ^ 2 ≤ P2.S0s ^ 2 := pow_le_pow_left₀ hP1.S0s hP12.S0s 2
  have hS0s_3 : P1.S0s ^ 3 ≤ P2.S0s ^ 3 := pow_le_pow_left₀ hP1.S0s hP12.S0s 3
  have _ := hN1.V0; have _ := hN1.V1; have _ := hN2.V0; have _ := hN2.V1
  have _ := hN12.V0; have _ := hN12.V1
  have _ := hP1.sI1r; have _ := hP1.S0s; have _ := hP2.sI1r; have _ := hP2.S0s
  have _ := hP12.sI1r; have _ := hP12.S0s
  have _ := hb1.RW; have _ := hb1.IRW; have _ := hb1.IR
  have _ := hc.C3S_030; have _ := hc.C3S_120; have _ := hc.C3S_021; have _ := hc.C3S_111
  have _ := hc.C3S_012; have _ := hc.C3S_102; have _ := hc.C3S_201; have _ := hc.C3S_210; have _ := hc.C3S_300
  unfold h8E0; gcongr

theorem alinE0_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    alinE0 e02C al1 N1 ≤ alinE0 e02C al2 N2 := by
  have hb1 := e02C_signsBase1; have hN2 := hN1.mono hN12
  have hA2 : N1.A ^ 2 ≤ N2.A ^ 2 := pow_le_pow_left₀ hN1.A hN12.A 2
  have hW1_2 : N1.W1 ^ 2 ≤ N2.W1 ^ 2 := pow_le_pow_left₀ hN1.W1 hN12.W1 2
  have hB2 : N1.B ^ 2 ≤ N2.B ^ 2 := pow_le_pow_left₀ hN1.B hN12.B 2
  have _ := hN1.A; have _ := hN1.W1; have _ := hN1.B
  have _ := hN2.A; have _ := hN2.W1; have _ := hN2.B
  have _ := hN12.A; have _ := hN12.W1; have _ := hN12.B
  have _ := hb1.ALIN_sq; have _ := hb1.ALIN_AB; have _ := hb1.ALIN_W1B; have _ := hb1.ALIN_BB
  have _ := hal1.trans hal12
  unfold alinE0; gcongr

theorem modE0_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    modE0 e02C al1 N1 ≤ modE0 e02C al2 N2 := by
  have hA2 : N1.A ^ 2 ≤ N2.A ^ 2 := pow_le_pow_left₀ hN1.A hN12.A 2
  have _ := e02C_signsBase1.MODA
  have _ := hal1.trans hal12
  unfold modE0; gcongr

theorem stripE0_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    stripE0 e02C eiC N1 ≤ stripE0 e02C eiC N2 := by
  have hb1 := e02C_signsBase1; have hm := eiC_signsMod; have hN2 := hN1.mono hN12
  have hV0_2 : N1.V0 ^ 2 ≤ N2.V0 ^ 2 := pow_le_pow_left₀ hN1.V0 hN12.V0 2
  have hA2 : N1.A ^ 2 ≤ N2.A ^ 2 := pow_le_pow_left₀ hN1.A hN12.A 2
  have _ := hN1.A; have _ := hN1.W1; have _ := hN2.A; have _ := hN2.W1
  have _ := hN12.A; have _ := hN12.W1
  have _ := hb1.SB; have _ := hb1.SA; have _ := hb1.IA; have _ := KR16_nonneg; have _ := hm.PHX
  unfold stripE0; gcongr

theorem qbE0_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    qbE0 e02C eiC N1 ≤ qbE0 e02C eiC N2 := by
  have hQs := Qs_mono hN1 hN12
  have _ := Qs_nonneg N1; have _ := Qs_nonneg N2; have _ := hN1.A; have _ := hN12.A
  have _ := e02C_signsBase1.b752; have _ := eiC_signsMod.QB
  unfold qbE0; gcongr

theorem W1X_mono (hN12 : N1.Le N2) (hP12 : P1.Le P2) :
    W1X e02C N1 P1 ≤ W1X e02C N2 P2 := by
  have _ := e02C_signsBase2.XW_COEF; have _ := hN12.W1; have _ := hP12.S0s
  unfold W1X; gcongr

theorem R0add_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) :
    R0add e02C eiC al1 N1 P1 ≤ R0add e02C eiC al2 N2 P2 := by
  have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2; have hm := eiC_signsMod
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hBTs := BTs_mono hal1 hal12 hP1 hP12
  have hABs := ABs_mono hal1 hal12 hP1 hP12
  have hABx := ABx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hBTx := BTx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hAB := AB_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hQs := Qs_mono hN1 hN12
  have hW1X := W1X_mono hN12 hP12
  have hS0s_2 : P1.S0s ^ 2 ≤ P2.S0s ^ 2 := pow_le_pow_left₀ hP1.S0s hP12.S0s 2
  have hV0_2 : N1.V0 ^ 2 ≤ N2.V0 ^ 2 := pow_le_pow_left₀ hN1.V0 hN12.V0 2
  have hV1_2 : N1.V1 ^ 2 ≤ N2.V1 ^ 2 := pow_le_pow_left₀ hN1.V1 hN12.V1 2
  have hA2 : N1.A ^ 2 ≤ N2.A ^ 2 := pow_le_pow_left₀ hN1.A hN12.A 2
  have hal_2 : al1 ^ 2 ≤ al2 ^ 2 := pow_le_pow_left₀ hal1 hal12 2
  have _ := hN1.A; have _ := hN1.V0; have _ := hN1.V1
  have _ := hN2.A; have _ := hN2.V0; have _ := hN2.V1
  have _ := hN12.A; have _ := hN12.V0; have _ := hN12.V1
  have _ := hP1.S0s; have _ := hP2.S0s; have _ := hP12.S0s
  have _ := hP1.Sall34; have _ := hP2.Sall34; have _ := hP12.Sall34
  have _ := W1X_nonneg hN1 hP1; have _ := W1X_nonneg hN2 hP2
  have _ := BTs_nonneg hal1 hP1; have _ := BTs_nonneg hal2 hP2
  have _ := ABs_nonneg hal1 hP1; have _ := ABs_nonneg hal2 hP2
  have _ := ABx_nonneg hal1 hN1 hP1; have _ := ABx_nonneg hal2 hN2 hP2
  have _ := BTx_nonneg hal1 hN1 hP1; have _ := BTx_nonneg hal2 hN2 hP2
  have _ := AB_nonneg hal1 hN1 hP1; have _ := AB_nonneg hal2 hN2 hP2
  have _ := Qs_nonneg N1; have _ := Qs_nonneg N2
  have _ := hb1.N3P; have _ := hb1.M_STRIP_00; have _ := hb1.M_STRIP_01; have _ := hb1.M_STRIP_02
  have _ := hb1.M_STRIP_11; have _ := hb1.M_STRIP_12; have _ := hb1.M_STRIP_22
  have _ := hb1.IR; have _ := hb1.IRW; have _ := hb1.RW
  have _ := hb2.CD0; have _ := hb2.CD1; have _ := hb2.CA0; have _ := hb2.CB0
  have _ := hb2.CA1; have _ := hb2.CB1; have _ := hb2.GABN; have _ := hb2.LOOPC
  have _ := hb2.RA2; have _ := hb2.RB2; have _ := hb2.HOB; have _ := hb2.H12AB; have _ := hb2.H12B
  have _ := hm.QAB; have _ := hm.BETA1; have _ := hm.QB
  unfold R0add; gcongr

theorem R0p_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) (hR1 : R1.Nonneg) (hR12 : R1.Le R2) :
    R0p e02C eiC al1 N1 P1 R1 ≤ R0p e02C eiC al2 N2 P2 R2 := by
  have ha := alinE0_mono hal1 hal12 hN1 hN12
  have hm := modE0_mono hal1 hal12 hN1 hN12
  have hc := cubE0_mono hN1 hN12 hP1 hP12 hR1 hR12
  have hh := h8E0_mono hN1 hN12 hP1 hP12
  have hs := stripE0_mono hN1 hN12
  have hq := qbE0_mono hN1 hN12
  have hr := R0add_mono hal1 hal12 hN1 hN12 hP1 hP12
  unfold R0p; linarith

theorem forcE0_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    forcE0 e02C eiC al1 N1 ≤ forcE0 e02C eiC al2 N2 := by
  have hFn := Fn_mono hal1 hal12
  have _ := Fn_nonneg hal1; have _ := hN1.A; have _ := hN12.A
  have _ := e02C_signsBase1.f572
  have _ := Fn_nonneg (hal1.trans hal12)
  unfold forcE0; gcongr

theorem Dq_mono (hN12 : N1.Le N2) : Dq e02C N1 ≤ Dq e02C N2 := by
  have hb1 := e02C_signsBase1
  have _ := hN12.D4; have _ := hN12.W3; have _ := hN12.B
  have _ := hb1.t22; have _ := hb1.t12
  unfold Dq; gcongr

theorem supw2f_mono (hP12 : P1.Le P2) (hR12 : R1.Le R2) :
    supw2f eiC P1 R1 ≤ supw2f eiC P2 R2 := by
  unfold supw2f
  refine max_le_max (max_le_max (max_le_max (hR12.rs 0 2) (hR12.rs 1 2))
      (max_le_max (max_le_max (hR12.rs 2 2) (hR12.rs 3 2)) (max_le_max (hR12.rs 4 2) (hR12.rs 5 2))))
    (max_le_max hP12.sI2r le_rfl)

theorem wstrip_mono (hP12 : P1.Le P2) : wstrip P1 ≤ wstrip P2 :=
  mul_le_mul_of_nonneg_left hP12.S0s (Real.sqrt_nonneg _)

theorem ND_mono (hN1 : N1.Nonneg) (hN12 : N1.Le N2) (hP1 : P1.Nonneg) (hP12 : P1.Le P2)
    (hR1 : R1.Nonneg) (hR12 : R1.Le R2) :
    ND e02C eiC N1 P1 R1 ≤ ND e02C eiC N2 P2 R2 := by
  have hb2 := e02C_signsBase2; have hP2 := hP1.mono hP12; have hR2 := hR1.mono hR12
  have hsup := supw2f_mono hP12 hR12
  have hsup0 : 0 ≤ supw2f eiC P1 R1 := supw2f_nonneg hP1
  have _ := supw2f_nonneg (R := R2) hP2
  have hsup2 : supw2f eiC P1 R1 ^ 2 ≤ supw2f eiC P2 R2 ^ 2 := pow_le_pow_left₀ hsup0 hsup 2
  have hw2 : R1.w2tip ^ 2 ≤ R2.w2tip ^ 2 := pow_le_pow_left₀ hR1.w2tip hR12.w2tip 2
  have _ := hR1.w2tip; have _ := hR2.w2tip; have _ := hR12.w2tip
  have _ := hN12.A; have _ := hN12.W1; have _ := hN12.B; have _ := hN12.W3; have _ := hN12.D4
  have _ := hN1.B; have _ := hN1.W3
  have _ := hb2.ND1; have _ := hb2.ND2; have _ := hb2.ND3; have _ := hb2.ND4
  have _ := hb2.ND5; have _ := hb2.ND6; have _ := hb2.ND7; have _ := hb2.ND8
  have _ := hb2.NF1; have _ := hb2.NF2; have _ := hb2.NF3; have _ := hb2.NF4
  have _ := hb2.NF5; have _ := hb2.NF6; have _ := hb2.NF7
  unfold ND; gcongr

theorem wprt_mono (hN12 : N1.Le N2) (hP12 : P1.Le P2) :
    wprt e02C N1 P1 ≤ wprt e02C N2 P2 := by
  have hb2 := e02C_signsBase2
  have _ := hN12.A; have _ := hN12.W1; have _ := hP12.S0s
  have _ := hb2.CA0; have _ := hb2.CB0; have _ := hb2.CA1; have _ := hb2.CB1; have _ := hb2.XW_COEF
  unfold wprt; gcongr

theorem u0pr_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) :
    u0pr e02C al1 ≤ u0pr e02C al2 := by
  have hb2 := e02C_signsBase2; have hal2 : 0 ≤ al2 := hal1.trans hal12
  have _ := hb2.GABN; have _ := hb2.RA2; have _ := hb2.RB2
  unfold u0pr; gcongr

theorem E2add_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) (hR1 : R1.Nonneg) (hR12 : R1.Le R2) :
    E2add e02C eiC al1 N1 P1 R1 ≤ E2add e02C eiC al2 N2 P2 R2 := by
  have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2; have hm := eiC_signsMod
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12; have hR2 := hR1.mono hR12
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have hDq := Dq_mono hN12
  have hABs := ABs_mono hal1 hal12 hP1 hP12
  have hBTx := BTx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hABx := ABx_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hABc := ABc_mono hal1 hal12
  have hQs := Qs_mono hN1 hN12
  have hsup := supw2f_mono hP12 hR12
  have hwstrip := wstrip_mono hP12
  have hwprt := wprt_mono hN12 hP12
  have hu0pr := u0pr_mono hal1 hal12
  have hsup2 : supw2f eiC P1 R1 ^ 2 ≤ supw2f eiC P2 R2 ^ 2 :=
    pow_le_pow_left₀ (supw2f_nonneg hP1) hsup 2
  have _ := Dq_nonneg hN1; have _ := Dq_nonneg hN2
  have _ := ABs_nonneg hal1 hP1; have _ := ABs_nonneg hal2 hP2
  have _ := BTx_nonneg hal1 hN1 hP1; have _ := BTx_nonneg hal2 hN2 hP2
  have _ := ABx_nonneg hal1 hN1 hP1; have _ := ABx_nonneg hal2 hN2 hP2
  have _ := ABc_nonneg hal1; have _ := ABc_nonneg hal2
  have _ := Qs_nonneg N1; have _ := Qs_nonneg N2
  have _ := supw2f_nonneg (R := R1) hP1; have _ := supw2f_nonneg (R := R2) hP2
  have _ := wstrip_nonneg hP1; have _ := wstrip_nonneg hP2
  have _ := wprt_nonneg hN1 hP1; have _ := wprt_nonneg hN2 hP2
  have _ := u0pr_nonneg hal1; have _ := u0pr_nonneg hal2
  have _ := hN1.A; have _ := hN1.V0; have _ := hN1.V1; have _ := hN1.V2; have _ := hN1.V3
  have _ := hN2.A; have _ := hN2.V0; have _ := hN2.V1; have _ := hN2.V2; have _ := hN2.V3
  have _ := hN12.A; have _ := hN12.V0; have _ := hN12.V1; have _ := hN12.V2; have _ := hN12.V3
  have _ := hb1.NF12; have _ := hb1.N3E2
  have _ := hb2.DAB; have _ := hb2.NH2R; have _ := hb2.SRW
  have _ := hb2.NF1; have _ := hb2.NF2; have _ := hb2.NF3; have _ := hb2.NF4
  have _ := hb2.NF5; have _ := hb2.NF6; have _ := hb2.NF7
  have _ := hm.CAB0_dlead; have _ := hm.MAB; have _ := hm.QAB
  unfold E2add; gcongr

theorem R2p_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) (hR1 : R1.Nonneg) (hR12 : R1.Le R2) :
    R2p e02C eiC al1 N1 P1 R1 ≤ R2p e02C eiC al2 N2 P2 R2 := by
  have hb1 := e02C_signsBase1
  have hN2 := hN1.mono hN12; have hP2 := hP1.mono hP12
  have hDq := Dq_mono hN12
  have hwstrip := wstrip_mono hP12
  have hND := ND_mono hN1 hN12 hP1 hP12 hR1 hR12
  have hE2 := E2add_mono hal1 hal12 hN1 hN12 hP1 hP12 hR1 hR12
  have hB2 : N1.B ^ 2 ≤ N2.B ^ 2 := pow_le_pow_left₀ hN1.B hN12.B 2
  have hA2 : N1.A ^ 2 ≤ N2.A ^ 2 := pow_le_pow_left₀ hN1.A hN12.A 2
  have _ := Dq_nonneg hN1; have _ := Dq_nonneg hN2
  have _ := wstrip_nonneg hP1; have _ := wstrip_nonneg hP2
  have _ := ND_nonneg hN1 hP1 hR1; have _ := ND_nonneg hN2 hP2 (hR1.mono hR12)
  have _ := hN1.A; have _ := hN1.W1; have _ := hN1.B; have _ := hN1.V0; have _ := hN1.V1; have _ := hN1.V2
  have _ := hN2.A; have _ := hN2.W1; have _ := hN2.B; have _ := hN2.V0; have _ := hN2.V1; have _ := hN2.V2
  have _ := hN12.A; have _ := hN12.W1; have _ := hN12.B; have _ := hN12.V0; have _ := hN12.V1; have _ := hN12.V2
  have _ := hb1.DS0; have _ := hb1.DS1; have _ := hb1.DS2; have _ := hb1.DS3
  have _ := hb1.R143; have _ := hb1.R163; have _ := hb1.R107; have _ := hb1.MODE2
  unfold R2p; gcongr

theorem FE2_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) :
    FE2 e02C eiC al1 ≤ FE2 e02C eiC al2 := by
  have hm := eiC_signsMod; have hb1 := e02C_signsBase1; have hb2 := e02C_signsBase2
  have hal2 : 0 ≤ al2 := hal1.trans hal12
  have _ := hm.BETAF; have _ := hm.PHIAB; have _ := hb1.N3E2; have _ := hb1.NF12
  have _ := hb2.NH2R; have _ := hb2.GABN; have _ := hb2.RA2; have _ := hb2.RB2
  unfold FE2; gcongr

theorem forcE2_mono (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    forcE2 e02C eiC al1 N1 ≤ forcE2 e02C eiC al2 N2 := by
  have hFE2 := FE2_mono hal1 hal12
  have hFn := Fn_mono hal1 hal12
  have hDq := Dq_mono hN12
  have _ := FE2_nonneg hal1; have _ := FE2_nonneg (hal1.trans hal12); have _ := Fn_nonneg hal1; have _ := Fn_nonneg (hal1.trans hal12)
  have _ := Dq_nonneg hN1; have _ := Dq_nonneg (hN1.mono hN12)
  unfold forcE2; gcongr

end E02SMono

/-! ### `TotSMono`, `totS_pos` monotonicity, and the `stateOf` bridge -/

theorem totS_H_mono {al1 al2 : ℝ} {N1 N2 : EINorms} {P1 P2 : EISup} {R1 R2 : E02Sup}
    (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2)
    (hP1 : P1.Nonneg) (hP12 : P1.Le P2) (hR1 : R1.Nonneg) (hR12 : R1.Le R2) :
    totS_H al1 N1 P1 R1 ≤ totS_H al2 N2 P2 R2 := by
  have hR0 := R0p_mono hal1 hal12 hN1 hN12 hP1 hP12 hR1 hR12
  have hR2 := R2p_mono hal1 hal12 hN1 hN12 hP1 hP12 hR1 hR12
  have hI0 := I0_mono hal1 hal12 hN1 hN12 hP1 hP12
  have hI2 := I2_mono hal1 hal12 hN1 hN12 hP1 hP12
  have _ := epsQ_nonneg; have _ := muQ_nonneg; have _ := epsIQ_nonneg
  unfold totS_H; gcongr

theorem totS_L_mono {al1 al2 : ℝ} {N1 N2 : EINorms}
    (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hN1 : N1.Nonneg) (hN12 : N1.Le N2) :
    totS_L al1 N1 ≤ totS_L al2 N2 := by
  have hf0 := forcE0_mono hal1 hal12 hN1 hN12
  have hf2 := forcE2_mono hal1 hal12 hN1 hN12
  have hL0 := L0_mono hal1 hal12 hN1 hN12
  have hL2 := L2_mono hal1 hal12 hN1 hN12
  have _ := epsQ_nonneg; have _ := muQ_nonneg; have _ := epsIQ_nonneg
  unfold totS_L; gcongr

/-- Positive part `totS_H + totS_L` of `totS` (monotone in both `al` and `x : VState`). -/
def totS_pos (al : ℝ) (x : VState) : ℝ :=
  let N := normsOfVState x
  totS_H al N (supsV eiC N) (ssetSup e02C eiC N) + totS_L al N

theorem totS_pos_mono {al1 al2 : ℝ} {x1 x2 : VState}
    (hal1 : 0 ≤ al1) (hal12 : al1 ≤ al2) (hx1 : x1.Nonneg) (hx12 : x1.Le x2) :
    totS_pos al1 x1 ≤ totS_pos al2 x2 := by
  have hN1 := normsOfVState_nonneg hx1
  have hN12 := normsOfVState_mono hx1 hx12
  have hP1 := supsV_nonneg hN1
  have hP12 := supsV_mono hN1 hN12
  have hR1 := ssetSup_nonneg (normsOfVState x1)
  have hR12 := ssetSup_mono hN1 hN12
  exact add_le_add (totS_H_mono hal1 hal12 hN1 hN12 hP1 hP12 hR1 hR12)
    (totS_L_mono hal1 hal12 hN1 hN12)

/-- **`TotSMono`**: `totS al x` is monotone in `al` for `0 ≤ al1 ≤ al2` and `x.Nonneg`
(since `totS_H` and `totS_L` are monotone in `al` and `totS_NEG` is independent of `al`). -/
theorem TotSMono {al1 al2 : ℝ} {x : VState} (h0 : 0 ≤ al1) (h12 : al1 ≤ al2) (hx : x.Nonneg) :
    totS al1 x ≤ totS al2 x := by
  have hN := normsOfVState_nonneg hx
  have hP := supsV_nonneg hN
  have hR := ssetSup_nonneg (normsOfVState x)
  have hpos := add_le_add
    (totS_H_mono h0 h12 hN (EINorms.Le.refl _) hP (EISup.Le.refl _) hR (E02Sup.Le.refl _))
    (totS_L_mono h0 h12 hN (EINorms.Le.refl _))
  unfold totS totSOf
  linarith

theorem totS_NEG_eq_normsOfVState (N : EINorms) :
    totS_NEG N = totS_NEG (normsOfVState (stateOf N)) := rfl

theorem totSOf_le_totS_stateOf {al : ℝ} {N : EINorms} {P : EISup} {R : E02Sup}
    (hal : 0 ≤ al) (hN : N.Nonneg) (hP : P.Nonneg) (hR : R.Nonneg)
    (hNV : N.Le (normsOfVState (stateOf N)))
    (hPV : P.Le (supsV eiC (normsOfVState (stateOf N))))
    (hRV : R.Le (ssetSup e02C eiC (normsOfVState (stateOf N)))) :
    totSOf al N P R ≤ totS al (stateOf N) := by
  have hH := totS_H_mono hal le_rfl hN hNV hP hPV hR hRV
  have hL := totS_L_mono hal le_rfl hN hNV
  have hneg : totS_NEG N = totS_NEG (normsOfVState (stateOf N)) := rfl
  unfold totS totSOf
  linarith

/-- Bridge from `totSOf` at `(normsOf S w, supsV eiC (normsOf S w), ssetSup e02C eiC (normsOf S w))`
to `totS al (stateOf (normsOf S w))`. -/
theorem totSOf_normsOf_le_totS (S : Shrinker) (D : Step3.SlowData) (B : Finset ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    {al : ℝ} (hal : 0 ≤ al) :
    totSOf al (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
      ≤ totS al (stateOf (normsOf S w)) := by
  have hN := normsOf_nonneg S w
  have hNV := normsOf_le_normsOfVState S D B w hW hreg hlo hhi
  have hP := supsV_nonneg hN
  have hPV := supsV_mono hN hNV
  have hR := ssetSup_nonneg (normsOf S w)
  have hRV := ssetSup_mono hN hNV
  exact totSOf_le_totS_stateOf hal hN hP hR hNV hPV hRV

/-! ### Bridge from true trajectory pairings (`E0`, `E2`, `I0`, `I2`) to `totS` -/

private lemma epsQ_eq_epsE : (epsQ : ℝ) = Step3.epsE := by norm_num [epsQ, Step3.epsE]
private lemma muQ_eq_muL : (muQ : ℝ) = Step3.muL := by norm_num [muQ, Step3.muL]
private lemma epsIQ_eq_epsI : (epsIQ : ℝ) = Step3.epsI := by norm_num [epsIQ, Step3.epsI]

/-- True-trajectory RHS bridge given the four pairing bounds at the derived sups
`P = supsV eiC (normsOf S w)` and `R = ssetSup e02C eiC (normsOf S w)`. -/
theorem pairings_le_totS_of_bounds (S : Shrinker) (D : Step3.SlowData) (B : Finset ℝ)
    (α a b β : ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hreg : EIReg D B w) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hE0 : pairE0 S D α a b β w
      ≤ -neg0 e02C (normsOf S w)
        + R0p e02C eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
        + forcE0 e02C eiC |α| (normsOf S w))
    (hE2 : pairE2 S D α a b β w
      ≤ -neg2 (normsOf S w)
        + R2p e02C eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
        + forcE2 e02C eiC |α| (normsOf S w))
    (hI0 : pair0 S D α a b β w
      ≤ -(eiC.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2
        + I0 eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) + L0 eiC |α| (normsOf S w)
        + K0OR S D α a b w)
    (hI2 : pair2 S D α a b β w
      ≤ -(1 / 2 * (normsOf S w).V4 ^ 2) - eiC.MU2 * (normsOf S w).V2 ^ 2
        + I2 eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) + L2 eiC |α| (normsOf S w)
        + K2OR S D α a b w) :
    pairE0 S D α a b β w + (epsQ : ℝ) * pairE2 S D α a b β w
        + (muQ : ℝ) * (pair0 S D α a b β w + (epsIQ : ℝ) * pair2 S D α a b β w)
      ≤ totS |α| (stateOf (normsOf S w))
          + (muQ : ℝ) * (K0OR S D α a b w + (epsIQ : ℝ) * K2OR S D α a b w) := by
  have hbr := totSOf_normsOf_le_totS S D B w hW hreg hlo hhi (abs_nonneg α)
  have he : 0 ≤ (epsQ : ℝ) := epsQ_nonneg
  have hm : 0 ≤ (muQ : ℝ) := muQ_nonneg
  have hi : 0 ≤ (epsIQ : ℝ) := epsIQ_nonneg
  have hcomb :
      pairE0 S D α a b β w + (epsQ : ℝ) * pairE2 S D α a b β w
          + (muQ : ℝ) * (pair0 S D α a b β w + (epsIQ : ℝ) * pair2 S D α a b β w)
        ≤ (-neg0 e02C (normsOf S w)
            + R0p e02C eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
            + forcE0 e02C eiC |α| (normsOf S w))
          + (epsQ : ℝ) * (-neg2 (normsOf S w)
            + R2p e02C eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
            + forcE2 e02C eiC |α| (normsOf S w))
          + (muQ : ℝ) * ((-(eiC.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2
            + I0 eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) + L0 eiC |α| (normsOf S w)
            + K0OR S D α a b w)
            + (epsIQ : ℝ) * (-(1 / 2 * (normsOf S w).V4 ^ 2) - eiC.MU2 * (normsOf S w).V2 ^ 2
            + I2 eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) + L2 eiC |α| (normsOf S w)
            + K2OR S D α a b w)) := by
    gcongr
  have hid :
      (-neg0 e02C (normsOf S w)
          + R0p e02C eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
          + forcE0 e02C eiC |α| (normsOf S w))
        + (epsQ : ℝ) * (-neg2 (normsOf S w)
          + R2p e02C eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
          + forcE2 e02C eiC |α| (normsOf S w))
        + (muQ : ℝ) * ((-(eiC.MU1 * (normsOf S w).V0 ^ 2) - 1 / 2 * (normsOf S w).V2 ^ 2
          + I0 eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) + L0 eiC |α| (normsOf S w)
          + K0OR S D α a b w)
          + (epsIQ : ℝ) * (-(1 / 2 * (normsOf S w).V4 ^ 2) - eiC.MU2 * (normsOf S w).V2 ^ 2
          + I2 eiC |α| (normsOf S w) (supsV eiC (normsOf S w)) + L2 eiC |α| (normsOf S w)
          + K2OR S D α a b w))
      = totSOf |α| (normsOf S w) (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w))
          + (muQ : ℝ) * (K0OR S D α a b w + (epsIQ : ℝ) * K2OR S D α a b w) := by
    unfold totSOf totS_H totS_L totS_NEG
    ring
  linarith

/-- Full true-trajectory RHS bridge combining `ModM.E02_hair_block2`, `EI2.ei_hair`,
`EI.derivedSups_statement_proof`, `E02S.regSups`, and `totSOf_normsOf_le_totS`. -/
theorem pairings_le_totS (S : Shrinker) (D : Step3.SlowData) (B Bf : Finset ℝ)
    (α a b β : ℝ) (w : ℝ → ℝ)
    (hW : NumEIW S eiC) (hT : NumEIT S D B eiC) (hN02 : E02Num S D e02C)
    (hSpec : NumSpectral S D e02C) (hM : ModM.ModHairNum2 S D B Bf)
    (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (hreg : EIReg D B w) (htip : E02Tip w) (hcons : Step3.Constraints S D w)
    (hmodEq : ModEq S D α a b β w)
    (hmodB : ModBounds eiC α a b β (normsOf S w) (supsV eiC (normsOf S w)))
    (hBox : EIBox S α w) (hBe : BeBox eiC w)
    (h0 : E0Box α w) (h8 : H8Box α w) (h2 : E2Box α w) (hJ : JetBox16 w) :
    pairE0 S D α a b β w + Step3.epsE * pairE2 S D α a b β w
        + Step3.muL * (pair0 S D α a b β w + Step3.epsI * pair2 S D α a b β w)
      ≤ totS |α| (stateOf (normsOf S w))
          + Step3.muL * (K0OR S D α a b w + Step3.epsI * K2OR S D α a b w) := by
  have hSup : SupHyp w (supsV eiC (normsOf S w)) :=
    EI.derivedSups_statement_proof S D B eiC w hW hreg hlo hhi
  have hRsup : RegSupHyp w (ssetSup e02C eiC (normsOf S w)) :=
    E02S.regSups S D B w hlo hhi hW hreg htip
  have hCommon : E02Common S D B eiC e02C α a b β w
      (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w)) :=
    ⟨hSpec, hlo, hhi, hreg, htip, hcons, hmodEq, hmodB, hSup, hRsup, hBox, e02Arith_hair⟩
  obtain ⟨hE0, hE2⟩ := ModM.E02_hair_block2 S D B Bf α a b β w
    (supsV eiC (normsOf S w)) (ssetSup e02C eiC (normsOf S w)) hCommon hW hN02 h0 h8 h2 hJ hM
  obtain ⟨hI0, hI2⟩ := EI2.ei_hair S D B ⟨hW, hT⟩ hlo hhi α a b β w
    (supsV eiC (normsOf S w)) hreg hSup hBox hBe hmodB
  have hmain := pairings_le_totS_of_bounds S D B α a b β w hW hreg hlo hhi hE0 hE2 hI0 hI2
  rw [← epsQ_eq_epsE, ← muQ_eq_muL, ← epsIQ_eq_epsI]
  exact hmain

/-- info: 'CWFlow.Hairclip.Cells.TotSMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms TotSMono

/-- info: 'CWFlow.Hairclip.Cells.totSOf_normsOf_le_totS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms totSOf_normsOf_le_totS

/-- info: 'CWFlow.Hairclip.Cells.pairings_le_totS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms pairings_le_totS

end CWFlow.Hairclip.Cells
