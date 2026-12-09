import CWFlow.Hairclip.Flux3.All
import CWFlow.Hairclip.Flux2.ConstsR

/-!
# W1C: the window part of flux lemma v2 that does not need the shell chart (DESIGN1 F3/F4, A6-free part)

`flux2_lemma_v44.tex` Lemma `F:lem:data`. The data stage has two layers:

1. **`M`-level data** (`FluxMData`): pointwise `M_l ≤ M̄_l` (`l ≤ 2`, part (a)) and the windows
   `∫_I M₃² ≤ m₃c + m₃s T`, `∫_I M₄² ≤ m₄c + m₄s T` (part (b)), `M_l = ‖∂ˡg‖_{L²(OR)}`. Their proof needs the chart
   identity on the shell (`D^k g = z^A_k∘Y − D^k d − χ_k`, unit A6), the S(A) exports (BΦ) and the conversion of
   Lemma S(A) (e). **Not proved here: statement only** (`FluxMData` is the obligation of units F3/F4 on A6).
2. **From `M` to the `FluxTraj` fields** (this file, proved): `N_l² ≤ W(57)·M_l²` (`W` decreasing on `OR`, field
   `FluxShellNumW.W57`), hence `N_l ≤ N̄_l` (`FluxPtHyp.nbar`) and `win_N3`, `win_N4`; and part (c): Agmon
   `s₂² ≤ M₂²/3 + 2M₂M₃` (`U1cConcl.agmon`), `2M₂M₃ ≤ M̄₂(1 + M₃²)` (`λ_s = 1`), hence `win_s2`.

Closed arithmetic `DataArith FC` (`W(57)M̄_l² ≤ N̄_l²`, `W(57)m ≤ n`, `M̄₂m₃c ≤ σ₂c`, `M̄₂²/3 + M̄₂ + M̄₂m₃s ≤ σ₂s`) holds
at `flux2Consts_hairR` (`dataArith_hairR`, `norm_num`; rooms 7.2e-7 to 8.1e-6 [exact]).

`fluxTraj_of_MData`: `FluxTraj` from `FluxShellNumW`, the three closed-arithmetic conditions, the one-time boxes
`FluxPtHyp0` at every time, `FluxMData` and the U-1 (c) regularity `FluxWinReg` (`fluxWinReg_of_U1c`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.Flux3

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.EIS CWFlow.Hairclip.Flux2 CWFlow.Hairclip.K6

namespace FWL

/-- `W(57)` (`flux2_coef.py` #3; `W` is decreasing on `OR`, `inf_OR ψ′ ≥ 1.2826 > 0`).
  @cert file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/flux/out/flux2_coef.json key=res.W57 raw=1.340304797627754e-18 lit=1.3403048e-18 dir=up kind=c -/
def W57 : ℝ := 1.3403048e-18

/-- `M̄₀` (`F:lem:data` (a); the 8-digit literal of the Lean-shaped replay, GATES §B.3).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.Mbar0 raw=1.721055100000e-02 lit=0.017210551 dir=up kind=c -/
def M0 : ℝ := 0.017210551

/-- `M̄₁`.
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.Mbar1 raw=2.813701600000e-03 lit=0.0028137016 dir=up kind=c -/
def M1 : ℝ := 0.0028137016

/-- `M̄₂`.
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.Mbar2 raw=1.262702000000e-03 lit=0.001262702 dir=up kind=c -/
def M2 : ℝ := 0.001262702

/-- `m₃c` (`F:lem:data` (b)).
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.m3c raw=1.579673054937e-05 lit=1.579674e-5 dir=up kind=c -/
def m3c : ℝ := 1.579674e-5

/-- `m₃s`.
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.m3s raw=2.809910193440e-07 lit=2.809911e-7 dir=up kind=c -/
def m3s : ℝ := 2.809911e-7

/-- `m₄c`.
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.m4c raw=3.675883218894e-03 lit=3.675884e-3 dir=up kind=c -/
def m4c : ℝ := 3.675884e-3

/-- `m₄s`.
  @cert file=s1spec/writeup/lean_wp/TAKEOVER/GATES/out/flux_gate.json key=replay.m4s raw=8.462120852902e-06 lit=8.462121e-6 dir=up kind=c -/
def m4s : ℝ := 8.462121e-6

end FWL

/-- `FluxShellNum` plus the weight bound on `OR` (review R_W1BC S-4). -/
structure FluxShellNumW (S : Shrinker) (D : SlowData) (B : Finset ℝ) : Prop extends FluxShellNum S D B where
  /-- `W ≤ W(57)` on `OR` -/
  W57 : ∀ x ∈ Icc xOR0 xOR1, wW x ≤ FWL.W57

/-- **`M`-level data** (`F:lem:data` (a), (b)) along one trajectory: the obligation of units F3/F4 on the shell
chart A6. Statement only. -/
structure FluxMData (τ₁ τ' : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  mpt : ∀ τ ∈ Icc τ₁ τ', U1P.MOR (w τ) 0 ≤ FWL.M0 ∧ U1P.MOR (w τ) 1 ≤ FWL.M1 ∧ U1P.MOR (w τ) 2 ≤ FWL.M2
  m3win : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.MOR (w u) 3 ^ 2 ≤ FWL.m3c + FWL.m3s * (τ - σ)
  m4win : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.MOR (w u) 4 ^ 2 ≤ FWL.m4c + FWL.m4s * (τ - σ)

/-- The U-1 (c) regularity used by the windows (all fields of `U1P.U1cConcl`). -/
structure FluxWinReg (τ₁ τ' : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  M_cont : ∀ l : ℕ, ContinuousOn (fun τ => U1P.MOR (w τ) l) (Icc τ₁ τ')
  N_cont : ∀ l : ℕ, ContinuousOn (fun τ => U1P.NOR (w τ) l) (Icc τ₁ τ')
  s2_cont : ContinuousOn (fun τ => U1P.s2OR (w τ)) (Icc τ₁ τ')
  agmon : ∀ τ ∈ Icc τ₁ τ', U1P.s2OR (w τ) ^ 2 ≤
    U1P.MOR (w τ) 2 ^ 2 / 3 + 2 * U1P.MOR (w τ) 2 * U1P.MOR (w τ) 3

theorem fluxWinReg_of_U1c {D : SlowData} {α : ℝ → ℝ} {τ₁ τ' : ℝ} {uC : ℝ × ℝ → ℝ}
    (h : U1P.U1cConcl D α τ₁ τ' uC) : FluxWinReg τ₁ τ' (U1P.wSl D α uC) :=
  ⟨h.M_cont, h.N_cont, h.s2_cont, h.agmon⟩

/-- The one-time boxes of `FluxPtHyp` without `nbar`. -/
structure FluxPtHyp0 (S : Shrinker) (D : SlowData) (B : Finset ℝ) (α a b : ℝ) (w : ℝ → ℝ) : Prop where
  box : EIBox S α w
  ab : |a| ≤ 1e-6 ∧ |b| ≤ 1e-6
  be : ∀ x ∈ Icc xOR0 xOR1, |deriv w x| ≤ 0.0153 ∧ |iteratedDeriv 2 w x| ≤ s1F
  reg : EIReg D B w

/-- Closed arithmetic of the data layer. -/
def DataArith (FC : Flux2Consts) : Prop :=
  0 ≤ FC.N0bar ∧ 0 ≤ FC.N1bar ∧ 0 ≤ FC.N2bar ∧
  FWL.W57 * FWL.M0 ^ 2 ≤ FC.N0bar ^ 2 ∧ FWL.W57 * FWL.M1 ^ 2 ≤ FC.N1bar ^ 2 ∧
  FWL.W57 * FWL.M2 ^ 2 ≤ FC.N2bar ^ 2 ∧
  FWL.W57 * FWL.m3c ≤ FC.n3c ∧ FWL.W57 * FWL.m3s ≤ FC.n3s ∧
  FWL.W57 * FWL.m4c ≤ FC.n4c ∧ FWL.W57 * FWL.m4s ≤ FC.n4s ∧
  FWL.M2 * FWL.m3c ≤ FC.sig2c ∧ FWL.M2 ^ 2 / 3 + FWL.M2 + FWL.M2 * FWL.m3s ≤ FC.sig2s

theorem dataArith_hairR : DataArith flux2Consts_hairR := by
  unfold DataArith flux2Consts_hairR
  norm_num [HairLitR.N0bar, HairLitR.N1bar, HairLitR.N2bar, HairLitR.n3c, HairLitR.n3s, HairLitR.n4c,
    HairLitR.n4s, HairLitR.sig2c, HairLitR.sig2s, FWL.W57, FWL.M0, FWL.M1, FWL.M2, FWL.m3c, FWL.m3s, FWL.m4c,
    FWL.m4s]

theorem fwl_nonneg : 0 ≤ FWL.W57 ∧ 0 ≤ FWL.M2 ∧ 0 ≤ FWL.m3s ∧ 0 ≤ FWL.m4s := by
  unfold FWL.W57 FWL.M2 FWL.m3s FWL.m4s; norm_num

/-! ### `N_l² ≤ W(57)·M_l²` -/

section one

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {w : ℝ → ℝ}

theorem nor_sq_le (hS : FluxShellNumW S D B) {l : ℕ}
    (hi : IntervalIntegrable (fun x => gj w l x ^ 2) volume xOR0 xOR1) :
    U1P.NOR w l ^ 2 ≤ FWL.W57 * U1P.MOR w l ^ 2 := by
  have h0 : 0 ≤ ∫ x in xOR0..xOR1, wW x * gj w l x ^ 2 :=
    intervalIntegral.integral_nonneg hOR fun x _ => mul_nonneg (wW_pos x).le (sq_nonneg _)
  have h1 : 0 ≤ ∫ x in xOR0..xOR1, gj w l x ^ 2 :=
    intervalIntegral.integral_nonneg hOR fun x _ => sq_nonneg _
  have eN : U1P.NOR w l ^ 2 = ∫ x in xOR0..xOR1, wW x * gj w l x ^ 2 := Real.sq_sqrt h0
  have eM : U1P.MOR w l ^ 2 = ∫ x in xOR0..xOR1, gj w l x ^ 2 := Real.sq_sqrt h1
  rw [eN, eM, ← intervalIntegral.integral_const_mul]
  have iW : IntervalIntegrable (fun x => wW x * gj w l x ^ 2) volume xOR0 xOR1 :=
    hi.continuousOn_mul (by rw [uIcc_of_le hOR]; exact K0.cont_W)
  refine intervalIntegral.integral_mono_on hOR iW (hi.const_mul _) fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (hS.W57 x hx) (sq_nonneg _)

theorem gj_sq_ii (hr : EIReg D B w) {l : ℕ} (hl : l ≤ 4) :
    IntervalIntegrable (fun x => gj w l x ^ 2) volume xOR0 xOR1 := by
  rcases Nat.lt_or_ge l 4 with h | h
  · exact ContinuousOn.intervalIntegrable_of_Icc hOR ((K0.cont_gj hr (by omega)).pow 2)
  · have hl4 : l = 4 := by omega
    subst hl4
    obtain ⟨M, hM⟩ := K2.g4_bdd hr
    refine K2.ii_of_aesm_bdd (M := M ^ 2) ((K2.meas_gj w 4).pow_const 2).aestronglyMeasurable B
      fun x hx hB => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM x hx hB) 2

theorem nor_le_of (hS : FluxShellNumW S D B) (hr : EIReg D B w) {l : ℕ} (hl : l ≤ 4) {Mb Nb : ℝ}
    (hM : U1P.MOR w l ≤ Mb) (hN : 0 ≤ Nb) (hA : FWL.W57 * Mb ^ 2 ≤ Nb ^ 2) : U1P.NOR w l ≤ Nb := by
  have h := nor_sq_le hS (gj_sq_ii hr hl)
  have hM0 : 0 ≤ U1P.MOR w l := Real.sqrt_nonneg _
  have hW := fwl_nonneg.1
  have h2 : U1P.MOR w l ^ 2 ≤ Mb ^ 2 := pow_le_pow_left₀ hM0 hM 2
  have h3 : U1P.NOR w l ^ 2 ≤ Nb ^ 2 := h.trans ((mul_le_mul_of_nonneg_left h2 hW).trans hA)
  have hN0 : 0 ≤ U1P.NOR w l := Real.sqrt_nonneg _
  nlinarith

end one

/-! ### Windows -/

section win

variable {S : Shrinker} {D : SlowData} {B : Finset ℝ} {FC : Flux2Consts} {τ₁ τ' : ℝ} {α a b : ℝ → ℝ}
  {w : ℝ → ℝ → ℝ}

theorem win_N (hS : FluxShellNumW S D B) (hP0 : ∀ τ ∈ Icc τ₁ τ', FluxPtHyp0 S D B (α τ) (a τ) (b τ) (w τ))
    (hR : FluxWinReg τ₁ τ' w) {l : ℕ} (hl : l ≤ 4) {mc ms nc ns : ℝ}
    (hm : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.MOR (w u) l ^ 2 ≤ mc + ms * (τ - σ))
    (hc : FWL.W57 * mc ≤ nc) (hs : FWL.W57 * ms ≤ ns) :
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.NOR (w u) l ^ 2 ≤ nc + ns * (τ - σ) := by
  intro σ τ h1 h2 h3
  have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h3
  have iN : IntervalIntegrable (fun u => U1P.NOR (w u) l ^ 2) volume σ τ :=
    (((hR.N_cont l).mono hsub).pow 2).intervalIntegrable_of_Icc h2
  have iM : IntervalIntegrable (fun u => U1P.MOR (w u) l ^ 2) volume σ τ :=
    (((hR.M_cont l).mono hsub).pow 2).intervalIntegrable_of_Icc h2
  have hpt : ∀ u ∈ Icc σ τ, U1P.NOR (w u) l ^ 2 ≤ FWL.W57 * U1P.MOR (w u) l ^ 2 := fun u hu =>
    nor_sq_le hS (gj_sq_ii (hP0 u (hsub hu)).reg hl)
  have hmono := intervalIntegral.integral_mono_on h2 iN (iM.const_mul _) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hW := fwl_nonneg.1
  have hT : 0 ≤ τ - σ := sub_nonneg.2 h2
  have := mul_le_mul_of_nonneg_left (hm σ τ h1 h2 h3) hW
  have := mul_le_mul_of_nonneg_right hs hT
  nlinarith

theorem win_s2 (hM : FluxMData τ₁ τ' w) (hR : FluxWinReg τ₁ τ' w) (hD : DataArith FC) :
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.s2OR (w u) ^ 2 ≤ FC.sig2c + FC.sig2s * (τ - σ) := by
  intro σ τ h1 h2 h3
  have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h3
  have iS : IntervalIntegrable (fun u => U1P.s2OR (w u) ^ 2) volume σ τ :=
    ((hR.s2_cont.mono hsub).pow 2).intervalIntegrable_of_Icc h2
  have iM : IntervalIntegrable (fun u => U1P.MOR (w u) 3 ^ 2) volume σ τ :=
    (((hR.M_cont 3).mono hsub).pow 2).intervalIntegrable_of_Icc h2
  obtain ⟨-, hM2, -, -⟩ := fwl_nonneg
  set K : ℝ := FWL.M2 ^ 2 / 3 + FWL.M2 with hK
  have hpt : ∀ u ∈ Icc σ τ, U1P.s2OR (w u) ^ 2 ≤ K + FWL.M2 * U1P.MOR (w u) 3 ^ 2 := by
    intro u hu
    have ha := hR.agmon u (hsub hu)
    have hm2 := (hM.mpt u (hsub hu)).2.2
    have h20 : 0 ≤ U1P.MOR (w u) 2 := Real.sqrt_nonneg _
    have h30 : 0 ≤ U1P.MOR (w u) 3 := Real.sqrt_nonneg _
    have e1 : U1P.MOR (w u) 2 ^ 2 ≤ FWL.M2 ^ 2 := pow_le_pow_left₀ h20 hm2 2
    have e2 : 2 * U1P.MOR (w u) 2 * U1P.MOR (w u) 3 ≤ FWL.M2 * (1 + U1P.MOR (w u) 3 ^ 2) := by
      have : 2 * U1P.MOR (w u) 3 ≤ 1 + U1P.MOR (w u) 3 ^ 2 := by nlinarith [sq_nonneg (U1P.MOR (w u) 3 - 1)]
      calc 2 * U1P.MOR (w u) 2 * U1P.MOR (w u) 3 = U1P.MOR (w u) 2 * (2 * U1P.MOR (w u) 3) := by ring
        _ ≤ FWL.M2 * (1 + U1P.MOR (w u) 3 ^ 2) := mul_le_mul hm2 this (by positivity) hM2
    rw [hK]; nlinarith
  have hmono := intervalIntegral.integral_mono_on h2 iS (intervalIntegrable_const.add (iM.const_mul _)) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (iM.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs2c, hs2s⟩ := hD
  have hT : 0 ≤ τ - σ := sub_nonneg.2 h2
  have := mul_le_mul_of_nonneg_left (hM.m3win σ τ h1 h2 h3) hM2
  have h4 : (K + FWL.M2 * FWL.m3s) * (τ - σ) ≤ FC.sig2s * (τ - σ) := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hT
  nlinarith

/-- **`FluxTraj` from the `M`-level data** (all of the flux unit except `FluxMData`, which needs A6). -/
theorem fluxTraj_of_MData (hS : FluxShellNumW S D B) (hA0 : K0Arith FC) (hA2 : K2Arith FC) (hD : DataArith FC)
    (hP0 : ∀ τ ∈ Icc τ₁ τ', FluxPtHyp0 S D B (α τ) (a τ) (b τ) (w τ)) (hM : FluxMData τ₁ τ' w)
    (hR : FluxWinReg τ₁ τ' w) : FluxTraj S D FC τ₁ τ' α a b w := by
  obtain ⟨hN0n, hN1n, hN2n, a0, a1, a2, a3c, a3s, a4c, a4s, -, -⟩ := id hD
  refine fluxTraj_of_ptHyp hS.toFluxShellNum hA0 hA2 (fun τ hτ => ?_)
    (win_N hS hP0 hR (by norm_num) hM.m3win a3c a3s) (win_N hS hP0 hR le_rfl hM.m4win a4c a4s)
    (win_s2 hM hR hD)
  have h0 := hP0 τ hτ
  obtain ⟨m0, m1, m2⟩ := hM.mpt τ hτ
  exact ⟨h0.box, h0.ab, h0.be,
    ⟨nor_le_of hS h0.reg (by norm_num) m0 hN0n a0, nor_le_of hS h0.reg (by norm_num) m1 hN1n a1,
      nor_le_of hS h0.reg (by norm_num) m2 hN2n a2⟩, h0.reg⟩

end win

/-- info: 'CWFlow.Hairclip.Flux3.dataArith_hairR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dataArith_hairR
/-- info: 'CWFlow.Hairclip.Flux3.fluxTraj_of_MData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fluxTraj_of_MData

end CWFlow.Hairclip.Flux3
