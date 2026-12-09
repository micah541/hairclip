import CWFlow.Hairclip.FluxM.Bridge

/-!
# W3B (5): `fluxMData_of_shell` — the `M`-level data of `F:lem:data` from the shell chart

`TAKEOVER/R_W2A/REVIEW_W2A.md` §4.4 (2), W3P §3. Order m₃ → s₂ → m₄ (GATES §B.3): the level-4 bound contains the
`s₂` window (`B₄₂₂ g″²` term), which is Agmon on `M₂`, `M₃`.

Premises (all at the times of the window `[τ₁, τ′]`): the fixed-number premises `ShellProfNum`, `TipEncl`; the
witnesses `r.ok K` and the closed arithmetic `MDataArith K FC r`, `DataArith FC`; the regularity `SAReg B τ′`
(`SAHypT.smooth`, `alpha_smooth`), the smooth slices of the U-1 chart, `FluxWinReg` (U-1 (c)); the identification
`B.alpha = α`, `wSl = B.w` on `[−60, 60]`; the shell data `ShellData` (W3A `shellChart_bsCanon`); the members
`E^A_j ≤ 2Ê_j` (B2′) and (BΦ) (`MemF1` at `τ′`); `|α| ≤ 2.5·10⁻⁴` (B1(c)).

No sorry/admit/axiom/native_decide; no number.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.FluxM

open CWFlow.Hairclip Step3 TipRay K6 EIS Flux3 U1

/-- `s₂ = sup|g″|` bounds `|g″|` on the shell. -/
theorem s2OR_props {w : ℝ → ℝ} (hg : ContinuousOn (gj w 2) (Icc (57 : ℝ) 60)) :
    (∀ x ∈ Icc (57 : ℝ) 60, |gj w 2 x| ≤ U1P.s2OR w) ∧ 0 ≤ U1P.s2OR w := by
  have c := hg.abs
  have hbdd : BddAbove ((fun x => |gj w 2 x|) '' Icc (57 : ℝ) 60) :=
    (isCompact_Icc.image_of_continuousOn c).bddAbove
  have h1 : ∀ x ∈ Icc (57 : ℝ) 60, |gj w 2 x| ≤ U1P.s2OR w := fun x hx => by
    unfold U1P.s2OR; simp only [xOR0, xOR1]; exact le_csSup hbdd (mem_image_of_mem _ hx)
  exact ⟨h1, (abs_nonneg _).trans (h1 57 ⟨le_rfl, h5760⟩)⟩

/-- **Agmon window** (`Flux3.win_s2` with only the `mpt` level-2 and `m3win` inputs). -/
theorem win_s2' {FC : Flux2.Flux2Consts} {τ₁ τ' : ℝ} {w : ℝ → ℝ → ℝ}
    (hM2 : ∀ τ ∈ Icc τ₁ τ', U1P.MOR (w τ) 2 ≤ FWL.M2)
    (hM3 : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' → ∫ u in σ..τ, U1P.MOR (w u) 3 ^ 2 ≤ FWL.m3c + FWL.m3s * (τ - σ))
    (hR : FluxWinReg τ₁ τ' w) (hD : DataArith FC) :
    ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.s2OR (w u) ^ 2 ≤ FC.sig2c + FC.sig2s * (τ - σ) := by
  intro σ τ h1 h2 h3
  have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h3
  have iS : IntervalIntegrable (fun u => U1P.s2OR (w u) ^ 2) volume σ τ :=
    ((hR.s2_cont.mono hsub).pow 2).intervalIntegrable_of_Icc h2
  have iM : IntervalIntegrable (fun u => U1P.MOR (w u) 3 ^ 2) volume σ τ :=
    (((hR.M_cont 3).mono hsub).pow 2).intervalIntegrable_of_Icc h2
  obtain ⟨-, hM2p, -, -⟩ := fwl_nonneg
  set K : ℝ := FWL.M2 ^ 2 / 3 + FWL.M2 with hK
  have hpt : ∀ u ∈ Icc σ τ, U1P.s2OR (w u) ^ 2 ≤ K + FWL.M2 * U1P.MOR (w u) 3 ^ 2 := by
    intro u hu
    have ha := hR.agmon u (hsub hu)
    have hm2 := hM2 u (hsub hu)
    have h20 : 0 ≤ U1P.MOR (w u) 2 := Real.sqrt_nonneg _
    have h30 : 0 ≤ U1P.MOR (w u) 3 := Real.sqrt_nonneg _
    have e1 : U1P.MOR (w u) 2 ^ 2 ≤ FWL.M2 ^ 2 := pow_le_pow_left₀ h20 hm2 2
    have e2 : 2 * U1P.MOR (w u) 2 * U1P.MOR (w u) 3 ≤ FWL.M2 * (1 + U1P.MOR (w u) 3 ^ 2) := by
      have : 2 * U1P.MOR (w u) 3 ≤ 1 + U1P.MOR (w u) 3 ^ 2 := by nlinarith [sq_nonneg (U1P.MOR (w u) 3 - 1)]
      calc 2 * U1P.MOR (w u) 2 * U1P.MOR (w u) 3 = U1P.MOR (w u) 2 * (2 * U1P.MOR (w u) 3) := by ring
        _ ≤ FWL.M2 * (1 + U1P.MOR (w u) 3 ^ 2) := mul_le_mul hm2 this (by positivity) hM2p
    rw [hK]; nlinarith
  have hmono := intervalIntegral.integral_mono_on h2 iS (intervalIntegrable_const.add (iM.const_mul _)) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (iM.const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hmono
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs2c, hs2s⟩ := hD
  have hT : 0 ≤ τ - σ := sub_nonneg.2 h2
  have := mul_le_mul_of_nonneg_left (hM3 σ τ h1 h2 h3) hM2p
  have h4 : (K + FWL.M2 * FWL.m3s) * (τ - σ) ≤ FC.sig2s * (τ - σ) :=
    mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hT
  nlinarith

/-- The window entry of an `X_j` jet: `∫_I (y_max⁵/28) X_j ≤ F(C0 + C1 T)` from (BΦ). -/
theorem win_X {B : BSData} {K : BSConsts} {τ₁ τ' : ℝ} (hB1 : B.τ₁ = τ₁) (hSR : SA.D1.SAReg B τ')
    (hF1 : MemF1 B K τ') {j : Fin 3} (hj : (j : ℕ) = 1 ∨ (j : ℕ) = 2) {σ τ : ℝ} (h1 : τ₁ ≤ σ) (h2 : σ ≤ τ)
    (h3 : τ ≤ τ') :
    IntervalIntegrable (fun u => √(ymax ^ 5 / 28 * SA.XA B j u) ^ 2) volume σ τ ∧
      ∫ u in σ..τ, √(ymax ^ 5 / 28 * SA.XA B j u) ^ 2 ≤ Fw * K.C0 j + Fw * K.C1 j * (τ - σ) := by
  have hym : 0 < ymax := consts_pos.2.2.2.2.2.1
  have e : ∀ u, √(ymax ^ 5 / 28 * SA.XA B j u) ^ 2 = ymax ^ 5 / 28 * SA.XA B j u := fun u =>
    Real.sq_sqrt (mul_nonneg (by positivity) (XA_nonneg B j u))
  simp only [e]
  have hsub : Icc σ τ ⊆ Icc B.τ₁ τ' := by rw [hB1]; exact Icc_subset_Icc h1 h3
  have hi : IntervalIntegrable (SA.XA B j) volume σ τ :=
    ((SA.D1.XA_continuousOnR hSR j).mono hsub).intervalIntegrable_of_Icc h2
  refine ⟨hi.const_mul _, ?_⟩
  have hF := hF1 j hj σ (τ - σ) (by rw [hB1]; exact h1) (sub_nonneg.2 h2) (by linarith)
  rw [show σ + (τ - σ) = τ by ring] at hF
  have hX : (∫ u in σ..τ, SA.XA B j u) ≤ 2 * (K.C0 j + K.C1 j * (τ - σ)) := hF
  rw [intervalIntegral.integral_const_mul]
  calc ymax ^ 5 / 28 * ∫ u in σ..τ, SA.XA B j u ≤ ymax ^ 5 / 28 * (2 * (K.C0 j + K.C1 j * (τ - σ))) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = Fw * K.C0 j + Fw * K.C1 j * (τ - σ) := by unfold Fw; ring

/-- A constant window entry. -/
theorem win_const (a : ℝ) {σ τ : ℝ} (h : σ ≤ τ) :
    IntervalIntegrable (fun _ : ℝ => a ^ 2) volume σ τ ∧
      ∫ _u in σ..τ, a ^ 2 ≤ 0 + a ^ 2 * (τ - σ) := by
  refine ⟨intervalIntegrable_const, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]; linarith

/-- **`FluxMData` from the shell chart** (F:lem:data (a), (b); W3P §3, order m₃ → s₂ → m₄). -/
theorem fluxMData_of_shell {S : Shrinker} {D : SlowData5} {B : BSData} {K : BSConsts} {FC : Flux2.Flux2Consts}
    {τ₁ τ' : ℝ} {α : ℝ → ℝ} {uC : ℝ × ℝ → ℝ} {r : MDataWit}
    (hTE : SA.D1.TR.TipEncl S) (hSP : ShellProfNum S D) (hr : r.ok K) (hA : MDataArith K FC r)
    (hD : DataArith FC) (hB1 : B.τ₁ = τ₁) (hSR : SA.D1.SAReg B τ')
    (hsl : ∀ τ ∈ Icc τ₁ τ', ContDiff ℝ ∞ (fun x => uC (τ, x)))
    (hα : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ ∧ |α τ| ≤ 2.5e-4)
    (hw : ∀ τ ∈ Icc τ₁ τ', EqOn (U1P.wSl D.toSlowData α uC τ) (B.w D.toSlowData τ) (Icc (-XS) XS))
    (hSh : ∀ τ ∈ Icc τ₁ τ', TipRay.ShellData S D.toSlowData B τ (fun x => uC (τ, x)))
    (hE : ∀ τ ∈ Icc τ₁ τ', ∀ j < 3, energyA (B.vA τ) j ≤ 2 * K.Eh j)
    (hF1 : MemF1 B K τ') (hR : FluxWinReg τ₁ τ' (U1P.wSl D.toSlowData α uC)) :
    FluxMData τ₁ τ' (U1P.wSl D.toSlowData α uC) := by
  have hs : 0 < smin := consts_pos.1
  have hαe : ∀ τ ∈ Icc τ₁ τ', B.alpha τ = α τ := fun τ hτ => (hα τ hτ).1
  -- the one-time hypotheses at every time
  have hOne : ∀ τ ∈ Icc τ₁ τ', OneHyp S.sigmaTip (U1P.wSl D.toSlowData α uC τ)
      (zS S D.toSlowData B τ (fun x => uC (τ, x))) (dS S D.toSlowData B τ) (PS D.toSlowData B τ) r
      (ZS B 1 τ) (ZS B 2 τ) := by
    intro τ hτ
    have hτ' : τ ∈ Icc B.τ₁ τ' := by rw [hB1]; exact hτ
    have hab : |B.alpha τ| ≤ 2.5e-4 := by rw [hαe τ hτ]; exact (hα τ hτ).2
    have heq : EqOn (wOf D.toSlowData (B.alpha τ) (fun x => uC (τ, x))) (B.w D.toSlowData τ) (Icc (-XS) XS) := by
      rw [← TipRay.wSl_eq_wOf hαe hτ]; exact hw τ hτ
    have H := oneHyp_of_shell hTE hSP hr hSR hτ' (hsl τ hτ) hab heq (hSh τ hτ) (hE τ hτ)
    rwa [← TipRay.wSl_eq_wOf hαe hτ] at H
  -- (a) pointwise
  have hM0 : (0 : ℝ) ≤ FWL.M0 := by norm_num [FWL.M0]
  have hM1 : (0 : ℝ) ≤ FWL.M1 := by norm_num [FWL.M1]
  have hM2 : (0 : ℝ) ≤ FWL.M2 := by norm_num [FWL.M2]
  have mpt2 : ∀ τ ∈ Icc τ₁ τ', U1P.MOR (U1P.wSl D.toSlowData α uC τ) 2 ≤ FWL.M2 := by
    intro τ hτ
    have h := lvl2 (hOne τ hτ)
    have hp : 0 < smin ^ 3 * d22 ^ 2 := by have := consts_pos.2.1; positivity
    have h2 : U1P.MOR (U1P.wSl D.toSlowData α uC τ) 2 ^ 2 ≤ FWL.M2 ^ 2 := by
      have := h.trans hA.M2
      rw [mul_comm (smin ^ 3 * d22 ^ 2)] at this
      exact le_of_mul_le_mul_right this hp
    exact (pow_le_pow_iff_left₀ (MOR_nonneg _ _) hM2 (by norm_num)).1 h2
  have mpt : ∀ τ ∈ Icc τ₁ τ', U1P.MOR (U1P.wSl D.toSlowData α uC τ) 0 ≤ FWL.M0 ∧
      U1P.MOR (U1P.wSl D.toSlowData α uC τ) 1 ≤ FWL.M1 ∧ U1P.MOR (U1P.wSl D.toSlowData α uC τ) 2 ≤ FWL.M2 := by
    intro τ hτ
    refine ⟨?_, ?_, mpt2 τ hτ⟩
    · have h := (lvl0 (hOne τ hτ)).trans hA.M0
      exact (pow_le_pow_iff_left₀ (MOR_nonneg _ _) hM0 (by norm_num)).1 h
    · have h := (lvl1 (hOne τ hτ)).trans hA.M1
      have h2 : U1P.MOR (U1P.wSl D.toSlowData α uC τ) 1 ^ 2 ≤ FWL.M1 ^ 2 :=
        le_of_mul_le_mul_right (a := smin) (by linarith) hs
      exact (pow_le_pow_iff_left₀ (MOR_nonneg _ _) hM1 (by norm_num)).1 h2
  have hρ : (0 : ℝ) ≤ 1 + rhoSh := by norm_num [rhoSh]
  have hZS : ∀ j u, ZS B j u = √(1 + rhoSh) * √(ymax ^ 5 / 28 * SA.XA B j u) := fun j u => rfl
  -- m₃
  have m3win : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.MOR (U1P.wSl D.toSlowData α uC u) 3 ^ 2 ≤ FWL.m3c + FWL.m3s * (τ - σ) := by
    intro σ τ h1 h2 h3
    have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h3
    have hX1 := win_X hB1 hSR hF1 (j := 1) (Or.inl rfl) h1 h2 h3
    have key := win_cs (n := 4) ![√s3sq * √(1 + rhoSh), √s3sq, √s3sq * 3, √s3sq * 2] (L3a K) (L3b K r) th3
      ![fun u => √(ymax ^ 5 / 28 * SA.XA B 1 u), fun _ => r.c3, fun _ => r.y2, fun _ => r.y1] (fun u => U1P.MOR (U1P.wSl D.toSlowData α uC u) 3) h2
      th3_pos th3_sum
      (fun u hu => by
        refine ⟨MOR_nonneg _ _, ?_⟩
        have h := lvl3 (hOne u (hsub hu)) (mpt2 u (hsub hu))
        simp only [Fin.sum_univ_four, Matrix.cons_val]
        refine h.trans (le_of_eq ?_)
        unfold R3; simp only [hZS]; ring)
      ((((hR.M_cont 3).mono hsub).pow 2).intervalIntegrable_of_Icc h2)
      (fun i => by
        fin_cases i
        · exact hX1.1
        · exact (win_const r.c3 h2).1
        · exact (win_const r.y2 h2).1
        · exact (win_const r.y1 h2).1)
      (fun i => by
        fin_cases i
        · simpa [L3a, L3b] using hX1.2
        · simpa [L3a, L3b] using (win_const r.c3 h2).2
        · simpa [L3a, L3b] using (win_const r.y2 h2).2
        · simpa [L3a, L3b] using (win_const r.y1 h2).2)
    have hc2 : ∀ i, (![√s3sq * √(1 + rhoSh), √s3sq, √s3sq * 3, √s3sq * 2] : Fin 4 → ℝ) i ^ 2 = L3w i := by
      have e3 : √s3sq ^ 2 = s3sq := Real.sq_sqrt (by unfold s3sq; have := consts_pos.2.2.1; positivity)
      have ep : √(1 + rhoSh) ^ 2 = 1 + rhoSh := Real.sq_sqrt hρ
      intro i; fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val, L3w, mul_pow, e3, ep] <;> ring
    refine key.trans (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by rw [hc2 i]) ?_)
    rw [win_split]
    exact add_le_add hA.m3c (mul_le_mul_of_nonneg_right hA.m3s (sub_nonneg.2 h2))
  -- s₂
  have s2win := win_s2' (FC := FC) mpt2 m3win hR hD
  -- m₄
  have m4win : ∀ σ τ : ℝ, τ₁ ≤ σ → σ ≤ τ → τ ≤ τ' →
      ∫ u in σ..τ, U1P.MOR (U1P.wSl D.toSlowData α uC u) 4 ^ 2 ≤ FWL.m4c + FWL.m4s * (τ - σ) := by
    intro σ τ h1 h2 h3
    have hsub : Icc σ τ ⊆ Icc τ₁ τ' := Icc_subset_Icc h1 h3
    have hX1 := win_X hB1 hSR hF1 (j := 1) (Or.inl rfl) h1 h2 h3
    have hX2 := win_X hB1 hSR hF1 (j := 2) (Or.inr rfl) h1 h2 h3
    have hS2i : IntervalIntegrable (fun u => U1P.s2OR (U1P.wSl D.toSlowData α uC u) ^ 2) volume σ τ :=
      ((hR.s2_cont.mono hsub).pow 2).intervalIntegrable_of_Icc h2
    have key := win_cs (n := 15)
      ![√s4sq * √(1 + rhoSh), √s4sq, (√s4sq * Bsh43 * √(1 / smin) * √s3sq) * √(1 + rhoSh), (√s4sq * Bsh43 * √(1 / smin) * √s3sq), (√s4sq * Bsh43 * √(1 / smin) * √s3sq) * 3, (√s4sq * Bsh43 * √(1 / smin) * √s3sq) * 2,
        √s4sq * (2 * Bsh422 * √(1 / smin) * FWL.M2), √s4sq * 6 * √(1 + rhoSh), √s4sq * 6,
        (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq) * √(1 + rhoSh), (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq), (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq) * 3, (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq) * 2, √s4sq * 11, √s4sq * 6]
      (L4a K FC) (L4b K FC r) th4
      ![fun u => √(ymax ^ 5 / 28 * SA.XA B 2 u), fun _ => r.c4, fun u => √(ymax ^ 5 / 28 * SA.XA B 1 u), fun _ => r.c3, fun _ => r.y2, fun _ => r.y1,
        fun u => U1P.s2OR (U1P.wSl D.toSlowData α uC u), fun u => √(ymax ^ 5 / 28 * SA.XA B 1 u), fun _ => r.c3,
        fun u => √(ymax ^ 5 / 28 * SA.XA B 1 u), fun _ => r.c3,
        fun _ => r.y2, fun _ => r.y1, fun _ => r.y2, fun _ => r.y1]
      (fun u => U1P.MOR (U1P.wSl D.toSlowData α uC u) 4) h2 th4_pos th4_sum
      (fun u hu => by
        refine ⟨MOR_nonneg _ _, ?_⟩
        have hO := hOne u (hsub hu)
        obtain ⟨hs2b, hs20⟩ := s2OR_props (gj_cont hO 2)
        have h := lvl4 hO (mpt2 u (hsub hu)) hs20 hs2b
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
        refine h.trans (le_of_eq ?_)
        unfold R4 R3; simp only [hZS]; ring)
      ((((hR.M_cont 4).mono hsub).pow 2).intervalIntegrable_of_Icc h2)
      (fun i => by
        fin_cases i
        · exact hX2.1
        · exact (win_const r.c4 h2).1
        · exact hX1.1
        · exact (win_const r.c3 h2).1
        · exact (win_const r.y2 h2).1
        · exact (win_const r.y1 h2).1
        · exact hS2i
        · exact hX1.1
        · exact (win_const r.c3 h2).1
        · exact hX1.1
        · exact (win_const r.c3 h2).1
        · exact (win_const r.y2 h2).1
        · exact (win_const r.y1 h2).1
        · exact (win_const r.y2 h2).1
        · exact (win_const r.y1 h2).1)
      (fun i => by
        fin_cases i
        · simpa [L4a, L4b] using hX2.2
        · simpa [L4a, L4b] using (win_const r.c4 h2).2
        · simpa [L4a, L4b] using hX1.2
        · simpa [L4a, L4b] using (win_const r.c3 h2).2
        · simpa [L4a, L4b] using (win_const r.y2 h2).2
        · simpa [L4a, L4b] using (win_const r.y1 h2).2
        · simpa [L4a, L4b] using s2win σ τ h1 h2 h3
        · simpa [L4a, L4b] using hX1.2
        · simpa [L4a, L4b] using (win_const r.c3 h2).2
        · simpa [L4a, L4b] using hX1.2
        · simpa [L4a, L4b] using (win_const r.c3 h2).2
        · simpa [L4a, L4b] using (win_const r.y2 h2).2
        · simpa [L4a, L4b] using (win_const r.y1 h2).2
        · simpa [L4a, L4b] using (win_const r.y2 h2).2
        · simpa [L4a, L4b] using (win_const r.y1 h2).2)
    have hc2 : ∀ i, (![√s4sq * √(1 + rhoSh), √s4sq, (√s4sq * Bsh43 * √(1 / smin) * √s3sq) * √(1 + rhoSh), (√s4sq * Bsh43 * √(1 / smin) * √s3sq), (√s4sq * Bsh43 * √(1 / smin) * √s3sq) * 3, (√s4sq * Bsh43 * √(1 / smin) * √s3sq) * 2,
        √s4sq * (2 * Bsh422 * √(1 / smin) * FWL.M2), √s4sq * 6 * √(1 + rhoSh), √s4sq * 6,
        (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq) * √(1 + rhoSh), (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq), (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq) * 3, (√s4sq * 6 * Bsh33 * √(1 / smin) * √s3sq) * 2, √s4sq * 11, √s4sq * 6] : Fin 15 → ℝ) i ^ 2 = L4w i := by
      have e3 : √s3sq ^ 2 = s3sq := Real.sq_sqrt (by unfold s3sq; have := consts_pos.2.2.1; positivity)
      have e4 : √s4sq ^ 2 = s4sq := Real.sq_sqrt (by unfold s4sq; have := consts_pos.2.2.2.1; positivity)
      have ep : √(1 + rhoSh) ^ 2 = 1 + rhoSh := Real.sq_sqrt hρ
      have eq' : √(1 / smin) ^ 2 = 1 / smin := Real.sq_sqrt (by positivity)
      intro i
      fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val, L4w, mul_pow, e3, e4, ep, eq'] <;> ring
    refine key.trans (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by rw [hc2 i]) ?_)
    rw [win_split]
    exact add_le_add hA.m4c (mul_le_mul_of_nonneg_right hA.m4s (sub_nonneg.2 h2))
  exact ⟨mpt, m3win, m4win⟩

/-- info: 'CWFlow.Hairclip.FluxM.fluxMData_of_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fluxMData_of_shell

end CWFlow.Hairclip.FluxM
