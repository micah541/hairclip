import CWFlow.Hairclip.P2W3.Start
import CWFlow.Hairclip.P2W3.Tip

/-!
# P2W3 5: `BaseCertD → P2W2.BaseCertM`

`CertForD` = `P2W2.CertForM` with the clauses `start` (C7) and `fin` (C6) stated by bounds on cells: `StartCert`, `CylD`, `RayD`, `TipD`.  All other clauses are unchanged.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W3

open CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit P2K P2W P2A P2W2
open CWFlow.Hairclip.P2 hiding sg_cont

/-- The tables of the tip and of the ray as `P2W.FinTab`. -/
def finTab (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) (rn : ℕ → ℝ) (NN : ℕ) (T : TipTab) (Y : ℕ → ℝ) (mr : ℕ → ℕ → ℝ) (nr : ℕ) : FinTab where
  U := uTab t v n
  rn := rn
  N := NN
  δ := ⟨T.t, T.δ, T.n⟩
  η := ⟨T.t, T.η, T.n⟩
  d0 := ⟨T.t, T.m, T.c0, T.n⟩
  d1 := ⟨T.t, T.m, T.c1, T.n⟩
  e := ⟨T.t, T.e, T.n⟩
  wc := ⟨T.t, T.m, T.cw, T.n⟩
  we := ⟨T.t, T.we, T.n⟩
  M := uTab T.t T.M T.n
  MR := uTab (fun i => Real.log (Y i)) mr nr

/-- **C0–C7 for one family `D`, all of C1, C3, C4, C6, C7 on cells.** -/
structure CertForD (D : ℕ → SlabData) (X : ℕ → ℝ) : Prop where
  /-- C0 -/
  tk0 : ∀ i < 179, (D (i + 2)).tk 0 = 0
  mesh : ∀ i < 179, ∀ s ∈ Icc (-1 : ℝ) 1, s ∈ SlabData.good (D (i + 2)) ∧ 19 / 10 * (D (i + 2)).l s ≤ X i ∧ X i ≤ 2 * (D (i + 2)).l s
  /-- C2 -/
  coer : CoerCert (fun i => (D i).k) (fun i => (D i).c) fun i s => 19 / 10 * (D i).l s
  /-- C1, C3, C4 -/
  wt : WtCert
  time : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), ∃ G : Grid,
    TimeM (rowAt i) G (bth D i τ) (bthT D i τ) (bl D i τ) (blT D i τ) (bc D i τ) (bthe D i τ) (btheT D i τ)
  /-- C1 (6) -/
  joint : ∀ i, i + 1 < 179 → ∃ ε d0 d4 K0 K4 Ke, P2.JointCert rW (bth D i (tg (i + 1))) (bth D (i + 1) (tg (i + 1))) (bl D i (tg (i + 1)))
    (bl D (i + 1) (tg (i + 1))) nW ε nA0 nA4 (-π) d0 d4 K0 K4 Ke nD0 nD4
  jointX : ∀ i, i + 1 < 179 → 19 / 10 * max (bl D i (tg (i + 1))) (bl D (i + 1) (tg (i + 1))) ≤ X i ∧
    19 / 10 * max (bl D i (tg (i + 1))) (bl D (i + 1) (tg (i + 1))) ≤ X (i + 1)
  jointLam : ∀ i, i + 1 < 179 → |SlabData.pol (D (i + 3)).gc (-1) - SlabData.pol (D (i + 2)).gc 1| ≤ 1e-29
  the : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), |-π - bthe D i τ| ≤ nde
  /-- C5 -/
  clock : ∑ i ∈ Finset.range 179, ∫ τ in tg i..tg (i + 1), blam D i τ ^ 4 ≤ 8.074e-6
  rate : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), |bc D i τ + blamT D i τ / blam D i τ| ≤ 1e-19
  lamLow : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), 6.4e-5 ≤ blam D i τ
  /-- C7 -/
  start : ∃ n x S0 S4 V0 V4, StartCert (blam D 0 0) (bl D 0 0) (bthe D 0 0) (bth D 0 0) n x S0 S4 V0 V4
  /-- C6: norms and cylinders, ray, tip -/
  fin : ∃ (t : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (n : ℕ) (rn : ℕ → ℝ) (NN : ℕ) (T : TipTab) (Y : ℕ → ℝ) (mr : ℕ → ℕ → ℝ) (nr : ℕ)
      (xl xh dx : ℕ → ℝ) (K u d : ℕ → ℕ → ℝ) (Xa Xb ψ mc dgm : ℝ) (X1 : ℝ) (q₀ : Fin 3 → ℝ) (R : ℝ) (Am : Matrix (Fin 3) (Fin 3) ℝ) (β X0 XL : ℝ) (cK cC cF : P2T.CylData),
    CylD S1Ex.S1 D t v n q₀ R X0 X1 cK cC cF ∧
    RayD S1Ex.S1 (bFin D (uTab t v n).f dgF) q₀ R (rodd rn NN 60) (stp T.t T.δ T.n 60) β X0 XL X1 nr Y mr xl xh dx K u d Xa Xb ψ mc dgm ∧
    TipD S1Ex.S1 Main.DF3.toSlowData (bFin D (uTab t v n).f dgF) q₀ R Am (rodd rn NN) T ∧
    XmF ≤ cF.b ∧ lmaxF * (q₀ 1 + R) ≤ 6.75e-5 ∧ X1 ≤ (1 - nW) * (D 180).l 1
  finL : 377000 ≤ 51 / 50 * (D 180).l 1 ∧ (1 + nW) * (D 180).l 1 ≤ XmF
  finLam : (D 180).lam 1 * (1 + 1e-9) ≤ lmaxF

/-- **The single premise of the late phase, on cells.** -/
def BaseCertD : Prop := ∃ (D : ℕ → SlabData) (X : ℕ → ℝ), CertForD D X

/-- **`BaseCertD → BaseCertM`.** -/
theorem baseCertM_of_D (H : BaseCertD) : P2W2.BaseCertM := by
  obtain ⟨D, X, h⟩ := H
  have F : SlabData.Fixed (D 180) 1 := SlabData.fixed (SlabData.mesh_of (h.tk0 178 (by norm_num)) (h.mesh 178 (by norm_num) 1 (by norm_num)).1)
  refine ⟨D, X, { start := ?_, fin := ?_, tk0 := h.tk0, mesh := h.mesh, coer := h.coer, wt := h.wt, time := h.time, joint := h.joint, jointX := h.jointX, jointLam := h.jointLam, the := h.the, clock := h.clock, rate := h.rate, lamLow := h.lamLow, finL := h.finL, finLam := h.finLam }⟩
  · obtain ⟨n, x, S0, S4, V0, V4, s⟩ := h.start
    have h0 : (0 : ℝ) ∈ Icc (tg 0) (tg (0 + 1)) := ⟨tg_zero.le, by have := tg_lt 0; rw [tg_zero] at this; exact this.le⟩
    exact s.switch (rb_of (D := D) (h.tk0 0 (by norm_num)) (h.mesh 0 (by norm_num) _ (sOf_mem h0)).1)
  · obtain ⟨t, v, n, rn, NN, T, Y, mr, nr, xl, xh, dx, K, u, d, Xa, Xb, ψ, mc, dgm, X1, q₀, R, Am, β, X0, XL, cK, cC, cF, hc, hr, ht, h4, h5, h6⟩ := h.fin
    have hb := baseReg (D := D) F (uTab t v n).f
    exact ⟨finTab t v n rn NN T Y mr nr, X1, q₀, R, Am, β, X0, XL, cK, cC, cF, ht.tip hb Main.DF3.f3_cont, hr.ray hb rfl rfl, hc.cyl, hc.norm F, h4, h5, h6⟩

/-- info: 'CWFlow.Hairclip.P2W3.baseCertM_of_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseCertM_of_D

end CWFlow.Hairclip.P2W3
