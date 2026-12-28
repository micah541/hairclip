import CWFlow.Hairclip.P2W2.TimeC
import CWFlow.Hairclip.P2W2.RowData

/-!
# P2W2 7: `BaseCertM → P2W.BaseCertN`

`BaseCertM` = `P2W.BaseCertN` with C1, C3, C4 stated by bounds on cells (`TimeM`), the weight clauses once and for all (`WtCert`), and the rational arithmetic of the
179 slabs in Lean (`rows_ok`).  The clauses `size`, `finWt` of `BaseCertN` are consequences.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit P2K P2W P2A
open CWFlow.Hairclip.P2 hiding sg_cont

/-- **C0–C7 for one family `D`; C1, C3, C4 on cells.** -/
structure CertForM (D : ℕ → SlabData) (X : ℕ → ℝ) : Prop where
  /-- C0 -/
  tk0 : ∀ i < 179, (D (i + 2)).tk 0 = 0
  mesh : ∀ i < 179, ∀ s ∈ Icc (-1 : ℝ) 1, s ∈ SlabData.good (D (i + 2)) ∧ 19 / 10 * (D (i + 2)).l s ≤ X i ∧ X i ≤ 2 * (D (i + 2)).l s
  /-- C2 -/
  coer : CoerCert (fun i => (D i).k) (fun i => (D i).c) fun i s => 19 / 10 * (D i).l s
  /-- C1, C3, C4: weight and cut-off alone -/
  wt : WtCert
  /-- C1, C3, C4: one time, cells -/
  time : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), ∃ G : Grid,
    TimeM (rowAt i) G (bth D i τ) (bthT D i τ) (bl D i τ) (blT D i τ) (bc D i τ) (bthe D i τ) (btheT D i τ)
  /-- C1 (6) -/
  joint : ∀ i, i + 1 < 179 → ∃ ε d0 d4 K0 K4 Ke, P2.JointCert rW (bth D i (tg (i + 1))) (bth D (i + 1) (tg (i + 1))) (bl D i (tg (i + 1)))
    (bl D (i + 1) (tg (i + 1))) nW ε nA0 nA4 (-π) d0 d4 K0 K4 Ke nD0 nD4
  jointX : ∀ i, i + 1 < 179 → 19 / 10 * max (bl D i (tg (i + 1))) (bl D (i + 1) (tg (i + 1))) ≤ X i ∧
    19 / 10 * max (bl D i (tg (i + 1))) (bl D (i + 1) (tg (i + 1))) ≤ X (i + 1)
  jointLam : ∀ i, i + 1 < 179 → |SlabData.pol (D (i + 3)).gc (-1) - SlabData.pol (D (i + 2)).gc 1| ≤ 1e-29
  /-- the far end: half turning of the base -/
  the : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), |-π - bthe D i τ| ≤ nde
  /-- C5 -/
  clock : ∑ i ∈ Finset.range 179, ∫ τ in tg i..tg (i + 1), blam D i τ ^ 4 ≤ 8.074e-6
  rate : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), |bc D i τ + blamT D i τ / blam D i τ| ≤ 1e-19
  lamLow : ∀ i < 179, ∀ τ ∈ Icc (tg i) (tg (i + 1)), 6.4e-5 ≤ blam D i τ
  /-- C7 -/
  start : SwitchCert (blam D 0 0) (bl D 0 0) (bth D 0 0)
  /-- C6 -/
  fin : ∃ (N : FinTab) (X1 : ℝ) (q₀ : Fin 3 → ℝ) (R : ℝ) (Am : Matrix (Fin 3) (Fin 3) ℝ) (β X0 XL : ℝ) (cK cC cF : P2T.CylData),
    TipCertF S1Ex.S1 Main.DF3.toSlowData (bFin D N.U.f dgF) q₀ R Am N.r N.δ.f N.η.f N.d0.f N.d1.f N.e.f N.wc.f N.we.f N.M.f ∧
    RayCertF S1Ex.S1 (bFin D N.U.f dgF) q₀ R N.r N.δ.f β X0 XL X1 N.MR.f (P2T.Wg rW 3) (nF 3) ∧ P2T.CylCert S1Ex.S1 (bFin D N.U.f dgF) q₀ R X0 X1 cK cC cF ∧
    NormNumF (bFin D N.U.f dgF) (P2T.Wg rW) nF cK cC cF ∧ XmF ≤ cF.b ∧ lmaxF * (q₀ 1 + R) ≤ 6.75e-5 ∧ X1 ≤ (1 - nW) * (D 180).l 1
  finL : 377000 ≤ 51 / 50 * (D 180).l 1 ∧ (1 + nW) * (D 180).l 1 ≤ XmF
  finLam : (D 180).lam 1 * (1 + 1e-9) ≤ lmaxF
/-- **The single premise of the late phase, on cells.** -/
def BaseCertM : Prop := ∃ (D : ℕ → SlabData) (X : ℕ → ℝ), CertForM D X

theorem nums : nA0 = ((qA0 : ℚ) : ℝ) ∧ nA4 = ((qA4 : ℚ) : ℝ) ∧ nW = ((qW : ℚ) : ℝ) ∧ nde = ((qde : ℚ) : ℝ) ∧ nα = 8 / 100 ∧ nβ = 5 / 100 ∧ nΦ = 4.12e-26 ∧ nCc = 4.8e10 ∧ nΦ4 = 7e-15 := by
  unfold nA0 nA4 nW nde nα nβ nΦ nCc nΦ4 qA0 qA4 qW qde; norm_num

/-- **`BaseCertM → BaseCertN`.** -/
theorem baseCertN_of_M (H : BaseCertM) : P2W.BaseCertN := by
  obtain ⟨D, X, h⟩ := H
  obtain ⟨e0, e4, eW, ed, ea, eb, eΦ, ec, e4'⟩ := nums
  refine ⟨D, X, { slab := fun i hi => ?_, size := fun i hi τ hτ => ?_, finWt := ?_, tk0 := h.tk0, mesh := h.mesh, coer := h.coer, joint := h.joint, jointX := h.jointX, jointLam := h.jointLam, the := h.the, clock := h.clock, rate := h.rate, lamLow := h.lamLow, start := h.start, fin := h.fin, finL := h.finL, finLam := h.finLam }⟩
  · have ok := rows_ok hi
    have hs := ok.1
    refine ⟨(rowAt i).C, (rowAt i).Q, (rowAt i).J,
      { hC := ok.pos, f0 := by simp only [Row.C]; exact_mod_cast hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hQ := ok.posQ, hJ := ok.majOK, eK := rfl, er0 := rfl, eK0 := rfl, eth0 := rfl
        gk := by have := cst hs.2.2.2.2.2.2.2.2.2.1; push_cast at this; exact this
        m1 := by have := cst hs.2.2.2.2.2.2.2.2.2.2.2.2.1; push_cast at this; exact this
        eA0 := e0.symm, eA4 := e4.symm, eW := eW.symm, ede := ed.symm
        ar0 := ⟨_, _, _, by rw [ea, eb, eΦ]; exact ok.arith0⟩
        full := ok.full
        ar4 := by rw [ea, ec, e4']; exact ok.arith4
        time := fun τ hτ => ?_ }⟩
    obtain ⟨G, t⟩ := h.time i hi τ hτ
    have hR := rb_of (D := D) (h.tk0 i hi) (h.mesh i hi _ (sOf_mem hτ)).1
    exact ⟨t.sup ok h.wt hR, _, _, t.cert0 ok h.wt hR, t.cert4 ok h.wt hR⟩
  · have ok := rows_ok hi
    obtain ⟨G, t⟩ := h.time i hi τ hτ
    have hR := rb_of (D := D) (h.tk0 i hi) (h.mesh i hi _ (sOf_mem hτ)).1
    have l1 := cst ok.1.2.2.1
    push_cast at l1
    refine ⟨t.l1.trans l1, fun x hx => ?_⟩
    obtain ⟨j, a, b, -⟩ := t.cell ok hR hx
    have := t.km j a x b
    rw [hR.rf_eq (m := 1) le_rfl (by norm_num)] at this
    linarith
  · exact ⟨_, _, _, by norm_num, by norm_num, by norm_num, h.wt.wtN (by linarith [h.finL.1])⟩

/-- info: 'CWFlow.Hairclip.P2W2.baseCertN_of_M' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms baseCertN_of_M

end CWFlow.Hairclip.P2W2
