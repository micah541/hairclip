import CWFlow.Hairclip.P2B.Slab
import CWFlow.Hairclip.P2.Slab0

/-!
# P2B: `P2.BaseSlab` from `SlabData`
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.P2K

theorem TReg.baseSlab {a b X : ℝ} {th thT : ℝ → ℕ → ℝ → ℝ} {l lT c lam lamT the theT : ℝ → ℝ} (h : TReg a b X th thT l lT c lam lamT the theT) :
    P2.BaseSlab a b X th thT l lT c lam lamT the theT :=
  ⟨h.jet, h.jet6, h.meas6, h.bdd6, h.jetT, h.cont, h.contT, h.der, h.lc, h.lTc, h.ld, h.cc, h.lamc, h.lamd, h.thec, h.thed, h.par0, h.par2, h.par4,
    h.parT0, h.parT2, h.lpos, h.lampos, h.lX, h.Xl, h.refl⟩

/-- **All fields of `BaseSlab` for the base of step 4**: first knot `0`, positive steps, `ℓ` changes by at most `20/19` (certificate C0). -/
theorem SlabData.baseSlab {D : SlabData} (t0 : D.tk 0 = 0) {a b q r : ℝ} (hab : a ≤ b) (hg : ∀ τ ∈ Icc a b, q * τ + r ∈ good D)
    (hr : ∀ τ ∈ Icc a b, ∀ τ' ∈ Icc a b, D.l (q * τ + r) ≤ 20 / 19 * D.l (q * τ' + r)) :
    ∃ X, P2.BaseSlab a b X (fun τ => D.th (q * τ + r)) (fun τ j x => q * D.thT (q * τ + r) j x) (fun τ => D.l (q * τ + r))
      (fun τ => q * deriv D.l (q * τ + r)) (fun τ => D.c (q * τ + r)) (fun τ => D.lam (q * τ + r)) (fun τ => q * deriv D.lam (q * τ + r))
      (fun τ => D.the (q * τ + r)) (fun τ => q * deriv D.the (q * τ + r)) := by
  obtain ⟨X, h1, h2⟩ := X_exists hab hr
  exact ⟨X, (treg t0 hg h1 h2).baseSlab⟩

/-- info: 'CWFlow.Hairclip.P2K.SlabData.baseSlab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SlabData.baseSlab

end CWFlow.Hairclip.P2K
