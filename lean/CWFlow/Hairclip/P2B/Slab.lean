import CWFlow.Hairclip.P2B.Time

/-!
# P2B: the base on a time interval (unit T of `TAKEOVER/P2KL/BASE_LINK.md`)

The time is `τ`, the slab coordinate `s = q τ + r` (`q = 2/dt`).  `TReg` lists the fields of `P2.BaseSlab` (same names, same statements); it is proved
for `D.th (q τ + r)` and `q ∂ₛ D.th` from positivity of the steps alone (`SlabData.good`); `X` exists as soon as `ℓ(s) ≤ 20/19 ℓ(s')`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.P2 (JetR Jet)

/-- The fields of `P2.BaseSlab`. -/
structure TReg (a b X : ℝ) (th thT : ℝ → ℕ → ℝ → ℝ) (l lT c lam lamT the theT : ℝ → ℝ) : Prop where
  jet : ∀ τ ∈ Icc a b, Jet 5 X (th τ)
  jet6 : ∀ τ ∈ Icc a b, ∀ x ∈ Ioo 0 X, HasDerivWithinAt (th τ 5) (th τ 6 x) (Ioi x) x
  meas6 : ∀ τ ∈ Icc a b, AEStronglyMeasurable (th τ 6) (volume.restrict (Icc 0 X))
  bdd6 : ∀ τ ∈ Icc a b, ∃ M, ∀ x ∈ Icc 0 X, |th τ 6 x| ≤ M
  jetT : ∀ τ ∈ Icc a b, Jet 4 X (thT τ)
  cont : ∀ j ≤ 5, ContinuousOn (fun q : ℝ × ℝ => th q.1 j q.2) (Icc a b ×ˢ Icc 0 X)
  contT : ∀ j ≤ 4, ContinuousOn (fun q : ℝ × ℝ => thT q.1 j q.2) (Icc a b ×ˢ Icc 0 X)
  der : ∀ j ≤ 4, ∀ τ ∈ Ioo a b, ∀ x ∈ Icc 0 X, HasDerivAt (fun s => th s j x) (thT τ j x) τ
  lc : ContinuousOn l (Icc a b)
  lTc : ContinuousOn lT (Icc a b)
  ld : ∀ τ ∈ Ioo a b, HasDerivAt l (lT τ) τ
  cc : ContinuousOn c (Icc a b)
  lamc : ContinuousOn lam (Icc a b)
  lamd : ∀ τ ∈ Ioo a b, HasDerivAt lam (lamT τ) τ
  thec : ContinuousOn the (Icc a b)
  thed : ∀ τ ∈ Ioo a b, HasDerivAt the (theT τ) τ
  par0 : ∀ τ ∈ Icc a b, th τ 0 0 = 0
  par2 : ∀ τ ∈ Icc a b, th τ 2 0 = 0
  par4 : ∀ τ ∈ Icc a b, th τ 4 0 = 0
  parT0 : ∀ τ ∈ Icc a b, thT τ 0 0 = 0
  parT2 : ∀ τ ∈ Icc a b, thT τ 2 0 = 0
  lpos : ∀ τ ∈ Icc a b, 0 < l τ
  lampos : ∀ τ ∈ Icc a b, 0 < lam τ
  lX : ∀ τ ∈ Icc a b, 19 / 10 * l τ ≤ X
  Xl : ∀ τ ∈ Icc a b, X ≤ 2 * l τ
  refl : ∀ τ ∈ Icc a b, ∀ x ∈ Icc (2 * l τ - X) X, th τ 0 (2 * l τ - x) = 2 * the τ - th τ 0 x

namespace SlabData

variable {D : SlabData} {s : ℝ}

theorem the_hasDeriv (t0 : D.tk 0 = 0) (hs : s ∈ good D) : HasDerivAt D.the (deriv D.the s) s := by
  have h : HasDerivAt D.the _ s := (thFam t0).chain good_open hs (j := 0) (by omega) (l_hasDeriv s)
  exact h.differentiableAt.hasDerivAt

theorem lam_hasDeriv (s : ℝ) : HasDerivAt D.lam (deriv D.lam s) s := by
  have h : ContDiff ℝ 1 D.lam := (pol_cd D.gc).exp
  exact (h.differentiable (by norm_num) s).hasDerivAt

theorem parT (t0 : D.tk 0 = 0) (hs : s ∈ good D) {j : ℕ} (hj : j = 0 ∨ j = 2) : D.thT s j 0 = 0 := by
  have e : (fun r => D.th r j 0) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [good_open.mem_nhds hs] with r hr
    rcases hj with rfl | rfl
    · exact (fixed (mesh_of t0 hr)).par0
    · exact (fixed (mesh_of t0 hr)).par2
  unfold thT
  rw [e.deriv_eq, deriv_const]

theorem c_cont (t0 : D.tk 0 = 0) : ContinuousOn D.c (good D) := by
  have k : ∀ j ≤ 5, ContinuousOn (fun s => D.th s j 0) (good D) := fun j hj =>
    ((thFam t0).cont j hj).comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
  have h : ContinuousOn (fun s => -(D.th s 5 0 + D.K0 ^ 2 * D.th s 3 0) / D.K0) (good D) :=
    ((k 5 le_rfl).add (continuousOn_const.mul (k 3 (by norm_num)))).neg.div_const _
  exact h

/-- The change of time `s = q τ + r` for abstract data. -/
theorem treg_gen {U : Set ℝ} {f fT : ℝ → ℕ → ℝ → ℝ} {l lT c lam lamT the theT : ℝ → ℝ} (F : Fam 4 U f fT)
    (six : ∀ s ∈ U, (∀ x, HasDerivWithinAt (f s 5) (f s 6 x) (Ioi x) x) ∧ Measurable (f s 6) ∧ (∀ R, ∃ M, ∀ x, |x| ≤ R → |f s 6 x| ≤ M))
    (par : ∀ s ∈ U, f s 0 0 = 0 ∧ f s 2 0 = 0 ∧ f s 4 0 = 0 ∧ fT s 0 0 = 0 ∧ fT s 2 0 = 0) (refl : ∀ s ∈ U, ∀ x, f s 0 (2 * l s - x) = 2 * the s - f s 0 x)
    (pos : ∀ s ∈ U, 0 < l s ∧ 0 < lam s) (cc : ContinuousOn c U) (ld : ∀ s ∈ U, HasDerivAt l (lT s) s) (lTc : ContinuousOn lT U)
    (lamd : ∀ s ∈ U, HasDerivAt lam (lamT s) s) (thed : ∀ s ∈ U, HasDerivAt the (theT s) s) {a b X q r : ℝ} (hg : ∀ τ ∈ Icc a b, q * τ + r ∈ U)
    (lX : ∀ τ ∈ Icc a b, 19 / 10 * l (q * τ + r) ≤ X) (Xl : ∀ τ ∈ Icc a b, X ≤ 2 * l (q * τ + r)) :
    TReg a b X (fun τ => f (q * τ + r)) (fun τ j x => q * fT (q * τ + r) j x) (fun τ => l (q * τ + r)) (fun τ => q * lT (q * τ + r))
      (fun τ => c (q * τ + r)) (fun τ => lam (q * τ + r)) (fun τ => q * lamT (q * τ + r)) (fun τ => the (q * τ + r)) (fun τ => q * theT (q * τ + r)) := by
  have aff : ContinuousOn (fun τ : ℝ => q * τ + r) (Icc a b) := by fun_prop
  have c2 : ContinuousOn (fun p : ℝ × ℝ => (q * p.1 + r, p.2)) (Icc a b ×ˢ Icc 0 X) := by fun_prop
  have m2 : MapsTo (fun p : ℝ × ℝ => (q * p.1 + r, p.2)) (Icc a b ×ˢ Icc 0 X) (U ×ˢ univ) := fun p hp => ⟨hg p.1 hp.1, mem_univ _⟩
  have dl : ∀ {f : ℝ → ℝ} {f' τ : ℝ}, HasDerivAt f f' (q * τ + r) → HasDerivAt (fun τ => f (q * τ + r)) (q * f') τ := fun {f f' τ} h => by
    have := HasDerivAt.comp (h₂ := f) (h := fun τ => q * τ + r) τ h (((hasDerivAt_id' τ).const_mul q).add_const r)
    exact this.congr_deriv (by ring)
  have dc : ∀ {f f' : ℝ → ℝ}, (∀ s ∈ U, HasDerivAt f (f' s) s) → ContinuousOn (fun τ => f (q * τ + r)) (Icc a b) := fun h τ hτ =>
    (dl (h _ (hg τ hτ))).continuousAt.continuousWithinAt
  refine
    { jet := fun τ hτ => ⟨fun j hj x _ => F.dx _ (hg τ hτ) j hj x, ((F.jet (hg τ hτ)).top).continuousOn⟩
      jet6 := fun τ hτ x _ => (six _ (hg τ hτ)).1 x
      meas6 := fun τ hτ => (six _ (hg τ hτ)).2.1.aestronglyMeasurable
      bdd6 := fun τ hτ => ?_
      jetT := fun τ hτ => ⟨fun j hj x _ => (F.dxT _ (hg τ hτ) j hj x).const_mul q, (continuous_const.mul (F.jetT (hg τ hτ)).top).continuousOn⟩
      cont := fun j hj => (F.cont j hj).comp c2 m2
      contT := fun j hj => continuousOn_const.mul ((F.contT j hj).comp c2 m2)
      der := fun j hj τ hτ x _ => dl (f := fun s => f s j x) (F.ds _ (hg τ (Ioo_subset_Icc_self hτ)) j hj x)
      lc := dc ld
      lTc := continuousOn_const.mul (lTc.comp aff hg)
      ld := fun τ hτ => dl (ld _ (hg τ (Ioo_subset_Icc_self hτ)))
      cc := cc.comp aff hg
      lamc := dc lamd
      lamd := fun τ hτ => dl (lamd _ (hg τ (Ioo_subset_Icc_self hτ)))
      thec := dc thed
      thed := fun τ hτ => dl (thed _ (hg τ (Ioo_subset_Icc_self hτ)))
      par0 := fun τ hτ => (par _ (hg τ hτ)).1
      par2 := fun τ hτ => (par _ (hg τ hτ)).2.1
      par4 := fun τ hτ => (par _ (hg τ hτ)).2.2.1
      parT0 := fun τ hτ => by simp only [(par _ (hg τ hτ)).2.2.2.1, mul_zero]
      parT2 := fun τ hτ => by simp only [(par _ (hg τ hτ)).2.2.2.2, mul_zero]
      lpos := fun τ hτ => (pos _ (hg τ hτ)).1
      lampos := fun τ hτ => (pos _ (hg τ hτ)).2
      lX := lX
      Xl := Xl
      refl := fun τ hτ x _ => refl _ (hg τ hτ) x }
  obtain ⟨M, hM⟩ := (six _ (hg τ hτ)).2.2 X
  exact ⟨M, fun x hx => hM x (by rw [abs_of_nonneg hx.1]; exact hx.2)⟩

/-- **The base in the time `τ`.** Only the steps have to be positive. -/
theorem treg (t0 : D.tk 0 = 0) {a b X q r : ℝ} (hg : ∀ τ ∈ Icc a b, q * τ + r ∈ good D) (lX : ∀ τ ∈ Icc a b, 19 / 10 * D.l (q * τ + r) ≤ X)
    (Xl : ∀ τ ∈ Icc a b, X ≤ 2 * D.l (q * τ + r)) :
    TReg a b X (fun τ => D.th (q * τ + r)) (fun τ j x => q * D.thT (q * τ + r) j x) (fun τ => D.l (q * τ + r)) (fun τ => q * deriv D.l (q * τ + r))
      (fun τ => D.c (q * τ + r)) (fun τ => D.lam (q * τ + r)) (fun τ => q * deriv D.lam (q * τ + r)) (fun τ => D.the (q * τ + r))
      (fun τ => q * deriv D.the (q * τ + r)) :=
  have fx : ∀ s ∈ good D, Fixed D s := fun _ hs => fixed (mesh_of t0 hs)
  treg_gen (f := D.th) (fT := D.thT) (l := D.l) (lT := deriv D.l) (c := D.c) (lam := D.lam) (lamT := deriv D.lam) (the := D.the) (theT := deriv D.the)
    (thFam t0) (fun s hs => ⟨(fx s hs).jet6, (fx s hs).meas6, (fx s hs).bdd6⟩)
    (fun s hs => ⟨(fx s hs).par0, (fx s hs).par2, (fx s hs).par4, parT t0 hs (Or.inl rfl), parT t0 hs (Or.inr rfl)⟩) (fun s hs => (fx s hs).refl)
    (fun s hs => ⟨(fx s hs).lpos, exp_pos _⟩) (c_cont t0) (fun s _ => l_hasDeriv s) (((pol_cd D.lc).continuous_deriv le_rfl).continuousOn)
    (fun s _ => lam_hasDeriv s) (fun s hs => the_hasDeriv t0 hs) hg lX Xl

/-- The fixed interval `[0, X]` exists as soon as `ℓ` changes by at most the factor `20/19`. -/
theorem X_exists {a b q r : ℝ} (hab : a ≤ b) (hr : ∀ τ ∈ Icc a b, ∀ τ' ∈ Icc a b, D.l (q * τ + r) ≤ 20 / 19 * D.l (q * τ' + r)) :
    ∃ X, (∀ τ ∈ Icc a b, 19 / 10 * D.l (q * τ + r) ≤ X) ∧ ∀ τ ∈ Icc a b, X ≤ 2 * D.l (q * τ + r) := by
  have hl : Continuous D.l := (pol_cd D.lc).continuous
  obtain ⟨m, hm, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hl.comp (by fun_prop : Continuous fun τ : ℝ => q * τ + r)).continuousOn
  exact ⟨19 / 10 * D.l (q * m + r), fun τ hτ => mul_le_mul_of_nonneg_left (h hτ) (by norm_num), fun τ hτ => by linarith [hr m hm τ hτ]⟩

end SlabData

/-- info: 'CWFlow.Hairclip.P2K.SlabData.treg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SlabData.treg
/-- info: 'CWFlow.Hairclip.P2K.SlabData.X_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SlabData.X_exists

end CWFlow.Hairclip.P2K
