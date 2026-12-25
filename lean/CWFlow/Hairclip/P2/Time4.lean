import CWFlow.Hairclip.P2.Slab4

/-!
# P2: both levels on a slab (unit P2L1)

`slab_level4`: `N₄²` is continuous on the slab, differentiable inside, and `(N₄²)′ ≤ -α₄ N₄² + C (N₀² + B²) + 2Φ₄` at every time at which the
certificates and the a priori sizes hold.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- Numbers for the full norms of `u′, u″`. -/
structure FullNum (C : C0) (kF δF : ℝ) : Prop where
  a1 : (3 + 2 * C.H1 * C.L1) / 2 ≤ kF
  a2 : (3 + 2 * C.H1 * C.L1) * (1 / 2 + C.κ) + 2 * C.H1 * C.L0 ≤ kF
  b1 : 3 + C.H2 * C.L1 ≤ kF
  b2 : 2 * C.H2 * (C.L0 + C.L1 * (1 / 2 + C.κ)) ≤ kF
  d1 : 2 * C.H1 * C.δ ≤ δF
  d2 : 2 * C.H2 * C.δ ≤ δF
  L1 : 0 ≤ C.L1

theorem full_sizes {C : C0} (hC : C.Pos) {kF δF : ℝ} (hn : FullNum C kF δF) {X x1 l Λ : ℝ} {r ph ph1 z z1 z2 : ℝ → ℝ} {k u hh : ℕ → ℝ → ℝ}
    (hz : Cut X x1 l (wA r) z z1 z2) (hw : LogWgt X r ph ph1) (hu : Jet 2 X u) (h0 : u 0 0 = 0) (hZ : Zone0 C X x1 l r ph ph1 z z1 z2 k hh)
    (hp : ∀ m ≤ 2, ∀ x ∈ Icc x1 X, |u m x| ≤ |u m (2 * l - x)| + hh m x * Λ)
    (hΛ : Λ ^ 2 ≤ C.L0 * wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + C.L1 * wl2 (wA r) 0 X (zjet z z1 z2 u 1) ^ 2 + C.δ) :
    wl2 (wA r) 0 X (u 1) ^ 2 ≤ kF * (wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + wl2 (wA r) 0 X (zjet z z1 z2 u 2) ^ 2) + δF ∧
      wl2 (wA r) 0 X (u 2) ^ 2 ≤ kF * (wl2 (wA r) 0 X (zjet z z1 z2 u 0) ^ 2 + wl2 (wA r) 0 X (zjet z z1 z2 u 2) ^ 2) + δF := by
  have u1 := hu.cont (j := 1) (by norm_num)
  have u2 := hu.cont (j := 2) le_rfl
  have hv := zjet_jet hz.dz hz.dz1 hz.cz2 hu
  have wz := hz.wc.mono hz.sub2
  have ih : ∀ m ≤ 2, IntervalIntegrable (fun x => wA r x * hh m x ^ 2) volume x1 X := fun m hm => by
    have := hZ.hc m hm
    exact ContinuousOn.intervalIntegrable_of_Icc hz.xX (by fun_prop)
  have v1 := hv.cont (j := 1) (by norm_num)
  have v2 := hv.cont (j := 2) le_rfl
  have e1 : ∀ x ∈ Icc 0 x1, zjet z z1 z2 u 1 x = u 1 x := fun x hx => by simp [zjet, hz.one x hx, hz.one1 x hx]
  have e2 : ∀ x ∈ Icc 0 x1, zjet z z1 z2 u 2 x = u 2 x := fun x hx => by simp [zjet, hz.one x hx, hz.one1 x hx, hz.one2 x hx]
  have f1 := full_norm hz u1 v1 e1 (zone_norm hz u1 v1 e1 (hp 1 (by norm_num)) (ih 1 (by norm_num)) hZ.H1)
  have f2 := full_norm hz u2 v2 e2 (zone_norm hz u2 v2 e2 (hp 2 le_rfl) (ih 2 le_rfl) hZ.H2)
  have i1 := interp1 hz.X0 hw hv (by simp [zjet, h0]) (by simp [zjet, hz.zX]) hZ.κ
  set N := wl2 (wA r) 0 X (zjet z z1 z2 u 0)
  set N1 := wl2 (wA r) 0 X (zjet z z1 z2 u 1)
  set B := wl2 (wA r) 0 X (zjet z z1 z2 u 2)
  have H1 := hC.H1
  have H2 := hC.H2
  have L1 := hn.L1
  have i1' : N1 ^ 2 ≤ (1 / 2 + C.κ) * N ^ 2 + 1 / 2 * B ^ 2 := by nlinarith [sq_nonneg (N - B)]
  have c1 := mul_le_mul_of_nonneg_left hΛ (by positivity : 0 ≤ 2 * C.H1)
  have c2 := mul_le_mul_of_nonneg_left hΛ (by positivity : 0 ≤ 2 * C.H2)
  have d1 := mul_le_mul_of_nonneg_left i1' (by positivity : 0 ≤ 3 + 2 * C.H1 * C.L1)
  have d2 := mul_le_mul_of_nonneg_left i1' (by positivity : 0 ≤ 2 * C.H2 * C.L1)
  have a1 := mul_le_mul_of_nonneg_right hn.a1 (sq_nonneg B)
  have a2 := mul_le_mul_of_nonneg_right hn.a2 (sq_nonneg N)
  have b1 := mul_le_mul_of_nonneg_right hn.b1 (sq_nonneg B)
  have b2 := mul_le_mul_of_nonneg_right hn.b2 (sq_nonneg N)
  have := hn.d1
  have := hn.d2
  constructor <;> linarith

/-- `|g| ≤ ‖x k‖ N₀`. -/
theorem gf_le {X gk : ℝ} {w z : ℝ → ℝ} {k u : ℕ → ℝ → ℝ} (X0 : 0 ≤ X) (wc : ContinuousOn w (Icc 0 X)) (wn : ∀ x ∈ Icc 0 X, 0 ≤ w x)
    (zc : ContinuousOn z (Icc 0 X)) (z0 : ∀ x ∈ Icc 0 X, 0 ≤ z x) (z1 : ∀ x ∈ Icc 0 X, z x ≤ 1) (k0 : ContinuousOn (k 0) (Icc 0 X))
    (u0 : ContinuousOn (u 0) (Icc 0 X)) (hg : wl2 w 0 X (fun x => x * k 0 x) ≤ gk) :
    |gf (fun x => w x * z x ^ 2) k u X| ≤ gk * wl2 w 0 X (fun x => z x * u 0 x) := by
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 X) → IntervalIntegrable f volume 0 X := fun h => h.intervalIntegrable_of_Icc X0
  have cs := cs4 X0 wc wn (f := fun x => x * k 0 x) (g := fun x => z x * u 0 x) (BM.of_cont (by fun_prop)) (BM.of_cont (by fun_prop))
  refine (abs_integral_le_integral_abs X0).trans (le_trans ?_ (cs.trans (mul_le_mul_of_nonneg_right hg (wl2_nonneg _ _ _ _))))
  refine intervalIntegral.integral_mono_on X0 (ii (by fun_prop)) (ii (by fun_prop)) fun x hx => ?_
  have e : w x * z x ^ 2 * (x * k 0 x) * u 0 x = w x * (z x * (x * k 0 x * (z x * u 0 x))) := by ring
  rw [e, abs_mul, abs_of_nonneg (wn x hx), abs_mul (z x), abs_of_nonneg (z0 x hx)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (z1 x hx)) (wn x hx)

section
variable {a b X : ℝ} {th thT θ θT : ℝ → ℕ → ℝ → ℝ} {l lT c lam lamT the theT cf lf : ℝ → ℝ} {E : ℝ} {r ph ph1 : ℝ → ℝ}

theorem om_joint {S B : Set ℝ} {L : ℝ → ℝ} (hW : ContinuousOn (wA r) B) (hc : ContinuousOn L S) (h0 : ∀ τ ∈ S, 0 < L τ) :
    ContinuousOn (fun q : ℝ × ℝ => sg q.2 ^ 4 * cz (L q.1) q.2 ^ 8) (S ×ˢ B) := by
  have := (cz_joint (B := B) hc h0).1
  have s : Continuous fun q : ℝ × ℝ => sg q.2 := sg_cont.comp continuous_snd
  exact (s.continuousOn.pow 4).mul (this.pow 8)

/-- **Level 4 on a slab.** -/
theorem slab_level4 (hW : WgtOK r ph ph1) (hB : BaseSlab a b X th thT l lT c lam lamT the theT) (hF : FlowSlab a b θ θT cf lf E) {K' : ℝ}
    (hc : ∀ τ ∈ Icc a b, cf τ = c τ + K' * gOf r (l τ) (kOf (th τ)) (uOf (θ τ) (th τ))) :
    ContinuousOn (fun τ => E4 r (l τ) (uOf (θ τ) (th τ))) (Icc a b) ∧
      ∃ Z' : ℝ → ℝ, ∀ τ ∈ Ioo a b, HasDerivAt (fun τ => E4 r (l τ) (uOf (θ τ) (th τ))) (Z' τ) τ ∧
        ∀ (C : C0) (D : C4) (α Cc Φ t p κm : ℝ) (ks : ℕ → ℝ → ℝ) (tR : ℝ → ℝ) (M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ), C.Pos → D.Pos → 0 ≤ K' →
          FullNum C D.kF D.δF → Arith4 D (K' * C.gk) α Cc Φ →
          At0 C r ph ph1 (θ τ) (th τ) (thT τ) (l τ) (lT τ) (c τ) (lf τ) (the τ) E t p κm ks tR M dM →
          At4 D r ph ph1 (θ τ) (th τ) (thT τ) (l τ) (lT τ) (c τ) (cf τ) →
          Z' τ ≤ -α * E4 r (l τ) (uOf (θ τ) (th τ)) + Cc * (EN r 0 (l τ) (uOf (θ τ) (th τ)) + EN r 2 (l τ) (uOf (θ τ) (th τ))) + 2 * Φ := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty (not_le.2 hab), Ioo_eq_empty (not_lt.2 hab.le)]
    exact ⟨continuousOn_empty _, fun _ => 0, fun τ hτ => hτ.elim⟩
  have X0 : 0 ≤ X := (mul_nonneg (by norm_num) (hB.lpos a ⟨le_rfl, hab⟩).le).trans (hB.lX a ⟨le_rfl, hab⟩)
  have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log X).rc.pow 2
  have wp : ∀ x, 0 < wA r x := fun x => by have := hW.pos x; unfold wA; positivity
  have sU : Icc a b ×ˢ Icc 0 X ⊆ Icc a b ×ˢ (univ : Set ℝ) := prod_mono le_rfl (subset_univ _)
  have uc : ContinuousOn (fun q : ℝ × ℝ => uOf (θ q.1) (th q.1) 4 q.2) (Icc a b ×ˢ Icc 0 X) :=
    ((hF.cont 4 (by norm_num)).mono sU).sub (hB.cont 4 (by norm_num))
  have uTc : ContinuousOn (fun q : ℝ × ℝ => θT q.1 4 q.2 - thT q.1 4 q.2) (Icc a b ×ˢ Icc 0 X) :=
    ((hF.contT 4 le_rfl).mono sU).sub (hB.contT 4 le_rfl)
  obtain ⟨z0, z1, z2⟩ := cz_joint (B := Icc 0 X) hB.lc hB.lpos
  have ju : ∀ τ ∈ Icc a b, Jet 5 X (uOf (θ τ) (th τ)) := fun τ hτ => Jet.sub' (hF.jet τ hτ) (hB.jet τ hτ) (by norm_num) le_rfl
  have l1 : ContinuousOn (fun q : ℝ × ℝ => l q.1) (Icc a b ×ˢ Icc 0 X) := hB.lc.comp continuousOn_fst fun q hq => hq.1
  have l2 : ContinuousOn (fun q : ℝ × ℝ => lT q.1) (Icc a b ×ˢ Icc 0 X) := hB.lTc.comp continuousOn_fst fun q hq => hq.1
  have l0 : ∀ q ∈ Icc a b ×ˢ Icc 0 X, l q.1 ≠ 0 := fun q hq => (hB.lpos _ hq.1).ne'
  have s4 : ContinuousOn (fun q : ℝ × ℝ => sg q.2 ^ 4) (Icc a b ×ˢ Icc 0 X) := ((sg_cont.comp continuous_snd).pow 4).continuousOn
  have zτ : ContinuousOn (fun q : ℝ × ℝ => sg q.2 ^ 4 * (8 * cz (l q.1) q.2 ^ 7 * (-(q.2 * lT q.1 / l q.1) * cz1 (l q.1) q.2))) (Icc a b ×ˢ Icc 0 X) :=
    s4.mul ((continuousOn_const.mul (z0.pow 7)).mul (((continuousOn_snd.mul l2).div l1 l0).neg.mul z1))
  obtain ⟨ce1, ce2⟩ := cut_energy (a := a) (b := b) X0 (w := wA r) (Z := fun τ x => sg x ^ 4 * cz (l τ) x ^ 8)
    (Zτ := fun τ x => sg x ^ 4 * (8 * cz (l τ) x ^ 7 * (-(x * lT τ / l τ) * cz1 (l τ) x))) (u := fun τ => uOf (θ τ) (th τ) 4)
    (uτ := fun τ x => θT τ 4 x - thT τ 4 x) wc (s4.mul (z0.pow 8)) zτ uc uTc
    (fun τ hτ x _ => (((cz_time (hB.ld τ hτ) (hB.lpos τ (Ioo_subset_Icc_self hτ)).ne' x).pow 8).const_mul (sg x ^ 4)).congr_deriv (by push_cast; ring))
    (fun τ hτ x hx => (hF.der 4 le_rfl τ hτ x).sub (hB.der 4 le_rfl τ hτ x hx))
  have wj : ContinuousOn (fun q : ℝ × ℝ => wA r q.2) (Icc a b ×ˢ Icc 0 X) := wc.comp continuousOn_snd fun q hq => hq.2
  have e0 : ∀ τ ∈ Icc a b, E4 r (l τ) (uOf (θ τ) (th τ)) = ∫ x in (0 : ℝ)..X, wA r x * (sg x ^ 4 * cz (l τ) x ^ 8) * uOf (θ τ) (th τ) 4 x ^ 2 :=
    fun τ hτ => by
    have hl := hB.lpos τ hτ
    refine (int_ext (by positivity) (hB.lX τ hτ) (slice (F := fun τ x => wA r x * (sg x ^ 4 * cz (l τ) x ^ 8) * uOf (θ τ) (th τ) 4 x ^ 2)
      ((wj.mul (s4.mul (z0.pow 8))).mul (uc.pow 2)) hτ) fun x hx => by simp [cz_zero hl hx.1]).symm
  refine ⟨ce1.congr e0, fun τ => ∫ x in (0 : ℝ)..X, (wA r x * (sg x ^ 4 * (8 * cz (l τ) x ^ 7 * (-(x * lT τ / l τ) * cz1 (l τ) x))) * uOf (θ τ) (th τ) 4 x ^ 2
      + 2 * (wA r x * (sg x ^ 4 * cz (l τ) x ^ 8) * uOf (θ τ) (th τ) 4 x * (θT τ 4 x - thT τ 4 x))), fun τ hτ => ⟨?_, ?_⟩⟩
  · refine (ce2 τ hτ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs using e0 s (Ioo_subset_Icc_self hs)
  · intro C D α Cc Φ t p κm ks tR M dM hP hD K0 hn hA h0 h4
    have hτ' := Ioo_subset_Icc_self hτ
    have hl := hB.lpos τ hτ'
    have hX := hB.lX τ hτ'
    have hs : Icc 0 (19 / 10 * l τ) ⊆ Icc 0 X := Icc_subset_Icc_right hX
    have Y0 : 0 ≤ 19 / 10 * l τ := by positivity
    have hz := cz_cut hl (wc.mono hs) (fun x _ => wp x) hW.anti
    have hbj := hB.jet τ hτ'
    have hb5 : Jet 5 (19 / 10 * l τ) (th τ) := ⟨fun j hj x hx => hbj.der j hj x (hs hx), hbj.top.mono hs⟩
    have hbT : Jet 4 (19 / 10 * l τ) (thT τ) := ⟨fun j hj x hx => (hB.jetT τ hτ').der j hj x (hs hx), (hB.jetT τ hτ').top.mono hs⟩
    have ju' := Jet.sub' (X := 19 / 10 * l τ) (hF.jet τ hτ') hbj (by norm_num) hX
    have jk := hbj.kOf hX (n := 3) (by norm_num)
    have hΛ := lam_data hW hl hX ((ju τ hτ').two (by norm_num)) h0.lam
    obtain ⟨F1, F2⟩ := full_sizes hP hn hz (hW.log _) (ju'.two (by norm_num)) (by simp [uOf, hF.par0 τ hτ', hB.par0 τ hτ']) h0.zone
      (zone_data hl hX (hB.Xl τ hτ') (hF.jet τ hτ') hbj (hF.refl τ hτ') (hB.refl τ hτ') h0.far (hW.pos _)) hΛ
    have hg := gf_le (z := cz (l τ)) Y0 (wc.mono hs) (fun x _ => (wp x).le) hz.zc hz.z0 hz.zle (jk.cont (j := 0) (by norm_num))
      (ju'.cont (j := 0) (by norm_num)) h0.zone.gk
    have hM : BM (19 / 10 * l τ) (th τ 6) := by
      obtain ⟨M, hM⟩ := hB.bdd6 τ hτ'
      exact ⟨(hB.meas6 τ hτ').mono_measure (Measure.restrict_mono hs le_rfl), M, fun x hx => hM x (hs hx)⟩
    have key := level4_at hD hA hW (N := wl2 (wA r) 0 (19 / 10 * l τ) (vOf (l τ) (uOf (θ τ) (th τ)) 0))
      (B := wl2 (wA r) 0 (19 / 10 * l τ) (vOf (l τ) (uOf (θ τ) (th τ)) 2)) hl (hF.jet τ hτ') (hF.jetT τ hτ') (hF.eqT τ hτ') hb5
      (fun x hx => hB.jet6 τ hτ' x ⟨hx.1, hx.2.trans_le hX⟩) hM hbT (hF.par2 τ hτ') (hF.par4 τ hτ') (hB.par2 τ hτ') (hB.par4 τ hτ')
      (hF.parT2 τ hτ') (hB.parT2 τ hτ') (hc τ hτ') h4 (wl2_nonneg _ _ _ _)
      (by rw [abs_mul, abs_of_nonneg K0, mul_assoc]; exact mul_le_mul_of_nonneg_left hg K0) F1 F2
    have hf : ContinuousOn (fun x => wA r x * (sg x ^ 4 * (8 * cz (l τ) x ^ 7 * (-(x * lT τ / l τ) * cz1 (l τ) x))) * uOf (θ τ) (th τ) 4 x ^ 2) (Icc 0 X) :=
      slice (F := fun τ x => wA r x * (sg x ^ 4 * (8 * cz (l τ) x ^ 7 * (-(x * lT τ / l τ) * cz1 (l τ) x))) * uOf (θ τ) (th τ) 4 x ^ 2)
        ((wj.mul zτ).mul (uc.pow 2)) hτ'
    have hg : ContinuousOn (fun x => wA r x * (sg x ^ 4 * cz (l τ) x ^ 8) * uOf (θ τ) (th τ) 4 x * (θT τ 4 x - thT τ 4 x)) (Icc 0 X) :=
      slice (F := fun τ x => wA r x * (sg x ^ 4 * cz (l τ) x ^ 8) * uOf (θ τ) (th τ) 4 x * (θT τ 4 x - thT τ 4 x))
        (((wj.mul (s4.mul (z0.pow 8))).mul uc).mul uTc) hτ'
    show (∫ x in (0 : ℝ)..X, _) ≤ _
    rw [intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc X0) ((hg.intervalIntegrable_of_Icc X0).const_mul 2),
      intervalIntegral.integral_const_mul, int_ext Y0 hX hf fun x hx => by simp [cz_zero hl hx.1],
      int_ext Y0 hX hg fun x hx => by simp [cz_zero hl hx.1]]
    unfold EN
    have e : (∫ x in (0 : ℝ)..(19 / 10 * l τ), om r (l τ) x * uOf (θ τ) (th τ) 4 x * uOf (θT τ) (thT τ) 4 x) =
        ∫ x in (0 : ℝ)..(19 / 10 * l τ), wA r x * (sg x ^ 4 * cz (l τ) x ^ 8) * uOf (θ τ) (th τ) 4 x * (θT τ 4 x - thT τ 4 x) := rfl
    rw [e] at key
    linarith

end

/-- info: 'CWFlow.Hairclip.P2.slab_level4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_level4

end CWFlow.Hairclip.P2
