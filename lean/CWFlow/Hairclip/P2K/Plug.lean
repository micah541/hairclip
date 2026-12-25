import CWFlow.Hairclip.P2K.Main

/-!
# P2K: the coercivity theorem in the form in which the slab theorem of `P2/` uses it

* `ric_of_cert`: `CoerCert` gives, at every time of the slabs `2, …, 180`, a `P2.RicCert` (field `ric` of `P2.At0`), with a reserve `≥ 1/20`.
* `rW_anti`, `wA_anti`: with `logWgt`, `rW_pos` these are the fields of `P2.WgtOK rW phW ph1W`.
* `int_cut`: an integrand that vanishes on `(X, Xf]` may be integrated over `[0, Xf]` or `[0, X]`.
* `coer_zeta_fixed`: `coer_zeta` with all integrals over a fixed interval `[0, Xf] ⊇ [0, X]`, for a cut-off that vanishes beyond `X`.
-/

open Set Matrix Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2K

open CWFlow.Hairclip.P2 (Jet)

/-! ### The weight decreases -/

theorem Hw_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 16) : 0 ≤ Hw x := by
  unfold Hw hg
  simp only [max_def]
  split_ifs <;> linarith

theorem phW_nonpos {x : ℝ} (h0 : 0 ≤ x) : phW x ≤ 0 := by
  have := Hw_nonneg (le_min h0 (by norm_num : (0 : ℝ) ≤ 16)) (min_le_right x 16)
  have h : 0 < max x 16 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold phW
  exact neg_nonpos.2 (by positivity)

theorem rW_anti : AntitoneOn rW (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun x _ => (rW_der x).continuousAt.continuousWithinAt)
    (fun x _ => (rW_der x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(rW_der x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [phW_nonpos hx.le]) (rW_pos x).le

theorem wA_anti : AntitoneOn (P2.wA rW) (Ici 0) := fun _ hx _ hy h =>
  pow_le_pow_left₀ (rW_pos _).le (rW_anti hx hy h) 2

/-! ### The certificate at one time -/

theorem thW_ge (x : ℝ) : 1 / 20 ≤ thW x := by unfold thW; split_ifs <;> norm_num

theorem ric_of_cert {k : ℕ → ℝ → ℕ → ℝ → ℝ} {c X : ℕ → ℝ → ℝ} (hC : CoerCert k c X) {i : ℕ} (h2 : 2 ≤ i) (h180 : i ≤ 180)
    {s : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) :
    35 < X i s ∧ ∃ M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ, P2.RicCert (X i s) rW phW ph1W (k i s) (c i s) (3 / 50) 8 thW M dM := by
  obtain ⟨p, hp, hi, ha, hb⟩ := pieces_cover h2 h180 hs hs'
  obtain ⟨c1, c2⟩ := hC p hp s ha hb
  obtain ⟨o1, o2⟩ := piece_ok hp
  rw [hi] at c1 c2
  exact ⟨c2.hX, _, _, ricCert o1 o2 c1 c2⟩

/-! ### A longer interval of integration -/

theorem int_cut {X Xf : ℝ} (h0 : 0 ≤ X) (hX : X ≤ Xf) {f : ℝ → ℝ} (hz : ∀ x, X < x → x ≤ Xf → f x = 0) :
    ∫ x in (0 : ℝ)..Xf, f x = ∫ x in (0 : ℝ)..X, f x := by
  rw [integral_of_le h0, integral_of_le (h0.trans hX)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hX) fun x hx => ?_
  exact hz x (not_le.1 fun h => hx.2 ⟨hx.1.1, h⟩) hx.1.2

/-- `coer_zeta` over a fixed interval. -/
theorem coer_zeta_fixed {k : ℕ → ℝ → ℕ → ℝ → ℝ} {c X : ℕ → ℝ → ℝ} (hC : CoerCert k c X) {i : ℕ} (h2 : 2 ≤ i) (h180 : i ≤ 180)
    {s Xf : ℝ} (hs : -1 ≤ s) (hs' : s ≤ 1) (hXf : X i s ≤ Xf) (hk : Jet 3 Xf (k i s)) {z z1 z2 : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hz : ∀ x ∈ Icc 0 Xf, HasDerivAt z (z1 x) x) (hz1 : ∀ x ∈ Icc 0 Xf, HasDerivAt z1 (z2 x) x) (hz2 : ContinuousOn z2 (Icc 0 Xf))
    (zX : ∀ x, X i s ≤ x → z x = 0) (z1X : ∀ x, X i s ≤ x → z1 x = 0) (z2X : ∀ x, X i s ≤ x → z2 x = 0)
    (hu : Jet 2 Xf u) (u0 : u 0 0 = 0) :
    (∫ x in (0 : ℝ)..Xf, P2.Fint (P2.wA rW) (P2.wA1 rW phW) (P2.wA2 rW phW ph1W) (k i s) (c i s) (P2.zjet z z1 z2 u)
        (P2.Vf (k i s) (P2.zjet z z1 z2 u)) x)
      + 1 / 20 * (∫ x in (0 : ℝ)..Xf, P2.wA rW x * P2.zjet z z1 z2 u 2 x ^ 2)
      + 3 / 50 * (∫ x in (0 : ℝ)..Xf, P2.wA rW x * P2.zjet z z1 z2 u 0 x ^ 2)
      ≤ 8 * P2.gf (P2.wA rW) (k i s) (P2.zjet z z1 z2 u) Xf ^ 2 := by
  have X0 : 0 ≤ X i s := by linarith [(ric_of_cert hC h2 h180 hs hs').1]
  have sub : Icc 0 (X i s) ⊆ Icc 0 Xf := Icc_subset_Icc_right hXf
  have mono : ∀ {n : ℕ} {f : ℕ → ℝ → ℝ}, Jet n Xf f → Jet n (X i s) f := fun h => ⟨fun j hj x hx => h.der j hj x (sub hx), h.top.mono sub⟩
  have v0 : ∀ x, X i s < x → P2.zjet z z1 z2 u 0 x = 0 := fun x hx => by simp [P2.zjet, zX x hx.le]
  have v1 : ∀ x, X i s < x → P2.zjet z z1 z2 u 1 x = 0 := fun x hx => by simp [P2.zjet, zX x hx.le, z1X x hx.le]
  have v2 : ∀ x, X i s < x → P2.zjet z z1 z2 u 2 x = 0 := fun x hx => by simp [P2.zjet, zX x hx.le, z1X x hx.le, z2X x hx.le]
  unfold P2.gf
  rw [int_cut X0 hXf fun x hx _ => by simp [P2.Fint, v0 x hx, v1 x hx, v2 x hx], int_cut X0 hXf fun x hx _ => by simp [v2 x hx],
    int_cut X0 hXf fun x hx _ => by simp [v0 x hx], int_cut X0 hXf fun x hx _ => by simp [v0 x hx]]
  exact coer_zeta hC h2 h180 hs hs' (mono hk) (fun x hx => hz x (sub hx)) (fun x hx => hz1 x (sub hx)) (hz2.mono sub)
    (zX _ le_rfl) (z1X _ le_rfl) (mono hu) u0

/-- info: 'CWFlow.Hairclip.P2K.coer_zeta_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coer_zeta_fixed

/-- info: 'CWFlow.Hairclip.P2K.ric_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ric_of_cert

end CWFlow.Hairclip.P2K
