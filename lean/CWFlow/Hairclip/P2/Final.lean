import CWFlow.Hairclip.P2.Assemble

/-!
# P2: the a priori step on a run that stops at any time `s` (unit P2L1)

The scale–clock system (`clock_slabs`) needs bounds for solutions that exist only up to `s`, inside some slab.  `run_bounds`: `p2_bounds` on the grid
cut at `s`.  `run_log`: `|ln(λ/λ̃)| ≤ η`.  `run_clock`: the flow time used so far is `≤ e^{4η} Σ ∫ λ̃⁴`.  The flow is abstract (`FlowSlab`), so the
orientation (`θ` or `-θ`) does not matter here.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

theorem BaseSlab.mono {a b b' X : ℝ} {th thT : ℝ → ℕ → ℝ → ℝ} {l lT c lam lamT the theT : ℝ → ℝ} (h : BaseSlab a b X th thT l lT c lam lamT the theT)
    (hb : b' ≤ b) : BaseSlab a b' X th thT l lT c lam lamT the theT := by
  have s1 : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb
  have s2 : Ioo a b' ⊆ Ioo a b := Ioo_subset_Ioo_right hb
  exact
    { jet := fun τ hτ => h.jet τ (s1 hτ)
      jet6 := fun τ hτ => h.jet6 τ (s1 hτ)
      meas6 := fun τ hτ => h.meas6 τ (s1 hτ)
      bdd6 := fun τ hτ => h.bdd6 τ (s1 hτ)
      jetT := fun τ hτ => h.jetT τ (s1 hτ)
      cont := fun j hj => (h.cont j hj).mono (prod_mono s1 le_rfl)
      contT := fun j hj => (h.contT j hj).mono (prod_mono s1 le_rfl)
      der := fun j hj τ hτ => h.der j hj τ (s2 hτ)
      lc := h.lc.mono s1
      lTc := h.lTc.mono s1
      ld := fun τ hτ => h.ld τ (s2 hτ)
      cc := h.cc.mono s1
      lamc := h.lamc.mono s1
      lamd := fun τ hτ => h.lamd τ (s2 hτ)
      thec := h.thec.mono s1
      thed := fun τ hτ => h.thed τ (s2 hτ)
      par0 := fun τ hτ => h.par0 τ (s1 hτ)
      par2 := fun τ hτ => h.par2 τ (s1 hτ)
      par4 := fun τ hτ => h.par4 τ (s1 hτ)
      parT0 := fun τ hτ => h.parT0 τ (s1 hτ)
      parT2 := fun τ hτ => h.parT2 τ (s1 hτ)
      lpos := fun τ hτ => h.lpos τ (s1 hτ)
      lampos := fun τ hτ => h.lampos τ (s1 hτ)
      lX := fun τ hτ => h.lX τ (s1 hτ)
      Xl := fun τ hτ => h.Xl τ (s1 hτ)
      refl := fun τ hτ => h.refl τ (s1 hτ) }

theorem SlabCert.mono {C : C0} {D : C4} {J : Maj} {A0 A4 W de α β Φ Cc Φ4 K' : ℝ} {r ph ph1 : ℝ → ℝ} {a b b' : ℝ} {th thT : ℝ → ℕ → ℝ → ℝ}
    {l lT c : ℝ → ℝ} (h : SlabCert C D J A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 a b th thT l lT c) (hb : b' ≤ b) :
    SlabCert C D J A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 a b' th thT l lT c :=
  { h with time := fun τ hτ => h.time τ ⟨hτ.1, hτ.2.trans hb⟩ }

theorem grid_le {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ht j (by omega))

section
variable {n : ℕ} {t : ℕ → ℝ} {A0 A4 W de α β Φ Cc Φ4 K' E Y0 Z0 : ℝ} {r ph ph1 : ℝ → ℝ} {X : ℕ → ℝ} {th thT : ℕ → ℝ → ℕ → ℝ → ℝ}
  {l lT c lam lamT the theT : ℕ → ℝ → ℝ} {C : ℕ → C0} {D : ℕ → C4} {J : ℕ → Maj} {D0 D4 : ℕ → ℝ}

/-- **All bounds up to the time `s`** (the flow is only needed up to `s`). -/
theorem run_bounds (hα : 0 < α) (hβ : 0 < β) (hCc : 0 ≤ Cc) (hΦ : 0 ≤ Φ) (hΦ4 : 0 ≤ Φ4) (K0 : 0 ≤ K')
    (ht : ∀ i < n, t i ≤ t (i + 1)) (hW : WgtOK r ph ph1)
    (hB : ∀ i < n, BaseSlab (t i) (t (i + 1)) (X i) (th i) (thT i) (l i) (lT i) (c i) (lam i) (lamT i) (the i) (theT i))
    (hS : ∀ i < n, SlabCert (C i) (D i) (J i) A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 (t i) (t (i + 1)) (th i) (thT i) (l i) (lT i) (c i))
    (hd0 : ∀ i, 0 ≤ D0 i) (hd4 : ∀ i, 0 ≤ D4 i)
    (hJ : ∀ i, i + 1 < n → ∃ ε d0 d4 K0j K4j Kej, JointCert r (th i (t (i + 1))) (th (i + 1) (t (i + 1))) (l i (t (i + 1))) (l (i + 1) (t (i + 1)))
      W ε A0 A4 E d0 d4 K0j K4j Kej (D0 i) (D4 i))
    (hX1 : ∀ i, i + 1 < n → 19 / 10 * max (l i (t (i + 1))) (l (i + 1) (t (i + 1))) ≤ X i ∧
      19 / 10 * max (l i (t (i + 1))) (l (i + 1) (t (i + 1))) ≤ X (i + 1))
    (hE : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), |E - the i τ| ≤ de) (A0p : 0 < A0) (A4p : 0 < A4)
    {s : ℝ} {θ : ℝ → ℕ → ℝ → ℝ} {θT : ℕ → ℝ → ℕ → ℝ → ℝ} {cf : ℕ → ℝ → ℝ} {lf : ℝ → ℝ}
    (hF : ∀ i < n, t i ≤ s → FlowSlab (t i) (min (t (i + 1)) s) θ (θT i) (cf i) lf E)
    (hc : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s → cf i τ = c i τ + K' * gOf r (l i τ) (kOf (th i τ)) (uOf (θ τ) (th i τ)))
    (hl0 : |lf (t 0) - l 0 (t 0)| ≤ W * l 0 (t 0))
    (hY0 : EN r 0 (l 0 (t 0)) (uOf (θ (t 0)) (th 0 (t 0))) + (∑ j ∈ Finset.range n, (2 * A0 * D0 j + D0 j ^ 2)) + 2 * Φ / α ≤ Y0) (nY : Y0 < A0 ^ 2)
    (hZ0 : E4 r (l 0 (t 0)) (uOf (θ (t 0)) (th 0 (t 0))) + (∑ j ∈ Finset.range n, (2 * A4 * D4 j + D4 j ^ 2)) + Cc * (Y0 / β)
      + (Cc * Y0 + 2 * Φ4) / α ≤ Z0) (nZ : Z0 < A4 ^ 2) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s →
      EN r 0 (l i τ) (uOf (θ τ) (th i τ)) ≤ Y0 ∧ E4 r (l i τ) (uOf (θ τ) (th i τ)) ≤ Z0 ∧ |lf τ - l i τ| < W / 2 * l i τ ∧
      (∀ x ∈ Icc 0 (19 / 10 * l i τ), |uOf (θ τ) (th i τ) 1 x| ≤ (C i).m) ∧ Mid r (l i τ) (uOf (θ τ) (th i τ)) (J i).A1 (J i).A2 (J i).A3 := by
  intro i hi τ hτ hs
  have hts : ∀ j ≤ i, t j ≤ s := fun j hj => ((grid_le ht hj hi.le).trans hτ.1).trans hs
  set t' : ℕ → ℝ := fun j => min (t j) s with ht'
  have e1 : ∀ j ≤ i, t' j = t j := fun j hj => min_eq_left (hts j hj)
  have e0 := e1 0 (Nat.zero_le i)
  have le1 : ∀ j, t' (j + 1) ≤ t (j + 1) := fun j => min_le_left _ _
  have sumle : ∀ {A : ℝ} {d : ℕ → ℝ}, 0 ≤ A → (∀ j, 0 ≤ d j) →
      ∑ j ∈ Finset.range (i + 1), (2 * A * d j + d j ^ 2) ≤ ∑ j ∈ Finset.range n, (2 * A * d j + d j ^ 2) := fun hA hd =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => by have := hd j; positivity
  have s0 := sumle A0p.le hd0
  have s4 := sumle A4p.le hd4
  choose! ε d0 d4 K0j K4j Kej hJ' using hJ
  have key := p2_bounds (n := i + 1) (t := t') (E := E) (Y0 := Y0) hα hβ hCc hΦ hΦ4 K0
    (fun j hj => by rw [e1 j (by omega)]; exact le_min (ht j (by omega)) (hts j (by omega))) hW (X := X) (th := th) (thT := thT) (l := l) (lT := lT) (c := c)
    (lam := lam) (lamT := lamT) (the := the) (theT := theT)
    (fun j hj => by rw [e1 j (by omega)]; exact (hB j (by omega)).mono (le1 j)) (C := C) (D := D) (J := J)
    (fun j hj => by rw [e1 j (by omega)]; exact (hS j (by omega)).mono (le1 j)) (ε := ε) (d0 := d0) (d4 := d4) (K0j := K0j) (K4j := K4j) (Kej := Kej)
    (D0 := D0) (D4 := D4) hd0 hd4 (fun j hj => by rw [e1 (j + 1) (by omega)]; exact hJ' j (by omega))
    (fun j hj => by rw [e1 (j + 1) (by omega)]; exact hX1 j (by omega)) (θ := θ) (θT := θT) (cf := cf) (lf := lf)
    (fun j hj => by rw [e1 j (by omega)]; exact hF j (by omega) (hts j (by omega)))
    (fun j hj σ hσ => by rw [e1 j (by omega)] at hσ; exact hc j (by omega) σ ⟨hσ.1, hσ.2.trans (le1 j)⟩ (hσ.2.trans (min_le_right _ _)))
    (fun j hj σ hσ => by rw [e1 j (by omega)] at hσ; exact hE j (by omega) σ ⟨hσ.1, hσ.2.trans (le1 j)⟩)
    (by rw [e0]; exact hl0) A0p A4p (by rw [e0]; linarith) nY (by rw [e0]; linarith)
  obtain ⟨k1, k2, k3, k4, k5⟩ := key i (Nat.lt_succ_self i) τ (by rw [e1 i le_rfl]; exact ⟨hτ.1, le_min hτ.2 hs⟩)
  rw [e0] at k2
  exact ⟨k1, by linarith, k3, k4, k5⟩

/-- **The scale**: `|ln(λ/λ̃)| ≤ η`. `Mg` bounds the feedback plus the scale residual. -/
theorem run_log (hW : WgtOK r ph ph1) (K0 : 0 ≤ K') (ht : ∀ i < n, t i ≤ t (i + 1))
    (hB : ∀ i < n, BaseSlab (t i) (t (i + 1)) (X i) (th i) (thT i) (l i) (lT i) (c i) (lam i) (lamT i) (the i) (theT i))
    (hS : ∀ i < n, SlabCert (C i) (D i) (J i) A0 A4 W de α β Φ Cc Φ4 K' r ph ph1 (t i) (t (i + 1)) (th i) (thT i) (l i) (lT i) (c i))
    (A0p : 0 < A0) {s : ℝ} {θ : ℝ → ℕ → ℝ → ℝ} {θT : ℕ → ℝ → ℕ → ℝ → ℝ} {cf : ℕ → ℝ → ℝ} {lf : ℝ → ℝ}
    (hF : ∀ i < n, t i ≤ s → FlowSlab (t i) (min (t (i + 1)) s) θ (θT i) (cf i) lf E)
    (hc : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s → cf i τ = c i τ + K' * gOf r (l i τ) (kOf (th i τ)) (uOf (θ τ) (th i τ)))
    (hN : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s → EN r 0 (l i τ) (uOf (θ τ) (th i τ)) ≤ A0 ^ 2)
    {lamf : ℝ → ℝ} (cl : ContinuousOn lamf (Icc (t 0) s)) (pos : ∀ τ ∈ Icc (t 0) s, 0 < lamf τ)
    (dl : ∀ i < n, ∀ τ ∈ Ioo (t i) (t (i + 1)), τ < s → HasDerivAt lamf (-lamf τ * cf i τ) τ)
    {ep Mg δ η0 η : ℝ} (rate : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), |c i τ + lamT i τ / lam i τ| ≤ ep) (fb : ∀ i < n, K' * (C i).gk * A0 + ep ≤ Mg)
    (Mg0 : 0 ≤ Mg) (δ0 : 0 ≤ δ) (lj : ∀ i, i + 1 < n → |log (lam (i + 1) (t (i + 1))) - log (lam i (t (i + 1)))| ≤ δ)
    (h0 : |log (lamf (t 0)) - log (lam 0 (t 0))| ≤ η0) (hη : η0 + Mg * (t n - t 0) + n * δ ≤ η) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s → |log (lamf τ / lam i τ)| ≤ η := by
  intro i hi τ hτ hs
  have hts : ∀ j ≤ i, t j ≤ s := fun j hj => ((grid_le ht hj hi.le).trans hτ.1).trans hs
  have h00 : ∀ j ≤ n, t 0 ≤ t j := fun j hj => grid_le ht (Nat.zero_le j) hj
  set t' : ℕ → ℝ := fun j => min (t j) s with ht'
  have e1 : ∀ j ≤ i, t' j = t j := fun j hj => min_eq_left (hts j hj)
  have le1 : ∀ j, t' (j + 1) ≤ t (j + 1) := fun j => min_le_left _ _
  have le2 : ∀ j, t' (j + 1) ≤ s := fun j => min_le_right _ _
  have sub : ∀ j ≤ i, Icc (t' j) (t' (j + 1)) ⊆ Icc (t j) (t (j + 1)) := fun j hj σ hσ => by rw [e1 j hj] at hσ; exact ⟨hσ.1, hσ.2.trans (le1 j)⟩
  have sub0 : ∀ j ≤ i, Icc (t' j) (t' (j + 1)) ⊆ Icc (t 0) s := fun j hj σ hσ => by
    rw [e1 j hj] at hσ; exact ⟨(h00 j (by omega)).trans hσ.1, hσ.2.trans (le2 j)⟩
  have wcX : ∀ Y, ContinuousOn (wA r) (Icc 0 Y) := fun Y => (hW.log Y).wgt.cont
  have key := slab_drift (n := i + 1) (t := t') (M := Mg) (δ := δ) (g := fun j σ => log (lamf σ) - log (lam j σ))
    (g' := fun j σ => -lamf σ * cf j σ / lamf σ - lamT j σ / lam j σ)
    (fun j hj => by rw [e1 j (by omega)]; exact le_min (ht j (by omega)) (hts j (by omega)))
    (fun j hj => ((cl.mono (sub0 j (by omega))).log fun σ hσ => (pos σ (sub0 j (by omega) hσ)).ne').sub
      (((hB j (by omega)).lamc.mono (sub j (by omega))).log fun σ hσ => ((hB j (by omega)).lampos σ (sub j (by omega) hσ)).ne'))
    (fun j hj σ hσ => by
      have h1 := sub0 j (by omega) (Ioo_subset_Icc_self hσ)
      have h2 := sub j (by omega) (Ioo_subset_Icc_self hσ)
      have h3 : σ ∈ Ioo (t j) (t (j + 1)) := by rw [e1 j (by omega)] at hσ; exact ⟨hσ.1, hσ.2.trans_le (le1 j)⟩
      exact ((dl j (by omega) σ h3 (hσ.2.trans_le (le2 j))).log (pos σ h1).ne').sub (((hB j (by omega)).lamd σ h3).log ((hB j (by omega)).lampos σ h2).ne'))
    (fun j hj σ hσ => by
      have jn : j < n := by omega
      have h1 := sub0 j (by omega) (Ioo_subset_Icc_self hσ)
      have h2 := sub j (by omega) (Ioo_subset_Icc_self hσ)
      have h2s : σ ≤ s := h1.2
      have B := hB j jn
      have F := hF j jn (hts j (by omega))
      have hσ' : σ ∈ Icc (t j) (min (t (j + 1)) s) := by have := Ioo_subset_Icc_self hσ; rwa [e1 j (by omega)] at this
      have lp := B.lpos σ h2
      have Y0 : 0 ≤ 19 / 10 * l j σ := by positivity
      have zc : Continuous (cz (l j σ)) := continuous_iff_continuousAt.2 fun x => (cz_der _ x).continuousAt
      have b := (B.jet σ h2)
      have sX : Icc 0 (19 / 10 * l j σ) ⊆ Icc 0 (X j) := Icc_subset_Icc_right (B.lX σ h2)
      obtain ⟨ks, U, tt, p, -, hc0, -⟩ := (hS j jn).time σ h2
      have g := gf_le (z := cz (l j σ)) Y0 (wcX _) (fun x _ => sq_nonneg _) zc.continuousOn (fun x _ => cz_nonneg _ x) (fun x _ => cz_le_one _ x)
        (k := kOf (th j σ)) (u := uOf (θ σ) (th j σ)) ((b.cont (j := 1) (by norm_num)).mono sX)
        (((F.jet σ hσ').cont (j := 0) (by norm_num)).continuousOn.sub ((b.cont (j := 0) (by norm_num)).mono sX)) hc0.zone.gk
      have hn0 : wl2 (wA r) 0 (19 / 10 * l j σ) (fun x => cz (l j σ) x * uOf (θ σ) (th j σ) 0 x) ≤ A0 :=
        (abs_le_of_sq_le_sq' (hN j jn σ h2 h2s) A0p.le).2
      have gk0 := (hS j jn).hC.gk
      have g2 : |K' * gOf r (l j σ) (kOf (th j σ)) (uOf (θ σ) (th j σ))| ≤ K' * (C j).gk * A0 := by
        rw [abs_mul, abs_of_nonneg K0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left hn0 gk0)) K0
      have e : -lamf σ * cf j σ / lamf σ - lamT j σ / lam j σ =
          -(c j σ + lamT j σ / lam j σ) + -(K' * gOf r (l j σ) (kOf (th j σ)) (uOf (θ σ) (th j σ))) := by
        rw [hc j jn σ h2 h2s]; field_simp [(pos σ h1).ne']; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg]
      linarith [rate j jn σ h2, fb j jn])
    (fun j hj => by
      rw [e1 (j + 1) (by omega)]
      have := lj j (by omega)
      rw [abs_sub_comm] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; ring)
    i (Nat.lt_succ_self i) τ (by rw [e1 i le_rfl]; exact ⟨hτ.1, le_min hτ.2 hs⟩)
  simp only [e1 0 (Nat.zero_le i)] at key
  have m0 : τ ∈ Icc (t 0) s := ⟨(h00 i hi.le).trans hτ.1, hs⟩
  rw [log_div (pos τ m0).ne' ((hB i hi).lampos τ hτ).ne']
  have a1 : Mg * (τ - t 0) ≤ Mg * (t n - t 0) := mul_le_mul_of_nonneg_left (by linarith [hτ.2, grid_le ht (show i + 1 ≤ n by omega) le_rfl]) Mg0
  have a2 : (i : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) δ0
  have a3 := abs_sub_abs_le_abs_sub (log (lamf τ) - log (lam i τ)) (log (lamf (t 0)) - log (lam 0 (t 0)))
  linarith

/-- **The clock**: flow time used up to `τ`. -/
theorem run_clock (ht : ∀ i < n, t i ≤ t (i + 1)) {lam : ℕ → ℝ → ℝ} (lc : ∀ i < n, ContinuousOn (lam i) (Icc (t i) (t (i + 1))))
    (lp : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), 0 < lam i τ) {s η : ℝ} {tc lamf : ℝ → ℝ} (ct : ContinuousOn tc (Icc (t 0) s))
    (cl : ContinuousOn lamf (Icc (t 0) s)) (pos : ∀ τ ∈ Icc (t 0) s, 0 < lamf τ)
    (dt : ∀ i < n, ∀ τ ∈ Ioo (t i) (t (i + 1)), τ < s → HasDerivAt tc (lamf τ ^ 4) τ)
    (hl : ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s → |log (lamf τ / lam i τ)| ≤ η) :
    ∀ i < n, ∀ τ ∈ Icc (t i) (t (i + 1)), τ ≤ s →
      tc τ ≤ tc (t 0) + exp (4 * η) * ∑ j ∈ Finset.range n, ∫ x in t j..t (j + 1), lam j x ^ 4 := by
  have Q0 : ∀ j < n, 0 ≤ ∫ x in t j..t (j + 1), lam j x ^ 4 := fun j hj =>
    intervalIntegral.integral_nonneg (ht j hj) fun x hx => pow_nonneg (lp j hj x hx).le 4
  have one : ∀ j < n, ∀ σ ∈ Icc (t j) (t (j + 1)), σ ≤ s → tc σ ≤ tc (t j) + exp (4 * η) * ∫ x in t j..t (j + 1), lam j x ^ 4 := by
    intro j hj σ hσ hs
    have h0 : t 0 ≤ t j := grid_le ht (Nat.zero_le j) hj.le
    have s1 : Icc (t j) σ ⊆ Icc (t 0) s := Icc_subset_Icc h0 hs
    have s2 : Icc (t j) σ ⊆ Icc (t j) (t (j + 1)) := Icc_subset_Icc_right hσ.2
    have i1 : IntervalIntegrable (fun x => lamf x ^ 4) volume (t j) σ := ((cl.mono s1).pow 4).intervalIntegrable_of_Icc hσ.1
    have i2 : IntervalIntegrable (fun x => lam j x ^ 4) volume (t j) (t (j + 1)) := ((lc j hj).pow 4).intervalIntegrable_of_Icc (ht j hj)
    have i3 : IntervalIntegrable (fun x => exp (4 * η) * lam j x ^ 4) volume (t j) σ := ((((lc j hj).mono s2).pow 4).const_mul _).intervalIntegrable_of_Icc hσ.1
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ.1 (ct.mono s1) (fun x hx => dt j hj x ⟨hx.1, hx.2.trans_le hσ.2⟩ (hx.2.trans_le hs)) i1
    have a : ∫ x in t j..σ, lamf x ^ 4 ≤ ∫ x in t j..σ, exp (4 * η) * lam j x ^ 4 := by
      refine intervalIntegral.integral_mono_on hσ.1 i1 i3 fun x hx => ?_
      have p1 := pos x (s1 hx)
      have p2 := lp j hj x (s2 hx)
      have h1 := (abs_le.1 (hl j hj x (s2 hx) (hx.2.trans hs))).2
      have h2 : lamf x ≤ exp η * lam j x := by
        rw [← div_le_iff₀ p2]; exact (Real.log_le_iff_le_exp (div_pos p1 p2)).1 h1
      have h3 := pow_le_pow_left₀ p1.le h2 4
      rw [mul_pow, ← Real.exp_nat_mul] at h3
      push_cast at h3; exact h3
    have b : ∫ x in t j..σ, lam j x ^ 4 ≤ ∫ x in t j..t (j + 1), lam j x ^ 4 := by
      refine intervalIntegral.integral_mono_interval le_rfl hσ.1 hσ.2 ?_ i2
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => pow_nonneg (lp j hj x (Ioc_subset_Icc_self hx)).le 4)
    rw [intervalIntegral.integral_const_mul] at a
    have d := mul_le_mul_of_nonneg_left b (exp_pos (4 * η)).le
    linarith
  have start : ∀ j, j < n → t j ≤ s → tc (t j) ≤ tc (t 0) + exp (4 * η) * ∑ m ∈ Finset.range j, ∫ x in t m..t (m + 1), lam m x ^ 4 := by
    intro j
    induction j with
    | zero => intro _ _; simp
    | succ j ih =>
      intro hj hs
      have hj' : j < n := by omega
      have h1 := ih hj' ((ht j hj').trans hs)
      have h2 := one j hj' _ (right_mem_Icc.2 (ht j hj')) hs
      rw [Finset.sum_range_succ, mul_add]; linarith
  intro i hi τ hτ hs
  have h1 := start i hi (hτ.1.trans hs)
  have h2 := one i hi τ hτ hs
  have h3 : ∑ m ∈ Finset.range (i + 1), ∫ x in t m..t (m + 1), lam m x ^ 4 ≤ ∑ m ∈ Finset.range n, ∫ x in t m..t (m + 1), lam m x ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j hj _ => Q0 j (Finset.mem_range.1 hj)
  have h4 := mul_le_mul_of_nonneg_left h3 (exp_pos (4 * η)).le
  rw [Finset.sum_range_succ, mul_add] at h4
  linarith

end

/-- info: 'CWFlow.Hairclip.P2.run_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_bounds

/-- info: 'CWFlow.Hairclip.P2.run_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_log

/-- info: 'CWFlow.Hairclip.P2.run_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_clock

end CWFlow.Hairclip.P2
