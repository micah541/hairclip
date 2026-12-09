import CWFlow.Hairclip.TipRay.Jets

/-!
# TipRay A6, unit U3 (`R_A5/DESIGN_A5.md` §3.1): `sDer` from finite jet families

* `Top_id` : `Top id = Ttop id`.
* `sDer_of_jets` : if `g = J 0` and `J j′ = J (j+1)` on an open `N ⊆ (0, ∞)` for `j < k`, `k ≤ 4`, then
  `(s d/ds)ᵏ g (log σ) = Σ_m S(k, m) σᵐ J_m(σ)` (no `C^∞` assumption; this is what the `C³`/`C⁴` remainder jets need).
* `idSysOn O`, `idSys` : the trivial chart system `Y = id`; `top_id_iter_U : (Top id)ᵏ U(α, ·) = pᵏ U(α, ·)`.
* `ChartSys.sDer_b_sub_U` : `Dᵏ(b₀ − U(α, ·)) = Σ_m S(k, m) σᵐ b_m − pᵏ U(α, σ)`.

Records `writeup/lean_wp/TAKEOVER/W2A/`.
-/

open Set Filter Topology

noncomputable section

namespace CWFlow.Hairclip.TipRay

open CWFlow.Hairclip.Step3

theorem Top_id : TipRay.Top (fun s : ℝ => s) = Ttop (fun s : ℝ => s) := by
  funext g σ
  simp only [TipRay.Top, Ttop, deriv_id'', div_one]

/-- One derivative step of `s ↦ Dat j (eˢ) (J · (eˢ))`. -/
theorem hasDerivAt_Dat_exp {J : ℕ → ℝ → ℝ} {s : ℝ} {j : ℕ} (hj : j < 4)
    (hJ : ∀ m ≤ j, HasDerivAt (J m) (J (m + 1) (Real.exp s)) (Real.exp s)) :
    HasDerivAt (fun s => ChartSys.Dat j (Real.exp s) (fun m => J m (Real.exp s)))
      (ChartSys.Dat (j + 1) (Real.exp s) (fun m => J m (Real.exp s))) s := by
  have hE := Real.hasDerivAt_exp s
  have c : ∀ m ≤ j, HasDerivAt (fun s => J m (Real.exp s)) (J (m + 1) (Real.exp s) * Real.exp s) s :=
    fun m hm => (hJ m hm).comp s hE
  interval_cases j
  · simp only [ChartSys.Dat, Nat.reduceAdd]
    exact (c 0 le_rfl).congr_deriv (by ring)
  · simp only [ChartSys.Dat, Nat.reduceAdd]
    exact (hE.mul (c 1 le_rfl)).congr_deriv (by ring)
  · simp only [ChartSys.Dat, Nat.reduceAdd]
    exact ((hE.mul (c 1 (by norm_num))).add ((hE.pow 2).mul (c 2 le_rfl))).congr_deriv
      (by simp only [Pi.pow_apply, Nat.reduceAdd, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring)
  · simp only [ChartSys.Dat, Nat.reduceAdd]
    have H := ((hE.mul (c 1 (by norm_num))).add (((hE.pow 2).mul (c 2 (by norm_num))).const_mul 3)).add
      ((hE.pow 3).mul (c 3 le_rfl))
    refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.pow_apply, Nat.reduceAdd, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring

/-- **`sDer` from a finite jet family** (no `C^∞`). -/
theorem sDer_of_jets {g : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {N : Set ℝ} (hN : IsOpen N) (hpos : ∀ s ∈ N, 0 < s)
    {k : ℕ} (hk : k ≤ 4) (h0 : ∀ s ∈ N, g s = J 0 s)
    (hJ : ∀ j < k, ∀ s ∈ N, HasDerivAt (J j) (J (j + 1) s) s) {σ : ℝ} (hσ : σ ∈ N) :
    sDer k g (Real.log σ) = ChartSys.Dat k σ (fun m => J m σ) := by
  have hN' : IsOpen (Real.exp ⁻¹' N) := hN.preimage Real.continuous_exp
  have key : ∀ j ≤ k, ∀ s ∈ Real.exp ⁻¹' N, iteratedDeriv j (fun s => g (Real.exp s)) =ᶠ[𝓝 s]
      fun s => ChartSys.Dat j (Real.exp s) (fun m => J m (Real.exp s)) := by
    intro j
    induction j with
    | zero =>
      intro _ s hs
      filter_upwards [hN'.mem_nhds hs] with x hx
      simp only [iteratedDeriv_zero, ChartSys.Dat]
      exact h0 _ hx
    | succ j ih =>
      intro hj s hs
      filter_upwards [hN'.mem_nhds hs] with x hx
      rw [iteratedDeriv_succ, (ih (by omega) x hx).deriv_eq]
      exact (hasDerivAt_Dat_exp (by omega) fun m hm => hJ m (by omega) _ hx).deriv
  have hσ' : Real.log σ ∈ Real.exp ⁻¹' N := by
    simp only [mem_preimage, Real.exp_log (hpos σ hσ)]; exact hσ
  have h := (key k le_rfl _ hσ').eq_of_nhds
  simp only [Real.exp_log (hpos σ hσ)] at h
  exact h

/-- The trivial chart system `Y = id` (`rY = 1`, `rH = u = k_i = b_i = 0`) on any `O`. -/
def idSysOn (O : Set ℝ) : ChartSys O where
  Y := fun s => s
  rY := fun _ => 1
  rH := fun _ => 0
  u := fun _ => 0
  k := fun _ _ => 0
  b := fun _ _ => 0
  hY σ _ := (hasDerivAt_id' σ).congr_deriv (by ring)
  hrY σ _ := (hasDerivAt_const σ (1 : ℝ)).congr_deriv (by ring)
  hrH σ _ := (hasDerivAt_const σ (0 : ℝ)).congr_deriv (by ring)
  hu σ _ := hasDerivAt_const σ (0 : ℝ)
  hk _ σ _ := hasDerivAt_const σ (0 : ℝ)
  hb _ σ _ := hasDerivAt_const σ (0 : ℝ)
  hYp σ _ := by norm_num

/-- The trivial chart system on `ℝ`. -/
def idSys : ChartSys (Set.univ : Set ℝ) := idSysOn Set.univ

theorem top_id_iter_U (α : ℝ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (TipRay.Top (fun s : ℝ => s))^[k] (Uprof α) σ = pExp ^ k * Uprof α σ :=
  (idSysOn (Ioi 0)).top_iter_U isOpen_Ioi (fun _ h => h) α k σ hσ

/-! ### `Dᵏ(b₀ − U(α, ·))` -/

/-- Falling factorial `p (p−1) ⋯ (p−m+1)`. -/
def ffp : ℕ → ℝ
  | 0 => 1
  | m + 1 => ffp m * (pExp - m)

/-- The jets of `U(α, ·)`: `U⁽ᵐ⁾(s) = cU α (p)_m sᵖ / sᵐ`. -/
def Uj (α : ℝ) (m : ℕ) (s : ℝ) : ℝ := cU * α * ffp m * (s ^ pExp / s ^ m)

theorem Uj_zero (α s : ℝ) : Uj α 0 s = Uprof α s := by
  simp [Uj, ffp, Uprof]

theorem hasDerivAt_Uj (α : ℝ) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Uj α m) (Uj α (m + 1) s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ pExp) (pExp * s ^ (pExp - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun s : ℝ => s ^ m) ((m : ℝ) * s ^ (m - 1)) s := hasDerivAt_pow m s
  have hm : s ^ m ≠ 0 := pow_ne_zero _ hs.ne'
  have h := ((h1.div h2 hm).const_mul (cU * α * ffp m))
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne']
  simp only [Uj, ffp]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp; field_simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

theorem Dat_Uj (α : ℝ) {k : ℕ} (hk : k ≤ 4) {σ : ℝ} (hσ : 0 < σ) :
    ChartSys.Dat k σ (fun m => Uj α m σ) = pExp ^ k * Uprof α σ := by
  have h0 : σ ≠ 0 := hσ.ne'
  interval_cases k <;> simp only [ChartSys.Dat, Uj, ffp, Uprof] <;> field_simp <;> push_cast <;> ring

/-- **`Dᵏ(b₀ − U(α, ·))` along a chart system.** -/
theorem ChartSys.sDer_b_sub_U {O : Set ℝ} (C : ChartSys O) (hO : IsOpen O) (hpos : ∀ s ∈ O, 0 < s) (α : ℝ)
    {g : ℝ → ℝ} {σ : ℝ} (hσ : σ ∈ O) (hg : ∀ s ∈ O, g s = C.b 0 s - Uprof α s) {k : ℕ} (hk : k ≤ 4) :
    sDer k g (Real.log σ) = ChartSys.Dat k σ (fun m => C.b m σ) - pExp ^ k * Uprof α σ := by
  rw [sDer_of_jets (J := fun m s => C.b m s - Uj α m s) hO hpos hk
    (fun s hs => by rw [hg s hs, Uj_zero])
    (fun j _ s hs => (C.hb j s hs).sub (hasDerivAt_Uj α j (hpos s hs))) hσ,
    ← Dat_Uj α hk (hpos σ hσ)]
  interval_cases k <;> simp only [ChartSys.Dat] <;> ring

/-- info: 'CWFlow.Hairclip.TipRay.sDer_of_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sDer_of_jets

/-- info: 'CWFlow.Hairclip.TipRay.top_id_iter_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms top_id_iter_U

/-- info: 'CWFlow.Hairclip.TipRay.ChartSys.sDer_b_sub_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ChartSys.sDer_b_sub_U

end CWFlow.Hairclip.TipRay
