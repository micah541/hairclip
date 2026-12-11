import CWFlow.Hairclip.LemmaU.WJ.WeightJets
import CWFlow.Hairclip.LemmaU.QOuterConsumer

/-!
# Lemma U, unit M1 (part 4): bridges from the weight jets to the certified-kernel coordinates

`LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`; `QHDefs`, `QLinkOuter`, `QOuterConsumer` are
the QH/QHO true-quantity files (the kernels the `NumUHair`/`NumUOuter` certificates bound).

* Coordinates of `Θφ` (`LU_PLAN` M1): `ThPhi s_ρ = ThetaPhiW s_ρ` (weight constants, `WtDom`),
  `= ThPhiIn (s_ρ − ln 56) gU` (inner ramp, `w = s_ρ − ln 56`), and, for `s_ρ = ln(ρ/λ)`,
  `= ThPhiOut (ln(253λ₁/ρ)) gU (ln(λ₁/λ))` (outer ramp).
* η bridge (`REVIEW_QH` §1): the clamped `η(e^s)` equals the polynomial `etaP` on the closed inner ramp; on the
  open ramp every derivative of the clamped `η²` equals that of `etaSqP`, and the jets `etaSqJ l` (`l ≤ 3`) equal
  `iteratedDeriv l etaSqP`. Likewise `χ` (`chiU` at `r = λe^s` is `chiC (ln(λ₁/λ))`) and `chiSqJ l = (chiSqO)^{(l)}`
  on the open outer ramp.
* The split pieces in kernel form: on the open inner ramp `remEtaJ = remIn · ThPhiIn` (`QHDefs.remIn`, the text's
  `rem^η_m`, per unit `Θφ`); on the open outer ramp `remChiJ = remOut · ThPhiOut` (`QLinkOuter.remOut`).
* `WtDom` membership for `τ ≥ τ_ρ`: a launched centre has `56 λ(τ) ≤ ρ` (`Launched` + `λ` antitone, `λ ≤ λ₁`),
  so `(s, ln(ρ/λ)) ∈ WtDom` for `s ≥ ln 28`.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.WJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU.NumUHair

/-! ### Coordinates of `Θφ` -/

theorem ThPhi_eq_ThetaPhiW (sρ : ℝ) : ThPhi sρ = ThetaPhiW sρ := rfl

theorem ThPhi_eq_ThPhiIn (sρ : ℝ) : ThPhi sρ = ThPhiIn (sρ - Real.log 56) gU := by
  funext s
  unfold ThPhi ThPhiIn DUg
  rw [show s - Real.log 56 - (sρ - Real.log 56) = s - sρ by ring]
  rfl

theorem ThPhi_eq_ThPhiOut {lam1 lam ρ : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hρ : 0 < ρ) :
    ThPhi (Real.log (ρ / lam)) = ThPhiOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) := by
  funext s
  unfold ThPhi ThPhiOut DUg
  rw [show s - (Real.log 253 + Real.log (lam1 / lam)) + Real.log (253 * lam1 / ρ) = s - Real.log (ρ / lam) by
    rw [Real.log_div h1.ne' hl.ne', Real.log_div (by positivity) hρ.ne', Real.log_mul (by norm_num) h1.ne',
      Real.log_div hρ.ne' hl.ne']; ring]
  rfl

theorem thJ_eq_In (sρ : ℝ) (k : ℕ) (s : ℝ) :
    thJ sρ k s = iteratedDeriv k (ThPhiIn (sρ - Real.log 56) gU) s := by
  simp only [thJ, smoothJ, ThPhi_eq_ThPhiIn]

theorem thJ_eq_Out {lam1 lam ρ : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hρ : 0 < ρ) (k : ℕ) (s : ℝ) :
    thJ (Real.log (ρ / lam)) k s =
      iteratedDeriv k (ThPhiOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam))) s := by
  simp only [thJ, smoothJ, ThPhi_eq_ThPhiOut h1 hl hρ]

/-! ### The η bridge -/

theorem etaU_exp_eq_etaP {s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) : etaU (Real.exp s) = etaP s := by
  have hL := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h0 : 0 ≤ (s - Real.log 28) / Real.log 2 := div_nonneg (by linarith [hs.1]) hL.le
  have h1 : (s - Real.log 28) / Real.log 2 ≤ 1 := by
    rw [div_le_one hL]; have := hs.2; rw [log56_eq] at this; linarith
  rw [etaU_exp]
  simp only [etaP, LemmaO.sstep, LemmaO.clamp01_of_mem h0 h1, uS, LemmaO.sPoly]

/-- The open inner ramp in the cutoff variable. -/
theorem etaArg_mem {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) :
    (s - Real.log 28) / Real.log 2 ∈ Ioo (0 : ℝ) 1 := by
  have hL := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨div_pos (by linarith [hs.1]) hL, (div_lt_one hL).2 ?_⟩
  have := hs.2; rw [log56_eq] at this; linarith

theorem etaSq_eventuallyEq {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) :
    (fun x => etaU (Real.exp x) ^ 2) =ᶠ[𝓝 s] etaSqP := by
  filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
  simp only [etaSqP, etaU_exp_eq_etaP (Ioo_subset_Icc_self hx)]

/-- On the open inner ramp every derivative of the clamped `η²` is that of the polynomial `etaSqP`. -/
theorem iteratedDeriv_etaSq_eq {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) (k : ℕ) :
    iteratedDeriv k (fun x => etaU (Real.exp x) ^ 2) s = iteratedDeriv k etaSqP s :=
  (etaSq_eventuallyEq hs).iteratedDeriv_eq k

/-- **The η bridge for the jets**: `etaSqJ l = (etaSqP)^{(l)}` on the open inner ramp, `l ≤ 3`. -/
theorem etaSqJ_eq_iteratedDeriv {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) {l : ℕ} (hl : l ≤ 3) :
    etaSqJ l s = iteratedDeriv l etaSqP s := by
  have hJ : IsJ3 etaSqJ {Real.log 28, Real.log 56} := isJ3_etaJ.mul isJ3_etaJ
  have hnot : ∀ x ∈ Ioo (Real.log 28) (Real.log 56), x ∉ ({Real.log 28, Real.log 56} : Finset ℝ) := by
    intro x hx h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact lt_irrefl _ hx.1
    · exact lt_irrefl _ hx.2
  refine (iteratedDeriv_eq_jet isOpen_Ioo 3 (fun x hx => ?_)
    (fun l hl x hx => hJ.deriv_lt x (hnot x hx) l hl) l hl s hs).symm
  show etaP x ^ 2 = etaJ 0 x * etaJ 0 x
  rw [← etaU_exp_eq_etaP (Ioo_subset_Icc_self hx), etaJ_zero]; ring

/-! ### The χ bridge -/

theorem chiU_exp_eq_chiC {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    chiU lam1 (lam * Real.exp s) = chiC (Real.log (lam1 / lam)) s := by
  rw [chiU_exp h1 hl]; unfold chiC; congr 3; ring

/-- **The χ bridge for the jets**: `chiSqJ v l = (chiSqO v)^{(l)}` on the open outer ramp, `l ≤ 3`. -/
theorem chiSqJ_eq_iteratedDeriv {v s : ℝ} (h0 : 0 < (s - Real.log 253 - v) / ell1)
    (h1 : (s - Real.log 253 - v) / ell1 < 1) {l : ℕ} (hl : l ≤ 3) :
    chiSqJ v l s = iteratedDeriv l (chiSqO v) s := by
  set U : Set ℝ := {x | 0 < (x - Real.log 253 - v) / ell1 ∧ (x - Real.log 253 - v) / ell1 < 1}
  have hU : IsOpen U := by
    have hc : Continuous fun x : ℝ => (x - Real.log 253 - v) / ell1 := by fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hJ : IsJ3 (chiSqJ v) {Real.log 253 + v, Real.log 253 + v + ell1} := (isJ3_chiJ v).mul (isJ3_chiJ v)
  have hnot : ∀ x ∈ U, x ∉ ({Real.log 253 + v, Real.log 253 + v + ell1} : Finset ℝ) := by
    intro x hx h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    obtain ⟨a, b⟩ := hx
    rcases h with rfl | rfl
    · simp at a
    · rw [show Real.log 253 + v + ell1 - Real.log 253 - v = ell1 by ring, div_self ell1_pos.ne'] at b
      exact lt_irrefl _ b
  refine (iteratedDeriv_eq_jet hU 3 (fun x hx => ?_)
    (fun l hl x hx => hJ.deriv_lt x (hnot x hx) l hl) l hl s ⟨h0, h1⟩).symm
  show chiSqO v x = chiJ v 0 x * chiJ v 0 x
  have hmem := hx
  simp only [chiSqO, chiO, chiJ, oneSubJ, affineJ, sJ, pow_zero, div_one]
  rw [show (x - (Real.log 253 + v)) / ell1 = (x - Real.log 253 - v) / ell1 by ring,
    LemmaO.sstep, LemmaO.clamp01_of_mem hmem.1.le hmem.2.le]
  simp only [uS, LemmaO.sPoly]; ring

/-! ### The split pieces in kernel form -/

/-- **Inner ramp**: `rem^η_m Θφ = remIn m w gU · ThPhiIn w gU`, `w = s_ρ − ln 56`, on `(ln 28, ln 56)`, `m ≤ 3`. -/
theorem remEtaJ_eq_remIn (sρ : ℝ) {m : ℕ} (hm : m ≤ 3) {s : ℝ} (hs : s ∈ Ioo (Real.log 28) (Real.log 56)) :
    remEtaJ sρ m s = remIn m (sρ - Real.log 56) gU s * ThPhiIn (sρ - Real.log 56) gU s := by
  have hpos : ThPhiIn (sρ - Real.log 56) gU s ≠ 0 := by
    rw [← ThPhi_eq_ThPhiIn]; exact (ThPhi_pos sρ s).ne'
  unfold remEtaJ remIn RPIn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_Icc] at hl
  rw [etaSqJ_eq_iteratedDeriv hs (hl.2.trans hm), thJ_eq_In]
  symm; rw [mul_assoc, div_mul_cancel₀ _ hpos]

/-- **Outer ramp**: `rem^χ_m Θφ = remOut m w gU v · ThPhiOut w gU v`, `w = ln(253λ₁/ρ)`, `v = ln(λ₁/λ)`, on the open
outer ramp, `m ≤ 3`. -/
theorem remChiJ_eq_remOut {lam1 lam ρ : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hρ : 0 < ρ) {m : ℕ} (hm : m ≤ 3)
    {s : ℝ} (h0 : 0 < (s - Real.log 253 - Real.log (lam1 / lam)) / ell1)
    (h1' : (s - Real.log 253 - Real.log (lam1 / lam)) / ell1 < 1) :
    remChiJ (Real.log (lam1 / lam)) (Real.log (ρ / lam)) m s =
      remOut m (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) s *
        ThPhiOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) s := by
  have hpos : ThPhiOut (Real.log (253 * lam1 / ρ)) gU (Real.log (lam1 / lam)) s ≠ 0 := by
    rw [← ThPhi_eq_ThPhiOut h1 hl hρ]; exact (ThPhi_pos _ s).ne'
  unfold remChiJ remOut RPOut
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [chiSqJ_eq_iteratedDeriv h0 h1' (hk.2.trans hm), thJ_eq_Out h1 hl hρ]
  symm; rw [mul_assoc, div_mul_cancel₀ _ hpos]

/-! ### `WtDom` for launched centres -/

/-- A launched centre satisfies `56 λ(τ) ≤ ρ` at every later time (`LU:96`, `y_c ≥ 56`; `LU_PLAN` F-6(c)). -/
theorem rho_ge56_of_launched {lam1 τ₁ τ ρ : ℝ} {lam : ℝ → ℝ} (hL : Launched lam1 lam τ₁ τ ρ)
    (hanti : AntitoneOn lam (Icc τ₁ τ)) (hle : lam τ ≤ lam1) : 56 * lam τ ≤ ρ := by
  obtain ⟨_, _, h | ⟨τρ, hτρ, e⟩⟩ := hL
  · linarith
  · rw [e]
    have := hanti hτρ ⟨hτρ.1.trans hτρ.2, le_rfl⟩ hτρ.2
    linarith

theorem wtDom_of_ge56 {lam ρ s : ℝ} (hl : 0 < lam) (hs : Real.log 28 ≤ s) (h : 56 * lam ≤ ρ) :
    (s, Real.log (ρ / lam)) ∈ WtDom :=
  ⟨hs, Real.log_le_log (by norm_num) ((le_div_iff₀ hl).2 h)⟩

/-- **`WtDom` membership for `τ ≥ τ_ρ`** (weight constants apply on the whole support of `Ψ_ρ(·, τ)`). -/
theorem wtDom_of_launched {lam1 τ₁ τ ρ s : ℝ} {lam : ℝ → ℝ} (hL : Launched lam1 lam τ₁ τ ρ)
    (hanti : AntitoneOn lam (Icc τ₁ τ)) (hle : lam τ ≤ lam1) (hl : 0 < lam τ) (hs : Real.log 28 ≤ s) :
    (s, Real.log (ρ / lam τ)) ∈ WtDom :=
  wtDom_of_ge56 hl hs (rho_ge56_of_launched hL hanti hle)

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.remEtaJ_eq_remIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remEtaJ_eq_remIn

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.remChiJ_eq_remOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms remChiJ_eq_remOut

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.chiSqJ_eq_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chiSqJ_eq_iteratedDeriv

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.wtDom_of_launched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wtDom_of_launched

end CWFlow.Hairclip.Step3.LemmaU.WJ
