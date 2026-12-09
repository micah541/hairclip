import CWFlow.Hairclip.Glue.HairConsts
import CWFlow.Hairclip.LemmaU.Closure

/-!
# Owed one-liners at `hairK` and `A15` (TAKEOVER wave 2B; review R_W1D H-1, H-3, L-1)

New file (no existing file edited). Closed arithmetic and table facts that later consumers need:

* **H-1** `hairK_Bh_pos` (`∀ j < 3, 0 < hairK.Bh j`; premise `hBpos` of `LemmaU/Spec.lean:309, 384`) and
  `hairK_Bh_lower` (the three premises of `LemmaU.Bfine_le_two_Bh`, `LemmaU/Closure.lean:47`), with the
  `Cells.bsConsts T τ₁ hairK` forms (`bsConsts` keeps `Bh`) and `Bfine_le_two_Bh_hairK`.
* **L-1** the four B2′ core rows at level `c′ = 0.6` (`bsC′ .b2core`) at the re-tuned supersolution `EhdispR`
  (`SA_leaf_statementR` proves only the `< 1×` forms): `S0core + dCore₀ ≤ 0.6·0.0153`,
  `S1core + dCore₁ + χ_C1 ≤ 0.6·0.6`, `c_U α₁ 60^p + S0core ≤ 0.6·0.11`, `p c_U α₁ 60^p + S1core ≤ 0.6·0.52`.
  Same witnesses (`S0_EhdispR_le`, `S1_EhdispR_le`, `U60_le`) as `SA_leaf_holdsR`; new right-hand sides.
* **H-3** `abar_A15_le`: `A15.table.abar τ₁ τ ≤ 1.5·10⁻⁴ = α₁` for `τ ≥ τ₁` (march: `c + (a₀ − c)e^{−λ̃z} ≤ max(a₀, c)
  ≤ au`; tail: `κ√ℓ ≤ κ√N ≤ a*`), from `tableCheck_A15` and two kernel checks (`au ≤ α₁` on every step, `a* ≤ α₁`).
  Generic part `abarL_le`.

No sorry/admit/axiom/native_decide; `decide +kernel` only for the two table checks (as `lbarPeak_A15`).
-/

open Set Real

noncomputable section

namespace CWFlow.Hairclip.Glue

open CWFlow.Hairclip Step3 Step3.SA

/-! ### H-1: `B̂` at `hairK` -/

theorem hairK_Bh_pos : ∀ j < 3, 0 < hairK.Bh j := by
  intro j hj
  interval_cases j <;> norm_num [hairK]

theorem hairK_Bh_lower : 4.8735e-6 ≤ hairK.Bh 0 ∧ 5.5941e-4 ≤ hairK.Bh 1 ∧ 0.36712 ≤ hairK.Bh 2 := by
  norm_num [hairK]

theorem bsConsts_hairK_Bh (T : Cells.Table) (τ₁ : ℝ) (j : ℕ) :
    (Cells.bsConsts T τ₁ hairK).Bh j = hairK.Bh j := rfl

theorem bsConsts_hairK_Bh_pos (T : Cells.Table) (τ₁ : ℝ) : ∀ j < 3, 0 < (Cells.bsConsts T τ₁ hairK).Bh j :=
  hairK_Bh_pos

theorem Bfine_le_two_Bh_hairK (T : Cells.Table) (τ₁ : ℝ) :
    ∀ j < 3, LemmaU.Bfine j ≤ 2 * (Cells.bsConsts T τ₁ hairK).Bh j :=
  LemmaU.Bfine_le_two_Bh hairK_Bh_lower.1 hairK_Bh_lower.2.1 hairK_Bh_lower.2.2

/-! ### L-1: the four B2′ core rows at level `0.6` -/

theorem core_s0_06 : S0core EhdispR + dCore 0 ≤ 0.6 * 0.0153 := by
  have h0 := S0_EhdispR_le
  have : dCore 0 = dC0 := rfl
  rw [this]; norm_num [dC0] at h0 ⊢; linarith

theorem core_s1_06 : S1core EhdispR + dCore 1 + chiC1 ≤ 0.6 * 0.6 := by
  have h1 := S1_EhdispR_le
  have e1 : dCore 1 = dC1 := rfl
  rw [e1]; norm_num [dC1, chiC1] at h1 ⊢; linarith

theorem core_f0_06 : cU * alpha1 * (60 : ℝ) ^ pExp + S0core EhdispR ≤ 0.6 * 0.11 := by
  have h0 := S0_EhdispR_le
  have u60 := U60_le
  norm_num [cU, alpha1] at u60 h0 ⊢; linarith

theorem core_f1_06 : pExp * (cU * alpha1 * (60 : ℝ) ^ pExp) + S1core EhdispR ≤ 0.6 * 0.52 := by
  have h1 := S1_EhdispR_le
  have u60 := U60_le
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have u60p := mul_le_mul_of_nonneg_left u60 hp
  norm_num [cU, alpha1, pExp] at u60p h1 ⊢; linarith

/-! ### H-3: the `α`-barrier of `A15` stays `≤ α₁` -/

/-- **The `α`-barrier on a checked march list followed by the tail is `≤ c`** for `τ ≥ t₀`, if every step's fixed
point level `au ≤ c` and `κ√N ≤ c` (march: `c_s + (a₀ − c_s)e^{−λ̃z} ≤ max(a₀, c_s) ≤ au`, `stepCheck_real`;
tail: `κ√max(L_F, Ne^{−ρ(τ−t₀)}) ≤ κ√N`). -/
theorem abarL_le (T : Cells.Table) (hn : 0 < T.nexp) (hnn : T.ac.nonnegB = true)
    (htc : (0 : ℝ) ≤ T.twoC) {c : ℝ} (htail : (T.tail.kappa : ℝ) * Real.sqrt T.tail.N ≤ c)
    (hκ : (0 : ℝ) < T.tail.kappa)
    (hLF : (T.tail.LF : ℝ) ≤ T.tail.N) (hN0 : (0 : ℝ) ≤ T.tail.N) (hρ : (0 : ℝ) < T.tail.rho) :
    ∀ L : List Cells.Step, T.marchCheck L = true → (∀ s ∈ L, (s.au : ℝ) ≤ c) →
      ∀ t0 τ : ℝ, t0 ≤ τ → T.abarL L t0 τ ≤ c := by
  have hlam : (0 : ℝ) < T.ac.lamtAbs := (T.ac.nonnegB_spec hnn).1
  intro L
  induction L with
  | nil =>
    intro _ _ t0 τ hτ
    simp only [Cells.Table.abarL]
    have he : Real.exp (-(T.tail.rho : ℝ) * (τ - t0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith)
    have hm : max (T.tail.LF : ℝ) ((T.tail.N : ℝ) * Real.exp (-(T.tail.rho : ℝ) * (τ - t0))) ≤ T.tail.N :=
      max_le hLF (mul_le_of_le_one_right hN0 he)
    have hs := Real.sqrt_le_sqrt hm
    exact (mul_le_mul_of_nonneg_left hs hκ.le).trans htail
  | cons s rest ih =>
    intro hm hau t0 τ hτ
    simp only [Cells.Table.marchCheck, Bool.and_eq_true] at hm
    obtain ⟨hs, hrest⟩ := hm
    simp only [Cells.Table.abarL]
    split_ifs with hlt
    · obtain ⟨-, -, -, -, -, hfix, -⟩ := Cells.stepCheck_real T hn hnn s _ _ hs T.twoC htc le_rfl
      have hau' := hau s List.mem_cons_self
      have he1 : Real.exp (-(T.ac.lamtAbs : ℝ) * (τ - t0)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith)
      have he0 : 0 < Real.exp (-(T.ac.lamtAbs : ℝ) * (τ - t0)) := Real.exp_pos _
      have hmax : (s.c : ℝ) + ((s.a0 : ℝ) - s.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * (τ - t0)) ≤
          max (s.a0 : ℝ) s.c := by
        rcases le_total (s.c : ℝ) s.a0 with hca | hca
        · have : ((s.a0 : ℝ) - s.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * (τ - t0)) ≤ (s.a0 : ℝ) - s.c :=
            mul_le_of_le_one_right (by linarith) he1
          exact (by linarith : _ ≤ (s.a0 : ℝ)).trans (le_max_left _ _)
        · have : ((s.a0 : ℝ) - s.c) * Real.exp (-(T.ac.lamtAbs : ℝ) * (τ - t0)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) he0.le
          exact (by linarith : _ ≤ (s.c : ℝ)).trans (le_max_right _ _)
      exact hmax.trans (hfix.trans hau')
    · exact ih hrest (fun s' hs' => hau s' (List.mem_cons_of_mem s hs')) (t0 + s.D) τ (not_lt.1 hlt)

/-- **`ᾱ(τ) ≤ α₁ = 1.5·10⁻⁴` for the production table `A15`** (review R_W1D H-3): the barrier starts at `a₀ = α₁`
and never rises above it (every step's `au ≤ α₁`; tail `κ√N ≤ a* ≤ α₁`). -/
theorem abar_A15_le : ∀ τ₁ τ : ℝ, τ₁ ≤ τ → Cells.A15.table.abar τ₁ τ ≤ (1.5e-4 : ℝ) := by
  intro τ₁ τ hτ
  obtain ⟨hnn, hst, hmarch, htl⟩ := Cells.tableCheck_parts _ Cells.tableCheck_A15
  have hn := (Cells.startCheck_real _ hst).1
  have htc : (0 : ℝ) ≤ Cells.A15.table.twoC := by
    have : (0 : ℚ) ≤ Cells.A15.table.twoC := by decide +kernel
    exact_mod_cast this
  obtain ⟨-, -, hρ, -, -, -, hLF0, hLFN, -, -, hκ, hast0, hκN, -⟩ :=
    Cells.tailCheck_real _ hnn htl 0 le_rfl htc
  have hauQ : Cells.A15.table.steps.all (fun s => decide (s.au ≤ (3 / 20000 : ℚ))) = true := by
    decide +kernel
  have hastQ : Cells.A15.table.tail.astar ≤ (3 / 20000 : ℚ) := by decide +kernel
  have hc : (((3 / 20000 : ℚ)) : ℝ) = (1.5e-4 : ℝ) := by push_cast; norm_num
  have hau : ∀ s ∈ Cells.A15.table.steps, (s.au : ℝ) ≤ (1.5e-4 : ℝ) := by
    intro s hs
    have := List.all_eq_true.1 hauQ s hs
    rw [decide_eq_true_eq] at this
    rw [← hc]; exact_mod_cast this
  have hast : (Cells.A15.table.tail.astar : ℝ) ≤ (1.5e-4 : ℝ) := by rw [← hc]; exact_mod_cast hastQ
  have hN0 : (0 : ℝ) ≤ Cells.A15.table.tail.N := hLF0.le.trans hLFN
  have htail : (Cells.A15.table.tail.kappa : ℝ) * Real.sqrt Cells.A15.table.tail.N ≤ (1.5e-4 : ℝ) := by
    have h1 : (Cells.A15.table.tail.kappa : ℝ) * Real.sqrt Cells.A15.table.tail.N =
        Real.sqrt ((Cells.A15.table.tail.kappa : ℝ) ^ 2 * Cells.A15.table.tail.N) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ.le]
    rw [h1]
    calc Real.sqrt ((Cells.A15.table.tail.kappa : ℝ) ^ 2 * Cells.A15.table.tail.N)
        ≤ Real.sqrt ((Cells.A15.table.tail.astar : ℝ) ^ 2) := Real.sqrt_le_sqrt hκN
      _ = Cells.A15.table.tail.astar := Real.sqrt_sq hast0
      _ ≤ 1.5e-4 := hast
  exact abarL_le _ hn hnn htc htail hκ hLFN hN0 hρ _ hmarch hau τ₁ τ hτ

/-- `abar_A15_le` in the `α₁` form of the Lemma U / S(A) inputs (`Step3.alpha1 = 3/20000`). -/
theorem abar_A15_le_alpha1 : ∀ τ₁ τ : ℝ, τ₁ ≤ τ → Cells.A15.table.abar τ₁ τ ≤ alpha1 := by
  intro τ₁ τ hτ
  have := abar_A15_le τ₁ τ hτ
  norm_num [alpha1] at this ⊢; linarith

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.hairK_Bh_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hairK_Bh_pos

/-- info: 'CWFlow.Hairclip.Glue.Bfine_le_two_Bh_hairK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Bfine_le_two_Bh_hairK

/-- info: 'CWFlow.Hairclip.Glue.core_s0_06' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_s0_06

/-- info: 'CWFlow.Hairclip.Glue.core_s1_06' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_s1_06

/-- info: 'CWFlow.Hairclip.Glue.core_f0_06' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_f0_06

/-- info: 'CWFlow.Hairclip.Glue.core_f1_06' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_f1_06

/-- info: 'CWFlow.Hairclip.Glue.abarL_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abarL_le

/-- info: 'CWFlow.Hairclip.Glue.abar_A15_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abar_A15_le

/-- info: 'CWFlow.Hairclip.Glue.abar_A15_le_alpha1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abar_A15_le_alpha1

end CWFlow.Hairclip.Glue
