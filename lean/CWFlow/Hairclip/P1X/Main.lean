import CWFlow.Hairclip.P1X.Sol

/-!
# P1X: `P1Data → EnclosureCert`

`TAKEOVER/P1X/DESIGN.md` §8.  `P1Data` is the whole finite premise of the early phase: explicit centre functions and numbers, inequalities
between them, two integrals of `Γ₀` data.  No unknown solution, no statement for all functions in a ball.
-/

open Set Real MeasureTheory intervalIntegral Filter Function
open scoped Topology ContDiff

noncomputable section

namespace CWFlow.Hairclip.P1X

open CWFlow.Hairclip.C1 CWFlow.Hairclip.Cert4Split

/-- Bound of `|m(θ) - m(θ_c)|` on a piece, `m = (1/π) ∫ θ''²`, from `‖θ'' - θ_c''‖ ≤ Λ² A₁` and `‖θ_c''‖ ≤ w`. -/
def dm (N : Nums) (w : ℝ) : ℝ := N.Λ ^ 2 * N.A1 * (2 * w + N.Λ ^ 2 * N.A1) / π

/-- **The certified data of the early phase.** -/
structure P1Data (n : ℕ) (t : ℕ → ℝ) (c cs : ℕ → ℕ → ℝ → ℝ → ℝ) (N : ℕ → Nums) (β e : ℝ) (w lo hi : ℕ → ℝ) : Prop where
  run : Run (1 / 1024) n t c cs N
  n_pos : 0 < n
  tn : t n = (sigma96_q : ℝ)
  /-- the closing parameter `b₂` is within `e` of `β` -/
  β_mem : β ∈ Icc (b2_lo_q : ℝ) (b2_hi_q : ℝ)
  close : |closureInt β| ≤ e
  slope : 3 / 2 ≤ I0 fun α => sin (phi0 β α) * sin (2 * α)
  /-- the first centre starts at `Γ₀(β)` -/
  start0 : nm (fun x => th0 β x - c 0 0 0 x) + 2 * e ≤ (N 0).A0
  start5 : nm (fun x => iteratedDeriv 5 (th0 β) x - c 0 5 0 x) + 64 * e ≤ (N 0).Q0
  /-- `∫ (1/π) ∫ θ_c''² dσ` over each piece -/
  w2 : ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), nm (kj (c i) 1 σ) ≤ w i
  mean : ∀ i < n, (∫ σ in t i..t (i + 1), mm fun j => kj (c i) j σ) ∈ Icc (lo i) (hi i)
  len_lo : (L96_lo_q : ℝ) ≤ (L0_q : ℝ) *
    exp (-∑ i ∈ Finset.range n, (hi i + dm (N i) (w i) * (t (i + 1) - t i)))
  len_hi : (L0_q : ℝ) *
    exp (-∑ i ∈ Finset.range n, (lo i - dm (N i) (w i) * (t (i + 1) - t i))) ≤ (L96_hi_q : ℝ)
  /-- the last centre ends at `thbar96` -/
  last : ∀ j : Fin 5, ∀ x ∈ Icc 0 π,
    |c (n - 1) j (t n) x - iteratedDeriv j thbar96 x| + (N (n - 1)).s j ≤ (e96 j : ℝ)

section
variable {n : ℕ} {t : ℕ → ℝ} {c cs : ℕ → ℕ → ℝ → ℝ → ℝ} {N : ℕ → Nums} {β e : ℝ} {w lo hi : ℕ → ℝ} {ε : ℝ}

/-- The pieces cover `[0, t n]`. -/
theorem Run.cover (h : Run ε n t c cs N) (hn : 0 < n) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ t n) : ∃ i < n, σ ∈ Icc (t i) (t (i + 1)) := by
  classical
  have hex : ∃ i, i < n ∧ σ ≤ t (i + 1) := ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel hn]⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
  · rw [hz, h.t0]; exact h0
  · by_contra hc
    refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨by have := (Nat.find_spec hex).1; omega, ?_⟩
    rw [Nat.sub_add_cancel hz]; exact (not_le.1 hc).le

theorem nm_sin {a : ℝ} {k : ℕ} (_hk : 0 < k) : nm (fun x => a * sin (k * x)) ≤ 2 * |a| ∧ nm (fun x => a * cos (k * x)) ≤ 2 * |a| := by
  have key : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ 1) → nm (fun x => a * g x) ≤ 2 * |a| := by
    intro g hg hb
    refine nm_le (by positivity) ?_
    calc (I0 fun x => (a * g x) ^ 2) ≤ I0 fun _ => a ^ 2 := I0_mono (by fun_prop) (by fun_prop) fun x _ => by
          rw [mul_pow]
          have : g x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hb x)
          nlinarith [sq_nonneg a]
      _ = π * a ^ 2 := I0_const _
      _ ≤ (2 * |a|) ^ 2 := by rw [mul_pow, sq_abs]; nlinarith [pi_le_four, sq_nonneg a]
  exact ⟨key _ (by fun_prop) fun x => abs_sin_le_one _, key _ (by fun_prop) fun x => abs_cos_le_one _⟩

theorem th0_diff (b β : ℝ) : (fun x => th0 b x) = fun x => th0 β x + (b - β) * sin ((2 : ℕ) * x) := by
  funext x; unfold th0; push_cast; ring

theorem th0_diff5 (b β x : ℝ) : iteratedDeriv 5 (th0 b) x = iteratedDeriv 5 (th0 β) x + 32 * (b - β) * cos ((2 : ℕ) * x) := by
  have d : ∀ (a : ℝ) (x : ℝ), HasDerivAt (fun x => a * sin (2 * x)) (2 * a * cos (2 * x)) x ∧
      HasDerivAt (fun x => a * cos (2 * x)) (-(2 * a) * sin (2 * x)) x := fun a x => by
    have h := (hasDerivAt_id x).const_mul (2 : ℝ)
    exact ⟨(h.sin.const_mul a).congr_deriv (by simp; ring), (h.cos.const_mul a).congr_deriv (by simp; ring)⟩
  have ds : ∀ a : ℝ, deriv (fun x => a * sin (2 * x)) = fun x => 2 * a * cos (2 * x) := fun a => funext fun x => (d a x).1.deriv
  have dc : ∀ a : ℝ, deriv (fun x => a * cos (2 * x)) = fun x => -(2 * a) * sin (2 * x) := fun a => funext fun x => (d a x).2.deriv
  have h5 : iteratedDeriv 5 (fun x => (b - β) * sin (2 * x)) = fun x => 32 * (b - β) * cos (2 * x) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, ds, dc]; funext x; ring
  have e : th0 b = fun x => th0 β x + (b - β) * sin (2 * x) := by funext x; unfold th0; ring
  rw [e, iteratedDeriv_fun_add (contDiff_infty.1 (contDiff_th0 β) 5).contDiffAt (by fun_prop), h5]
  push_cast; rfl

/-- **The early phase from finite data.** -/
theorem enclosure_of_data (D : P1Data n t c cs N β e w lo hi) : EnclosureCert := by
  have hr := D.run
  have hn := D.n_pos
  have Tn : ∀ i < n, ∀ j < 5, 0 ≤ (N i).T j := fun i hi j hj =>
    (abs_nonneg _).trans (hr.T i hi (t i) (left_mem_Icc.2 (hr.le hi)) j hj 0 ⟨le_rfl, pi_pos.le⟩)
  have sn : ∀ i < n, ∀ j, 0 ≤ (N i).s j := fun i hi => (hr.arith i hi).s0
  set W : ℝ := ∑ i ∈ Finset.range n, ((N i).T 1 + (N i).s 2) ^ 2 with hW
  set Ck : ℝ := ∑ i ∈ Finset.range n, ((N i).T 0 + (N i).s 1) with hCk
  have S96 : (0 : ℝ) ≤ sigma96_q := by rw [← D.tn]; exact hr.nonneg n le_rfl
  refine ⟨Ck, (L0_q : ℝ) * exp (-(W * (sigma96_q : ℝ))), mul_pos L0_pos (exp_pos _), ?_⟩
  intro b2 hb2 hcl s th L hS
  set u := jet th s with hu'
  have hu : JF u := sol_JF hS
  have hs := hS.s_pos
  -- the closing parameter
  have hbe : |b2 - β| ≤ e := by
    have hbox : |b2 - β| ≤ (b2_hi_q : ℝ) - (b2_lo_q : ℝ) := abs_sub_le_iff.2 ⟨by linarith [hb2.2, D.β_mem.1], by linarith [hb2.1, D.β_mem.2]⟩
    have hw : ((b2_hi_q : ℝ) - (b2_lo_q : ℝ)) ≤ 1 / 8 := by
      have : b2_hi_q - b2_lo_q ≤ 1 / 8 := by unfold b2_hi_q b2_lo_q; norm_num
      have h' : ((b2_hi_q - b2_lo_q : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at h'; exact h'
    exact b2_loc (by nlinarith [pi_le_four, pi_pos]) hbox D.close D.slope hcl
  -- the start
  have j0 : ∀ j x, u j 0 x = iteratedDeriv j (th0 b2) x := fun j x => by
    simp only [hu', jet, clp_eq (left_mem_Icc.2 hs.le)]
    exact congrArg (fun f => iteratedDeriv j f x) (funext hS.init)
  have cth : ∀ j, Continuous (iteratedDeriv j (th0 β)) := fun j => continuous_iff_continuousAt.2 fun x => (iD_der (contDiff_th0 β) j x).continuousAt
  have cc0 : ∀ j, Continuous (c 0 j 0) := fun j => ((hr.cJ 0 hn).sj 0).cont j
  have h0 : nm (fun x => u 0 0 x - c 0 0 0 x) ≤ (N 0).A0 := by
    have e1 : (fun x => u 0 0 x - c 0 0 0 x) = fun x => (th0 β x - c 0 0 0 x) + (b2 - β) * sin ((2 : ℕ) * x) := by
      funext x; rw [j0, iteratedDeriv_zero, congrFun (th0_diff b2 β) x]; ring
    rw [e1]
    refine (nm_add (f := fun x => th0 β x - c 0 0 0 x) ((contDiff_th0 β).continuous.sub (cc0 0)) (by fun_prop)).trans (le_trans ?_ D.start0)
    have := (nm_sin (a := b2 - β) (k := 2) (by norm_num)).1
    linarith
  have h5 : nm (fun x => u 5 0 x - c 0 5 0 x) ≤ (N 0).Q0 := by
    have e1 : (fun x => u 5 0 x - c 0 5 0 x) = fun x => (iteratedDeriv 5 (th0 β) x - c 0 5 0 x) + 32 * (b2 - β) * cos ((2 : ℕ) * x) := by
      funext x; rw [j0, th0_diff5 b2 β]; ring
    rw [e1]
    refine (nm_add (f := fun x => iteratedDeriv 5 (th0 β) x - c 0 5 0 x) ((cth 5).sub (cc0 5)) (by fun_prop)).trans (le_trans ?_ D.start5)
    have := (nm_sin (a := 32 * (b2 - β)) (k := 2) (by norm_num)).2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)] at this
    linarith
  have B := run_sup hr hu (sol_eq hS) h0 h5
  have B2 := run_nm hr hu (sol_eq hS) h0 h5
  -- the bound of `θ''`
  have B1 : ∀ i < n, ∀ σ ∈ Icc (t i) (t (i + 1)), σ ≤ s → ∀ x ∈ Icc 0 π, |kj u 1 σ x| ≤ (N i).T 1 + (N i).s 2 := by
    intro i hi σ hσ h' x hx
    have h1 := B i hi σ hσ h' 2 (by norm_num) x hx
    have h2 := hr.T i hi σ hσ 1 (by norm_num) x hx
    have e : kj u 1 σ x = kj (c i) 1 σ x + (u 2 σ x - c i 2 σ x) := by simp only [kj]; ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add h2 h1)
  have mm_nn : ∀ σ, 0 ≤ mm fun j => kj u j σ := fun σ => div_nonneg (I0_nonneg fun _ _ => sq_nonneg _) pi_pos.le
  have ck : ∀ (v : ℕ → ℝ → ℝ → ℝ), JF v → ∀ j σ, Continuous (kj v j σ) := fun v hv j σ => (kj_SJ hv σ).cont j
  have mm_c : ∀ (v : ℕ → ℝ → ℝ → ℝ), JF v → Continuous fun σ => mm fun j => kj v j σ := fun v hv =>
    (int_joint (f := fun σ x => kj v 1 σ x ^ 2) ((kj_joint hv 1).pow 2)).div_const π
  have mmW : ∀ σ ∈ Icc 0 s, σ ≤ (sigma96_q : ℝ) → (mm fun j => kj u j σ) ≤ W := by
    intro σ hσ h96
    obtain ⟨i, hi, hσi⟩ := hr.cover hn hσ.1 (by rw [D.tn]; exact h96)
    have h1 : (I0 fun x => kj u 1 σ x ^ 2) ≤ π * ((N i).T 1 + (N i).s 2) ^ 2 := by
      rw [← I0_const]
      exact I0_mono ((ck u hu 1 σ).pow 2) continuous_const fun x hx => sq_le_sq' (abs_le.1 (B1 i hi σ hσi hσ.2 x hx)).1 (abs_le.1 (B1 i hi σ hσi hσ.2 x hx)).2
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((N i).T 1 + (N i).s 2) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_range.2 hi))
    unfold mm; rw [div_le_iff₀ pi_pos]; linarith
  refine ⟨fun σ hσ h96 => ⟨?_, ?_⟩, fun hs96 => ⟨?_, ?_⟩⟩
  · -- the bound of `1 + th'`
    obtain ⟨i, hi, hσi⟩ := hr.cover hn hσ.1 (by rw [D.tn]; exact h96)
    have hC : ∀ x ∈ Icc 0 π, |1 + deriv (fun β => th (σ, β)) x| ≤ Ck := by
      intro x hx
      have h1 := B i hi σ hσi hσ.2 1 (by norm_num) x hx
      have h2 := hr.T i hi σ hσi 0 (by norm_num) x hx
      have e : 1 + deriv (fun β => th (σ, β)) x = kj (c i) 0 σ x + (u 1 σ x - c i 1 σ x) := by
        simp only [kj, hu', jet, clp_eq hσ, iteratedDeriv_one, if_true, zero_add]; ring
      rw [e]
      refine ((abs_add_le _ _).trans (add_le_add h2 h1)).trans
        (Finset.single_le_sum (f := fun i => (N i).T 0 + (N i).s 1) (fun i hi => ?_) (Finset.mem_range.2 hi))
      have hi' := Finset.mem_range.1 hi
      exact add_nonneg (Tn i hi' 0 (by norm_num)) (sn i hi' 1)
    intro α
    -- `1 + th'` is even and periodic
    have ev : ∀ x, deriv (fun β => th (σ, β)) (-x) = deriv (fun β => th (σ, β)) x := fun x => by
      have := iD_neg (f := fun β => th (σ, β)) (hS.odd σ hσ) 1 x
      simpa [iteratedDeriv_one] using this
    have pe : Periodic (deriv fun β => th (σ, β)) (2 * π) := fun x => by
      have := iD_per (f := fun β => th (σ, β)) (hS.periodic σ hσ) 1 x
      simpa [iteratedDeriv_one] using this
    obtain ⟨y, hy, e⟩ := pe.exists_mem_Ico₀ two_pi_pos α
    rw [e]
    rcases le_total y π with h1 | h1
    · exact hC y ⟨hy.1, h1⟩
    · have h3 := hC (-y + 2 * π) ⟨by linarith [hy.2], by linarith⟩
      rwa [pe (-y), ev] at h3
  · -- the lower bound of `L`
    rw [L_formula hS hσ]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) L0_pos.le
    have h1 : (∫ τ in (0 : ℝ)..σ, mm fun j => kj u j τ) ≤ ∫ _ in (0 : ℝ)..σ, W :=
      intervalIntegral.integral_mono_on hσ.1 ((mm_c u hu).intervalIntegrable _ _) intervalIntegrable_const
        fun τ hτ => mmW τ ⟨hτ.1, hτ.2.trans hσ.2⟩ (hτ.2.trans h96)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h96 hW0)
  · -- the length at the end
    have h1 : ∀ i < n, |(∫ τ in t i..t (i + 1), mm fun j => kj u j τ) - ∫ τ in t i..t (i + 1), mm fun j => kj (c i) j τ| ≤
        dm (N i) (w i) * (t (i + 1) - t i) := by
      intro i hi
      have hle := hr.le hi
      have hend : t (i + 1) ≤ s := by
        have : t (i + 1) ≤ t n := by
          have mono : ∀ m, i + 1 + m ≤ n → t (i + 1) ≤ t (i + 1 + m) := by
            intro m
            induction m with
            | zero => intro _; exact le_rfl
            | succ m ih => intro hm; exact (ih (by omega)).trans (hr.le (i := i + 1 + m) (by omega))
          have := mono (n - (i + 1)) (by omega)
          rwa [show i + 1 + (n - (i + 1)) = n by omega] at this
        rw [D.tn] at this; exact this.trans hs96
      rw [← intervalIntegral.integral_sub ((mm_c u hu).intervalIntegrable _ _) ((mm_c (c i) (hr.cJ i hi)).intervalIntegrable _ _)]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t i) (b := t (i + 1)) (C := dm (N i) (w i))
        (f := fun τ => (mm fun j => kj u j τ) - mm fun j => kj (c i) j τ) (fun τ hτ => by
          rw [uIoc_of_le hle] at hτ
          have hτ' := Ioc_subset_Icc_self hτ
          have cu := ck u hu 1 τ
          have cc := ck (c i) (hr.cJ i hi) 1 τ
          have e : ((mm fun j => kj u j τ) - mm fun j => kj (c i) j τ) = (I0 fun x => kj u 1 τ x ^ 2 - kj (c i) 1 τ x ^ 2) / π := by
            rw [I0_sub (f := fun x => kj u 1 τ x ^ 2) (g := fun x => kj (c i) 1 τ x ^ 2) (cu.pow 2) (cc.pow 2)]; unfold mm; ring
          have cz : Continuous fun x => u 2 τ x - c i 2 τ x := ((hu.sj τ).cont 2).sub (((hr.cJ i hi).sj τ).cont 2)
          have hz2 := B2 i hi τ hτ' (hτ'.2.trans hend) 2 (by norm_num)
          have hw := D.w2 i hi τ hτ'
          have ez : (I0 fun x => kj u 1 τ x ^ 2 - kj (c i) 1 τ x ^ 2) = I0 fun x => (u 2 τ x - c i 2 τ x) * (kj u 1 τ x + kj (c i) 1 τ x) :=
            I0_congr fun x => by simp only [kj]; ring
          have hs2 : nm (fun x => kj u 1 τ x + kj (c i) 1 τ x) ≤ 2 * w i + (N i).Λ ^ 2 * (N i).A1 := by
            have e1 : (fun x => kj u 1 τ x + kj (c i) 1 τ x) = fun x => 2 * kj (c i) 1 τ x + (u 2 τ x - c i 2 τ x) := by
              funext x; simp only [kj]; ring
            rw [e1]
            refine (nm_add (f := fun x => 2 * kj (c i) 1 τ x) (continuous_const.mul cc) cz).trans ?_
            rw [nm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          rw [Real.norm_eq_abs, e, abs_div, abs_of_pos pi_pos, ez]
          unfold dm
          refine div_le_div_of_nonneg_right ?_ pi_pos.le
          exact (P1X.cs cz (cu.add cc)).trans (mul_le_mul hz2 hs2 (nm_nonneg _) ((nm_nonneg _).trans hz2)))
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at h
    have h2 : (∫ τ in (0 : ℝ)..(sigma96_q : ℝ), mm fun j => kj u j τ) = ∑ i ∈ Finset.range n, ∫ τ in t i..t (i + 1), mm fun j => kj u j τ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => (mm_c u hu).intervalIntegrable _ _, hr.t0, D.tn]
    rw [L_formula hS ⟨S96, hs96⟩]
    refine ⟨D.len_lo.trans ?_, le_trans ?_ D.len_hi⟩ <;>
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) L0_pos.le <;>
      rw [← hu', h2] <;> refine Finset.sum_le_sum fun i hi => ?_ <;>
      have hi' := Finset.mem_range.1 hi <;>
      have h3 := abs_le.1 (h1 i hi') <;> have h4 := D.mean i hi'
    · linarith [h3.2, h4.2]
    · linarith [h3.1, h4.1]
  · -- the end set
    have hσ : (sigma96_q : ℝ) ∈ Icc 0 s := ⟨S96, hs96⟩
    have hc := hS.slice_smooth _ hσ
    have hb : ContDiff ℝ ∞ thbar96 := contDiff_sinSum modes96
    intro j α
    have od : ∀ x, (fun β => th ((sigma96_q : ℝ), β) - thbar96 β) (-x) = -(fun β => th ((sigma96_q : ℝ), β) - thbar96 β) x := fun x => by
      simp only [hS.odd _ hσ, thbar96, sinSum_neg]; ring
    have pe : ∀ x, (fun β => th ((sigma96_q : ℝ), β) - thbar96 β) (x + 2 * π) = (fun β => th ((sigma96_q : ℝ), β) - thbar96 β) x := fun x => by
      have := sinSum_periodic modes96 x
      simp only [hS.periodic _ hσ, thbar96, this]
    refine iD_red od pe j (fun x hx => ?_) α
    have e1 : iteratedDeriv j (fun β => th ((sigma96_q : ℝ), β) - thbar96 β) x = u j (sigma96_q : ℝ) x - iteratedDeriv j thbar96 x := by
      rw [iteratedDeriv_fun_sub (contDiff_infty.1 hc j).contDiffAt (contDiff_infty.1 hb j).contDiffAt]
      simp only [hu', jet, clp_eq hσ]
    have hin : (sigma96_q : ℝ) ∈ Icc (t (n - 1)) (t (n - 1 + 1)) := by
      rw [Nat.sub_add_cancel hn, ← D.tn]
      refine ⟨?_, le_rfl⟩
      have := hr.le (i := n - 1) (by omega)
      rwa [Nat.sub_add_cancel hn] at this
    have h1 := B (n - 1) (by omega) _ hin hs96 j j.2 x hx
    have h2 := D.last j x hx
    rw [D.tn] at h2
    rw [e1, show u j (sigma96_q : ℝ) x - iteratedDeriv j thbar96 x = (u j (sigma96_q : ℝ) x - c (n - 1) j (sigma96_q : ℝ) x)
      + (c (n - 1) j (sigma96_q : ℝ) x - iteratedDeriv j thbar96 x) by ring]
    exact (abs_add_le _ _).trans (by linarith)

/-- info: 'CWFlow.Hairclip.P1X.enclosure_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enclosure_of_data
end

end CWFlow.Hairclip.P1X
