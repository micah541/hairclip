import CWFlow.Hairclip.P1F.Series

/-!
# P1F 3: the residual of a centre is a finite sine series; its norm for all times from finitely many times

`rho M a b m`: the coefficient of `sin mx` in `u_σ + u'''' - F` for `u = ∑ a_n sin nx`, `u_σ = ∑ b_n sin nx`, by convolutions.
-/

open Set Real MeasureTheory intervalIntegral
open scoped Topology Polynomial

noncomputable section

namespace CWFlow.Hairclip.P1F
open P1X

/-- Fourier coefficients of `k₀ = 1 + u'`. -/
def kh (a : ℕ → ℝ) (m : ℤ) : ℝ := if m = 0 then 1 else a m.natAbs * |(m : ℝ)| / 2
/-- Fourier coefficients of `i k₁ = i u''`. -/
def kw (a : ℕ → ℝ) (m : ℤ) : ℝ := -(a m.natAbs * (m : ℝ) * |(m : ℝ)| / 2)
/-- Fourier coefficients of `k₁²`. -/
def kq (M : ℕ) (a : ℕ → ℝ) (m : ℤ) : ℝ := -conv M M (kw a) (kw a) m
/-- Fourier coefficients of `i (S - k₀ k₁)`. -/
def kd (M : ℕ) (a : ℕ → ℝ) (m : ℤ) : ℝ := (kq M a m + kq M a (-m)) / (2 * m) - conv M M (kh a) (kw a) m
/-- Fourier coefficients of `i F`. -/
def kf (M : ℕ) (a : ℕ → ℝ) (m : ℤ) : ℝ := conv M (M + M) (kh a) (kd M a) m
/-- Sine coefficients of the residual. -/
def rho (M : ℕ) (a b : ℕ → ℝ) (m : ℕ) : ℝ := (if m ≤ M then b m + a m * (m : ℝ) ^ 4 else 0) - (kf M a m - kf M a (-m))

/-! ### Symmetric sums -/

theorem sum_symm (M : ℕ) (f : ℤ → ℂ) : ∑ m ∈ Finset.Icc (-(M : ℤ)) M, f m = f 0 + ∑ n ∈ Finset.Icc 1 M, (f n + f (-n)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) = insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega), Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega),
      ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

theorem ee_neg_sub (n : ℤ) (x : ℝ) : ee n x - ee (-n) x = 2 * Complex.I * (sin (n * x) : ℂ) := by
  rw [ee_eq, ee_eq]; push_cast; rw [show -(n : ℂ) * x = -(n * x) by ring, Complex.cos_neg, Complex.sin_neg]; ring
theorem ee_neg_add (n : ℤ) (x : ℝ) : ee n x + ee (-n) x = 2 * (cos (n * x) : ℂ) := by
  rw [ee_eq, ee_eq]; push_cast; rw [show -(n : ℂ) * x = -(n * x) by ring, Complex.cos_neg, Complex.sin_neg]; ring

variable (M : ℕ) (a b : ℕ → ℝ)

theorem k0_LS (x : ℝ) : ((1 + SS M a 1 x : ℝ) : ℂ) = LS M (kh a) x := by
  unfold LS; rw [sum_symm]
  unfold SS; push_cast
  congr 1
  · simp [kh, ee_zero]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have h0 : (n : ℤ) ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    have e : kh a (-(n : ℤ)) = kh a n := by unfold kh; simp
    rw [e, ← mul_add, ee_neg_add]
    have : kh a n = a n * n / 2 := by unfold kh; rw [if_neg h0]; simp
    rw [this, show (n : ℂ) * x + 1 * (π / 2) = n * x + π / 2 by ring, Complex.sin_add_pi_div_two]; push_cast; ring

theorem k1_LS (x : ℝ) : Complex.I * ((SS M a 2 x : ℝ) : ℂ) = LS M (kw a) x := by
  unfold LS; rw [sum_symm]
  unfold SS; push_cast
  rw [show (kw a 0 : ℂ) * ee 0 x = 0 by simp [kw], zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have e : kw a (-(n : ℤ)) = -kw a n := by unfold kw; simp; ring
  rw [e, show (kw a n : ℂ) * ee n x + ((-kw a n : ℝ) : ℂ) * ee (-n) x = (kw a n : ℂ) * (ee n x - ee (-n) x) by push_cast; ring, ee_neg_sub]
  have : kw a n = -(a n * n ^ 2 / 2) := by unfold kw; simp; ring
  rw [this, show (n : ℂ) * x + 2 * (π / 2) = n * x + π by ring, Complex.sin_add_pi]; push_cast; ring

theorem LS_neg (D : ℕ) (a : ℤ → ℝ) (x : ℝ) : LS D (fun m => -a m) x = -LS D a x := by
  unfold LS; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ => by push_cast; ring

/-- The real part of a sum, when the sum is real. -/
theorem LS_re {D : ℕ} {f : ℤ → ℝ} {x r : ℝ} (h : (r : ℂ) = LS D f x) : r = ∑ m ∈ Finset.Icc (-(D : ℤ)) D, f m * cos (m * x) := by
  have := congrArg Complex.re h
  rw [Complex.ofReal_re] at this
  rw [this]; unfold LS; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ee_eq, Complex.re_ofReal_mul]; simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
theorem LS_im {D : ℕ} {f : ℤ → ℝ} {x r : ℝ} (h : Complex.I * (r : ℂ) = LS D f x) : r = ∑ m ∈ Finset.Icc (-(D : ℤ)) D, f m * sin (m * x) := by
  have := congrArg Complex.im h
  rw [Complex.I_mul_im, Complex.ofReal_re] at this
  rw [this]; unfold LS; rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ee_eq, Complex.im_ofReal_mul]; simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem k1sq_LS (x : ℝ) : ((SS M a 2 x ^ 2 : ℝ) : ℂ) = LS (M + M) (kq M a) x := by
  unfold kq
  rw [LS_neg, ← LS_mul, ← k1_LS]
  push_cast; linear_combination ((SS M a 2 x : ℂ) ^ 2) * Complex.I_mul_I

/-- `∫₀ˣ k₁² - x mm`. -/
theorem Sx_eq {t : ℕ → ℝ → ℝ} (ht : ∀ x, t 1 x = SS M a 2 x) (x : ℝ) :
    Sx t x = ∑ m ∈ Finset.Icc (-((M + M : ℕ) : ℤ)) ((M + M : ℕ) : ℤ), kq M a m / m * sin (m * x) := by
  set D := Finset.Icc (-((M + M : ℕ) : ℤ)) ((M + M : ℕ) : ℤ) with hD
  have h0 : (0 : ℤ) ∈ D := by rw [hD, Finset.mem_Icc]; constructor <;> omega
  have hq : ∀ x, t 1 x ^ 2 = ∑ m ∈ D, kq M a m * cos (m * x) := fun x => by rw [ht]; exact LS_re (k1sq_LS M a x)
  have hm : mm t = kq M a 0 := by
    unfold mm
    rw [I0_congr hq, I0_sum _ fun m _ => by fun_prop, Finset.sum_eq_single 0]
    · simp [I0]
    · intro m _ hne
      rw [I0_mul]
      have := int_cos_nat hne 0
      simp only [Nat.cast_zero, zero_mul, add_zero] at this
      rw [this, mul_zero]
    · intro h; exact absurd h0 h
  have hd : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt (fun y : ℝ => kq M a 0 * y + ∑ m ∈ D, kq M a m / m * sin (m * y)) (t 1 y ^ 2) y := fun y _ => by
    have h1 : HasDerivAt (fun y : ℝ => ∑ m ∈ D, kq M a m / m * sin (m * y)) (∑ m ∈ D, kq M a m / m * (cos (m * y) * m)) y :=
      HasDerivAt.fun_sum fun m _ => ((((hasDerivAt_id y).const_mul (m : ℝ)).sin).const_mul _).congr_deriv (by simp)
    refine (((hasDerivAt_id y).const_mul (kq M a 0)).add h1).congr_deriv ?_
    rw [hq, ← Finset.add_sum_erase D _ h0, ← Finset.add_sum_erase D (fun m => kq M a m * cos (m * y)) h0]
    have : ∑ m ∈ D.erase 0, kq M a m / m * (cos (m * y) * m) = ∑ m ∈ D.erase 0, kq M a m * cos (m * y) := Finset.sum_congr rfl fun m hm' => by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_erase.1 hm').1
      field_simp
    rw [this]; simp
  have hc : Continuous fun y => t 1 y ^ 2 := by simp only [hq]; fun_prop
  unfold Sx
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), hm]
  simp; ring

theorem I_sin (m : ℤ) (x : ℝ) : Complex.I * (sin (m * x) : ℂ) = (ee m x - ee (-m) x) / 2 := by rw [ee_neg_sub]; ring

theorem LS_refl (D : ℕ) (f : ℤ → ℝ) (x : ℝ) : ∑ m ∈ Finset.Icc (-(D : ℤ)) D, (f m : ℂ) * ee (-m) x = LS D (fun m => f (-m)) x := by
  unfold LS
  refine Finset.sum_bij (fun m _ => -m) (fun m hm => ?_) (fun m _ m' _ h => neg_inj.1 h) (fun m hm => ⟨-m, ?_, by simp⟩) fun m _ => by simp
  · rw [Finset.mem_Icc] at hm ⊢; constructor <;> omega
  · rw [Finset.mem_Icc] at hm ⊢; constructor <;> omega

theorem Sx_LS {t : ℕ → ℝ → ℝ} (ht : ∀ x, t 1 x = SS M a 2 x) (x : ℝ) :
    Complex.I * (Sx t x : ℂ) = LS (M + M) (fun m => (kq M a m + kq M a (-m)) / (2 * m)) x := by
  rw [Sx_eq M a ht, Complex.ofReal_sum, Finset.mul_sum]
  have e : ∀ m : ℤ, Complex.I * ((kq M a m / m * sin (m * x) : ℝ) : ℂ) = ((kq M a m / (2 * m) : ℝ) : ℂ) * ee m x - ((kq M a m / (2 * m) : ℝ) : ℂ) * ee (-m) x := fun m => by
    have : Complex.I * ((kq M a m / m * sin (m * x) : ℝ) : ℂ) = ((kq M a m / m : ℝ) : ℂ) * (Complex.I * (sin (m * x) : ℂ)) := by push_cast; ring
    rw [this, I_sin, show kq M a m / (2 * m) = kq M a m / m / 2 by rw [div_div, mul_comm]]; push_cast; ring
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_sub_distrib, LS_refl]
  unfold LS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sub_mul, ← Complex.ofReal_sub]; congr 2
  push_cast; rw [show 2 * -(m : ℝ) = -(2 * m) by ring, div_neg, sub_neg_eq_add, add_div]

/-- `F` of the centre as a sine series. -/
theorem F_SS {t : ℕ → ℝ → ℝ} (h0 : ∀ x, t 0 x = 1 + SS M a 1 x) (h1 : ∀ x, t 1 x = SS M a 2 x) (x : ℝ) :
    Ff t x = SS (M + (M + M)) (fun m => kf M a m - kf M a (-m)) 0 x := by
  have e : Complex.I * (Ff t x : ℂ) = LS (M + (M + M)) (kf M a) x := by
    unfold kf
    rw [← LS_mul, ← k0_LS]
    have : LS (M + M) (kd M a) x = Complex.I * (Sx t x : ℂ) - ((1 + SS M a 1 x : ℝ) : ℂ) * (Complex.I * ((SS M a 2 x : ℝ) : ℂ)) := by
      rw [Sx_LS M a h1, k0_LS, k1_LS, LS_mul]
      unfold kd LS; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by push_cast; ring
    rw [this]; unfold Ff; rw [h0, h1]; push_cast; ring
  have h2 := LS_im e
  have h3 : ((Ff t x : ℝ) : ℂ) = ∑ m ∈ Finset.Icc (-((M + (M + M) : ℕ) : ℤ)) ((M + (M + M) : ℕ) : ℤ), ((kf M a m * sin (m * x) : ℝ) : ℂ) := by
    rw [h2, Complex.ofReal_sum]
  rw [sum_symm] at h3
  have h4 : Ff t x = kf M a 0 * sin ((0 : ℤ) * x) + ∑ n ∈ Finset.Icc 1 (M + (M + M)), (kf M a n * sin ((n : ℤ) * x) + kf M a (-n) * sin ((-(n : ℤ) : ℤ) * x)) := by
    exact_mod_cast h3
  rw [h4]
  unfold SS
  simp only [Int.cast_zero, zero_mul, sin_zero, mul_zero, zero_add, pow_zero, mul_one, Nat.cast_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; rw [show -(n : ℝ) * x = -(n * x) by ring, sin_neg]; ring

namespace Slab
variable (S : Slab)

/-- Sine coefficients of the residual at `s`. -/
def rh (m : ℕ) (s : ℝ) : ℝ := rho S.M (fun n => S.cn n s) (fun n => S.cd n s) m

theorem res0 (σ x : ℝ) : res S.c S.cs 0 σ x = SS (S.M + (S.M + S.M)) (fun m => S.rh m (S.tau σ)) 0 x := by
  set a := fun n => S.cn n (S.tau σ) with ha
  set b := fun n => S.cd n (S.tau σ) with hb
  have hF := F_SS S.M a (t := fun j => kj S.c j σ) (fun x => by simp [kj, c, ha]) (fun x => by simp [kj, c, ha]) x
  have h1 : S.cs 0 σ x + S.c 4 σ x = SS (S.M + (S.M + S.M)) (fun m => if m ≤ S.M then b m + a m * (m : ℝ) ^ 4 else 0) 0 x := by
    rw [← SS_mono (M := S.M) (by omega) fun n hn => by simp [not_le.2 hn]]
    unfold cs c SS
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only []
    rw [if_pos (Finset.mem_Icc.1 hn).2, show (n : ℝ) * x + ((4 : ℕ) : ℝ) * (π / 2) = n * x + 2 * π by push_cast; ring, sin_add_two_pi]
    simp [ha, hb]; ring
  have h2 : res S.c S.cs 0 σ x = S.cs 0 σ x + S.c 4 σ x - Ff (fun j => kj S.c j σ) x := by simp [res, Rj, Fj]; ring
  rw [h2, h1, hF, SS_sub]; rfl

theorem res_j {j : ℕ} (hj : j ≤ 5) (σ x : ℝ) : res S.c S.cs j σ x = SS (S.M + (S.M + S.M)) (fun m => S.rh m (S.tau σ)) j x := by
  induction j generalizing x with
  | zero => exact S.res0 σ x
  | succ j ih =>
    have h1 : HasDerivAt (res S.c S.cs j σ) (res S.c S.cs (j + 1) σ x) x := (S.cs_JF.sj σ j x).sub (Rj_der S.c_JF (by omega) σ x)
    have h2 := SS_SJ (S.M + (S.M + S.M)) (fun m => S.rh m (S.tau σ)) j x
    rw [show res S.c S.cs j σ = SS (S.M + (S.M + S.M)) (fun m => S.rh m (S.tau σ)) j from funext fun y => ih (by omega) y] at h1
    exact h1.unique h2

/-! ### Degrees in time -/

theorem _root_.CWFlow.Hairclip.P1F.conv_PD {A B d e : ℕ} {u v : ℤ → ℝ → ℝ} (hu : ∀ m, PD d (u m)) (hv : ∀ m, PD e (v m)) (m : ℤ) :
    PD (d + e) fun s => conv A B (fun j => u j s) (fun j => v j s) m := by
  unfold conv
  exact PD.sum _ fun j _ => PD.ite _ (fun _ => (hu j).mul (hv _)) fun _ => PD.const _ 0

theorem cn_PD (n : ℕ) : PD S.K (S.cn n) := by
  unfold cn
  refine PD.sum _ fun k hk => PD.smul _ ⟨_, ?_, fun s => rfl⟩
  rw [Polynomial.Chebyshev.natDegree_T]; rw [Finset.mem_range] at hk; simp; omega
theorem cd_PD (n : ℕ) : PD S.K (S.cd n) := by
  unfold cd
  refine PD.sum _ fun k hk => ?_
  have h : PD S.K (Dk k) := ⟨_, (Polynomial.natDegree_derivative_le _).trans (by
    rw [Polynomial.Chebyshev.natDegree_T]; rw [Finset.mem_range] at hk; simp; omega), fun s => rfl⟩
  have := h.smul (S.cf k n * (2 / S.h))
  refine (congrArg (PD S.K) (funext fun s => ?_)).mp this
  ring

theorem rh_PD (m : ℕ) : PD (3 * S.K) (S.rh m) := by
  have mc : ∀ {d : ℕ} {f : ℝ → ℝ} (r : ℝ), PD d f → PD d fun s => f s * r := fun r h => by simpa only [mul_comm] using h.smul r
  have h1 : ∀ m, PD S.K fun s => kh (fun n => S.cn n s) m := fun m => by
    unfold kh; exact PD.ite _ (fun _ => PD.const _ 1) fun _ => by simpa only [mul_div_assoc] using mc _ (S.cn_PD _)
  have h2 : ∀ m, PD S.K fun s => kw (fun n => S.cn n s) m := fun m => by
    have := (S.cn_PD m.natAbs).smul (-((m : ℝ) * |(m : ℝ)| / 2))
    refine (congrArg (PD S.K) (funext fun s => ?_)).mp this
    unfold kw; ring
  have h3 : ∀ m, PD (S.K + S.K) fun s => kq S.M (fun n => S.cn n s) m := fun m => by
    have := (conv_PD (A := S.M) (B := S.M) h2 h2 m).smul (-1)
    simpa only [kq, neg_one_mul] using this
  have h4 : ∀ m, PD (S.K + S.K) fun s => kd S.M (fun n => S.cn n s) m := fun m => by
    have := ((h3 m).add (h3 (-m))).smul (1 / (2 * (m : ℝ))) |>.add ((conv_PD (A := S.M) (B := S.M) h1 h2 m).smul (-1))
    refine (congrArg (PD (S.K + S.K)) (funext fun s => ?_)).mp this
    unfold kd; ring
  have h5 : ∀ m, PD (3 * S.K) fun s => kf S.M (fun n => S.cn n s) m := fun m =>
    (conv_PD (A := S.M) (B := S.M + S.M) h1 h4 m).mono (by omega)
  have h6 : PD (3 * S.K) fun s => if m ≤ S.M then S.cd m s + S.cn m s * (m : ℝ) ^ 4 else 0 :=
    PD.ite _ (fun _ => ((S.cd_PD m).add (mc _ (S.cn_PD m))).mono (by omega)) fun _ => PD.const _ 0
  have := h6.add (((h5 m).add ((h5 (-m)).smul (-1))).smul (-1))
  refine (congrArg (PD (3 * S.K)) (funext fun s => ?_)).mp this
  unfold rh rho; ring

/-- **The residual for all times of the slab from the times `cos (iπ/N)`.** -/
theorem nm_res {N : ℕ} (hN : 3 * S.K < N) {j : ℕ} (hj : j ≤ 5) {r : ℝ} (r0 : 0 ≤ r)
    (h : ∀ i ≤ N, π / 2 * ((N : ℝ) / (N - 3 * S.K : ℕ)) * ∑ m ∈ Finset.Icc 1 (S.M + (S.M + S.M)), S.rh m (cos (i * π / N)) ^ 2 * (m : ℝ) ^ (2 * j) ≤ r ^ 2)
    {σ : ℝ} (hs : S.tau σ ∈ Icc (-1 : ℝ) 1) : nm (res S.c S.cs j σ) ≤ r := by
  refine nm_le r0 ?_
  rw [I0_congr (S.res_j hj σ · |> congrArg (· ^ 2)), I0_SS_sq]
  have q : (0 : ℝ) < (N : ℝ) / (N - 3 * S.K : ℕ) := by
    have h1 : 0 < N := by omega
    have h2 : 0 < N - 3 * S.K := by omega
    have h1' : (0 : ℝ) < N := by exact_mod_cast h1
    have h2' : (0 : ℝ) < (N - 3 * S.K : ℕ) := by exact_mod_cast h2
    exact div_pos h1' h2'
  set R := r ^ 2 / (π / 2 * ((N : ℝ) / (N - 3 * S.K : ℕ))) with hR
  have p : 0 < π / 2 * ((N : ℝ) / (N - 3 * S.K : ℕ)) := by positivity
  have R0 : 0 ≤ R := by positivity
  have h1 := node_sup_vec hN (t := Finset.Icc 1 (S.M + (S.M + S.M))) (f := fun m s => (m : ℝ) ^ j * S.rh m s) (fun m _ => (S.rh_PD m).smul _) (sqrt_nonneg R)
    (fun i hi => by
      rw [sq_sqrt R0, hR, le_div_iff₀ p, mul_comm]
      refine le_trans (le_of_eq ?_) (h i hi)
      congr 1; exact Finset.sum_congr rfl fun m _ => by ring) hs
  rw [sq_sqrt R0] at h1
  have e : ∑ m ∈ Finset.Icc 1 (S.M + (S.M + S.M)), S.rh m (S.tau σ) ^ 2 * (m : ℝ) ^ (2 * j) = ∑ m ∈ Finset.Icc 1 (S.M + (S.M + S.M)), ((m : ℝ) ^ j * S.rh m (S.tau σ)) ^ 2 :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, hR, mul_div_cancel₀ _ p.ne']
end Slab

/-- info: 'CWFlow.Hairclip.P1F.Slab.nm_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Slab.nm_res

end CWFlow.Hairclip.P1F
