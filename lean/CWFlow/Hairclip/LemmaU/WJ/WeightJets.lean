import CWFlow.Hairclip.LemmaU.WJ.Jet3
import CWFlow.Hairclip.Defs2Far

/-!
# Lemma U, unit M1 (part 2): the jets `X₀..X₃` of the weight `Ψ_ρ(·, τ)`

`TAKEOVER/LU_PLAN/LU_PLAN.md` §2 M1; text `LU:n` = `s1spec/writeup/lemmaU/bulk/fix27_texts_v44/lemmaU_v44.tex`.

At a fixed time (scale `λ = λ(τ)`, centre `ρ`) the weight of Lemma U is (`LU:97`, `Step3.PsiU`)
`Ψ_ρ(s) = η²(s) χ²(s + ln λ) W(s − s_ρ) D(s) φ(s)`, `s_ρ = ln(ρ/λ)`.
With `v = ln(λ₁/λ)` (so `χ(s + ln λ) = 1 − S((s − ln 253 − v)/ℓ₁)`):

* `etaJ` = jets of `η(s) = S((s − ln 28)/ln 2)`, breaks `{ln 28, ln 56}`;
* `chiJ v` = jets of `χ = 1 − S((s − (ln 253 + v))/ℓ₁)`, breaks `{ln 253 + v, ln 253 + v + ℓ₁}`;
* `thJ s_ρ` = iterated derivatives of the smooth `Θφ = W(s − s_ρ) D φ` (`ThPhi`);
* `psiJ λ₁ λ ρ = (η²·χ²)·Θφ` jets (Leibniz, `mulJ`).

Proved (`h1 : 0 < λ₁`, `hl : 0 < λ`):

* `isJ3_psiJ`: `Ψ ∈ C²`, `Ψ″′` exists off `Bk = {ln 28, ln 56, ln(253λ₁/λ), ln(379.5λ₁/λ)}`, is continuous there,
  measurable and bounded on compacts (`LU:281`: "`Ψ ∈ C²`, `Ψ‴` bounded, piecewise continuous, jumps at `y = 56`
  and at `r = r_χλ₁`"; the jets jump only at those two points, at `ln 28` and `ln(379.5λ₁/λ)` all of them vanish);
* `psiJ_zero_eq`: `X₀ = Ψ_ρ` (`PsiU`);
* `psiJ_eq_zero_of_le`, `psiJ_eq_zero_of_ge`: all jets vanish for `s ≤ ln 28` and `s ≥ ln(379.5λ₁/λ)`;
* `psiJ_divForm`: the premises of `SA.D1.Div.divForm_j_i` on `[lo, hi] = [ln 28, ln(379.5λ₁/λ)]` with the break
  set `Bk` (rules off `Bk`, `X₀..X₂` continuous, `X_m(lo) = X_m(hi) = 0` for `m < 3`, `X₃` integrable);
* `psiJ_split` (`λ ≤ λ₁`): `Ψ^{(m)} = η²χ²(Θφ)^{(m)} + χ²·rem^η_m + η²·rem^χ_m` for `m ≤ 3` (`LU:289`), where
  `rem^η_m = Σ_{l=1}^m C(m,l)(η²)^{(l)}(Θφ)^{(m−l)}`, `rem^χ_m` likewise with `χ²` (this is `Θφ` times the text's
  `rem_m`, which is "per unit `Θφ`"); exact because the ramps are disjoint (`λ ≤ λ₁`, `ln 56 < ln 253`);
* support facts: `etaSqJ_hi_zero`/`etaSqJ_of_ge56` (`(η²)^{(l)} = 0`, `l ≥ 1`, off the open inner ramp;
  `η² = 1` for `s ≥ ln 56`) and `chiSqJ_*` (likewise for `χ²` and the open outer ramp, `χ² = 1` below it).
-/

open Set Real MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.WJ

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-! ### The factors -/

/-- Jets of the inner cutoff `η(s) = S((s − ln 28)/ln 2)` (`LU:95`). -/
def etaJ : ℕ → ℝ → ℝ := affineJ sJ (Real.log 28) (Real.log 2)

/-- Jets of `η²`. -/
def etaSqJ : ℕ → ℝ → ℝ := mulJ etaJ etaJ

/-- Jets of the outer cutoff `χ = 1 − S((s − (ln 253 + v))/ℓ₁)`, `v = ln(λ₁/λ)` (`LU:95`, `QHO` `chiO`). -/
def chiJ (v : ℝ) : ℕ → ℝ → ℝ := oneSubJ (affineJ sJ (Real.log 253 + v) ell1)

/-- Jets of `χ²`. -/
def chiSqJ (v : ℝ) : ℕ → ℝ → ℝ := mulJ (chiJ v) (chiJ v)

/-- `Θφ = W(s − s_ρ) D(s) φ(s)` (`LU:97`; `= QHDefs.ThetaPhiW s_ρ`). -/
def ThPhi (sρ s : ℝ) : ℝ := WU (s - sρ) * DU s * phiU s

/-- Jets of `Θφ` (iterated derivatives). -/
def thJ (sρ : ℝ) : ℕ → ℝ → ℝ := smoothJ (ThPhi sρ)

/-- **The jets `X₀..X₃` of `Ψ_ρ(·, τ)`** at scale `λ`: `(η² χ²) Θφ`, `v = ln(λ₁/λ)`, `s_ρ = ln(ρ/λ)`. -/
def psiJ (lam1 lam ρ : ℝ) : ℕ → ℝ → ℝ :=
  mulJ (mulJ etaSqJ (chiSqJ (Real.log (lam1 / lam)))) (thJ (Real.log (ρ / lam)))

/-- The break set `Bk = {ln 28, ln 56, ln(253λ₁/λ), ln(379.5λ₁/λ)}` (`LU_PLAN` M1, F-7; it depends on `τ`
through `λ`). -/
def BkU (lam1 lam : ℝ) : Finset ℝ :=
  {Real.log 28, Real.log 56, Real.log (253 * lam1 / lam), Real.log (379.5 * lam1 / lam)}

/-! ### Smoothness of `Θφ` -/

theorem DU_pos' (s : ℝ) : 0 < DU s := by unfold DU gU; positivity

theorem phiU_pos' (s : ℝ) : 0 < phiU s := by unfold phiU; positivity

theorem ThPhi_pos (sρ s : ℝ) : 0 < ThPhi sρ s := by
  unfold ThPhi; exact mul_pos (mul_pos (WU_pos _) (DU_pos' s)) (phiU_pos' s)

theorem contDiff_WU_sub (sρ : ℝ) : ContDiff ℝ ∞ (fun s => WU (s - sρ)) := by
  have hQ : ContDiff ℝ ∞ (fun s : ℝ => Real.exp (-(4 * (s - sρ + 3 / 10))) + 1 +
      Real.exp (4 * (s - sρ - ell1 - 3 / 10))) := by fun_prop
  exact hQ.inv fun s => (by positivity : (0 : ℝ) < _).ne'

theorem contDiff_DU : ContDiff ℝ ∞ DU := by unfold DU; fun_prop

theorem contDiff_phiU : ContDiff ℝ ∞ phiU := by unfold phiU; fun_prop

theorem contDiff_ThPhi (sρ : ℝ) : ContDiff ℝ ∞ (ThPhi sρ) :=
  ((contDiff_WU_sub sρ).mul contDiff_DU).mul contDiff_phiU

/-! ### Logarithm bookkeeping -/

theorem log56_eq : Real.log 56 = Real.log 28 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem log_253_eq {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) :
    Real.log (253 * lam1 / lam) = Real.log 253 + Real.log (lam1 / lam) := by
  rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos h1 hl).ne']

theorem log_3795_eq {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) :
    Real.log (379.5 * lam1 / lam) = Real.log 253 + Real.log (lam1 / lam) + ell1 := by
  rw [show (379.5 : ℝ) * lam1 / lam = 253 * (lam1 / lam) * (3 / 2) by ring,
    Real.log_mul (by positivity) (by norm_num), Real.log_mul (by norm_num) (div_pos h1 hl).ne']
  rfl

theorem log56_lt_253 {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) :
    Real.log 56 < Real.log (253 * lam1 / lam) := by
  refine Real.log_lt_log (by norm_num) ?_
  rw [lt_div_iff₀ hl]; nlinarith

theorem log28_lt_3795 {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) :
    Real.log 28 < Real.log (379.5 * lam1 / lam) := by
  refine Real.log_lt_log (by norm_num) ?_
  rw [lt_div_iff₀ hl]; nlinarith

/-! ### The jet structure -/

theorem isJ3_etaJ : IsJ3 etaJ {Real.log 28, Real.log 56} := by
  refine isJ3_sJ.affine (Real.log_pos (by norm_num)) fun t ht => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl
  · left; ring
  · right; rw [log56_eq]; ring

theorem isJ3_chiJ (v : ℝ) : IsJ3 (chiJ v) {Real.log 253 + v, Real.log 253 + v + ell1} := by
  refine (isJ3_sJ.affine ell1_pos fun t ht => ?_).oneSub
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl
  · left; ring
  · right; ring

/-- **`Ψ_ρ(·, τ)` has third-order jets with break set `Bk`.** -/
theorem isJ3_psiJ {lam1 lam : ℝ} (ρ : ℝ) (h1 : 0 < lam1) (hl : 0 < lam) :
    IsJ3 (psiJ lam1 lam ρ) (BkU lam1 lam) := by
  have hE : IsJ3 etaJ (BkU lam1 lam) := isJ3_etaJ.mono fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [BkU, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hC : IsJ3 (chiJ (Real.log (lam1 / lam))) (BkU lam1 lam) := (isJ3_chiJ _).mono fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [BkU, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl
    · right; right; left; exact (log_253_eq h1 hl).symm
    · right; right; right; exact (log_3795_eq h1 hl).symm
  exact ((hE.mul hE).mul (hC.mul hC)).mul ((IsJ3.smooth (contDiff_infty.1 (contDiff_ThPhi _) 3)) _)

/-! ### `X₀ = Ψ_ρ` -/

theorem etaU_exp (s : ℝ) : etaU (Real.exp s) = LemmaO.sstep ((s - Real.log 28) / Real.log 2) := by
  unfold etaU
  rw [Real.log_div (Real.exp_pos s).ne' (by norm_num), Real.log_exp]

theorem chiU_exp {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    chiU lam1 (lam * Real.exp s) =
      1 - LemmaO.sstep ((s - (Real.log 253 + Real.log (lam1 / lam))) / ell1) := by
  unfold chiU rChi
  congr 3
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hl.ne' (Real.exp_pos s).ne', Real.log_exp,
    Real.log_mul (by norm_num) h1.ne', Real.log_div h1.ne' hl.ne']
  ring

theorem etaJ_zero (s : ℝ) : etaJ 0 s = etaU (Real.exp s) := by
  simp [etaJ, affineJ, sJ, etaU_exp]

theorem chiJ_zero {lam1 lam : ℝ} (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    chiJ (Real.log (lam1 / lam)) 0 s = chiU lam1 (lam * Real.exp s) := by
  simp [chiJ, oneSubJ, affineJ, sJ, chiU_exp h1 hl]

/-- **`X₀ = Ψ_ρ`.** -/
theorem psiJ_zero_eq {lam1 lam : ℝ} (ρ : ℝ) (h1 : 0 < lam1) (hl : 0 < lam) (s : ℝ) :
    psiJ lam1 lam ρ 0 s = PsiU lam1 lam ρ s := by
  simp only [psiJ, mulJ, etaSqJ, chiSqJ, thJ, smoothJ, iteratedDeriv_zero, etaJ_zero, chiJ_zero h1 hl, PsiU, ThPhi]
  ring

/-! ### Vanishing outside the support -/

theorem etaJ_of_le {s : ℝ} (hs : s ≤ Real.log 28) : ∀ k, etaJ k s = 0 := by
  intro k
  simp only [etaJ, affineJ]
  rw [sJ_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_pos (by norm_num)).le) k, zero_div]

theorem chiJ_of_ge {v s : ℝ} (hs : Real.log 253 + v + ell1 ≤ s) : ∀ k, chiJ v k s = 0 := by
  have ht : 1 ≤ (s - (Real.log 253 + v)) / ell1 := by
    rw [le_div_iff₀ ell1_pos]; linarith
  obtain ⟨h0, hk⟩ := sJ_ge_one ht
  intro k
  match k with
  | 0 => simp [chiJ, oneSubJ, affineJ, h0]
  | k + 1 => simp [chiJ, oneSubJ, affineJ, hk (k + 1) (by omega)]

theorem psiJ_eq_zero_of_le {lam1 lam ρ s : ℝ} (hs : s ≤ Real.log 28) : ∀ m, psiJ lam1 lam ρ m s = 0 :=
  mulJ_zero_left fun k _ => mulJ_zero_left (fun k _ => mulJ_zero_left (fun k _ => etaJ_of_le hs k) k) k

theorem psiJ_eq_zero_of_ge {lam1 lam ρ s : ℝ} (h1 : 0 < lam1) (hl : 0 < lam)
    (hs : Real.log (379.5 * lam1 / lam) ≤ s) : ∀ m, psiJ lam1 lam ρ m s = 0 := by
  rw [log_3795_eq h1 hl] at hs
  exact mulJ_zero_left fun k _ => mulJ_zero_right (fun k _ => mulJ_zero_left (fun k _ => chiJ_of_ge hs k) k) k

/-! ### The premises of `divForm_j_i` -/

/-- **The weight jets in the form `SA.D1.Div.divForm_j_i` needs** on `[lo, hi] = [ln 28, ln(379.5λ₁/λ)]`, break set
`Bk` (`LU:281–283`; `LU_PLAN` F-7: `Bk` is built per `τ`). Here `X m = psiJ λ₁ λ ρ m`, `X 0 = Ψ_ρ`. -/
theorem psiJ_divForm {lam1 lam : ℝ} (ρ : ℝ) (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) :
    let X := psiJ lam1 lam ρ
    let lo := Real.log 28
    let hi := Real.log (379.5 * lam1 / lam)
    lo ≤ hi ∧
    (∀ s ∈ Ioo lo hi, s ∉ BkU lam1 lam → ∀ m < 3, HasDerivAt (X m) (X (m + 1) s) s) ∧
    (∀ m < 3, ContinuousOn (X m) (Icc lo hi)) ∧
    (∀ m < 3, X m lo = 0) ∧ (∀ m < 3, X m hi = 0) ∧
    IntegrableOn (X 3) (Icc lo hi) volume ∧
    (∀ s, X 0 s = PsiU lam1 lam ρ s) := by
  have hJ := isJ3_psiJ ρ h1 hl
  refine ⟨(log28_lt_3795 h1 hl hle).le, fun s _ hs => hJ.deriv_lt s hs, fun m hm => (hJ.cont m hm).continuousOn,
    fun m _ => psiJ_eq_zero_of_le le_rfl m, fun m _ => psiJ_eq_zero_of_ge h1 hl le_rfl m, hJ.i3 _ _,
    psiJ_zero_eq ρ h1 hl⟩

/-! ### Support facts for the cutoff jets -/

theorem etaJ_of_ge56 {s : ℝ} (hs : Real.log 56 ≤ s) : etaJ 0 s = 1 ∧ ∀ k, 1 ≤ k → etaJ k s = 0 := by
  have ht : 1 ≤ (s - Real.log 28) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]; rw [log56_eq] at hs; linarith
  obtain ⟨h0, hk⟩ := sJ_ge_one ht
  exact ⟨by simp [etaJ, affineJ, h0], fun k hk1 => by simp [etaJ, affineJ, hk k hk1]⟩

theorem chiJ_of_le {v s : ℝ} (hs : s ≤ Real.log 253 + v) : chiJ v 0 s = 1 ∧ ∀ k, 1 ≤ k → chiJ v k s = 0 := by
  have ht : (s - (Real.log 253 + v)) / ell1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ell1_pos.le
  refine ⟨by simp [chiJ, oneSubJ, affineJ, sJ_le_zero ht 0], fun k hk => ?_⟩
  match k with
  | 0 => omega
  | k + 1 => simp [chiJ, oneSubJ, affineJ, sJ_le_zero ht (k + 1)]

/-- `η² = 1` and `(η²)^{(l)} = 0` (`1 ≤ l ≤ 3`) for `s ≥ ln 56`. -/
theorem etaSqJ_of_ge56 {s : ℝ} (hs : Real.log 56 ≤ s) :
    etaSqJ 0 s = 1 ∧ ∀ k, 1 ≤ k → k ≤ 3 → etaSqJ k s = 0 := by
  obtain ⟨h0, hk⟩ := etaJ_of_ge56 hs
  refine ⟨by simp [etaSqJ, mulJ, h0], fun k hk1 hk3 => ?_⟩
  rw [etaSqJ, mulJ_one_left h0 (fun k h1 _ => hk k h1) k hk3]
  exact hk k hk1

/-- `χ² = 1` and `(χ²)^{(l)} = 0` (`1 ≤ l ≤ 3`) below the outer ramp. -/
theorem chiSqJ_of_le {v s : ℝ} (hs : s ≤ Real.log 253 + v) :
    chiSqJ v 0 s = 1 ∧ ∀ k, 1 ≤ k → k ≤ 3 → chiSqJ v k s = 0 := by
  obtain ⟨h0, hk⟩ := chiJ_of_le hs
  refine ⟨by simp [chiSqJ, mulJ, h0], fun k hk1 hk3 => ?_⟩
  rw [chiSqJ, mulJ_one_left h0 (fun k h1 _ => hk k h1) k hk3]
  exact hk k hk1

/-- `(η²)^{(l)} = 0` (`l ≥ 1`) off the open inner ramp `(ln 28, ln 56)`. -/
theorem etaSqJ_off {s : ℝ} (hs : s ∉ Ioo (Real.log 28) (Real.log 56)) : ∀ k, 1 ≤ k → k ≤ 3 → etaSqJ k s = 0 := by
  rcases le_or_gt s (Real.log 28) with h | h
  · intro k _ _; exact mulJ_zero_left (fun k _ => etaJ_of_le h k) k
  · have : Real.log 56 ≤ s := by
      by_contra hc; exact hs ⟨h, lt_of_not_ge hc⟩
    exact (etaSqJ_of_ge56 this).2

/-- `(χ²)^{(l)} = 0` (`l ≥ 1`) off the open outer ramp `(ln 253 + v, ln 253 + v + ℓ₁)`. -/
theorem chiSqJ_off {v s : ℝ} (hs : s ∉ Ioo (Real.log 253 + v) (Real.log 253 + v + ell1)) :
    ∀ k, 1 ≤ k → k ≤ 3 → chiSqJ v k s = 0 := by
  rcases le_or_gt s (Real.log 253 + v) with h | h
  · exact (chiSqJ_of_le h).2
  · have : Real.log 253 + v + ell1 ≤ s := by
      by_contra hc; exact hs ⟨h, lt_of_not_ge hc⟩
    intro k _ _; exact mulJ_zero_left (fun k _ => chiJ_of_ge this k) k

/-! ### The split `Ψ^{(m)} = base + rem^η + rem^χ` (`LU:289`) -/

/-- `rem^η_m Θφ = Σ_{l=1}^m C(m,l) (η²)^{(l)} (Θφ)^{(m−l)}` (`LU:289`; the text's `rem^η_m` is this divided by
`Θφ`, `QHDefs.remIn`). -/
def remEtaJ (sρ : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * etaSqJ l s * thJ sρ (m - l) s

/-- `rem^χ_m Θφ = Σ_{l=1}^m C(m,l) (χ²)^{(l)} (Θφ)^{(m−l)}` (`LU:289`; `QLinkOuter.remOut` times `Θφ`). -/
def remChiJ (v sρ : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * chiSqJ v l s * thJ sρ (m - l) s

theorem sum_Icc_one (F : ℕ → ℝ) :
    (Finset.sum (Finset.Icc 1 0) F = 0) ∧ (Finset.sum (Finset.Icc 1 1) F = F 1) ∧
      (Finset.sum (Finset.Icc 1 2) F = F 1 + F 2) ∧ (Finset.sum (Finset.Icc 1 3) F = F 1 + F 2 + F 3) := by
  have e0 : Finset.sum (Finset.Icc 1 0) F = 0 := by simp
  have e1 : Finset.sum (Finset.Icc 1 1) F = F 1 := by simp
  have e2 : Finset.sum (Finset.Icc 1 2) F = F 1 + F 2 := by
    show Finset.sum (Finset.Icc 1 (1 + 1)) F = _
    rw [Finset.sum_Icc_succ_top (by norm_num), e1]
  have e3 : Finset.sum (Finset.Icc 1 3) F = F 1 + F 2 + F 3 := by
    show Finset.sum (Finset.Icc 1 (2 + 1)) F = _
    rw [Finset.sum_Icc_succ_top (by norm_num), e2]
  exact ⟨e0, e1, e2, e3⟩

/-- `mulJ f g m s` reads `f` only at `s` and orders `≤ 3`. -/
theorem mulJ_congr_left {f f' g : ℕ → ℝ → ℝ} {s : ℝ} (h : ∀ k ≤ 3, f k s = f' k s) :
    ∀ m, mulJ f g m s = mulJ f' g m s := by
  intro m
  match m with
  | 0 => simp [mulJ, h 0 (by norm_num)]
  | 1 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num)]
  | 2 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]
  | 3 => simp [mulJ, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  | _ + 4 => rfl

/-- Leibniz with the first factor split as `f₀ T^{(m)} + Σ_{l≥1}`. -/
theorem mulJ_split (f g : ℕ → ℝ → ℝ) {m : ℕ} (hm : m ≤ 3) (s : ℝ) :
    mulJ f g m s = f 0 s * g m s + ∑ l ∈ Finset.Icc 1 m, (m.choose l : ℝ) * f l s * g (m - l) s := by
  obtain ⟨e0, e1, e2, e3⟩ := sum_Icc_one (fun l => (m.choose l : ℝ) * f l s * g (m - l) s)
  interval_cases m
  · rw [e0]; simp [mulJ]
  · rw [e1]; simp [mulJ]; ring
  · rw [e2]; simp [mulJ, Nat.choose]; ring
  · rw [e3]; simp [mulJ, Nat.choose]; ring

theorem sum_Icc_zero_of {m : ℕ} {F : ℕ → ℝ} (hm : m ≤ 3) (h : ∀ l, 1 ≤ l → l ≤ 3 → F l = 0) :
    Finset.sum (Finset.Icc 1 m) F = 0 :=
  Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Icc] at hl; exact h l hl.1 (hl.2.trans hm)

/-- **The split of `LU:289`** (`λ ≤ λ₁`, so the ramps `(ln 28, ln 56)` and `(ln(253λ₁/λ), ln(379.5λ₁/λ))` are
disjoint): `Ψ^{(m)} = η²χ²(Θφ)^{(m)} + χ²·(rem^η_m Θφ) + η²·(rem^χ_m Θφ)`, `m ≤ 3`. -/
theorem psiJ_split {lam1 lam : ℝ} (ρ : ℝ) (h1 : 0 < lam1) (hl : 0 < lam) (hle : lam ≤ lam1) {m : ℕ}
    (hm : m ≤ 3) (s : ℝ) :
    psiJ lam1 lam ρ m s =
      etaSqJ 0 s * chiSqJ (Real.log (lam1 / lam)) 0 s * thJ (Real.log (ρ / lam)) m s
        + chiSqJ (Real.log (lam1 / lam)) 0 s * remEtaJ (Real.log (ρ / lam)) m s
        + etaSqJ 0 s * remChiJ (Real.log (lam1 / lam)) (Real.log (ρ / lam)) m s := by
  unfold psiJ remEtaJ remChiJ
  rcases le_or_gt s (Real.log 253 + Real.log (lam1 / lam)) with h | h
  · obtain ⟨c0, ck⟩ := chiSqJ_of_le h
    rw [mulJ_congr_left (g := thJ (Real.log (ρ / lam))) (fun k hk => mulJ_one_right c0 ck k hk) m,
      mulJ_split _ _ hm,
      sum_Icc_zero_of hm (F := fun l => (m.choose l : ℝ) * chiSqJ (Real.log (lam1 / lam)) l s *
        thJ (Real.log (ρ / lam)) (m - l) s) (fun l h1 h3 => by simp [ck l h1 h3]), c0]
    ring
  · have h56 : Real.log 56 ≤ s := by
      have := log56_lt_253 h1 hl hle; rw [log_253_eq h1 hl] at this; linarith
    obtain ⟨e0, ek⟩ := etaSqJ_of_ge56 h56
    rw [mulJ_congr_left (g := thJ (Real.log (ρ / lam))) (fun k hk => mulJ_one_left e0 ek k hk) m,
      mulJ_split _ _ hm,
      sum_Icc_zero_of hm (F := fun l => (m.choose l : ℝ) * etaSqJ l s * thJ (Real.log (ρ / lam)) (m - l) s)
        (fun l h1 h3 => by simp [ek l h1 h3]), e0]
    ring

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.isJ3_psiJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms isJ3_psiJ

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.psiJ_divForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psiJ_divForm

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.WJ.psiJ_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms psiJ_split

end CWFlow.Hairclip.Step3.LemmaU.WJ
