import CWFlow.Hairclip.F3Ex.Adj
import CWFlow.Hairclip.ThetaL.Adjoint

/-!
# F3Ex 4: the function `u₃` (ledger R8)

For `f₃` with `IsF3Def S f₃` (no equation of `F` is used): with `u₃ = uOp S λ f₃` (`Weighted.lean`: an explicit polynomial in the
jets of `f₃`, `φ`, `k, m, q`),

  `⟨Lv, f₃⟩_ρ = ⟨v, u₃⟩_ρ + λ⟨v, f₃⟩_ρ`   for every `v` of `SpecClass` (`u3_identity`).

The integration by parts is `ThetaL.adjoint_identity`; hand proof with the boundary terms: `TAKEOVER/F3EX/LOG.md` §2. Here `ρ f₃` is
shown to have the required regularity (`C³` on `ℝ`, `C⁴` with bounded fourth derivative off `BfOf S`, even), and `L*f₃` is computed.
`u₃` is measurable and `ρu₃²` is integrable (`u3_integrable`).
-/

open Set MeasureTheory intervalIntegral
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.F3Ex

open CWFlow.Hairclip CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S
  CWFlow.Hairclip.EI CWFlow.Hairclip.ModM CWFlow.Hairclip.ModM.BDf CWFlow.Hairclip.F3Def CWFlow.Hairclip.ThetaL

/-! ### Regularity of `f₃` (global form) -/

/-- What is used of `f₃`. -/
structure F3G (S : Shrinker) (f : ℝ → ℝ) : Prop where
  even : ∀ x, f (-x) = f x
  c3 : ContDiff ℝ 3 f
  c4 : ∀ x, x ∉ BfOf S → ContDiffAt ℝ 4 f x
  bdd : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 60, x ∉ BfOf S → |iteratedDeriv 4 f x| ≤ M

theorem f3G_of_def {S : Shrinker} {f : ℝ → ℝ} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (h : IsF3Def S f) :
    F3G S f := by
  obtain ⟨F, ε, hε, hF, rfl⟩ := h
  exact ⟨fun x => by simp [f3Of, abs_neg], contDiff_iff_contDiffAt.2 fun x => contDiffAt3_f3Of hε hF hlo hhi x,
    fun x hx => contDiffAt4_f3Of hε hF hlo hhi hx, f3Of_jet4_bound hε hF hlo hhi⟩

section reg
variable {S : Shrinker} {f : ℝ → ℝ} (h : F3G S f)
include h

theorem F3G.d0 (x : ℝ) : HasDerivAt f (deriv f x) x := ((h.c3.differentiable (by norm_num)) x).hasDerivAt

theorem F3G.dj {j : ℕ} (hj : j < 3) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x :=
  hasDerivAt_iteratedDeriv_of_contDiffAt (h.c3.contDiffAt (x := x)) hj

theorem F3G.d1 (x : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have := h.dj (j := 1) (by norm_num) x; rwa [iteratedDeriv_one] at this

theorem F3G.d2 (x : ℝ) : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := h.dj (by norm_num) x

theorem F3G.d3 {x : ℝ} (hx : x ∉ BfOf S) : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x :=
  hasDerivAt_iteratedDeriv_of_contDiffAt (h.c4 x hx) (by norm_num)

/-! ### The jets of `ρ f₃` -/

theorem F3G.j1 : iteratedDeriv 1 (fun y => rho y * f y) = fun x => rho x * F3Ex.d1 (dphi x) (f x) (deriv f x) := by
  rw [iteratedDeriv_one]; exact funext fun x => (rho_j0 (h.d0 x)).deriv

theorem F3G.j2 : iteratedDeriv 2 (fun y => rho y * f y)
    = fun x => rho x * F3Ex.d2 (dphi x) (dphi2 x) (f x) (deriv f x) (iteratedDeriv 2 f x) := by
  rw [iteratedDeriv_succ, h.j1]; exact funext fun x => (rho_j1 (h.d0 x) (h.d1 x)).deriv

theorem F3G.j3 : iteratedDeriv 3 (fun y => rho y * f y)
    = fun x => rho x * F3Ex.d3 (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (f x) (deriv f x) (iteratedDeriv 2 f x)
        (iteratedDeriv 3 f x) := by
  rw [iteratedDeriv_succ, h.j2]; exact funext fun x => (rho_j2 (h.d0 x) (h.d1 x) (h.d2 x)).deriv

theorem F3G.j4 {x : ℝ} (hx : x ∉ BfOf S) : iteratedDeriv 4 (fun y => rho y * f y) x
    = rho x * F3Ex.d4 (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x) (iteratedDeriv 3 dphi x) (f x) (deriv f x)
        (iteratedDeriv 2 f x) (iteratedDeriv 3 f x) (iteratedDeriv 4 f x) := by
  rw [iteratedDeriv_succ, h.j3]; exact (rho_j3 (h.d0 x) (h.d1 x) (h.d2 x) (h.d3 hx)).deriv

/-- **`L*f₃ − λ f₃ = u₃`** off the break set. -/
theorem F3G.rAdj_eq (lam : ℝ) {x : ℝ} (hx : x ∉ BfOf S) : rAdj S f x = uOp S lam f x + lam * f x := by
  have hr := (rho_pos x).ne'
  unfold rAdj LstA
  rw [h.j1, h.j2, h.j4 hx, div_eq_iff hr]
  unfold uOp uJet
  ring

theorem F3G.bd (hlo : -2.25 ≤ S.sigmaTip) : BD univ 0 S.xChi1 (BfOf S) 4 (fun y => rho y * f y) := by
  obtain ⟨M, hM⟩ := h.bdd
  have hb : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  exact bd_mul isOpen_univ (subset_univ _) 4
    (bd_of_contDiffOn isOpen_univ (subset_univ _) 4 (contDiff_infty.1 contDiff_rhoX 4).contDiffOn)
    (bd_of_reg isOpen_univ (subset_univ _) 3 h.c3.contDiffOn (fun x hx => (h.c4 x hx.2).contDiffWithinAt)
      ⟨M, fun x hx hE => hM x ⟨hx.1, hx.2.trans hb⟩ hE⟩)

end reg

/-! ### The identity -/

theorem u3_identity_G {S : Shrinker} {f : ℝ → ℝ} (h : F3G S f) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (lam : ℝ) {v : ℝ → ℝ} (hv : SpecClass S v)
    (hi : IntervalIntegrable (fun x => rho x * v x * uOp S lam f x) volume 0 S.xChi1)
    (hj : IntervalIntegrable (fun x => rho x * v x * f x) volume 0 S.xChi1) :
    ipRho S (LAt S v) f = ipRho S v (uOp S lam f) + lam * ipRho S v f := by
  have hb0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hev : ∀ x ∈ Ioo (-1 : ℝ) 1, rho (-x) * f (-x) = rho x * f x := fun x _ => by rw [rho_even, h.even]
  rw [adjoint_identity hv hb0 (h.bd hlo) (iteratedDeriv_odd_zero hev 1 (by norm_num))
    (iteratedDeriv_odd_zero hev 3 (by norm_num))]
  unfold ipRho
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi (hj.const_mul lam)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(BfOf S).finite_toSet.countable.ae_notMem volume] with x hx _
  rw [h.rAdj_eq lam (by simpa using hx)]
  ring

/-! ### Boundedness and integrability -/

section bm
variable {b : ℝ} {B : Finset ℝ} {f g : ℝ → ℝ}

theorem bm_const (c : ℝ) : BM b B fun _ => c := BM.of_cont continuousOn_const measurable_const
theorem bm_neg (hf : BM b B f) : BM b B fun x => -f x := by simpa using hf.const_mul (-1)
theorem bm_sub (hf : BM b B f) (hg : BM b B g) : BM b B fun x => f x - g x := by
  have := hf.add (bm_neg hg); simpa only [sub_eq_add_neg] using this
theorem bm_pow (hf : BM b B f) : ∀ n : ℕ, BM b B fun x => f x ^ n
  | 0 => by simpa using bm_const (b := b) (B := B) 1
  | n + 1 => by simpa only [pow_succ] using (bm_pow hf n).mul hf
theorem bm_cont (hf : Continuous f) : BM b B f := BM.of_cont hf.continuousOn hf.measurable

end bm

theorem F3G.bm {S : Shrinker} {f : ℝ → ℝ} (h : F3G S f) (hlo : -2.25 ≤ S.sigmaTip) (lam : ℝ) :
    BM S.xChi1 (BfOf S) (uOp S lam f) := by
  obtain ⟨M, hM⟩ := h.bdd
  have hb : S.xChi1 ≤ 60 := by unfold Shrinker.xChi1; linarith
  have cont : ∀ {g g' : ℝ → ℝ}, (∀ x, HasDerivAt g (g' x) x) → Continuous g := fun hg =>
    continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have b0 : BM S.xChi1 (BfOf S) f := bm_cont h.c3.continuous
  have b1 : BM S.xChi1 (BfOf S) (deriv f) := bm_cont (cont h.d1)
  have b2 : BM S.xChi1 (BfOf S) (iteratedDeriv 2 f) := bm_cont (cont h.d2)
  have b3 : BM S.xChi1 (BfOf S) (iteratedDeriv 3 f) :=
    bm_cont (h.c3.continuous_iteratedDeriv 3 (by norm_num))
  have b4 : BM S.xChi1 (BfOf S) (iteratedDeriv 4 f) :=
    ⟨measurable_iteratedDeriv_succ f 3, M, fun x hx hE => hM x ⟨hx.1, hx.2.trans hb⟩ hE⟩
  have p1 : BM S.xChi1 (BfOf S) dphi := bm_cont (cont hasDerivAt_P1)
  have p2 : BM S.xChi1 (BfOf S) dphi2 := bm_cont (cont hasDerivAt_P2)
  have p3 : BM S.xChi1 (BfOf S) (iteratedDeriv 2 dphi) := bm_cont (cont hasDerivAt_P3)
  have p4 : BM S.xChi1 (BfOf S) (iteratedDeriv 3 dphi) :=
    bm_cont (K6.contDiff_dphi.continuous_iteratedDeriv 3 (by norm_num))
  have bk : BM S.xChi1 (BfOf S) S.k := bm_cont (K6.continuous_k S)
  have bM : BM S.xChi1 (BfOf S) S.m := bm_cont (K6.continuous_m S)
  have bq : BM S.xChi1 (BfOf S) S.q := bm_cont (K6.continuous_q S)
  have e : uOp S lam f = fun x => uJet lam (S.k x) (S.m x) (S.q x) (dphi x) (dphi2 x) (iteratedDeriv 2 dphi x)
      (iteratedDeriv 3 dphi x) (f x) (deriv f x) (iteratedDeriv 2 f x) (iteratedDeriv 3 f x) (iteratedDeriv 4 f x) := rfl
  rw [e]
  generalize deriv f = f1 at *
  generalize iteratedDeriv 2 f = f2 at *
  generalize iteratedDeriv 3 f = f3 at *
  generalize iteratedDeriv 4 f = f4 at *
  generalize iteratedDeriv 2 dphi = P3 at *
  generalize iteratedDeriv 3 dphi = P4 at *
  generalize dphi2 = P2 at *
  generalize dphi = P1 at *
  generalize S.k = k at *
  generalize S.m = m at *
  generalize S.q = q at *
  unfold uJet F3Ex.d4 F3Ex.d2 F3Ex.d1
  simp only [div_eq_mul_inv]
  repeat' first
    | assumption
    | exact bm_const _
    | refine BM.add ?_ ?_
    | refine bm_sub ?_ ?_
    | refine bm_neg ?_
    | refine BM.mul ?_ ?_

/-- `ρ u₃²` is integrable on `[0, x_{χ1}]` and `u₃` is measurable. -/
theorem u3_integrable {S : Shrinker} {f : ℝ → ℝ} (h : F3G S f) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (lam : ℝ) : IntervalIntegrable (fun x => rho x * uOp S lam f x ^ 2) volume 0 S.xChi1 ∧
      AEStronglyMeasurable (uOp S lam f) (volume.restrict (Ioc 0 S.xChi1)) :=
  ⟨((bm_cont continuous_rhoE).mul (bm_pow (h.bm hlo lam) 2)).ii (by unfold Shrinker.xChi1; linarith),
    (h.bm hlo lam).1.aestronglyMeasurable⟩

/-- `ρ v h` is integrable for `v` continuous on `[0, b]`, `h` measurable and bounded off a finite set. -/
theorem ii_v {b : ℝ} (hb0 : 0 ≤ b) {B : Finset ℝ} {v h : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 b)) (hh : BM b B h) :
    IntervalIntegrable (fun x => rho x * v x * h x) volume 0 b := by
  have h1 := (((bm_cont (b := b) (B := B) continuous_rhoE).mul hh).ii hb0).mul_continuousOn
    (show ContinuousOn v (uIcc 0 b) by rwa [uIcc_of_le hb0])
  refine h1.congr fun x _ => ?_
  ring

/-- **Ledger R8**: `⟨Lv, f₃⟩ = ⟨v, u₃⟩ + λ⟨v, f₃⟩` with the explicit `u₃ = uOp S λ f₃`, for every `f₃` with `IsF3Def` and every `v` of the
test class. -/
theorem u3_identity {S : Shrinker} {f : ℝ → ℝ} (h : F3G S f) (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249)
    (lam : ℝ) {v : ℝ → ℝ} (hv : SpecClass S v) :
    ipRho S (LAt S v) f = ipRho S v (uOp S lam f) + lam * ipRho S v f := by
  have hb0 : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hvc : ContinuousOn v (Icc 0 S.xChi1) :=
    hv.c3.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact u3_identity_G h hlo hhi lam hv (ii_v hb0 hvc (h.bm hlo lam))
    (ii_v (B := ∅) hb0 hvc (bm_cont h.c3.continuous))

end CWFlow.Hairclip.F3Ex

/-- info: 'CWFlow.Hairclip.F3Ex.u3_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.u3_identity
/-- info: 'CWFlow.Hairclip.F3Ex.u3_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CWFlow.Hairclip.F3Ex.u3_integrable
