import CWFlow.Hairclip.LemmaU.QOuterDelta

/-!
# Lemma U Step 8, unit QHO: the consumer (M13) obligations of the outer-ramp link (REVIEW_QHO F-2)

Hand-written (QHO fix round, Dec 10). `QOuterDelta.lean` proves `Δ_j ≤ outer_j` for the true `Δ_j`; the Step 8
consumer must also connect the trajectory to the kernels. REVIEW_QHO F-2 lists the facts it needs:

* **(a)** `Θφ ≤ DP = D(253)φ(253)` on the outer ramp (`WU ≤ 1` and `dphi_le_253`): **proved**, `thPhiOut_le_DPO`.
* **(b)** `|χ'| ≤ (15/8)/ℓ₁` for the **clamped** cutoff `χ = 1 − S(t)` (`LemmaO.sstep`) at every `s` (used by
  `Δ^{R,b}` and by footw input 22): **proved**, `abs_deriv_chiC_le` (from `S' = 30t²(1−t)² ≤ 15/8`, `LemmaO.sstep1_le`).
* **(c)** The weight constants `Γ_m(Θφ)`, `κ̃` used by footw/W₃₃ are sups over `WtDom` (`s_ρ ≥ ln 56`). The outer
  kernels only need `w ≥ 0`, so the consumer must supply `ρ/λ ≥ 56` (launch rule, `LU:96`): **named hypothesis**
  `OuterFrame'.rho_ge56`; with it `wtDom_of_frame'` puts `(s, ln(ρ/λ))` in `WtDom`.
* **(d)** `|z₁| ≤ z1`: `z₁ = y f_y − pU₁`, `|y f_y| ≤ b₁` (pad `0.42016`, HEAD `0.41974`), `0 ≤ pU₁ ≤ pU₁(379.5)`:
  **proved** as `z1_abs_le_pad`/`z1_abs_le_head` (with `pU1_mono`, `pU1_3795_le`); and `z1 ≤ M₁ = 0.52` (footw_out is
  built with `M₁`): `OuterPad.z1_le_M1`.
* **(e)** `chiO` is the polynomial extension; the true `χ` is clamped (C², `(χ²)'''` jumps at `t = 0, 1`). On the
  **open** ramp they agree near `s`, so all their derivatives agree (`chiC_eventuallyEq`, `iteratedDeriv_chiC_eq`,
  `iteratedDeriv_chiSqC_eq`): the kernel bounds hold off the two ramp ends, a null set (`ramp_ends_null`). The
  restriction to the open ramp is the **named hypothesis** `OuterFrame'.s_open`.
* **(f)** Structural zeros (hand step, not in Lean): `DeltaOTrue 0/1` have no footw (level 0), S33 (levels 0, 1) or
  cubic (levels 0, 1) terms. This rests on the chain classifier `g_ghat.run_levels` at the field literals
  (`u_outer.py`: `assert FWS[0] == ZERO and W33S[0] == ZERO and W33S[1] == ZERO`, `set(GENS) <= {(2,(2,2,2)),(2,(2,2,3))}`),
  re-read independently in `R_QHO/tools/items.out`. The consumer's level-0/1 foot and cubic classification must show
  those classes are empty.
* **(g)** `b̄ := SA.abar` in `Δ^{R,b}` (`cRO`): `Spec.modAB_input` bounds `|b| ≤ SA.abar` (docstring of `cRO`).
-/

open Set Real Filter Topology

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.NumUHair

open CWFlow.Hairclip CWFlow.Hairclip.Step3

/-! ### (a) `Θφ ≤ DP` -/

theorem DUg_gU (s : ℝ) : DUg gU s = DU s := rfl

theorem log253_le_of_outerDom {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ OuterDom) : Real.log 253 ≤ p.1 := by
  obtain ⟨⟨h0, _⟩, _, _, hv⟩ := hp
  linarith

/-- **(a)** `Θφ ≤ D(253)φ(253)` at `g = gU` for `s ≥ ln 253` (`WU ≤ 1`, `Dφ` decreasing). -/
theorem thPhiOut_le_DPO (w v : ℝ) {s : ℝ} (hs : Real.log 253 ≤ s) : ThPhiOut w gU v s ≤ DPO := by
  have hW := WU_le_one (s - (Real.log 253 + v) + w)
  have hD : 0 ≤ DU s * phiU s := (mul_pos (DU_pos s) (phiU_pos s)).le
  calc ThPhiOut w gU v s = WU (s - (Real.log 253 + v) + w) * (DU s * phiU s) := by
        unfold ThPhiOut; rw [DUg_gU]; ring
    _ ≤ 1 * (DU s * phiU s) := mul_le_mul_of_nonneg_right hW hD
    _ ≤ DPO := by rw [one_mul]; exact dphi_le_253 hs

theorem thPhiOut_pos (w v s : ℝ) : 0 < ThPhiOut w gU v s := by
  unfold ThPhiOut; rw [DUg_gU]; exact mul_pos (mul_pos (WU_pos _) (DU_pos s)) (phiU_pos s)

/-! ### (b) the clamped cutoff and `|χ'| ≤ (15/8)/ℓ₁` -/

/-- The true outer cutoff `χ = 1 − S(t)`, `S` clamped to `[0,1]` (`LemmaO.sstep`), `t = (s − ln 253 − v)/ℓ₁`. -/
def chiC (v s : ℝ) : ℝ := 1 - LemmaO.sstep ((s - Real.log 253 - v) / ell1)

theorem hasDerivAt_chiC (v s : ℝ) :
    HasDerivAt (chiC v) (-(LemmaO.sstep1 ((s - Real.log 253 - v) / ell1) / ell1)) s := by
  have h1 : HasDerivAt (fun x => (x - Real.log 253 - v) / ell1) (1 / ell1) s :=
    (((hasDerivAt_id s).sub_const _).sub_const _).div_const ell1
  have h2 := ((LemmaO.hasDerivAt_sstep ((s - Real.log 253 - v) / ell1)).comp s h1).const_sub 1
  exact h2.congr_deriv (by ring)

/-- **(b)** `|χ'| ≤ (15/8)/ℓ₁ = sup|χ'|` (`chipO`) at every `s` (ramp ends included). -/
theorem abs_deriv_chiC_le (v s : ℝ) : |deriv (chiC v) s| ≤ chipO := by
  rw [(hasDerivAt_chiC v s).deriv, abs_neg, abs_div, abs_of_nonneg (LemmaO.sstep1_nonneg _),
    abs_of_pos ell1_pos, chipO]
  have h := LemmaO.sstep1_le ((s - Real.log 253 - v) / ell1)
  unfold LemmaO.S1 at h
  exact div_le_div_of_nonneg_right h ell1_pos.le

/-! ### (e) clamped = polynomial on the open ramp -/

theorem chiC_eventuallyEq {v s : ℝ} (h0 : 0 < (s - Real.log 253 - v) / ell1)
    (h1 : (s - Real.log 253 - v) / ell1 < 1) : chiC v =ᶠ[𝓝 s] chiO v := by
  have hc : ContinuousAt (fun x => (x - Real.log 253 - v) / ell1) s := by fun_prop
  have hU : ∀ᶠ x in 𝓝 s, (x - Real.log 253 - v) / ell1 ∈ Ioo (0 : ℝ) 1 :=
    hc.eventually (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)
  filter_upwards [hU] with x hx
  simp only [chiC, chiO, LemmaO.sstep, LemmaO.clamp01_of_mem hx.1.le hx.2.le, uS, LemmaO.sPoly]

theorem iteratedDeriv_chiC_eq {v s : ℝ} (h0 : 0 < (s - Real.log 253 - v) / ell1)
    (h1 : (s - Real.log 253 - v) / ell1 < 1) (k : ℕ) :
    iteratedDeriv k (chiC v) s = iteratedDeriv k (chiO v) s :=
  Filter.EventuallyEq.iteratedDeriv_eq k (chiC_eventuallyEq h0 h1)

theorem iteratedDeriv_chiSqC_eq {v s : ℝ} (h0 : 0 < (s - Real.log 253 - v) / ell1)
    (h1 : (s - Real.log 253 - v) / ell1 < 1) (k : ℕ) :
    iteratedDeriv k (fun x => chiC v x ^ 2) s = iteratedDeriv k (chiSqO v) s := by
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [chiC_eventuallyEq h0 h1] with x hx
  simp only [chiSqO, hx]

/-- The two ramp ends form a null set. -/
theorem ramp_ends_null (a b : ℝ) : MeasureTheory.volume ({a, b} : Set ℝ) = 0 :=
  (Set.toFinite _).measure_zero _

/-! ### (c), (e) the extended frame -/

/-- `OuterFrame` plus the two consumer hypotheses of REVIEW_QHO F-2:
* **(c)** `rho_ge56`: `ρ/λ ≥ 56` (the launch rule `y_c ≥ 56` for `τ ≥ τ_ρ`, `LU:96`), so the weight constants
  (sups over `WtDom`) apply on the outer ramp;
* **(e)** `s_open`: the point is on the **open** outer ramp (the consumer works a.e.; the ends are a null set,
  `ramp_ends_null`). -/
structure OuterFrame' (l1 l ρ g s : ℝ) : Prop extends OuterFrame l1 l ρ g where
  rho_ge56 : 56 * l ≤ ρ
  s_open : Real.log (253 * l1 / l) < s ∧ s < Real.log (379.5 * l1 / l)

theorem OuterFrame'.l1_pos {l1 l ρ g s : ℝ} (hF : OuterFrame' l1 l ρ g s) : 0 < l1 :=
  hF.lam_pos.trans_le hF.lam_le

theorem outerDom_of_frame' {l1 l ρ g s : ℝ} (hF : OuterFrame' l1 l ρ g s) :
    (s, Real.log (253 * l1 / ρ), g, Real.log (l1 / l)) ∈ OuterDom :=
  outerDom_of_frame hF.toOuterFrame hF.s_open.1.le hF.s_open.2.le

/-- The cutoff argument lies in `(0, 1)` on the open ramp. -/
theorem tOpen_of_frame' {l1 l ρ g s : ℝ} (hF : OuterFrame' l1 l ρ g s) :
    0 < (s - Real.log 253 - Real.log (l1 / l)) / ell1 ∧ (s - Real.log 253 - Real.log (l1 / l)) / ell1 < 1 := by
  have h1 := hF.s_open.1
  have h2 := hF.s_open.2
  rw [log_253_mul hF.lam_pos hF.l1_pos] at h1
  rw [log_3795_mul hF.lam_pos hF.l1_pos] at h2
  refine ⟨div_pos (by linarith) ell1_pos, (div_lt_one ell1_pos).2 (by linarith)⟩

/-- **(e)** On the open ramp all derivatives of the clamped `χ²` equal those of `chiSqO`. -/
theorem dchiSq_frame' {l1 l ρ g s : ℝ} (hF : OuterFrame' l1 l ρ g s) (k : ℕ) :
    iteratedDeriv k (fun x => chiC (Real.log (l1 / l)) x ^ 2) s = iteratedDeriv k (chiSqO (Real.log (l1 / l))) s :=
  iteratedDeriv_chiSqC_eq (tOpen_of_frame' hF).1 (tOpen_of_frame' hF).2 k

/-- **(c)** The weight-constant domain: `(s, ln(ρ/λ)) ∈ WtDom`. -/
theorem wtDom_of_frame' {l1 l ρ g s : ℝ} (hF : OuterFrame' l1 l ρ g s) : (s, Real.log (ρ / l)) ∈ WtDom := by
  have h1 := hF.s_open.1
  rw [log_253_mul hF.lam_pos hF.l1_pos] at h1
  have hv : 0 ≤ Real.log (l1 / l) := Real.log_nonneg ((one_le_div hF.lam_pos).2 hF.lam_le)
  have h28 : Real.log 28 ≤ Real.log 253 := Real.log_le_log (by norm_num) (by norm_num)
  refine ⟨by simp only; linarith, ?_⟩
  simp only
  exact Real.log_le_log (by norm_num) ((le_div_iff₀ hF.lam_pos).2 hF.rho_ge56)

/-! ### (d) the `z₁` bound -/

/-- `pU₁` is increasing in `y`: `pU₁(y) ≤ pU₁(379.5)` for `0 ≤ y ≤ 379.5`. -/
theorem pU1_mono {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 379.5) : pExp * cU * alpha1 * y ^ pExp ≤ T_pU1_3795 := by
  unfold T_pU1_3795
  have hc : 0 ≤ pExp * cU * alpha1 := by norm_num [pExp, cU, alpha1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h (by norm_num [pExp])) hc

/-- `pU₁(379.5) ≤ 0.0881284521` from the QLink conjunct `pU1_3795`.
@cert file=s1spec/step3nl_v4c_uexport/out/u_export.json key=fields/pU1_3795/raw raw=0.08812845206928496 lit=8.81284521e-2 dir=up kind=c -/
theorem pU1_3795_le (hQ : QLink QHair) : T_pU1_3795 ≤ 8.81284521e-2 := by
  have h := hQ.pU1_3795
  simp only [QHair] at h
  exact h

/-- **(d)** pad version: `|y f_y| ≤ 0.42016`, `0 ≤ b ≤ pU₁(379.5)` ⟹ `|y f_y − b| ≤ Z1R = 0.508289`. -/
theorem z1_abs_le_pad (hQ : QLink QHair) {a b : ℝ} (ha : |a| ≤ 0.42016) (hb0 : 0 ≤ b) (hb : b ≤ T_pU1_3795) :
    |a - b| ≤ 0.508289 := by
  have hp := pU1_3795_le hQ
  rw [abs_le] at ha ⊢
  constructor <;> linarith [ha.1, ha.2]

/-- **(d)** HEAD version: `|y f_y| ≤ 0.41974` (`Spec.zoneIIIBox_input`) ⟹ `|y f_y − b| ≤ 0.50787 ≤ Z1R`. -/
theorem z1_abs_le_head (hQ : QLink QHair) {a b : ℝ} (ha : |a| ≤ 0.41974) (hb0 : 0 ≤ b) (hb : b ≤ T_pU1_3795) :
    |a - b| ≤ 0.50787 := by
  have hp := pU1_3795_le hQ
  rw [abs_le] at ha ⊢
  constructor <;> linarith [ha.1, ha.2]

/-- **(d)** `z1 ≤ M₁ = 0.52` (footw_out uses the box `M₁ = 0.52`). -/
theorem OuterPad.z1_le_M1 {N : ℕ → ℝ} {bz z1 : ℝ} (hP : OuterPad N bz z1) : z1 ≤ 0.52 :=
  hP.z1_le.trans (by norm_num)

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.thPhiOut_le_DPO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thPhiOut_le_DPO

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.abs_deriv_chiC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abs_deriv_chiC_le

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.dchiSq_frame'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dchiSq_frame'

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.wtDom_of_frame'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wtDom_of_frame'

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.z1_abs_le_pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms z1_abs_le_pad

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.NumUHair.ramp_ends_null' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ramp_ends_null

end CWFlow.Hairclip.Step3.LemmaU.NumUHair
