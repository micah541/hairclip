import CWFlow.Hairclip.ThetaL.R7Alg
import CWFlow.Hairclip.ThetaL.Main

/-!
# THETA7: the fields `proj123`, `q2lead` (`NumSpectral`), `gb` (`NumMod`), `qfull` (`NumModE0`) from `SpecCert`

Hypotheses: `SpecCert` (34 integrals of explicit functions; no test function), `D.f3` continuous, the tip range, and for
the constants `0 ≤ N3P`, `0 < MODE2`, `0 < Qfull` (true for `modC`, `e02C`).
-/

open Set MeasureTheory intervalIntegral

noncomputable section

namespace CWFlow.Hairclip.ThetaL

open CWFlow.Hairclip.Step3 CWFlow.Hairclip.GraphOp CWFlow.Hairclip.EIS CWFlow.Hairclip.E02S CWFlow.Hairclip.EI
  CWFlow.Hairclip.K6 CWFlow.Hairclip.ModM CWFlow.Hairclip.ModM.BDf

variable {S : Shrinker} {D : SlowData}

/-! ### The fixed functions are measurable and bounded off a finite set -/

theorem BB_rAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) : BB S.xChi1 (rAdj S fun x => S.chi x * ψ x) := by
  have hg : BD univ 0 S.xChi1 ({S.xChi0, S.xChi1} : Finset ℝ) 4 (fun y => rho y * (S.chi y * ψ y)) :=
    bd_mul isOpen_univ (subset_univ _) 4
      (bd_of_contDiffOn isOpen_univ (subset_univ _) 4 (contDiff_infty.1 contDiff_rhoX 4).contDiffOn) (bd_chi_mul S hψ)
  have gc : ∀ j < 4, Continuous (iteratedDeriv j fun y => rho y * (S.chi y * ψ y)) := fun j hj =>
    continuousOn_univ.1 (bd_contOn_iter hg hj)
  have g0 : Continuous fun y => rho y * (S.chi y * ψ y) := by simpa using gc 0 (by norm_num)
  obtain ⟨M, hM⟩ := bd_top hg
  have h4 : BB S.xChi1 (iteratedDeriv 4 fun y => rho y * (S.chi y * ψ y)) :=
    ⟨(measurable_iteratedDeriv_succ _ 3).aestronglyMeasurable, _, M, hM⟩
  have ck := K6.continuous_k S; have cm := K6.continuous_m S; have cq := K6.continuous_q S
  have g1 := gc 1 (by norm_num); have g2 := gc 2 (by norm_num)
  have hc : BB S.xChi1 fun x => -S.k x ^ 2 * iteratedDeriv 2 (fun y => rho y * (S.chi y * ψ y)) x
      + (S.k x * S.m x + S.q x / 4) * iteratedDeriv 1 (fun y => rho y * (S.chi y * ψ y)) x
      + rho x * (S.chi x * ψ x) / 2 := BB.of_cont (by fun_prop)
  have hr : BB S.xChi1 fun x => (rho x)⁻¹ := BB.of_cont (continuous_rhoE.inv₀ fun x => (rho_pos x).ne')
  have h := ((h4.const_mul (-1)).add hc).mul hr
  refine (congrArg (BB S.xChi1) (funext fun x => ?_)).mp h
  simp only [rAdj, LstA]; ring

theorem BB_sAdj {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) : BB S.xChi1 (sAdj fun x => S.chi x * ψ x) := by
  have hw : BD univ 0 S.xChi1 ({S.xChi0, S.xChi1} : Finset ℝ) 2
      (fun y => rho y * iteratedDeriv 2 (fun x => S.chi x * ψ x) y) :=
    bd_mul isOpen_univ (subset_univ _) 2
      (bd_of_contDiffOn isOpen_univ (subset_univ _) 2 (contDiff_infty.1 contDiff_rhoX 2).contDiffOn)
      (bd_iter2 (bd_chi_mul S hψ))
  obtain ⟨M, hM⟩ := bd_top hw
  have h2 : BB S.xChi1 (iteratedDeriv 2 fun y => rho y * iteratedDeriv 2 (fun x => S.chi x * ψ x) y) :=
    ⟨(measurable_iteratedDeriv_succ _ 1).aestronglyMeasurable, _, M, hM⟩
  have hr : BB S.xChi1 fun x => (rho x)⁻¹ := BB.of_cont (continuous_rhoE.inv₀ fun x => (rho_pos x).ne')
  exact h2.mul hr

theorem cont_p4 (S : Shrinker) : ContDiff ℝ 4 S.p := contDiff_infty.1 (contDiff_pX S) 4
theorem cont_psi24 (S : Shrinker) : ContDiff ℝ 4 (psi2 S) := contDiff_infty.1 (contDiff_psi2X S) 4

theorem bbs (hf3 : Continuous D.f3) : BBs S D where
  f1 := BB.of_cont (continuous_f1 S)
  f2 := BB.of_cont (continuous_f2 S)
  f3 := BB.of_cont hf3
  r1 := BB_rAdj (cont_p4 S)
  r2 := BB_rAdj (cont_psi24 S)

theorem cont_chi (S : Shrinker) : Continuous S.chi := (EI.contDiff_chi S).continuous
theorem cont_g0 (S : Shrinker) (D : SlowData) : Continuous (g0 S D) :=
  (cont_chi S).mul D.psi3_contDiff.continuous
theorem cont_gA (S : Shrinker) (D : SlowData) : Continuous (gA S D) :=
  (cont_chi S).mul (D.psi3_contDiff.continuous.sub
    ((K6.continuous_q S).mul (D.psi3_contDiff.continuous_deriv (by norm_num))))
theorem cont_gB (S : Shrinker) (D : SlowData) : Continuous (gB S D) :=
  ((cont_chi S).mul (D.psi3_contDiff.continuous_deriv (by norm_num))).mul (EIMod.continuous_cosTh S)

theorem xChi1_nn (hhi : S.sigmaTip ≤ -2.249) : 0 ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith

theorem BB_v {v : ℝ → ℝ} (hv : SpecClass S v) : BB S.xChi1 v :=
  BB.of_contOn (hv.c3.continuousOn.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

/-! ### `proj123` -/

theorem proj123_of_cert {C : ModC} {C2 : E02C} (hN : 0 ≤ C2.N3P) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)
    (h : SpecCert S D C C2) (v : ℝ → ℝ) (hv : SpecClass S v) (hp : Perp123 S D v) :
    |ipRho S (g0 S D) v| ≤ C2.N3P * nrm S v := by
  have hb := xChi1_nn hhi
  have B : BBs S D := bbs hf3
  have hv' := BB_v hv
  obtain ⟨c1, c2, c3⟩ := hp
  have hg : BB S.xChi1 (g0 S D) := BB.of_cont (cont_g0 S D)
  have key : ∀ x1 x2 x3 : ℝ, BB S.xChi1 (fun x => g0 S D x - (x1 * f1 S x + x2 * f2 S x + x3 * D.f3 x)) ∧
      ipRho S v (fun x => g0 S D x - (x1 * f1 S x + x2 * f2 S x + x3 * D.f3 x)) = ipRho S v (g0 S D) := by
    intro x1 x2 x3
    have e : (fun x => g0 S D x - (x1 * f1 S x + x2 * f2 S x + x3 * D.f3 x))
        = corr S D (g0 S D) 0 0 (-x1) (-x2) (-x3) := by
      funext x; simp only [corr]; ring
    rw [e]
    refine ⟨corr_BB B hg _ _ _ _ _, ?_⟩
    rw [ip_corr hb B hv' hg _ _ _ _ _ c1 c2 (by rw [c3, mul_zero])]; ring
  have k2 : ipRho S v (cProj S D) = ipRho S v (g0 S D) := (key _ _ _).2
  have k1 : BB S.xChi1 (cProj S D) := (key _ _ _).1
  have hc := ip_cs hb hv' k1
  rw [k2] at hc
  have h0 := norm_nonneg' hb (S := S) v
  rw [ip_comm, nrm]
  refine Real.abs_le_sqrt (y := normRhoSq S v * C2.N3P ^ 2) (hc.trans (mul_le_mul_of_nonneg_left h.proj h0)) |>.trans_eq ?_
  rw [Real.sqrt_mul h0, Real.sqrt_sq hN, mul_comm]

/-! ### `gb` -/

theorem gb_of_cert {C : ModC} {C2 : E02C} (hlo : -2.25 ≤ S.sigmaTip) (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3)
    (h : SpecCert S D C C2) :
    ∃ G' : ℝ × ℝ × ℝ, Mem G'.1 C.gp00lo C.gp00hi ∧ Mem G'.2.1 C.gp01lo C.gp01hi ∧ Mem G'.2.2 C.gp11lo C.gp11hi ∧
    ∀ v, SpecClass S v → ipRho S v (f1 S) = 0 → ipRho S v (f2 S) = 0 → ∀ h1 h2 : ℝ,
      (h1 * ipRho S (LAt S v) (f1 S) + h2 * ipRho S (LAt S v) (f2 S)) ^ 2
        ≤ (G'.1 * h1 ^ 2 + 2 * G'.2.1 * (h1 * h2) + G'.2.2 * h2 ^ 2) * normRhoSq S v := by
  refine ⟨(ipRho S (cGb1 S) (cGb1 S), ipRho S (cGb1 S) (cGb2 S), ipRho S (cGb2 S) (cGb2 S)), h.gb00, h.gb01, h.gb11, ?_⟩
  intro v hv c1 c2 h1 h2
  have hb := xChi1_nn hhi
  have B : BBs S D := bbs hf3
  have hv' := BB_v hv
  have key : ∀ {r : ℝ → ℝ}, BB S.xChi1 r → ∀ x1 x2 : ℝ, BB S.xChi1 (fun x => r x - (x1 * f1 S x + x2 * f2 S x)) ∧
      ipRho S v (fun x => r x - (x1 * f1 S x + x2 * f2 S x)) = ipRho S v r := by
    intro r hr x1 x2
    have e : (fun x => r x - (x1 * f1 S x + x2 * f2 S x)) = corr S D r 0 0 (-x1) (-x2) 0 := by
      funext x; simp only [corr]; ring
    rw [e]
    refine ⟨corr_BB B hr _ _ _ _ _, ?_⟩
    rw [ip_corr hb B hv' hr _ _ _ _ _ c1 c2 (zero_mul _)]; ring
  have b1 : BB S.xChi1 (cGb1 S) := (key B.r1 _ _).1
  have b2 : BB S.xChi1 (cGb2 S) := (key B.r2 _ _).1
  have i1 : ipRho S v (cGb1 S) = ipRho S v (rAdj S (f1 S)) := (key B.r1 _ _).2
  have i2 : ipRho S v (cGb2 S) = ipRho S v (rAdj S (f2 S)) := (key B.r2 _ _).2
  have hc := ip_cs hb hv' ((b1.const_mul h1).add (b2.const_mul h2))
  rw [ip_lin hb hv' b1 b2, norm_lin hb b1 b2, i1, i2, norm_eq_ip (cGb1 S), norm_eq_ip (cGb2 S)] at hc
  rw [adjoint_f1 hlo hhi hv, adjoint_f2 hlo hhi hv]
  refine hc.trans_eq ?_
  ring

/-! ### `q2lead` -/

theorem q2lead_of_cert {C : ModC} {C2 : E02C} (hM : 0 < C2.MODE2) (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3) (h : SpecCert S D C C2) (v : ℝ → ℝ) (hv : SpecClass S v)
    (c1 : ipRho S v (f1 S) = 0) (c2 : ipRho S v (f2 S) = 0) (y1 y2 : ℝ)
    (e1 : y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S))
    (e2 : y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S)) :
    -(y1 * ipRho S (f1 S) (Drho v)) - y2 * ipRho S (f2 S) (Drho v) ≤ C2.MODE2 * normRhoSq S v := by
  rw [adjoint_f1 hlo hhi hv] at e1
  rw [adjoint_f2 hlo hhi hv] at e2
  have := lead_bound (a1 := sAdj (f1 S)) (a2 := sAdj (f2 S)) (xChi1_nn hhi) (bbs hf3) (BB_v hv) (BB_sAdj (cont_p4 S)) (BB_sAdj (cont_psi24 S)) hM h.q2 c1 c2
    (by simp [mult_q2]) (by simp [mult_q2]) e1 e2
  rw [second_adjoint_f1 hhi hv, second_adjoint_f2 hhi hv]
  linarith [this]

/-! ### `qfull` -/

/-- An affine function on `[lo, hi]` is bounded by its values at the ends. -/
theorem affine_le {a b lo hi q c : ℝ} (hc : Mem c lo hi) (h1 : a + lo * b ≤ q) (h2 : a + hi * b ≤ q) :
    a + c * b ≤ q := by
  rcases le_total 0 b with hb | hb
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right hc.2 hb) a).trans h2
  · exact (add_le_add_right (mul_le_mul_of_nonpos_right hc.1 hb) a).trans h1

theorem qfull_of_cert {C : ModC} {C2 : E02C} (hQ : 0 < C.Qfull) (hlo : -2.25 ≤ S.sigmaTip)
    (hhi : S.sigmaTip ≤ -2.249) (hf3 : Continuous D.f3) (h : SpecCert S D C C2) (v : ℝ → ℝ) (hv : SpecClass S v)
    (hp : Perp123 S D v) (y1 y2 : ℝ)
    (e1 : y1 * ipRho S (f1 S) (f1 S) + y2 * ipRho S (f2 S) (f1 S) = ipRho S (LAt S v) (f1 S))
    (e2 : y1 * ipRho S (f1 S) (f2 S) + y2 * ipRho S (f2 S) (f2 S) = ipRho S (LAt S v) (f2 S))
    (c13 c23 : ℝ) (h13 : Mem c13 C.c13lo C.c13hi) (h23 : Mem c23 C.c23lo C.c23hi) :
    |-(y1 * ipRho S (gA S D) v) + y2 * ipRho S (gB S D) v + c13 * y1 * ipRho S (g0 S D) v
        + c23 * y2 * ipRho S (g0 S D) v| ≤ C.Qfull * normRhoSq S v := by
  have hb := xChi1_nn hhi
  have hv' := BB_v hv
  obtain ⟨c1, c2, c3⟩ := hp
  rw [adjoint_f1 hlo hhi hv] at e1
  rw [adjoint_f2 hlo hhi hv] at e2
  have g0B : BB S.xChi1 (g0 S D) := BB.of_cont (cont_g0 S D)
  have gAB : BB S.xChi1 (gA S D) := BB.of_cont (cont_gA S D)
  have gBB : BB S.xChi1 (gB S D) := BB.of_cont (cont_gB S D)
  have ea : ∀ sg c : ℝ, qA S D sg c = fun x => (-sg) * gA S D x + (sg * c) * g0 S D x := fun sg c => by
    funext x; simp only [qA]; ring
  have eb : ∀ sg c : ℝ, qB S D sg c = fun x => sg * gB S D x + (sg * c) * g0 S D x := fun sg c => by
    funext x; simp only [qB]; ring
  have key : ∀ {sg x1 x2 : ℝ} {m : Mult}, Lead S D C.Qfull (qA S D sg x1) (qB S D sg x2) m →
      (-sg * (-(y1 * ipRho S v (gA S D)) + y2 * ipRho S v (gB S D)) + x1 * (-sg * (y1 * ipRho S v (g0 S D))))
        + x2 * (-sg * (y2 * ipRho S v (g0 S D))) ≤ C.Qfull * normRhoSq S v := by
    intro sg x1 x2 m hL
    have hA : BB S.xChi1 (qA S D sg x1) := by rw [ea]; exact (gAB.const_mul _).add (g0B.const_mul _)
    have hB : BB S.xChi1 (qB S D sg x2) := by rw [eb]; exact (gBB.const_mul _).add (g0B.const_mul _)
    have l := lead_bound hb (bbs hf3) hv' hA hB hQ hL c1 c2 (by rw [c3, mul_zero]) (by rw [c3, mul_zero]) e1 e2
    rw [ea, eb, ip_lin hb hv' gAB g0B, ip_lin hb hv' gBB g0B] at l
    refine le_trans (le_of_eq ?_) l
    ring
  have box : ∀ {sg : ℝ} {m1 m2 m3 m4 : Mult}, Lead S D C.Qfull (qA S D sg C.c13lo) (qB S D sg C.c23lo) m1 →
      Lead S D C.Qfull (qA S D sg C.c13lo) (qB S D sg C.c23hi) m2 →
      Lead S D C.Qfull (qA S D sg C.c13hi) (qB S D sg C.c23lo) m3 →
      Lead S D C.Qfull (qA S D sg C.c13hi) (qB S D sg C.c23hi) m4 →
      (-sg * (-(y1 * ipRho S v (gA S D)) + y2 * ipRho S v (gB S D)) + c13 * (-sg * (y1 * ipRho S v (g0 S D))))
        + c23 * (-sg * (y2 * ipRho S v (g0 S D))) ≤ C.Qfull * normRhoSq S v := by
    intro sg m1 m2 m3 m4 l1 l2 l3 l4
    refine affine_le h23 ?_ ?_
    · have := affine_le (a := -sg * (-(y1 * ipRho S v (gA S D)) + y2 * ipRho S v (gB S D))
        + C.c23lo * (-sg * (y2 * ipRho S v (g0 S D)))) (b := -sg * (y1 * ipRho S v (g0 S D)))
        (q := C.Qfull * normRhoSq S v) h13 (by linarith [key l1]) (by linarith [key l3])
      linarith
    · have := affine_le (a := -sg * (-(y1 * ipRho S v (gA S D)) + y2 * ipRho S v (gB S D))
        + C.c23hi * (-sg * (y2 * ipRho S v (g0 S D)))) (b := -sg * (y1 * ipRho S v (g0 S D)))
        (q := C.Qfull * normRhoSq S v) h13 (by linarith [key l2]) (by linarith [key l4])
      linarith
  have p := box h.qf_pll h.qf_plh h.qf_phl h.qf_phh
  have n := box h.qf_nll h.qf_nlh h.qf_nhl h.qf_nhh
  rw [ip_comm (gA S D) v, ip_comm (gB S D) v, ip_comm (g0 S D) v, abs_le]
  constructor <;> linarith

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.ThetaL.proj123_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proj123_of_cert
/-- info: 'CWFlow.Hairclip.ThetaL.gb_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gb_of_cert
/-- info: 'CWFlow.Hairclip.ThetaL.q2lead_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms q2lead_of_cert
/-- info: 'CWFlow.Hairclip.ThetaL.qfull_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms qfull_of_cert

end CWFlow.Hairclip.ThetaL
