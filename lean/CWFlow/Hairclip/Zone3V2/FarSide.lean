import CWFlow.Hairclip.Zone3V2.FarMk

/-!
# Zone III v2, unit Z5c (far regime), part 3: ray order on a `t₁` arc and the side members

Unit Z5CP. `t1_order_ray`: along the `t₁` arc of a member whose axis is within slope `½` of `s·rayDir`, the
parameter order is the order of `s·Yh`. `side_mem`: a parameter of the base's `t₁` arc whose `ξ` differs from the
centre's by `≤ 145 λ₁` is a centre of the far family or of its mirror about `θend`, unless two points `150 λ₁` apart
(the chart points `490`, `640`, or their mirrors) lie in that portion of the arc (impossible: diameter
`≤ √1.0064·145 < 150`). `fullFam`: (H5), B4 and the member deviations on `farCentres ∪ reflectSet θend farCentres`.
-/

open Set Real Filter Topology MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open CWFlow.Curve CWFlow.Hairclip CWFlow.Hairclip.Chart Step3 H6
open CWFlow.Hairclip.Gauge (Cyl GraphArc graphFn xiOf)
open CWFlow.Hairclip.LemmaO (dx HypA HypI Params)

variable {S : Shrinker} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θ₀ : ℝ} {B : BSData} {τ' t : ℝ}

/-- **Ray order on a `t₁` arc.** -/
theorem t1_order_ray (hP : PathData S γ θ₀ B τ') {s : ℝ} (hs : s = 1 ∨ s = -1) (hγ : IsCDF I γ)
    (hsub : Icc B.t1 t ⊆ I) (hlt : B.t1 < t) {C : Cyl} {um up : ℝ → ℝ} {F : OFamily} {a b : ℝ}
    (hJ : GraphArc γ C B.t1 t um up) (hma : um B.t1 = a) (hpb : up B.t1 = b) (hD : OData F γ C B.t1 a b)
    (hs0 : F.s0 ≤ 0.08) (hq0 : 0 < (C.e * conj ((s : ℂ) * S.rayDir)).re)
    (hq : |(C.e * conj ((s : ℂ) * S.rayDir)).im| ≤ 1 / 2 * (C.e * conj ((s : ℂ) * S.rayDir)).re)
    {u1 u2 : ℝ} (hu1 : u1 ∈ Icc (um B.t1) (up B.t1)) (hu2 : u2 ∈ Icc (um B.t1) (up B.t1))
    (h : 0 < s * (Yh S B (γ (B.t1, u1)) - Yh S B (γ (B.t1, u2)))) : u2 < u1 := by
  have hl := pd_lam1 hP
  by_contra hc; push Not at hc
  have hξ := (t1_xi_mono hJ hlt.le).monotoneOn hu1 hu2 hc
  have heta := t1_eta_lip hγ hsub hlt hJ hma hpb hD hs0 hu1 hu2
  have hid := xi_sub_eq_of_cyl C (dCyl S B s hs) (γ (B.t1, u1)) (γ (B.t1, u2))
  rw [dCyl_xi hl hs, dCyl_xi hl hs] at hid
  have hE : (dCyl S B s hs).e = (s : ℂ) * S.rayDir := rfl
  rw [hE] at hid
  set Δξ := C.xi (γ (B.t1, u1)) - C.xi (γ (B.t1, u2))
  set Δη := C.eta (γ (B.t1, u1)) - C.eta (γ (B.t1, u2))
  set qr := (C.e * conj ((s : ℂ) * S.rayDir)).re
  set qi := (C.e * conj ((s : ℂ) * S.rayDir)).im
  have hΔξ : Δξ ≤ 0 := by simp only [Δξ]; linarith
  rw [abs_of_nonpos (by linarith : Δξ ≤ 0)] at heta
  have hb : |Δη * qi| ≤ (0.08 * -Δξ) * (1 / 2 * qr) := by
    rw [abs_mul]; exact mul_le_mul heta hq (abs_nonneg _) (by linarith)
  have hb' := (abs_le.1 hb).1
  have hlhs : 0 < B.lam1 * (s * (Yh S B (γ (B.t1, u1)) - Yh S B (γ (B.t1, u2)))) := mul_pos hl h
  have : s * (B.lam1 * Yh S B (γ (B.t1, u1))) - s * (B.lam1 * Yh S B (γ (B.t1, u2))) =
      B.lam1 * (s * (Yh S B (γ (B.t1, u1)) - Yh S B (γ (B.t1, u2)))) := by ring
  rw [this] at hid
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hΔξ hq0.le]

/-- **Side members are centres of the far family or of its mirror.** -/
theorem side_mem (hP : PathData S γ θ₀ B τ') (hR : ReflAbout I γ B.θend) (hγ : IsCDF I γ)
    (hsub : Icc B.t1 t ⊆ I) (hlt : B.t1 < t) {C : Cyl} {um up : ℝ → ℝ} {a b : ℝ}
    (hJ : GraphArc γ C B.t1 t um up) (hma : um B.t1 = a) (hpb : up B.t1 = b) (hD : OData farFam γ C B.t1 a b)
    {θF θ' : ℝ} (hF : θF ∈ Icc (um B.t1) (up B.t1)) (h' : θ' ∈ Icc (um B.t1) (up B.t1))
    (h145 : |C.xi (γ (B.t1, θ')) - C.xi (γ (B.t1, θF))| ≤ 145 * B.lam1)
    (hord : θ' ∈ uIcc (B.ϑ₁ 490) B.θend ∨ 2 * B.θend - θ' ∈ uIcc (B.ϑ₁ 490) B.θend ∨
      (B.ϑ₁ 490 ∈ uIcc θF θ' ∧ B.ϑ₁ 640 ∈ uIcc θF θ') ∨
      (2 * B.θend - B.ϑ₁ 490 ∈ uIcc θF θ' ∧ 2 * B.θend - B.ϑ₁ 640 ∈ uIcc θF θ')) :
    θ' ∈ farCentres B.ϑ₁ B.θend ∪ reflectSet B.θend (farCentres B.ϑ₁ B.θend) := by
  have hl := pd_lam1 hP
  have ht1I : B.t1 ∈ I := hsub ⟨le_rfl, hlt.le⟩
  have hs0 : farFam.s0 ≤ 0.08 := by norm_num [farFam]
  have h490 : (490 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have h640 : (640 : ℝ) ∈ Icc yG0 700 := ⟨by norm_num [yG0], by norm_num⟩
  have hd := chart_dist hP h490 h640
  rw [show |(490 : ℝ) - 640| = 150 by norm_num, mul_comm] at hd
  have hvw : |C.xi (γ (B.t1, θF)) - C.xi (γ (B.t1, θ'))| ≤ 145 * B.lam1 := by rwa [abs_sub_comm]
  unfold farCentres farR0
  rcases hord with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (mem_reflectSet_of h)
  · exact (t1_no_far_pair hγ hsub hlt hJ hma hpb hD hs0 hl hF h' hvw h1 h2 hd).elim
  · refine (t1_no_far_pair hγ hsub hlt hJ hma hpb hD hs0 hl hF h' hvw h1 h2 ?_).elim
    rw [hR B.t1 ht1I, hR B.t1 ht1I, ← map_sub, Complex.norm_conj]
    exact hd

/-- (H5), B4 and the member deviations of the far family on `farCentres ∪ reflectSet θend farCentres`. -/
theorem fullFam (hγ : IsCDF I γ) (hsym : U1.SymAbout I γ θ₀) (hend : B.θend = θ₀ + π ∨ B.θend = θ₀ - π)
    (hsub : Icc B.t1 t ⊆ I) (htt : B.t1 ≤ t)
    (h5 : OHandOff farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend))
    (hB : OApriori farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) t)
    (hD : MemberDev farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend) t devF) :
    OHandOff farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend ∪ reflectSet B.θend (farCentres B.ϑ₁ B.θend)) ∧
    OApriori farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend ∪ reflectSet B.θend (farCentres B.ϑ₁ B.θend)) t ∧
    MemberDev farFam γ B.t1 B.lam1 (farCentres B.ϑ₁ B.θend ∪ reflectSet B.θend (farCentres B.ϑ₁ B.θend)) t
      devF := by
  obtain ⟨m1, m2, m3⟩ := mirror_end (F := farFam) (t₁ := B.t1) (lam1 := B.lam1) (t := t)
    (Θ := farCentres B.ϑ₁ B.θend) (d := devF) hγ hsub htt hsym hend
  have r1 := m1 h5; have r2 := m2 hB; have r3 := m3 hD
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rcases hθ with h | h; exacts [h5 θ h, r1 θ h]
  · rcases hθ with h | h; exacts [hB θ h, r2 θ h]
  · rcases hθ with h | h; exacts [hD θ h, r3 θ h]

end CWFlow.Hairclip.Zone3V2.Cone
