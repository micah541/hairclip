import CWFlow.Hairclip.P2.Coer

/-!
# P2: the level-0 inequality at one time (unit P2L1; KC2 + KC4 + cut-off)

The left side is `½ d/dτ ∫ w ζ(x/ℓ)² u²` once differentiation under the integral is justified (KC3).  Scale law with feedback constant `K'`,
certificate with constant `K < K'` for the test function `ζ u`.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

theorem level0_ineq {X : ℝ} {r ph ph1 z z1 z2 : ℝ → ℝ} {k u : ℕ → ℝ → ℝ} {c l l' r0 K K' : ℝ} {th : ℝ → ℝ}
    {M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {ρ uτ : ℝ → ℝ} (hX : 0 ≤ X) (hw : LogWgt X r ph ph1) (hk : Jet 3 X k) (hu : Jet 4 X u)
    (h0 : u 0 0 = 0) (h2 : u 2 0 = 0)
    -- the cut-off
    (hz : ∀ x ∈ Icc 0 X, HasDerivAt z (z1 x) x) (hz1 : ∀ x ∈ Icc 0 X, HasDerivAt z1 (z2 x) x) (hz2 : ContinuousOn z2 (Icc 0 X))
    (zX : z X = 0) (z1X : z1 X = 0) (hzz : ∀ x ∈ Icc 0 X, z x * z1 x ≤ 0) (hl : 0 < l)
    (hD : ∀ x ∈ Icc 0 X, z x * z1 x ≠ 0 → Qf k x + x * (l' - c * l + Qf k l) / l ≤ x * Qf k l / l)
    -- the certificate and the feedback constant
    (hC : RicCert X r ph ph1 k c r0 K th M dM) (hK : K < K') (hρ : ContinuousOn ρ (Icc 0 X))
    -- the error equation with `c_true - c = K' g`
    (hE : ∀ x ∈ Icc 0 X, uτ x = Lop k u c x - K' * gf (fun x => wA r x * z x ^ 2) k u X * x * (k 0 x + u 1 x) + Nop k u x - ρ x) :
    (∫ x in (0 : ℝ)..X, wA r x * z x ^ 2 * u 0 x * uτ x)
        + 1 / 2 * (∫ x in (0 : ℝ)..X, wA r x * (-(2 * z x * z1 x) * (x * l' / l)) * u 0 x ^ 2) ≤
      -(∫ x in (0 : ℝ)..X, th x * (wA r x * zjet z z1 z2 u 2 x ^ 2)) - r0 * (∫ x in (0 : ℝ)..X, wA r x * zjet z z1 z2 u 0 x ^ 2)
        + K * K' / (K' - K) * (gf (wA r) k (zjet z z1 z2 u) X - gf (fun x => wA r x * z x ^ 2) k u X) ^ 2
        + (∫ x in (0 : ℝ)..X, Com (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k (zjet z z1 z2 u)) x)
        + K' * gf (fun x => wA r x * z x ^ 2) k u X / 2 *
            (∫ x in (0 : ℝ)..X, (wA r x * z x ^ 2 + x * (wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x))) * u 0 x ^ 2)
        + (∫ x in (0 : ℝ)..X, NLint (fun x => wA r x * z x ^ 2) (fun x => wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) k u x)
        + ∫ x in (0 : ℝ)..X, (∫ y in (0 : ℝ)..x, ρ y) *
            ((wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x)) * u 0 x + wA r x * z x ^ 2 * u 1 x) := by
  have hW := cut_wgt hw.wgt hz hz1 hz2
  have hu2 := hu.two (by norm_num)
  have hv := zjet_jet hz hz1 hz2 hu2
  have zc : ContinuousOn z (Icc 0 X) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have z1c : ContinuousOn z1 (Icc 0 X) := fun x hx => (hz1 x hx).continuousAt.continuousWithinAt
  have w0 := hw.wgt.cont
  have u0 := hu.cont (j := 0) (by norm_num)
  have q := Qf_cont hX hk
  have hid := level0_identity (c := c) (K := K') (Wτ := fun x => wA r x * (-(2 * z x * z1 x) * (x * l' / l))) hX hW hk hu h0 h2
    (by simp [zX]) (by simp [zX]) hρ hE
  have hco := coer_of_tables hX hw hk hC hv (by simp [zjet, h0]) (by simp [zjet, zX]) (by simp [zjet, zX, z1X])
  set v := zjet z z1 z2 u with hvd
  set W : ℝ → ℝ := fun x => wA r x * z x ^ 2 with hWd
  set W1 : ℝ → ℝ := fun x => wA1 r ph x * z x ^ 2 + wA r x * (2 * z x * z1 x) with hW1d
  set W2 : ℝ → ℝ := fun x => wA2 r ph ph1 x * z x ^ 2 + 2 * wA1 r ph x * (2 * z x * z1 x) + wA r x * (2 * (z1 x ^ 2 + z x * z2 x)) with hW2d
  -- integrability
  have iA : IntervalIntegrable (Fint W W1 W2 k c u (Vf k u)) volume 0 X := ii_of hX (Fint_int hX hW hk hu2 (Vf_cont hX hk u0))
  have iB : IntervalIntegrable (Fint (wA r) (wA1 r ph) (wA2 r ph ph1) k c v (Vf k v)) volume 0 X :=
    ii_of hX (Fint_int hX hw.wgt hk hv (Vf_cont hX hk (hv.cont (j := 0) (by norm_num))))
  have iT : IntervalIntegrable (fun x => wA r x * (z x * z1 x) * (c * x - Qf k x) * u 0 x ^ 2) volume 0 X :=
    ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have iM : IntervalIntegrable (fun x => wA r x * (-(2 * z x * z1 x) * (x * l' / l)) * u 0 x ^ 2) volume 0 X :=
    ContinuousOn.intervalIntegrable_of_Icc hX (by fun_prop)
  have hpt := fun x => form_cut_point (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k v) c x
  have iC : IntervalIntegrable (Com (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k v)) volume 0 X := by
    refine (((iA.sub iB).sub iT)).congr fun x _ => ?_
    have h3 : Fint W W1 W2 k c u (Vf k u) x = _ := hpt x
    simp only [h3, ← hvd]
    ring
  have hF : (∫ x in (0 : ℝ)..X, Fint W W1 W2 k c u (Vf k u) x) =
      (∫ x in (0 : ℝ)..X, Fint (wA r) (wA1 r ph) (wA2 r ph ph1) k c v (Vf k v) x)
        + (∫ x in (0 : ℝ)..X, Com (wA r) (wA1 r ph) (wA2 r ph ph1) z z1 z2 k u (Vf k u) (Vf k v) x)
        + ∫ x in (0 : ℝ)..X, wA r x * (z x * z1 x) * (c * x - Qf k x) * u 0 x ^ 2 := by
    rw [← intervalIntegral.integral_add iB iC, ← intervalIntegral.integral_add (iB.add iC) iT]
    exact intervalIntegral.integral_congr fun x _ => hpt x
  have hmove : (∫ x in (0 : ℝ)..X, wA r x * (z x * z1 x) * (c * x - Qf k x) * u 0 x ^ 2)
      + 1 / 2 * (∫ x in (0 : ℝ)..X, wA r x * (-(2 * z x * z1 x) * (x * l' / l)) * u 0 x ^ 2) ≤ 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iT (iM.const_mul _)]
    refine neg_nonneg.1 ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hX fun x hx => neg_nonneg.2 ?_
    have hw0 : 0 ≤ wA r x := sq_nonneg _
    by_cases hzx : z x * z1 x = 0
    · have e : 2 * z x * z1 x = 0 := by linarith
      simp [hzx, e]
    · have h3 := mul_nonpos_of_nonpos_of_nonneg (moving_nonpos hw0 (hzz x hx) hl (hD x hx hzx)) (sq_nonneg (u 0 x))
      linarith
  have hsplit := feedback_split (a := gf (wA r) k v X) (e := gf (wA r) k v X - gf W k u X) hK
  rw [sub_sub_cancel] at hsplit
  rw [hid, hF]
  linarith

/-- info: 'CWFlow.Hairclip.P2.level0_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level0_ineq

end CWFlow.Hairclip.P2
