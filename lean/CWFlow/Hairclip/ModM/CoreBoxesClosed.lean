import CWFlow.Hairclip.ModM.ContSetM
import CWFlow.Hairclip.U1P.BmodC
import CWFlow.Hairclip.U1P.ContSetMod
import CWFlow.Hairclip.U1P.PInt

/-!
# Unit M (M3a): slab-closedness of `BmodM` (`bmodM_closed_zero`)

Extends `U1P.Bmod_closed_zero` (`BmodC.lean`) with the closedness of the four `CoreBoxes`
conditions (`e0box`, `jet16`, `d1core`, `ebox`) on every slab `slab s₀ s ℓ₀` (`ℓ₀ > 0`),
using `U1P.gs_limit_frame`, `U1P.local_GSo`, and `U1P.contOn_sliceIter`.

Both the `Icc t₀ Tend` form (`bmodM_closed_zero`, for any closed subinterval `Icc t₀ Tend ⊆ I`)
and the `Iend t₀ Tend` form (`bmodM_closed_zero_Iend`, `Tend : EReal`, matching `U1P.ContSetMod`)
are proved.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.ModM

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P

/-- Generic sequential closedness of `BmodM S D J γ θtip Λbar ∩ slab s₀ s ℓ₀` whenever `J ⊆ I`,
`ℓ₀ > 0`, and membership in `J` along `slab s₀ s ℓ₀` is preserved by limits. -/
theorem bmodM_closed_of (S : Shrinker) (D : Step3.SlowData) {I J : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {s₀ s ℓ₀ Λbar : ℝ} (hℓ₀ : 0 < ℓ₀) (hJI : J ⊆ I)
    (hJcl : ∀ {Pn : ℕ → P4} {Ps : P4},
      (∀ n, (Pn n).1 ∈ J ∧ Pn n ∈ slab s₀ s ℓ₀) → Tendsto Pn atTop (𝓝 Ps) → Ps.1 ∈ J) :
    IsClosed (BmodM S D J γ θtip Λbar ∩ slab s₀ s ℓ₀) := by
  have hσ1 : -28 < S.sigmaTip := by have := htip.1; linarith
  have hσ2 : S.sigmaTip ≤ 32 := by have := htip.2; linarith
  have hslab : IsClosed (slab s₀ s ℓ₀) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.comp continuous_snd)))
  refine IsSeqClosed.isClosed fun {Pn Ps} hmem hlim => ?_
  have hPs : Ps ∈ slab s₀ s ℓ₀ := hslab.mem_of_tendsto hlim (Eventually.of_forall fun n => (hmem n).2)
  have hPsJ : Ps.1 ∈ J := hJcl (fun n => ⟨(hmem n).1.2.1, (hmem n).2⟩) hlim
  have hI : Ps.1 ∈ I := hJI hPsJ
  have hl : 0 < Ps.2.1 := lt_of_lt_of_le hℓ₀ hPs.2.2
  have hGS : GSat S γ θtip (toFP Ps) :=
    gs_limit_frame S hγ hsym (q := fun n => tlx (Pn n)) (qs := tlx Ps)
      (continuous_tlx.tendsto _ |>.comp hlim) hI hl.ne' fun n => (hmem n).1.1.1
  have hOGS : tlx Ps ∈ OGS S I γ θtip := ⟨hI, hl, hGS.gso⟩
  have hOGSP : Ps ∈ OGSP S I γ θtip := hOGS
  obtain ⟨𝒩, v, 𝒰, h𝒩o, hq𝒩, -, hvo, hIv, h𝒰s, hgs⟩ := local_GSo S hγ hsym hOGS
  set Wl : P4 × ℝ → ℝ := fun p => 𝒰 (tlx p.1, p.2) - p.1.2.2.2 * D.psi3 p.2 - p.1.2.2.2 ^ 2 * D.h2 p.2 with hWl
  set U : Set P4 := tlx ⁻¹' 𝒩 with hU
  have hUo : IsOpen U := h𝒩o.preimage continuous_tlx
  have hPsU : Ps ∈ U := hq𝒩
  have hO : IsOpen (U ×ˢ v) := hUo.prod hvo
  have hα : ContDiff ℝ ∞ (fun p : P4 × ℝ => p.1.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hWls : ContDiffOn ℝ 4 Wl (U ×ˢ v) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : P4 × ℝ => 𝒰 (tlx p.1, p.2)) (U ×ˢ v) :=
      h𝒰s.comp ((contDiff_tlx.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun p hp => ⟨hp.1, hp.2⟩
    exact ((h1.of_le (Lift.natCast_le_infty 4)).sub ((hα.contDiffOn.of_le (Lift.natCast_le_infty 4)).mul
      (D.psi3_contDiff.comp contDiff_snd).contDiffOn)).sub (((hα.contDiffOn.of_le (Lift.natCast_le_infty 4)).pow 2).mul
      (D.h2_contDiff.comp contDiff_snd).contDiffOn)
  have hev : ∀ᶠ n in atTop, Pn n ∈ U := hlim (hUo.mem_nhds hPsU)
  have heqw : ∀ P ∈ U, ∀ x ∈ Icc (-XS) XS,
      wAt S D γ θtip P x = Wl (P, x) := by
    intro P hP x hx
    have h := hgs (tlx P) hP P.2.2.2 x hx
    have h' : gsU S γ θtip (toFP P) x = 𝒰 (tlx P, x) := h
    simp only [wAt, wOf, hWl, h']
  have heqo : ∀ P ∈ U, ∀ x ∈ Ioo (-60 : ℝ) 60,
      wAt S D γ θtip P x = Wl (P, x) := fun P hP x hx =>
    heqw P hP x (by unfold XS; exact Ioo_subset_Icc_self hx)
  have hclose : ∀ {Q : P4 → ℝ} {c : ℝ}, ContinuousAt Q Ps → (∀ᶠ n in atTop, Q (Pn n) ≤ c) → Q Ps ≤ c :=
    fun hQ h => le_of_tendsto (hQ.tendsto.comp hlim) h
  have hX0 : (0 : ℝ) ≤ S.xChi1 := by unfold Shrinker.xChi1; linarith
  have hXv : Icc (0 : ℝ) S.xChi1 ⊆ v := fun x hx =>
    hIv ⟨by unfold XS; linarith [hx.1], by have := htip.1; unfold Shrinker.xChi1 at hx; unfold XS; linarith [hx.2]⟩
  have hVv : Icc xIR0 xOR1 ⊆ v := fun x hx =>
    hIv ⟨by unfold XS xIR0 at *; linarith [hx.1], by unfold XS xOR1 at *; linarith [hx.2]⟩
  have hshape : ∀ j ≤ 2, ContinuousAt (fun P => shapeRhoSq S (fun x => Wl (P, x)) j) Ps := by
    intro j hj
    have hF : ContDiffOn ℝ (3 : ℕ) (fun p : P4 × ℝ => S.chi p.2 * Wl p) (U ×ˢ v) :=
      (((EI.contDiff_chi S).comp contDiff_snd).contDiffOn).mul (hWls.of_le (by norm_num))
    have hc := contOn_sliceIter hO j 3 _ hF (by omega)
    refine continuousAt_pint0 hUo hPsU hX0 (G := fun p => rho p.2 * iteratedDeriv j
      (wTilde S fun y => Wl (p.1, y)) p.2 ^ 2) ?_
    exact (EI.continuous_rho.comp continuous_snd).continuousOn.mul
      ((hc.mono (prod_mono le_rfl hXv)).pow 2)
  have hvsq : ∀ j ≤ 2, ContinuousAt (fun P => VSq (fun x => Wl (P, x)) j) Ps := by
    intro j hj
    have hF : ContDiffOn ℝ (3 : ℕ) (fun p : P4 × ℝ => zeta p.2 * fderiv ℝ Wl p (0, 1)) (U ×ˢ v) :=
      ((EI.contDiff_zeta.comp contDiff_snd).contDiffOn).mul
        ((hWls.fderiv_of_isOpen hO (m := (3 : ℕ)) (by exact_mod_cast (show (3 : ℕ) + 1 ≤ 4 by norm_num))).clm_apply
          contDiffOn_const)
    have hc := contOn_sliceIter hO j 3 _ hF (by omega)
    have hcongr : ∀ p ∈ U ×ˢ v, iteratedDeriv j (vOf fun y => Wl (p.1, y)) p.2 =
        iteratedDeriv j (fun y => zeta y * fderiv ℝ Wl (p.1, y) (0, 1)) p.2 := by
      intro p hp
      have hOs : IsOpen {y : ℝ | (p.1, y) ∈ U ×ˢ v} := hO.preimage (continuous_const.prodMk continuous_id)
      refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
      filter_upwards [hOs.mem_nhds (show (p.1, p.2) ∈ U ×ˢ v from hp)] with y hy
      have hd : DifferentiableAt ℝ Wl (p.1, y) := (hWls.contDiffAt (hO.mem_nhds hy)).differentiableAt (by norm_num)
      simp only [vOf, (sliceE hd).deriv]
    refine continuousAt_pint0 hUo hPsU (by norm_num [xIR0, xOR1]) (G := fun p => wW p.2 * iteratedDeriv j
      (vOf fun y => Wl (p.1, y)) p.2 ^ 2) ?_
    exact (K6.continuous_wW.comp continuous_snd).continuousOn.mul
      (((hc.mono (prod_mono le_rfl hVv)).congr fun p hp => hcongr p ⟨hp.1, hVv hp.2⟩).pow 2)
  have hjet : ∀ j ≤ 2, ∀ x ∈ v, ContinuousAt (fun P => iteratedDeriv j (fun y => Wl (P, y)) x) Ps := by
    intro j hj x hx
    have hc := contOn_sliceIter hO j 4 Wl hWls (by omega)
    have hm : ContinuousWithinAt (fun P : P4 => (P, x)) U Ps :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    have h1 : ContinuousWithinAt (fun P => iteratedDeriv j (fun y => Wl (P, y)) x) U Ps :=
      ContinuousWithinAt.comp (g := fun p : P4 × ℝ => iteratedDeriv j (fun y => Wl (p.1, y)) p.2)
        (f := fun P : P4 => (P, x)) (hc (Ps, x) ⟨hPsU, hx⟩) hm fun P hP => (⟨hP, hx⟩ : (P, x) ∈ U ×ˢ v)
    exact h1.continuousAt (hUo.mem_nhds hPsU)
  have hstripI : ∀ x ∈ Icc S.xChi0 S.xChi1, x ∈ Ioo (-XS) XS := fun x hx => by
    have := htip.1; have := htip.2; unfold Shrinker.xChi0 Shrinker.xChi1 at hx; unfold XS
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hD1 : ∀ P ∈ U, ∀ x ∈ Ioo (-XS) XS, wD1 (wAt S D γ θtip P) x =
      iteratedDeriv 1 (fun y => Wl (P, y)) x := by
    intro P hP x hx
    simp only [wD1, iteratedDeriv_one]
    rw [derivWithin_congr (fun y hy => heqw P hP y hy) (heqw P hP x (Ioo_subset_Icc_self hx)),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hD2 : ∀ P ∈ U, ∀ x ∈ Ioo (-XS) XS, wD2 (wAt S D γ θtip P) x =
      iteratedDeriv 2 (fun y => Wl (P, y)) x := by
    intro P hP x hx
    simp only [wD2]
    rw [iteratedDerivWithin_congr (fun y hy => heqw P hP y hy) (Ioo_subset_Icc_self hx),
      iteratedDerivWithin_Icc_interior 2 hx]
  have hDeriv : ∀ P ∈ U, ∀ x ∈ Ioo (-XS) XS, deriv (wAt S D γ θtip P) x =
      iteratedDeriv 1 (fun y => Wl (P, y)) x := by
    intro P hP x hx
    have hev_x : wAt S D γ θtip P =ᶠ[𝓝 x] fun y => Wl (P, y) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => heqw P hP y (Ioo_subset_Icc_self hy)
    rw [iteratedDeriv_one]
    exact hev_x.deriv_eq
  have hcl_jet : ∀ {j : ℕ}, j ≤ 2 → ∀ {x : ℝ}, x ∈ Ioo (-XS) XS →
      ∀ {c : ℝ} {g : P4 → ℝ}, (∀ P ∈ U, g P = iteratedDeriv j (fun y => Wl (P, y)) x) →
      (∀ n, |g (Pn n)| ≤ c) → |g Ps| ≤ c := by
    intro j hj x hx c g hg hb
    have hxv : x ∈ v := hIv (Ioo_subset_Icc_self hx)
    rw [hg Ps hPsU]
    exact hclose ((continuous_abs.continuousAt).comp (hjet j hj x hxv)) (by
      filter_upwards [hev] with n hn
      show |iteratedDeriv j (fun y => Wl (Pn n, y)) x| ≤ c
      rw [← hg _ hn]; exact hb n)
  have hcα : ContinuousAt (fun P : P4 => |P.2.2.2|) Ps :=
    (continuous_abs.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
  -- 1. `BmodSet`
  have hBmod : Ps ∈ BmodSet S D γ θtip Λbar := by
    refine ⟨hGS, ?_, ?_⟩
    · have hW : ∀ P ∈ U, ∀ j, shapeRhoSq S (wAt S D γ θtip P) j =
          shapeRhoSq S (fun x => Wl (P, x)) j := fun P hP j => shapeRhoSq_congr S hσ1 hσ2 (heqo P hP) j
      refine ⟨?_, ?_, ?_, fun x hx => ?_⟩
      · exact hclose hcα (Eventually.of_forall fun n => (hmem n).1.1.2.1.alpha)
      · erw [hW Ps hPsU 0]
        exact hclose (hshape 0 (by norm_num)) (by
          filter_upwards [hev] with n hn; erw [← hW _ hn 0]; exact (hmem n).1.1.2.1.A)
      · erw [hW Ps hPsU 1]
        exact hclose (hshape 1 (by norm_num)) (by
          filter_upwards [hev] with n hn; erw [← hW _ hn 1]; exact (hmem n).1.1.2.1.W1)
      · have hxI := hstripI x hx
        have h0 : ∀ P ∈ U, wAt S D γ θtip P x = iteratedDeriv 0 (fun y => Wl (P, y)) x :=
          fun P hP => by rw [iteratedDeriv_zero]; exact heqw P hP x (Ioo_subset_Icc_self hxI)
        exact ⟨hcl_jet (by norm_num) hxI h0 fun n => ((hmem n).1.1.2.1.strip x hx).1,
          hcl_jet (by norm_num) hxI (fun P hP => hD1 P hP x hxI) fun n => ((hmem n).1.1.2.1.strip x hx).2.1,
          hcl_jet (by norm_num) hxI (fun P hP => hD2 P hP x hxI) fun n => ((hmem n).1.1.2.1.strip x hx).2.2⟩
    · have hL : ∀ P ∈ U, LamOf S D P.2.2.2 (gsU S γ θtip (toFP P)) = Lam S (fun x => Wl (P, x)) :=
        fun P hP => Lam_congr S hσ1 hσ2 (heqo P hP)
      have hc : ContinuousAt (fun P => Lam S (fun x => Wl (P, x))) Ps := by
        unfold Lam energyE energyEI
        exact ((hshape 0 (by norm_num)).add (continuousAt_const.mul (hshape 2 le_rfl))).add
          (continuousAt_const.mul ((hvsq 0 (by norm_num)).add (continuousAt_const.mul (hvsq 2 le_rfl))))
      rw [hL Ps hPsU]
      exact hclose hc (by filter_upwards [hev] with n hn; rw [← hL _ hn]; exact (hmem n).1.1.2.2)
  -- 2. `{c_j = 0}`
  have hcMod : ∀ j : Fin 3, cMod S D γ θtip j Ps = 0 := by
    intro j
    have hc : ContinuousAt (cMod S D γ θtip j) Ps :=
      ((cMod_smooth S D hγ hsym htip hf3 j).contDiffAt ((OGSP_open S hγ hsym).mem_nhds hOGSP)).continuousAt
    exact tendsto_nhds_unique (hc.tendsto.comp hlim)
      (tendsto_const_nhds.congr fun n => ((hmem n).1.2.2.2.1 j).symm)
  -- 3. `CoreBoxes`
  have hx0_le : S.xChi0 ≤ 31.25 := by have := htip.1; unfold Shrinker.xChi0; linarith
  have hx1_le : S.xChi1 ≤ 34.25 := by have := htip.1; unfold Shrinker.xChi1; linarith
  have hx0_ge : 31.249 ≤ S.xChi0 := by have := htip.2; unfold Shrinker.xChi0; linarith
  have h0w : ∀ {x : ℝ}, x ∈ Ioo (-XS) XS →
      ∀ P ∈ U, wAt S D γ θtip P x = iteratedDeriv 0 (fun y => Wl (P, y)) x :=
    fun {x} hx P hP => by rw [iteratedDeriv_zero]; exact heqw P hP x (Ioo_subset_Icc_self hx)
  have hCore : CoreBoxes S Ps.2.2.2 (wAt S D γ θtip Ps) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `e0box`
      refine ⟨hclose hcα (Eventually.of_forall fun n => (hmem n).1.2.2.2.2.e0box.1), fun x hx => ?_⟩
      have hxI : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
      exact hcl_jet (by norm_num) hxI (h0w hxI) fun n => (hmem n).1.2.2.2.2.e0box.2 x hx
    · -- `jet16`
      intro x hx
      have hxI : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2]⟩
      exact ⟨hcl_jet (by norm_num) hxI (h0w hxI) fun n => ((hmem n).1.2.2.2.2.jet16 x hx).1,
        hcl_jet (by norm_num) hxI (fun P hP => hDeriv P hP x hxI) fun n => ((hmem n).1.2.2.2.2.jet16 x hx).2⟩
    · -- `d1core`
      intro x hx
      have hxI : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2, hx0_le]⟩
      exact hcl_jet (by norm_num) hxI (fun P hP => hDeriv P hP x hxI) fun n => (hmem n).1.2.2.2.2.d1core x hx
    · -- `ebox`
      refine ⟨hclose hcα (Eventually.of_forall fun n => (hmem n).1.2.2.2.2.ebox.1),
        fun x hx => ?_, fun x hx => ?_⟩
      · have hxI : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1], by unfold XS; linarith [hx.2, hx0_le]⟩
        exact hcl_jet (by norm_num) hxI (h0w hxI) fun n => (hmem n).1.2.2.2.2.ebox.2.1 x hx
      · have hxI : x ∈ Ioo (-XS) XS := ⟨by unfold XS; linarith [hx.1, hx0_ge], by unfold XS; linarith [hx.2, hx1_le]⟩
        exact hcl_jet (by norm_num) hxI (h0w hxI) fun n => (hmem n).1.2.2.2.2.ebox.2.2 x hx
  exact ⟨⟨hBmod, hPsJ, hl, hcMod, hCore⟩, hPs⟩

/-- `BmodM ∩ slab` is closed on a closed subinterval `Icc t₀ Tend ⊆ I` (with `ℓ₀ > 0`). -/
theorem bmodM_closed_zero (S : Shrinker) (D : SlowData5) {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (htip : SigmaTipBox S) (hf3 : Continuous D.f3)
    {t₀ Tend s₀ s ℓ₀ Λbar : ℝ} (hIsub : Icc t₀ Tend ⊆ I) (hℓ₀ : 0 < ℓ₀) :
    IsClosed (BmodM S D.toSlowData (Icc t₀ Tend) γ θtip Λbar ∩ slab s₀ s ℓ₀) :=
  bmodM_closed_of S D.toSlowData hγ hsym htip hf3 hℓ₀ hIsub fun {Pn Ps} hmem hlim =>
    isClosed_Icc.mem_of_tendsto (continuous_fst.tendsto _ |>.comp hlim) (Eventually.of_forall fun n => (hmem n).1)

/-- `BmodM ∩ slab` is closed on the open interval `Iend t₀ Tend` (`Tend : EReal`),
for every `ContSet.closed` slab `t₀ < s₀`, `(s : EReal) < Tend`, `0 < ℓ₀`. -/
theorem bmodM_closed_zero_Iend (S : Shrinker) (D : SlowData5) (t₀ : ℝ) (Tend : EReal)
    {γ : ℝ × ℝ → ℂ} {θtip : ℝ}
    (hγ : IsCDF (Iend t₀ Tend) γ) (hsym : SymAbout (Iend t₀ Tend) γ θtip) (htip : SigmaTipBox S)
    (hf3 : Continuous D.f3) {s₀ s ℓ₀ Λbar : ℝ}
    (hs₀ : t₀ < s₀) (hs : (s : EReal) < Tend) (hℓ₀ : 0 < ℓ₀) :
    IsClosed (BmodM S D.toSlowData (Iend t₀ Tend) γ θtip Λbar ∩ slab s₀ s ℓ₀) := by
  have hslab : IsClosed (slab s₀ s ℓ₀) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.comp continuous_snd)))
  exact bmodM_closed_of S D.toSlowData hγ hsym htip hf3 hℓ₀ Subset.rfl fun {Pn Ps} hmem hlim =>
    (slab_sub hs₀ hs hℓ₀ (hslab.mem_of_tendsto hlim (Eventually.of_forall fun n => (hmem n).2))).1

/-- info: 'CWFlow.Hairclip.ModM.bmodM_closed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bmodM_closed_zero

/-- info: 'CWFlow.Hairclip.ModM.bmodM_closed_zero_Iend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bmodM_closed_zero_Iend

end CWFlow.Hairclip.ModM
