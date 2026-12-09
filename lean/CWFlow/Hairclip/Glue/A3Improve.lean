import CWFlow.Hairclip.Glue.A3SAHyp
import CWFlow.Hairclip.SAD1.CoreChartProof
import CWFlow.Hairclip.LemmaU.Spec
import CWFlow.Hairclip.Glue.InitGapInst
import CWFlow.Hairclip.SAProof.LeafR2

/-!
# A3 (improve): the indices `.b2E`, `.b2core`, `.b3bc` of `improve_statement` for `bsCanon`

Track A3 of `TAKEOVER/LU_SCOPE/LU_SCOPE.md` §2.5 (A6/A7 for these indices). Every `σ < τ_mod` (incl. `σ = τ₁`).

* `.b2E`, `.b2core` (`improve_b2_bsCanon`): `SA_theorem_holdsT` (needs `NumD1`, `NumD1L2`) on `SAHypT`
  (`saHypT_bsCanon`, `Glue/A3SAHyp.lean`), modulo the **gap fields `SAGaps`** (`box_seg`, `box_out`, `outer`,
  `hjw_int`, `hjw`; explicit premise, for every `σ` with `BS(σ)`), with `N2 = N2supR2` (N2PAD padding of `N2supR`, `SA/ConstsR2.lean`), the leaf
  `SA_leaf_holdsR2`, and the B2′ rows at `0.6` (`HairConstsW2.core_*_06`; row `s1` with the true-reading factor
  `1 + 10⁻¹²`, gate `A3/gate`). Generic form `improve_b2_of_SAHypT` (any data with `SAHypT`).
* `saData_of_SAHypT`: Lemma U input `saData_input` from the same theorem ((a), (b)).
* `.b3bc` (`improve_b3bc_bsCanon`): `LemmaU.qB3bc_le_052` given the **U-crude energy bound along `bsCanon`**
  (`𝔈^ρ_j ≤ B̂_j` for launched centres) as premise `hE`; everything else (`λ`, regularity) is produced.
  `improve_b3bc_bsCanon_of_uCrude`: `hE` from `LemmaU.uCrude_statement` + `NumU` + the Lemma U inputs
  `UInputs`, of which `uInputs_bsCanon` produces all except `zoneIIIBox_input`, `rampNorms_input` (zone III) and
  the `SAGaps` that `saData_input` inherits.

No sorry/admit/axiom/native_decide. Records `writeup/lean_wp/TAKEOVER/A3/`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Glue.A3

open CWFlow.Curve CWFlow.Hairclip Step3 U1 U1P M1 EIS E02S Glue Traj

/-! ### Generic lemmas -/

/-- `|U(α, y)| ≤ c_U α₁ 60^p` for `|α| ≤ α₁`, `0 < y ≤ 60`. -/
theorem abs_Uprof_le60 {α y : ℝ} (hα : |α| ≤ alpha1) (hy0 : 0 < y) (hy : y ≤ 60) :
    |Uprof α y| ≤ cU * alpha1 * (60 : ℝ) ^ pExp := by
  have hc : (0 : ℝ) < cU := by norm_num [cU]
  have hp : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have hyp : y ^ pExp ≤ (60 : ℝ) ^ pExp := Real.rpow_le_rpow hy0.le hy hp
  have hyp0 : 0 ≤ y ^ pExp := Real.rpow_nonneg hy0.le _
  have ha0 : 0 ≤ alpha1 := (abs_nonneg α).trans hα
  unfold Uprof
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hyp0]
  calc cU * |α| * y ^ pExp ≤ cU * alpha1 * y ^ pExp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hc.le) hyp0
    _ ≤ cU * alpha1 * (60 : ℝ) ^ pExp := mul_le_mul_of_nonneg_left hyp (mul_nonneg hc.le ha0)

/-- **`y f_y = z^A_1 + p U(α, y)`** at `y ∈ (14, 700)` (`Ymax ≥ 700`, `f ∘ exp` smooth on `[ln 14, ln 700]`). -/
theorem fD_eq_vA {B : BSData} {τ y : ℝ} (hY : 700 ≤ B.Ymax τ) (hy : y ∈ Ioo (14 : ℝ) 700)
    (hf : ContDiffOn ℝ ∞ (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700))) :
    B.fD τ y = sDer 1 (B.vA τ) (Real.log y) + pExp * Uprof (B.alpha τ) y := by
  have hy0 : 0 < y := by linarith [hy.1]
  have hs : Real.log y ∈ Ioo (Real.log 14) (Real.log 700) :=
    ⟨Real.log_lt_log (by norm_num) hy.1, Real.log_lt_log hy0 hy.2⟩
  set g : ℝ → ℝ := fun s => B.f τ (Real.exp s) with hg
  have hgd : DifferentiableAt ℝ g (Real.log y) :=
    (hf.contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
  have hU := hasDerivAt_Uexp (B.alpha τ) (Real.log y)
  have hv : HasDerivAt (fun s => B.vA τ (Real.exp s))
      (deriv g (Real.log y) - pExp * Uprof (B.alpha τ) (Real.exp (Real.log y))) (Real.log y) :=
    hgd.hasDerivAt.sub hU
  rw [Real.exp_log hy0] at hv
  have hs1 : sDer 1 (B.vA τ) (Real.log y) = deriv g (Real.log y) - pExp * Uprof (B.alpha τ) y := by
    unfold sDer; rw [iteratedDeriv_one]; exact hv.deriv
  have hmem : y ∈ Icc yG0 (B.Ymax τ) := ⟨by unfold yG0; linarith [hy.1], by linarith [hy.2]⟩
  have h1 : HasDerivAt (fun z => g (Real.log z)) (deriv g (Real.log y) * y⁻¹) y :=
    hgd.hasDerivAt.comp y (Real.hasDerivAt_log hy0.ne')
  have hev : (fun z => g (Real.log z)) =ᶠ[𝓝 y] B.f τ := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    simp only [hg, Real.exp_log hz]
  have h2 : HasDerivAt (B.f τ) (deriv g (Real.log y) * y⁻¹) y := h1.congr_of_eventuallyEq hev.symm
  have hfd : B.fD τ y = y * derivWithin (B.f τ) (Icc yG0 (B.Ymax τ)) y := rfl
  have hY0 : yG0 < B.Ymax τ := by unfold yG0; linarith
  rw [hfd, h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hY0 y hmem), hs1]
  have e : y * (deriv g (Real.log y) * y⁻¹) = deriv g (Real.log y) := by field_simp
  rw [e]; ring

/-- `(1 + 10⁻¹²)(S^v_1(Ê^disp) + sup|Dd| + sup|χ₁|) ≤ 0.6 · 0.6` (gate `A3/gate` row `b2core.s1`, ratio 0.288). -/
theorem core_s1_06_kap :
    (1 + SA.D1.kapY) * (SA.S1core SA.EhdispR + SA.dCore 1 + SA.chiC1) ≤ 0.6 * 0.6 := by
  have h1 := SA.S1_EhdispR_le
  have e1 : SA.dCore 1 = SA.dC1 := rfl
  rw [e1]
  norm_num [SA.D1.kapY, SA.dC1, SA.chiC1] at h1 ⊢
  nlinarith

theorem N2supR_nonneg : ∀ k, 0 ≤ SA.N2supR k := by
  intro k; fin_cases k <;> norm_num [SA.N2supR, SA.N2_0R, SA.N2_1R, SA.N2_2R]

/-! ### `.b2E`, `.b2core` and `saData_input` from Theorem A (true reading), any data with `SAHypT` -/

section generic

variable {S : Shrinker} {Ds : SlowData} {B : BSData} {K : BSConsts} {σ : ℝ} {N2 : Fin 3 → ℝ}

/-- **The `.b2E` and `.b2core` rows** for data with `SAHypT` on `[τ₁, σ]`: `E^A_j ≤ Ê^disp_j ≤ K.Eh j`, and the four
B2′ rows at `0.6` (`s0`, `f0`, `f1` from Lemma A:lem:z1 at `Ê^disp`; `s1` from (c)-chart in the true reading with
`y ≤ (1 + 10⁻¹²)σ`). -/
theorem improve_b2_of_SAHypT (hT : SA.D1.SA_theorem_statementT SA.SAlit) (hH : SA.D1.SAHypT S Ds B σ N2)
    (hN0 : ∀ k, 0 ≤ N2 k) (hNle : ∀ k, N2 k ≤ SA.N2supR2 k)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j)
    (hDP : SA.DProfFacts Ds) (hKE : ∀ j : Fin 3, SA.EhdispR j ≤ K.Eh j)
    (hY : ∀ τ ∈ Icc B.τ₁ σ, 700 ≤ B.Ymax τ)
    (hcc : ∀ τ ∈ Icc B.τ₁ σ, SA.D1.CoreChartT S Ds B τ) :
    ∀ τ ∈ Icc B.τ₁ σ, (∀ j : Fin 3, bsQ S Ds B (.b2E j) τ ≤ bsC' K (.b2E j)) ∧
      bsQ S Ds B .b2core τ ≤ bsC' K .b2core := by
  obtain ⟨ha, -, -, hc⟩ := hT S Ds B σ N2 hH h14 h60
  have hEh : ∀ j, SA.SAlit.EhVec N2 SA.HOdat j ≤ SA.EhdispR j := fun j =>
    (SA.SA_leaf_holdsR2.1 N2 hN0 hNle).1 j
  have hSR := hH.toReg
  intro τ hτ
  have hEA : ∀ j : Fin 3, SA.EA B j τ ≤ SA.EhdispR j := fun j => (ha j τ hτ).trans (hEh j)
  refine ⟨fun j => (hEA j).trans (hKE j), ?_⟩
  have hα : |B.alpha τ| ≤ alpha1 := hH.alpha_le τ hτ
  have hsob : ∀ y ∈ Icc (28 : ℝ) 60,
      |B.vA τ y| ≤ SA.S0core SA.EhdispR ∧ |sDer 1 (B.vA τ) (Real.log y)| ≤ SA.S1core SA.EhdispR := by
    intro y hy
    have hc0 := SA.SA_coreSobolev_holds (B.vA τ) (fun j => SA.EA B j τ) (SA.D1.core_contDiffOnR hSR hτ)
      (fun j => SA.D1.core_energy_leR hSR hτ j) y hy
    exact ⟨hc0.1.trans (SA.D1.S0core_mono (fun j => energyA_nonneg _ _) hEA),
      hc0.2.trans (SA.D1.S1core_mono (fun j => energyA_nonneg _ _) hEA)⟩
  have hd0 : ∀ y ∈ Icc (28 : ℝ) 60, |dProf Ds (B.alpha τ) y| ≤ SA.dCore 0 := by
    intro y hy
    have hd := hDP.core _ hα 0 y hy
    have hy0 : (0 : ℝ) < y := by linarith [hy.1]
    simp only [Fin.val_zero, sDer_zero, Real.exp_log hy0] at hd
    exact hd
  have hU : ∀ y ∈ Icc (28 : ℝ) 60, |Uprof (B.alpha τ) y| ≤ cU * alpha1 * (60 : ℝ) ^ pExp := fun y hy =>
    abs_Uprof_le60 hα (by linarith [hy.1]) hy.2
  have hs1 : ∀ x ∈ Icc (34.25 : ℝ) 60, yOf x * |wD2 (B.w Ds τ) x| ≤ 0.6 * 0.6 := by
    intro x hx
    have h0E : ∀ j, 0 ≤ SA.SAlit.EhVec N2 SA.HOdat j := fun j => (energyA_nonneg _ _).trans (ha j τ hτ)
    have hcx := hc τ hτ (hcc τ hτ) x hx
    have hS1 := SA.D1.S1core_mono h0E hEh
    have hy := SA.D1.yOf_le_tip hH.tip hx.1
    have hk0 : (0 : ℝ) ≤ 1 + SA.D1.kapY := by norm_num [SA.D1.kapY]
    have hw0 : 0 ≤ |wD2 (B.w Ds τ) x| := abs_nonneg _
    calc yOf x * |wD2 (B.w Ds τ) x| ≤ (1 + SA.D1.kapY) * (x + S.sigmaTip) * |wD2 (B.w Ds τ) x| :=
          mul_le_mul_of_nonneg_right hy hw0
      _ = (1 + SA.D1.kapY) * ((x + S.sigmaTip) * |wD2 (B.w Ds τ) x|) := by ring
      _ ≤ (1 + SA.D1.kapY) * (SA.S1core (SA.SAlit.EhVec N2 SA.HOdat) + SA.dCore 1 + SA.chiC1) :=
          mul_le_mul_of_nonneg_left hcx hk0
      _ ≤ (1 + SA.D1.kapY) * (SA.S1core SA.EhdispR + SA.dCore 1 + SA.chiC1) :=
          mul_le_mul_of_nonneg_left (by linarith) hk0
      _ ≤ 0.6 * 0.6 := core_s1_06_kap
  have hfs : ContDiffOn ℝ ∞ (fun s => B.f τ (Real.exp s)) (Icc (Real.log 14) (Real.log 700)) :=
    hSR.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨hτ, hs⟩
  show qB2core Ds B τ ≤ 0.6
  unfold qB2core
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_)) <;> rw [supR_le_iff (by norm_num) (by norm_num)]
  · rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    rw [div_le_iff₀ (by norm_num)]
    have h1 := (hsob y hy).1
    have h2 := hd0 y' hy'
    have h3 := core_s0_06
    linarith
  · intro x hx
    rw [div_le_iff₀ (by norm_num)]
    have := hs1 x hx
    linarith
  · intro y hy
    rw [div_le_iff₀ (by norm_num)]
    have hf : B.f τ y = B.vA τ y + Uprof (B.alpha τ) y := by simp only [BSData.vA]; ring
    rw [hf]
    have h0 := abs_add_le (B.vA τ y) (Uprof (B.alpha τ) y)
    have h1 := (hsob y hy).1
    have h2 := hU y hy
    have h3 := core_f0_06
    linarith
  · intro y hy
    rw [div_le_iff₀ (by norm_num)]
    rw [fD_eq_vA (hY τ hτ) ⟨by linarith [hy.1], by linarith [hy.2]⟩ hfs]
    have h0 := abs_add_le (sDer 1 (B.vA τ) (Real.log y)) (pExp * Uprof (B.alpha τ) y)
    have hp : (0 : ℝ) < pExp := by norm_num [pExp]
    rw [abs_mul, abs_of_pos hp] at h0
    have h1 := (hsob y hy).2
    have h2 := mul_le_mul_of_nonneg_left (hU y hy) hp.le
    have h3 := core_f1_06
    linarith

/-- **Lemma U input `saData_input`** from Theorem A (a), (b) (true reading) for data with `SAHypT`, given the
certified display values `C0_{0,1}`, `C1_{0,1}` (`SA_leaf_holdsR2`) below `K.C0`, `K.C1`. -/
theorem saData_of_SAHypT (hT : SA.D1.SA_theorem_statementT SA.SAlit) (hH : SA.D1.SAHypT S Ds B σ N2)
    (hN0 : ∀ k, 0 ≤ N2 k) (hNle : ∀ k, N2 k ≤ SA.N2supR2 k)
    (h14 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 14 60 ≤ H2thr j)
    (h60 : ∀ j : Fin 3, shellE (B.vA B.τ₁) j 60 700 ≤ H2fthr j)
    (hKE : ∀ j : Fin 3, SA.EhdispR j ≤ K.Eh j)
    (hK0 : 1.1328e-6 ≤ K.C0 0 ∧ 1.6626e-4 ≤ K.C0 1 ∧ 1.5226e-9 ≤ K.C1 0 ∧ 5.52694e-8 ≤ K.C1 1) :
    LemmaU.saData_input B K σ := by
  obtain ⟨ha, hb, -, -⟩ := hT S Ds B σ N2 hH h14 h60
  obtain ⟨hEh, c00, c01, c10, c11⟩ := SA.SA_leaf_holdsR2.1 N2 hN0 hNle
  refine ⟨fun τ hτ j hj => ?_, ?_⟩
  · have h1 := ha ⟨j, hj⟩ τ hτ
    have h2 := hEh ⟨j, hj⟩
    have h3 := hKE ⟨j, hj⟩
    exact (h1.trans h2).trans h3
  · rintro k (rfl | rfl) τa T h1 h2 h3
    · have hw := (hb 0).2 τa T ⟨h1, h2, h3⟩
      have hT0 := mul_le_mul_of_nonneg_right (c10.trans hK0.2.2.1) h2
      exact le_trans hw (by linarith [c00.trans hK0.1])
    · have hw := (hb 1).2 τa T ⟨h1, h2, h3⟩
      have hT0 := mul_le_mul_of_nonneg_right (c11.trans hK0.2.2.2) h2
      exact le_trans hw (by linarith [c01.trans hK0.2.1])

end generic

/-! ### The gap fields of `SAHypT` -/

/-- **The five `SAHypT` fields with no Lean producer** (statement-level bundle; each field is verbatim the
corresponding `SAHypT` field): `box_seg` (zones I/II reduced to members by `Glue/A3Seg.lean`; zone III = D5a),
`box_out` (zone III = D5a), `outer` (Lemma N), `hjw_int`, `hjw` (H-J-W, track HJW_L). -/
structure SAGaps (Ds : SlowData) (B : BSData) (τ' : ℝ) (N2 : Fin 3 → ℝ) : Prop where
  box_seg : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (60 : ℝ) 350, SA.BoxAt B (3 / 20) (13 / 25) (161 / 1000) (61 / 100) τ y
  box_out : ∀ τ ∈ Icc B.τ₁ τ', ∀ y ∈ Icc (350 : ℝ) 700, SA.BoxAt B (1 / 2) 1 (331 / 500) (1166 / 1000) τ y
  outer : ∀ τ ∈ Icc B.τ₁ τ', ∀ k : Fin 3, SA.outerL2 (B.vA τ) k ≤ N2 k
  hjw_int : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ),
    IntervalIntegrable (fun τ => VSq (B.w Ds τ) m) MeasureTheory.volume B.τ₁ τ'
  hjw : ∀ m ∈ ({0, 1, 2, 4} : Finset ℕ), ∀ τa T : ℝ, SA.Window B.τ₁ τ' τa T →
    ∫ τ in τa..τa + T, VSq (B.w Ds τ) m ≤ SA.Jm m * (1 + SA.kappaJ) + SA.sm m * T

/-- The gap fields are exactly the corresponding fields of `SAHypT` (so `SAGaps` is necessary). -/
theorem SAGaps.of_SAHypT {S : Shrinker} {Ds : SlowData} {B : BSData} {τ' : ℝ} {N2 : Fin 3 → ℝ}
    (h : SA.D1.SAHypT S Ds B τ' N2) : SAGaps Ds B τ' N2 :=
  ⟨h.box_seg, h.box_out, h.outer, h.hjw_int, h.hjw⟩

/-! ### `bsCanon` -/

section canon

variable {S : Shrinker} {D : SlowData6} {I : Set ℝ} {γ : ℝ × ℝ → ℂ} {θtip τ₁ : ℝ} {τm : EReal}
  {P : ℝ → P4} {u θ h ϑ : ℝ → ℝ} {θend : ℝ}

variable (hτm : (τ₁ : EReal) < τm)
  (hsol : ∀ τ : ℝ, τ₁ ≤ τ → (τ : EReal) < τm →
    P τ ∈ OMod S D.toSlowData I γ θtip ∧
      HasDerivWithinAt P (modField S D.toSlowData γ θtip (P τ)) (Ici τ₁) τ)

include hτm hsol in
/-- **`SAHypT` for `bsCanon`** at `N2 = N2supR2`, from `BS(σ)` and the gap bundle. -/
theorem saHypT_bsCanon_gaps (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, K.Eh j = SA.EhdispR j)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hG : SAGaps D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2) :
    SA.D1.SAHypT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2 :=
  saHypT_bsCanon hτm hsol hγ hsym hN hR hTE hW hCN hDPC hE02 hSpec hMH hP H hLP hAB (fun j => (hKE j).le) hle hσ
    hBS hG.box_seg hG.box_out hG.outer hG.hjw_int hG.hjw

/-- (H2), (H2f) at `τ₁` for `v_A` of `bsCanon` (hand-off). -/
theorem h2_h2f_bsCanon {P₁ : FramePt} (hP : toFP (P τ₁) = P₁)
    (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend) :
    (∀ j : Fin 3, shellE ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).vA
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁) j 14 60 ≤ H2thr j) ∧
    (∀ j : Fin 3, shellE ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).vA
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁) j 60 700 ≤ H2fthr j) := by
  have hI := handOffId_bsCanon (S := S) (D := D.toSlowData) (γ := γ) (θ₀ := θtip) (τ₁ := τ₁) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP
  rw [vA_τ₁_of_handOff hI H]
  exact ⟨fun j => H.h2 j j.2, fun j => H.h2f j j.2⟩

include hτm hsol in
/-- **The core chart for `bsCanon` at every `τ ∈ [τ₁, σ]`** (one-time `TipRay.coreChartT_of_members` with the
smooth representative; no U-1 window chart, so `σ = τ₁` is included). -/
theorem coreChartT_bsCanon_all (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    {σ : ℝ} (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
      SA.D1.CoreChartT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) τ := by
  intro τ hτ
  obtain ⟨ub, hub, heqU, hr, -⟩ := hrepU_bsCanon (D := D) (u := u) (θ := θ) (h := h) (ϑ := ϑ) (θend := θend)
    hγ hsym hτ.1 (hsol_window (D := D) hτm hsol hσ τ hτ).1 (hBS τ hτ).1.1
  exact TipRay.coreChartT_of_members S hN hR hTE hW hCN hγ (TipRay.t_mem_bsCanon hτm hsol hσ τ hτ) (hBS τ hτ).1
    (ymax_win hτm hsol hσ hBS hτ) (alphaLe_bsCanon hAB hBS τ hτ) hub heqU hr (lamPeak_bsCanon hLP hBS τ hτ)
    (hBS τ hτ).2.1.1 (hBS τ hτ).2.1.2.2.1.s1

include hτm hsol in
/-- **Improve's `.b2E` and `.b2core` indices for `bsCanon`**, every `σ < τ_mod` (incl. `σ = τ₁`), modulo the gap
bundle `SAGaps` at `N2supR2` (premise `hgap`, for every `σ ≥ τ₁` with `BS(σ)`). Fixed-number premises: `NumD1`,
`NumD1L2` (Theorem A), `DProfFacts D` (row `s0`), `DProfFactsC (−σ_tip) D` (`SAHypT.dprof`), and those of
`saHypT_bsCanon`. Constants: `K.Eh = Ê^disp` (e.g. `bsConsts A15 τ₁ hairK`, `hairK_Eh_eq`). -/
theorem improve_b2_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip)
    (hN : Hairclip.Num.TipS S) (hR : ArmRampS S) (hTE : SA.D1.TR.TipEncl S) (hW : NumEIW S eiC)
    (hCN : TipRay.ChartNum S D.toSlowData) (hDPC : SA.D1.TR.DProfFactsC (-S.sigmaTip) D.toSlowData)
    (hDP : SA.DProfFacts D.toSlowData) (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    (hE02 : E02Num S D.toSlowData e02C) (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, K.Eh j = SA.EhdispR j)
    (hgap : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm → τ₁ ≤ σ →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      SAGaps D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        (∀ j : Fin 3, bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) (.b2E j) τ ≤
          bsC' K (.b2E j)) ∧
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b2core τ ≤ bsC' K .b2core := by
  intro σ hσ hBS τ hτ
  have hle : τ₁ ≤ σ := hτ.1.trans hτ.2
  have hH := saHypT_bsCanon_gaps hτm hsol hγ hsym hN hR hTE hW hCN hDPC hE02 hSpec hMH hP H hLP hAB hKE hle hσ
    hBS (hgap σ hσ hle hBS)
  obtain ⟨h14, h60⟩ := h2_h2f_bsCanon (S := S) (D := D) (γ := γ) (θtip := θtip) (τ₁ := τ₁) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP H
  exact improve_b2_of_SAHypT (SA.D1.SA_theorem_holdsT hND1 hND2) hH SA.N2supR2_nonneg (fun _ => le_rfl) h14 h60 hDP
    (fun j => (hKE j).ge) (fun τ' hτ' => ymax_win hτm hsol hσ hBS hτ')
    (coreChartT_bsCanon_all hτm hsol hγ hsym hN hR hTE hW hCN hLP hAB hσ hBS) τ hτ

/-! ### `.b3bc` -/

include hτm hsol in
/-- **Improve's `.b3bc` index for `bsCanon`**, every `σ < τ_mod` (incl. `σ = τ₁`), from the U-crude energy bound
along `bsCanon` (premise `hE`: `𝔈^ρ_j(τ) ≤ B̂_j` for launched centres, `τ ∈ [τ₁, σ]`, under `BS(σ)` — the conclusion
of `LemmaU.uCrude_statement`) and `B̂ ≤ (4.92217e-6, 5.64998e-4, 0.370787)` (`hBh`). `λ`, `λ₁`, the continuity of
`λ` and the regularity premises of `qB3bc_le_052` are produced. -/
theorem improve_b3bc_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S)
    {K : BSConsts} (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    (hE : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc τ₁ σ, ∀ ρ, Launched (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1
        (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ₁ τ ρ → ∀ j < 3,
        energyU (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam1
          ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).lam τ) ρ
          ((bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).v τ) j ≤ K.Bh j) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b3bc τ ≤ bsC' K .b3bc := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  intro σ hσ hBS τ hτ
  have hle : τ₁ ≤ σ := hτ.1.trans hτ.2
  have hsw := hsol_window (D := D) hτm hsol hσ
  have hτσ : ∀ τ' ∈ Icc τ₁ τ, τ' ∈ Icc τ₁ σ := fun τ' hτ' => ⟨hτ'.1, hτ'.2.trans hτ.2⟩
  have h1 : 0 < B.lam1 := lam1_pos_win hτm hsol hσ hle
  have hl : 0 < B.lam τ := lam_pos_win hτm hsol hσ hτ
  have hlel : B.lam τ ≤ B.lam1 := lam_le_win hτm hsol hσ hBS hτ
  have hlamc : ContinuousOn B.lam (Icc B.τ₁ τ) := fun τ' hτ' =>
    (frameLaw_bsOfMod_of hτ'.1 (hsw τ' (hτσ τ' hτ')).2).lam_deriv.continuousAt.continuousWithinAt
  have hα : |B.alpha B.τ₁| ≤ 1.5e-4 := by
    have := alphaLe_bsCanon hAB hBS τ₁ ⟨le_rfl, hle⟩
    norm_num [alpha1] at this ⊢; exact this
  have hsm : LemmaU.smooth_input B τ :=
    smooth_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ τ P hτ.1 (fun τ' hτ' => hsw τ' (hτσ τ' hτ'))
      (fun τ' hτ' => a_le_quarter_of_F2 (hBS τ' (hτσ τ' hτ')).2.1.2.1) (fun τ' hτ' => (hBS τ' (hτσ τ' hτ')).1)
  obtain ⟨hv, hint⟩ := LemmaU.regularity_of_smooth hsm ⟨hτ.1, le_rfl⟩ h1 hl hlel
  exact LemmaU.qB3bc_le_052 (S := S) (Ds := D.toSlowData) h1 hl hlel hτ.1 hlamc hα hBh (hE σ hσ hBS τ hτ) hv hint

include hτm hsol in
/-- **The Lemma U inputs `UInputs` for `bsCanon`** at `σ` under `BS(σ)`, from `SAHypT` at `σ` (for `saData_input`)
and the two zone-III inputs `zoneIIIBox_input`, `rampNorms_input` (premises; D5a). The other eleven conjuncts are
produced. -/
theorem uInputs_bsCanon (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S) (hNE : NumEIW S eiC) (hE02 : E02Num S D.toSlowData e02C)
    (hSpec : NumSpectral S D.toSlowData e02C)
    {Bf : Finset ℝ} (hMH : ModM.ModHairNum2 S D.toSlowData (BU1 S) Bf)
    {P₁ : FramePt} (hP : toFP (P τ₁) = P₁) (H : HandOffWith S D.toSlowData γ θtip P₁ u θ h ϑ θend)
    (hND1 : SA.D1.NumD1.NumD1) (hND2 : SA.D1.NumD1L2.NumD1L2)
    {K : BSConsts} (hLP : LbarPeakK K τ₁) (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hKE : ∀ j : Fin 3, SA.EhdispR j ≤ K.Eh j)
    (hK0 : 1.1328e-6 ≤ K.C0 0 ∧ 1.6626e-4 ≤ K.C0 1 ∧ 1.5226e-9 ≤ K.C1 0 ∧ 5.52694e-8 ≤ K.C1 1)
    {σ : ℝ} (hle : τ₁ ≤ σ) (hσ : (σ : WithTop ℝ) < toWithTop τm)
    (hBS : Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ)
    (hH : SA.D1.SAHypT S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ SA.N2supR2)
    (hZ3 : LemmaU.zoneIIIBox_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ)
    (hRN : LemmaU.rampNorms_input (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) σ) :
    LemmaU.UInputs (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ := by
  set B := bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend with hBdef
  have hsw := hsol_window (D := D) hτm hsol hσ
  have hI := handOffId_bsCanon (S := S) (D := D.toSlowData) (γ := γ) (θ₀ := θtip) (τ₁ := τ₁) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP
  obtain ⟨h14, h60⟩ := h2_h2f_bsCanon (S := S) (D := D) (γ := γ) (θtip := θtip) (τ₁ := τ₁) (P := P) (u := u)
    (θ := θ) (h := h) (ϑ := ϑ) (θend := θend) hP H
  have hab := ab_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS
  refine ⟨lam1_pos_win hτm hsol hσ hle, alphaLe_bsCanon hAB hBS τ₁ ⟨le_rfl, hle⟩,
    handoffH2_input_of_handOff hI H, handoffH3_input_of_handOff hI H, fun τ hτ => lam_pos_win hτm hsol hσ hτ,
    fun τ hτ => frameLaw_bsOfMod_of hτ.1 (hsw τ hτ).2, hab,
    ⟨alphaSmooth_bsCanon hτm hsol hγ hsym htip hle hσ hBS, alphaLe_bsCanon hAB hBS,
      alphaMod_bsCanon hτm hsol hγ hsym htip hNE hE02 hSpec hMH hP H hLP hAB hσ hBS⟩,
    smooth_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hle hsw
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1),
    Far.slopeEq_input_bsOfMod S hN D I γ θtip hγ hsym htip τ₁ σ P hsw
      (fun τ hτ => a_le_quarter_of_F2 (hBS τ hτ).2.1.2.1) (fun τ hτ => (hBS τ hτ).1),
    saData_of_SAHypT (SA.D1.SA_theorem_holdsT hND1 hND2) hH SA.N2supR2_nonneg (fun _ => le_rfl) h14 h60 hKE hK0,
    hZ3, hRN⟩

include hτm hsol in
/-- **Improve's `.b3bc` index from `uCrude_statement`**: `hE` of `improve_b3bc_bsCanon` from Prop. U (U-crude),
`NumU`, and the Lemma U inputs (`hIn`; produced by `uInputs_bsCanon` from `SAHypT` and the two zone-III inputs). -/
theorem improve_b3bc_bsCanon_of_uCrude (hγ : IsCDF I γ) (hsym : SymAbout I γ θtip) (hN : Hairclip.Num.TipS S)
    (htip : SigmaTipBox S)
    {K : BSConsts} (hAB : ∀ τ : ℝ, τ₁ ≤ τ → K.alphaBar τ ≤ alpha1)
    (hBh : K.Bh 0 ≤ 4.92217e-6 ∧ K.Bh 1 ≤ 5.64998e-4 ∧ K.Bh 2 ≤ 0.370787)
    {NumU : Prop}
    (hUc : LemmaU.uCrude_statement NumU S D.toSlowData γ θtip
      (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K) (hNum : NumU)
    (hIn : ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      LemmaU.UInputs (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ) :
    ∀ σ : ℝ, (σ : WithTop ℝ) < toWithTop τm →
      Step3.BS S D.toSlowData γ θtip (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) K σ →
      ∀ τ ∈ Icc (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend).τ₁ σ,
        bsQ S D.toSlowData (bsCanon S D.toSlowData γ θtip τ₁ P u θ h ϑ θend) .b3bc τ ≤ bsC' K .b3bc :=
  improve_b3bc_bsCanon hτm hsol hγ hsym hN htip hAB hBh
    fun σ hσ hBS => hUc hNum σ hBS (hIn σ hσ hBS)

end canon

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Glue.A3.fD_eq_vA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fD_eq_vA

/-- info: 'CWFlow.Hairclip.Glue.A3.improve_b2_of_SAHypT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b2_of_SAHypT

/-- info: 'CWFlow.Hairclip.Glue.A3.saData_of_SAHypT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saData_of_SAHypT

/-- info: 'CWFlow.Hairclip.Glue.A3.saHypT_bsCanon_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saHypT_bsCanon_gaps

/-- info: 'CWFlow.Hairclip.Glue.A3.coreChartT_bsCanon_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coreChartT_bsCanon_all

/-- info: 'CWFlow.Hairclip.Glue.A3.improve_b2_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b2_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.improve_b3bc_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b3bc_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.uInputs_bsCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uInputs_bsCanon

/-- info: 'CWFlow.Hairclip.Glue.A3.improve_b3bc_bsCanon_of_uCrude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms improve_b3bc_bsCanon_of_uCrude

end CWFlow.Hairclip.Glue.A3
