import CWFlow.Hairclip.LemmaU.ConvGeom
import CWFlow.Hairclip.LemmaU.ConvStep
import CWFlow.Hairclip.LemmaU.ConvAbel
import CWFlow.Hairclip.LemmaU.ConvSweepLink
import CWFlow.Hairclip.LemmaU.ForcingNorm
import CWFlow.Hairclip.LemmaU.PUArithLit
import CWFlow.Hairclip.LemmaU.QHLink

/-!
# M6b: Conversion (`ConvSpec`, Unit M6b)

Proves `ConvSpec` (`PUSpec.lean`) for all 19 `uLit_*` cells (`PUArithLit.lean`) by combining:
* `ConvGeom`: `WU` monotonicity on `(−∞, 0]`, `ln(b/a) ≤ wt`, integrand identities, `dRamp_split_le`,
  `shell_v_le_Ek`, `shell_deltaU_le`, `spaceTime_minkowski`, `xA_integrableOn`;
* `ForcingNorm.lam_le_exp` (`cm = cminU`): `Y(t) = ρ / λ(t) ≥ y_c exp(cminU · (t − τ_ρ))`;
* `ConvStep`: step-plus-tail antitone majorant `Mhat` with `κ = 4 cminU`, matching each sweep cell and tail;
* `ConvAbel.abel_antitone`: layer-cake / Abel inequality against the `(A)` dissipation window bound;
* `ConvSweepLink` (`ConvQ`): exact rational closed-sum certificates for all 19 cells × 5 targets and grid links.
-/

open Set Real MeasureTheory intervalIntegral Filter Topology
open scoped ContDiff

noncomputable section

namespace CWFlow.Hairclip.Step3.LemmaU.ConvU

open CWFlow.Hairclip CWFlow.Hairclip.Step3 NumUHair

/-! ### Grid and profile nonnegativity helpers -/

private theorem cm_eq_cminU : cm = PU.cminU := by
  unfold cm PU.cminU; rfl

private theorem uGrid_ge_56 (i : ℕ) (hi : i < 2818) : 56 ≤ NumUHair.uGrid.getD i 0 := by
  induction i with
  | zero => exact ConvQ.uGrid_head.ge
  | succ k ih =>
    have hk : k + 1 < 2818 := hi
    exact (ih (by omega)).trans (ConvQ.uGrid_lt hk).le

private theorem uGrid_pos (i : ℕ) (hi : i < 2818) : 0 < NumUHair.uGrid.getD i 0 :=
  lt_of_lt_of_le (by norm_num) (uGrid_ge_56 i hi)

private theorem uGrid_monoOn : MonotoneOn (fun i : ℕ => NumUHair.uGrid.getD i 0) (Icc 0 2817) := by
  intro a _ b hb hab
  revert hb
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hle ih =>
    intro hkb
    have hk : k ∈ Icc 0 2817 := ⟨Nat.zero_le _, by have := hkb.2; omega⟩
    exact (ih hk).trans (ConvQ.uGrid_lt (by have := hkb.2; omega)).le

private theorem fInn_nonneg {y : ℝ} (hy : y ∈ Icc (28 : ℝ) 56) : 0 ≤ fInn y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  unfold fInn
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg (abs_nonneg _) (Real.log_pos (by norm_num)).le)
    (WJ.DU_pos' (Real.log y)).le) (WJ.phiU_pos' (Real.log y)).le) hy0.le) (by norm_num)

private theorem fE_nonneg {y : ℝ} (hy : y ∈ Icc (28 : ℝ) 56) : 0 ≤ fE y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  unfold fE
  exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (by norm_num) hy0.le) 3)
    (WJ.DU_pos' (Real.log y)).le) (WJ.phiU_pos' (Real.log y)).le

private theorem fX_nonneg {y : ℝ} (hy : y ∈ Icc (28 : ℝ) 56) : 0 ≤ fX y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  unfold fX
  exact div_nonneg (mul_nonneg (mul_nonneg (WJ.DU_pos' (Real.log y)).le
    (WJ.phiU_pos' (Real.log y)).le) hy0.le) (by norm_num)

private theorem fRs_nonneg {G y : ℝ} (hy : y ∈ Icc (28 : ℝ) 56) : 0 ≤ fRs G y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  unfold fRs
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hy0.le 4))
    (le_max_left _ _)) (sq_nonneg _)) (WJ.phiU_pos' (Real.log y)).le) hy0.le) (by norm_num)

/-! ### Step-plus-tail sweep majorant in `t` -/

section Majorant

private def sweepGt (G : List ℝ) (T : ℝ) (i : ℕ) : ℝ :=
  if i < 2817 then G.getD i 0 else T

private def sweepS (yc : ℝ) (i : ℕ) : ℝ :=
  Real.log (NumUHair.uGrid.getD i 0 / yc) / PU.cminU

private def sweepM (G : List ℝ) (T yc τρ t : ℝ) (i0 : ℕ) : ℝ :=
  ConvStep.Mhat (sweepGt G T) (sweepS yc) i0 2817 T (4 * PU.cminU) (t - τρ)

private theorem sweepGt_anti {G : List ℝ} {T : ℝ}
    (hanti : ∀ i, i + 1 < 2817 → G.getD (i + 1) 0 ≤ G.getD i 0)
    (htail : T ≤ G.getD 2816 0) (i0 : ℕ) :
    ∀ i ∈ Finset.Ico i0 2817, sweepGt G T (i + 1) ≤ sweepGt G T i := by
  intro i hi
  simp only [Finset.mem_Ico] at hi
  by_cases h : i + 1 < 2817
  · simp only [sweepGt, h, if_true, show i < 2817 by omega]
    exact hanti i h
  · have hi2816 : i = 2816 := by omega
    subst hi2816
    simp only [sweepGt, lt_irrefl, if_false, show (2816 : ℕ) < 2817 by omega, if_true]
    exact htail

private theorem sweepS_monoOn {yc : ℝ} (hyc : 0 < yc) (i0 : ℕ) :
    MonotoneOn (sweepS yc) (Icc i0 2817) := by
  intro a ha b hb hab
  rw [mem_Icc] at ha hb
  have ha0 : 0 < NumUHair.uGrid.getD a 0 := uGrid_pos a (by omega)
  have hle : NumUHair.uGrid.getD a 0 ≤ NumUHair.uGrid.getD b 0 :=
    uGrid_monoOn ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hab
  unfold sweepS
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos ha0 hyc) (div_le_div_of_nonneg_right hle hyc.le))
    PU.cminU_pos.le

private theorem sweepS_self {yc : ℝ} (hyc_pos : 0 < yc) {i0 : ℕ}
    (hyc : NumUHair.uGrid.getD i0 0 = yc) :
    sweepS yc i0 = 0 := by
  unfold sweepS
  rw [hyc, div_self hyc_pos.ne', Real.log_one, zero_div]

private theorem sweepM_antitone {G : List ℝ} {T yc τρ : ℝ} {i0 : ℕ}
    (hanti : ∀ i, i + 1 < 2817 → G.getD (i + 1) 0 ≤ G.getD i 0)
    (htail : T ≤ G.getD 2816 0) (hT0 : 0 ≤ T) :
    Antitone (sweepM G T yc τρ · i0) := by
  intro a b hab
  unfold sweepM
  exact ConvStep.Mhat_antitone (sweepGt_anti hanti htail i0) hT0 (by positivity [PU.cminU_pos])
    (sub_le_sub_right hab τρ)

private theorem sweepM_nonneg {G : List ℝ} {T yc τρ : ℝ} {i0 : ℕ}
    (hanti : ∀ i, i + 1 < 2817 → G.getD (i + 1) 0 ≤ G.getD i 0)
    (htail : T ≤ G.getD 2816 0) (hT0 : 0 ≤ T) (t : ℝ) :
    0 ≤ sweepM G T yc τρ t i0 :=
  ConvStep.Mhat_nonneg (sweepGt_anti hanti htail i0) hT0 (t - τρ)

private theorem sweepM_at_left {G : List ℝ} {T yc τρ : ℝ} {i0 : ℕ}
    (hi0 : i0 < 2817) (hyc_pos : 0 < yc) (hyc : NumUHair.uGrid.getD i0 0 = yc) :
    sweepM G T yc τρ τρ i0 = G.getD i0 0 := by
  have hm := sweepS_monoOn hyc_pos i0
  have hs0 : sweepS yc i0 = 0 := sweepS_self hyc_pos hyc
  have hsn : 0 ≤ sweepS yc 2817 := by
    rw [← hs0]
    exact hm ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ hi0.le
  unfold sweepM ConvStep.Mhat
  rw [sub_self]
  have hmin : min 1 (Real.exp (-(4 * PU.cminU * (0 - sweepS yc 2817)))) = 1 := by
    refine min_eq_left (Real.one_le_exp ?_)
    have := PU.cminU_pos
    nlinarith
  rw [hmin, mul_one]
  have hind : ∀ i ∈ Finset.Ico i0 2817,
      (sweepGt G T i - sweepGt G T (i + 1)) * (Iio (sweepS yc (i + 1))).indicator (fun _ => (1 : ℝ)) 0
        = sweepGt G T i - sweepGt G T (i + 1) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hlt : 0 < sweepS yc (i + 1) := by
      have hi1 : NumUHair.uGrid.getD i0 0 < NumUHair.uGrid.getD (i + 1) 0 := by
        calc NumUHair.uGrid.getD i0 0 ≤ NumUHair.uGrid.getD i 0 :=
              uGrid_monoOn ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ hi.1
          _ < NumUHair.uGrid.getD (i + 1) 0 := ConvQ.uGrid_lt (by omega)
      rw [hyc] at hi1
      unfold sweepS
      exact div_pos (Real.log_pos ((one_lt_div hyc_pos).2 hi1)) PU.cminU_pos
    simp [Set.indicator, hlt]
  rw [Finset.sum_congr rfl hind, ConvStep.tele (sweepGt G T) hi0.le]
  simp [sweepGt, hi0]

private theorem sweepM_pw_le {B : BSData} {σ ρ τρ yc : ℝ}
    {f : ℝ → ℝ} {G : List ℝ} {T : ℝ} {i0 : ℕ}
    (hi0 : i0 < 2817) (hyc : NumUHair.uGrid.getD i0 0 = yc)
    (hSL : SweepList f NumUHair.uGrid G) (hST : SweepTail f NumUHair.uYN T)
    (hf0 : ∀ y ∈ Icc (28 : ℝ) 56, 0 ≤ f y)
    (hanti : ∀ i, i + 1 < 2817 → G.getD (i + 1) 0 ≤ G.getD i 0)
    (htail : T ≤ G.getD 2816 0) (hT0 : 0 ≤ T)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hyc_le : yc ≤ ρ / B.lam τρ)
    {t : ℝ} (ht : t ∈ Icc τρ σ) {s : ℝ} (hs : s ∈ Icc (Real.log 28) (Real.log 56)) :
    f (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))) ≤ sweepM G T yc τρ t i0 := by
  have hyc56 : 56 ≤ yc := by
    rw [← hyc]; exact uGrid_ge_56 i0 (by omega)
  have hyc_pos : 0 < yc := lt_of_lt_of_le (by norm_num) hyc56
  have hy_mem : Real.exp s ∈ Icc (28 : ℝ) 56 :=
    ⟨by calc (28 : ℝ) = Real.exp (Real.log 28) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp s := Real.exp_le_exp.2 hs.1,
     by calc Real.exp s ≤ Real.exp (Real.log 56) := Real.exp_le_exp.2 hs.2
        _ = 56 := Real.exp_log (by norm_num)⟩
  have hlt := hpos t ⟨hτρ.trans ht.1, ht.2⟩
  have hl0 := hpos τρ ⟨hτρ, ht.1.trans ht.2⟩
  have hlam := lam_le_exp hF hpos hab hτρ ht.1 ht.2
  rw [cm_eq_cminU] at hlam
  set u := t - τρ
  have hu0 : 0 ≤ u := sub_nonneg.2 ht.1
  set Ylo := yc * Real.exp (PU.cminU * u)
  have hYlo_pos : 0 < Ylo := mul_pos hyc_pos (Real.exp_pos _)
  have hYlo_le : Ylo ≤ ρ / B.lam t := by
    have he := Real.exp_pos (PU.cminU * u)
    have hinv : (B.lam τρ * Real.exp (-(PU.cminU * u)))⁻¹ ≤ (B.lam t)⁻¹ :=
      inv_anti₀ hlt hlam
    have h1 : yc * Real.exp (PU.cminU * u) ≤ (ρ / B.lam τρ) * Real.exp (PU.cminU * u) :=
      mul_le_mul_of_nonneg_right hyc_le he.le
    have h2 : (ρ / B.lam τρ) * Real.exp (PU.cminU * u) = ρ * (B.lam τρ * Real.exp (-(PU.cminU * u)))⁻¹ := by
      rw [Real.exp_neg]; field_simp [hl0.ne', he.ne']
    have h3 : ρ * (B.lam t)⁻¹ = ρ / B.lam t := by ring
    exact h1.trans (h2.trans_le (by rw [← h3]; exact mul_le_mul_of_nonneg_left hinv hρ.le))
  have hYt_pos : 0 < ρ / B.lam t := div_pos hρ hlt
  have h56_Ylo : 56 ≤ Ylo := by
    have h1 : 1 ≤ Real.exp (PU.cminU * u) := Real.one_le_exp (mul_nonneg PU.cminU_pos.le hu0)
    calc (56 : ℝ) ≤ yc := hyc56
      _ = yc * 1 := (mul_one yc).symm
      _ ≤ yc * Real.exp (PU.cminU * u) := mul_le_mul_of_nonneg_left h1 hyc_pos.le
  have hlog_le : Real.log (Real.exp s / (ρ / B.lam t)) ≤ Real.log (Real.exp s / Ylo) :=
    Real.log_le_log (div_pos (Real.exp_pos s) hYt_pos)
      (div_le_div_of_nonneg_left (Real.exp_pos s).le hYlo_pos hYlo_le)
  have hlog_nonpos : Real.log (Real.exp s / Ylo) ≤ 0 :=
    Real.log_nonpos (div_nonneg (Real.exp_pos s).le hYlo_pos.le)
      ((div_le_one hYlo_pos).2 (hy_mem.2.trans h56_Ylo))
  have hW : WU (Real.log (Real.exp s / (ρ / B.lam t))) ≤ WU (Real.log (Real.exp s / Ylo)) :=
    ConvGeom.WU_mono_nonpos hlog_le hlog_nonpos
  have hfW : f (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))) ≤
      f (Real.exp s) * WU (Real.log (Real.exp s / Ylo)) :=
    mul_le_mul_of_nonneg_left hW (hf0 _ hy_mem)
  refine hfW.trans ?_
  have hc0 := PU.cminU_pos
  have hG_anti := sweepGt_anti hanti htail i0
  have hκ : 0 ≤ 4 * PU.cminU := mul_nonneg (by norm_num) hc0.le
  by_cases hcell : u < sweepS yc 2817
  · have hu_ge : sweepS yc i0 ≤ u := by rw [sweepS_self hyc_pos hyc]; exact hu0
    obtain ⟨k, hk, hsk1, hsk2⟩ := ConvStep.exists_cell 2817 hi0.le
      (ConvStep.step_of_mono (sweepS_monoOn hyc_pos i0)) u hu_ge hcell
    have hk_lt : k < G.length := by
      have hk_mem := Finset.mem_Ico.1 hk
      have hlen : G.length = 2817 := by linarith [hSL.1, ConvQ.len_uGrid]
      omega
    have hk2817 : k < 2817 := (Finset.mem_Ico.1 hk).2
    have hYk1 : NumUHair.uGrid.getD k 0 ≤ Ylo := by
      have hk_pos : 0 < NumUHair.uGrid.getD k 0 := uGrid_pos k (by omega)
      have h1 : Real.log (NumUHair.uGrid.getD k 0 / yc) ≤ PU.cminU * u := by
        have := mul_le_mul_of_nonneg_left hsk1 hc0.le
        rwa [sweepS, mul_div_cancel₀ _ hc0.ne'] at this
      have h2 : NumUHair.uGrid.getD k 0 / yc ≤ Real.exp (PU.cminU * u) := by
        rw [← Real.exp_log (div_pos hk_pos hyc_pos)]
        exact Real.exp_le_exp.2 h1
      calc NumUHair.uGrid.getD k 0 ≤ Real.exp (PU.cminU * u) * yc := (div_le_iff₀ hyc_pos).1 h2
        _ = Ylo := by ring
    have hYk2 : Ylo ≤ NumUHair.uGrid.getD (k + 1) 0 := by
      have hk_pos : 0 < NumUHair.uGrid.getD (k + 1) 0 := uGrid_pos (k + 1) (by omega)
      have h1 : PU.cminU * u < Real.log (NumUHair.uGrid.getD (k + 1) 0 / yc) := by
        have := mul_lt_mul_of_pos_left hsk2 hc0
        rwa [sweepS, mul_div_cancel₀ _ hc0.ne'] at this
      have h2 : Real.exp (PU.cminU * u) ≤ NumUHair.uGrid.getD (k + 1) 0 / yc := by
        rw [← Real.exp_log (div_pos hk_pos hyc_pos)]
        exact Real.exp_le_exp.2 h1.le
      calc Ylo = Real.exp (PU.cminU * u) * yc := by ring
        _ ≤ NumUHair.uGrid.getD (k + 1) 0 := (le_div_iff₀ hyc_pos).1 h2
    have hsl := hSL.2 k hk_lt Ylo ⟨hYk1, hYk2⟩ (Real.exp s) hy_mem
    have hmhat := ConvStep.Mhat_ge_cell (sweepS_monoOn hyc_pos i0) hG_anti hT0 hκ
      (by simp [sweepGt]) hk hsk2
    have hGt_eq : sweepGt G T k = G.getD k 0 := by simp [sweepGt, hk2817]
    rw [hGt_eq] at hmhat
    exact hsl.trans hmhat
  · push Not at hcell
    have huYN : NumUHair.uYN ≤ Ylo := by
      have hpos_last : 0 < NumUHair.uGrid.getD 2817 0 := uGrid_pos 2817 (by omega)
      have h1 : Real.log (NumUHair.uGrid.getD 2817 0 / yc) ≤ PU.cminU * u := by
        have := mul_le_mul_of_nonneg_left hcell hc0.le
        rwa [sweepS, mul_div_cancel₀ _ hc0.ne'] at this
      have h2 : NumUHair.uGrid.getD 2817 0 / yc ≤ Real.exp (PU.cminU * u) := by
        rw [← Real.exp_log (div_pos hpos_last hyc_pos)]
        exact Real.exp_le_exp.2 h1
      calc NumUHair.uYN = NumUHair.uGrid.getD 2817 0 := ConvQ.uGrid_last.symm
        _ ≤ Real.exp (PU.cminU * u) * yc := (div_le_iff₀ hyc_pos).1 h2
        _ = Ylo := by ring
    have hst := hST Ylo huYN (Real.exp s) hy_mem
    have huYN_pos : 0 < NumUHair.uYN := by rw [← ConvQ.uGrid_last]; exact uGrid_pos 2817 (by omega)
    have hexp_eq : (NumUHair.uYN / Ylo) ^ 4 =
        Real.exp (-(4 * PU.cminU * (u - sweepS yc 2817))) := by
      have hbase : NumUHair.uYN / Ylo = Real.exp (-(PU.cminU * (u - sweepS yc 2817))) := by
        have e1 : NumUHair.uYN / Ylo = (NumUHair.uYN / yc) * Real.exp (-(PU.cminU * u)) := by
          simp only [Ylo, Real.exp_neg]; field_simp [hyc_pos.ne', (Real.exp_pos (PU.cminU * u)).ne']
        rw [e1, ← Real.exp_log (div_pos huYN_pos hyc_pos), ← Real.exp_add]
        congr 1
        simp only [sweepS, ConvQ.uGrid_last]
        field_simp [hc0.ne']
        ring
      rw [hbase, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp_eq] at hst
    exact hst.trans (ConvStep.Mhat_ge_tail hG_anti hT0 hκ hcell)

private theorem sweepM_int_le {G : List ℝ} {T yc τρ τ : ℝ} {i0 : ℕ}
    (hi0 : i0 < 2817) (hyc_pos : 0 < yc) (hyc : NumUHair.uGrid.getD i0 0 = yc)
    (hG0 : ∀ i, 0 ≤ G.getD i 0)
    (hanti : ∀ i, i + 1 < 2817 → G.getD (i + 1) 0 ≤ G.getD i 0)
    (htail : T ≤ G.getD 2816 0) (hT0 : 0 ≤ T) (hτ : τρ ≤ τ) :
    (∫ t in τρ..τ, sweepM G T yc τρ t i0) ≤
      ((∑ i ∈ Finset.Ico i0 2817,
          G.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
            - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
        + T / 4) / PU.cminU := by
  have hc0 := PU.cminU_pos
  have hshift : (∫ t in τρ..τ, sweepM G T yc τρ t i0) =
      ∫ u in (0 : ℝ)..(τ - τρ), ConvStep.Mhat (sweepGt G T) (sweepS yc) i0 2817 T (4 * PU.cminU) u := by
    rw [show (∫ t in τρ..τ, sweepM G T yc τρ t i0) =
        ∫ t in τρ..τ, ConvStep.Mhat (sweepGt G T) (sweepS yc) i0 2817 T (4 * PU.cminU) (t - τρ) by rfl,
      intervalIntegral.integral_comp_sub_right
        (fun u => ConvStep.Mhat (sweepGt G T) (sweepS yc) i0 2817 T (4 * PU.cminU) u) τρ, sub_self]
  rw [hshift]
  have hκpos : 0 < 4 * PU.cminU := mul_pos (by norm_num) hc0
  have hGn : sweepGt G T 2817 = T := by simp [sweepGt]
  have hint := ConvStep.int_Mhat (sweepGt G T) (sweepS yc) i0 2817 T (4 * PU.cminU)
    (sweepS_monoOn hyc_pos i0) (sweepGt_anti hanti htail i0) hT0
    hκpos hGn (sweepS_self hyc_pos hyc) hi0.le (sub_nonneg.2 hτ)
  refine hint.trans ?_
  have hterm : ∀ i ∈ Finset.Ico i0 2817,
      sweepGt G T i * (sweepS yc (i + 1) - sweepS yc i) ≤
        G.getD i 0 * (((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2) / PU.cminU) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hi_pos : 0 < NumUHair.uGrid.getD i 0 := uGrid_pos i (by omega)
    have hi1_pos : 0 < NumUHair.uGrid.getD (i + 1) 0 := uGrid_pos (i + 1) (by omega)
    have hlt : NumUHair.uGrid.getD i 0 ≤ NumUHair.uGrid.getD (i + 1) 0 :=
      (ConvQ.uGrid_lt (by omega)).le
    have hGt_eq : sweepGt G T i = G.getD i 0 := by simp [sweepGt, hi.2]
    have hdiff : sweepS yc (i + 1) - sweepS yc i =
        (Real.log (NumUHair.uGrid.getD (i + 1) 0) - Real.log (NumUHair.uGrid.getD i 0)) / PU.cminU := by
      simp only [sweepS, Real.log_div hi1_pos.ne' hyc_pos.ne', Real.log_div hi_pos.ne' hyc_pos.ne']
      ring
    rw [hGt_eq, hdiff]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (ConvGeom.log_div_le_wt hi_pos hlt) hc0.le) (hG0 i)
  calc (∑ i ∈ Finset.Ico i0 2817, sweepGt G T i * (sweepS yc (i + 1) - sweepS yc i)) + T / (4 * PU.cminU)
      ≤ (∑ i ∈ Finset.Ico i0 2817, G.getD i 0 *
          (((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
            - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2) / PU.cminU))
          + T / (4 * PU.cminU) := add_le_add (Finset.sum_le_sum hterm) le_rfl
    _ = ((∑ i ∈ Finset.Ico i0 2817,
          G.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
            - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
          + T / 4) / PU.cminU := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        ring

end Majorant

/-! ### Generic `ConvSpec` proof for any cell -/

section GenericConv

private theorem thPhi_mul_epsU_eq_fE {B : BSData} {ρ t s Y : ℝ} (hY : ρ / B.lam t = Y) (hYpos : 0 < Y) :
    PU.epsU s * PU.thPhi B ρ t s = PU.eps28 * fE (Real.exp s) * WU (Real.log (Real.exp s / Y)) * (28 / Real.exp s) := by
  have hy0 : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  unfold PU.epsU PU.thPhi PU.eps28 fE
  rw [hY, Real.log_div (Real.exp_pos s).ne' hYpos.ne', Real.log_exp]
  have he4 : Real.exp (-(4 * s)) = (Real.exp s ^ 4)⁻¹ := by
    rw [Real.exp_neg, show (4 : ℝ) * s = (4 : ℕ) * s by norm_num, Real.exp_nat_mul]
  rw [he4]
  field_simp

private theorem thPhi_mul_epsU_eq_fX {B : BSData} {ρ t s Y : ℝ} (hY : ρ / B.lam t = Y) (hYpos : 0 < Y) :
    PU.epsU s * PU.thPhi B ρ t s =
      fX (Real.exp s) * WU (Real.log (Real.exp s / Y)) * (PU.epsU s * (28 / Real.exp s)) := by
  have hy0 : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  unfold PU.thPhi fX
  rw [hY, Real.log_div (Real.exp_pos s).ne' hYpos.ne', Real.log_exp]
  field_simp

private theorem T_deltaU_mul_pExp (k : ℕ) :
    NumUHair.T_deltaU k = pExp ^ (2 * k) * NumUHair.T_deltaU 0 := by
  unfold NumUHair.T_deltaU
  simp only [pow_zero, one_mul]
  rw [show pExp ^ (2 * k) = (pExp ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
  ring

private theorem continuous_WU' : Continuous (fun r : ℝ => WU r) :=
  (WJ.contDiff_WU_sub 0).continuous.congr fun r => by simp

private theorem continuous_sstep' : Continuous LemmaO.sstep :=
  continuous_iff_continuousAt.2 fun s => (LemmaO.hasDerivAt_sstep s).continuousAt

private theorem continuousOn_shell_thPhi {B : BSData} {σ ρ : ℝ}
    (hρ : 0 < ρ) (hF : frame_input B σ) (hpos : lamPos_input B σ) :
    ContinuousOn (fun q : ℝ × ℝ => PU.thPhi B ρ q.1 q.2)
      (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) := by
  have hlamC : ContinuousOn (fun q : ℝ × ℝ => B.lam q.1)
      (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) :=
    (lam_continuousOn hF).comp continuousOn_fst fun q hq => hq.1
  have hWUc : ContinuousOn (fun q : ℝ × ℝ => WU (q.2 - Real.log (ρ / B.lam q.1)))
      (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) := by
    refine continuous_WU'.continuousOn.comp
      (continuousOn_snd.sub (ContinuousOn.log ?_ ?_)) (Set.mapsTo_univ _ _)
    · exact continuousOn_const.div hlamC fun q hq => (hpos q.1 hq.1).ne'
    · intro q hq
      exact (div_pos hρ (hpos q.1 hq.1)).ne'
  have hD : ContinuousOn (fun q : ℝ × ℝ => DU q.2) (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) :=
    (WJ.contDiff_DU.continuous.comp continuous_snd).continuousOn
  have hP : ContinuousOn (fun q : ℝ × ℝ => phiU q.2) (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) :=
    (WJ.contDiff_phiU.continuous.comp continuous_snd).continuousOn
  exact (hWUc.mul hD).mul hP

private theorem shell_mul_zU_integrable {B : BSData} {σ t : ℝ} (j : ℕ)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hsm : smooth_input B σ) (ht : t ∈ Icc B.τ₁ σ)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (Real.log 28) (Real.log 56))) :
    IntervalIntegrable (fun s => φ s * PU.zU B j t s ^ 2) volume (Real.log 28) (Real.log 56) := by
  have hz : ContinuousOn (fun s => PU.zU B j t s) (Icc (Real.log 28) (Real.log 56)) :=
    ConvGeom.v_ramp_sDer_continuousOn hF hpos hab hsm ht j
  exact (hφ.mul (hz.pow 2)).intervalIntegrable_of_Icc ConvGeom.log28_le_log56

private theorem xA_piece_integrable {B : BSData} {σ ρ τρ τ : ℝ} (k : ℕ)
    (hτ : τ ∈ Icc τρ σ) (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ) :
    IntervalIntegrable
      (fun t => ∫ s in Real.log 28..Real.log 56,
        PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2) volume τρ τ := by
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_gt
  · simp
  · have hlt : B.τ₁ < σ := hτρ.trans_lt (hτ_gt.trans_le hτ.2)
    have h14 : Real.log 14 < Real.log 700 := SA.D1.log14_lt_log700
    have h28 : Real.log 28 ≤ Real.log 56 := ConvGeom.log28_le_log56
    set t1 := σ - B.τ₁
    have ht1 : 0 < t1 := sub_pos.mpr hlt
    set Gs : ℝ × ℝ → ℝ := fun q => B.vA (B.τ₁ + q.1) (Real.exp q.2)
    have hGs : ContDiffOn ℝ ∞ Gs (LemmaO.rect t1 (Real.log 14) (Real.log 700)) := by
      have hmap : MapsTo (fun q : ℝ × ℝ => (B.τ₁ + q.1, q.2))
          (LemmaO.rect t1 (Real.log 14) (Real.log 700)) (RgnU B σ) := by
        intro q hq
        have htI : B.τ₁ + q.1 ∈ Icc B.τ₁ σ := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
        have h1 := ConvGeom.lam1_pos_of hpos hlt.le
        have hl := hpos (B.τ₁ + q.1) htI
        have hle := lam_le_lam1 hF hpos hab htI
        have hYm : 700 ≤ B.Ymax (B.τ₁ + q.1) := by
          unfold BSData.Ymax; rw [le_div_iff₀ hl]; linarith
        exact ⟨htI, hq.2.1, hq.2.2.trans (Real.log_le_log (by norm_num) hYm)⟩
      have hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.f (B.τ₁ + q.1) (Real.exp q.2))
          (LemmaO.rect t1 (Real.log 14) (Real.log 700)) :=
        hsm.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => (B.τ₁ + q.1, q.2)).contDiffOn hmap
      have hα : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => B.alpha (B.τ₁ + q.1))
          (LemmaO.rect t1 (Real.log 14) (Real.log 700)) :=
        hαm.1.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.τ₁ + q.1).contDiffOn
          fun q hq => ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      have heq : Gs = fun q => B.f (B.τ₁ + q.1) (Real.exp q.2) - cU * B.alpha (B.τ₁ + q.1) * Real.exp (q.2 * pExp) := by
        funext q
        simp only [Gs, BSData.vA, Uprof, Real.rpow_def_of_pos (Real.exp_pos q.2), Real.log_exp]
      rw [heq]
      exact hf.sub ((contDiffOn_const.mul hα).mul (by fun_prop))
    set zeta : ℝ × ℝ → ℝ := fun q => (LemmaO.pdx t1 (Real.log 14) (Real.log 700))^[k] Gs (q.1 - B.τ₁, q.2)
    have hzc : ContinuousOn zeta (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) := by
      have h0 := (LemmaO.contDiffOn_pdx_iterate hGs ht1 h14 k).continuousOn
      have hcomp : ContinuousOn zeta (Icc B.τ₁ σ ×ˢ Icc (Real.log 14) (Real.log 700)) :=
        h0.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - B.τ₁, q.2)).continuousOn
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      exact hcomp.mono (prod_mono_right (Icc_subset_Icc (Real.log_le_log (by norm_num) (by norm_num))
        (Real.log_le_log (by norm_num) (by norm_num))))
    have hEc : ContinuousOn (fun q : ℝ × ℝ => PU.epsU q.2)
        (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) := by
      unfold PU.epsU; exact (by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (-(4 * q.2))).continuousOn
    have hFc : ContinuousOn (fun q : ℝ × ℝ => PU.epsU q.2 * PU.thPhi B ρ q.1 q.2 * zeta q ^ 2)
        (Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)) :=
      (hEc.mul (continuousOn_shell_thPhi hρ hF hpos)).mul (hzc.pow 2)
    have hpc := SA.D1.continuousOn_paramIntegral h28 hFc
    have hcont : ContinuousOn
        (fun t => ∫ s in Real.log 28..Real.log 56,
          PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2) (Icc B.τ₁ σ) := by
      refine hpc.congr fun t ht => ?_
      have hg := ConvGeom.vA_slice_contDiffOn hF hpos hab hαm hsm ht
      refine (ConvGeom.shell_congr_Ioo h28
        (f := fun s => PU.epsU s * PU.thPhi B ρ t s * zeta (t, s) ^ 2)
        (g := fun s => PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2)
        ((hFc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) fun s hs =>
          ⟨ht, hs⟩).intervalIntegrable_of_Icc h28)
        fun s hs => ?_).2.symm
      have hs' : s ∈ Ioo (Real.log 14) (Real.log 700) :=
        ⟨lt_of_lt_of_le (Real.log_lt_log (by norm_num) (by norm_num : (14 : ℝ) < 28)) hs.1.le,
         lt_trans hs.2 (Real.log_lt_log (by norm_num) (by norm_num : (56 : ℝ) < 700))⟩
      have hca : ContDiffAt ℝ k (fun u => B.vA t (Real.exp u)) s :=
        (hg.contDiffAt (Icc_mem_nhds hs'.1 hs'.2)).of_le (by exact_mod_cast le_top)
      have hτ' : t - B.τ₁ ∈ Icc 0 t1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have eGs : (fun u => B.vA t (Real.exp u)) = fun y => Gs (t - B.τ₁, y) := by
        funext y; simp only [Gs, add_sub_cancel]
      have e1 : sDer k (B.vA t) s = iteratedDerivWithin k (fun u => B.vA t (Real.exp u))
          (Icc (Real.log 14) (Real.log 700)) s :=
        (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h14) hca (Ioo_subset_Icc_self hs')).symm
      have e2 : iteratedDerivWithin k (fun u => B.vA t (Real.exp u)) (Icc (Real.log 14) (Real.log 700)) s =
          zeta (t, s) := by
        rw [eGs]
        exact LemmaO.iteratedDerivWithin_eq_pdx_iterate hGs ht1 h14 hτ' k s (Ioo_subset_Icc_self hs')
      dsimp only
      rw [e1, e2]
    exact (hcont.mono (Icc_subset_Icc hτρ hτ.2)).intervalIntegrable_of_Icc hτ.1

private theorem deltaU_piece_integrable {B : BSData} {σ ρ τρ τ : ℝ} (k : ℕ)
    (hτ : τ ∈ Icc τρ σ) (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hαm : alphaMod_input B σ) :
    IntervalIntegrable
      (fun t => ∫ s in Real.log 28..Real.log 56,
        PU.epsU s * PU.thPhi B ρ t s * sDer k (deltaU B t) s ^ 2) volume τρ τ := by
  have h28 : Real.log 28 ≤ Real.log 56 := ConvGeom.log28_le_log56
  have h1 := ConvGeom.lam1_pos_of hpos (hτρ.trans (hτ.1.trans hτ.2))
  set dom := Icc B.τ₁ σ ×ˢ Icc (Real.log 28) (Real.log 56)
  have hEc : ContinuousOn (fun q : ℝ × ℝ => PU.epsU q.2) dom := by
    unfold PU.epsU; exact (by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (-(4 * q.2))).continuousOn
  have hlamC : ContinuousOn (fun q : ℝ × ℝ => B.lam q.1) dom :=
    (lam_continuousOn hF).comp continuousOn_fst fun q hq => hq.1
  have hαC : ContinuousOn (fun q : ℝ × ℝ => B.alpha q.1) dom :=
    hαm.1.continuousOn.comp continuousOn_fst fun q hq => hq.1
  have hDerC : ContinuousOn
      (fun q : ℝ × ℝ =>
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam q.1) - Real.log B.lam1)) - B.alpha q.1))
          * pExp ^ k * Real.exp (pExp * q.2)) dom := by
    have hLog : ContinuousOn (fun q : ℝ × ℝ => Real.log (B.lam q.1) - Real.log B.lam1) dom :=
      (ContinuousOn.log hlamC fun q hq => (hpos q.1 hq.1).ne').sub continuousOn_const
    have hPLog : ContinuousOn (fun q : ℝ × ℝ => pExp * (Real.log (B.lam q.1) - Real.log B.lam1)) dom :=
      continuousOn_const.mul hLog
    have hExpLam : ContinuousOn (fun q : ℝ × ℝ => Real.exp (pExp * (Real.log (B.lam q.1) - Real.log B.lam1))) dom :=
      (Real.continuous_exp).continuousOn.comp hPLog (Set.mapsTo_univ _ _)
    have hCoef : ContinuousOn (fun q : ℝ × ℝ =>
        cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam q.1) - Real.log B.lam1)) - B.alpha q.1)) dom :=
      continuousOn_const.mul ((continuousOn_const.mul hExpLam).sub hαC)
    have hCoefP : ContinuousOn (fun q : ℝ × ℝ =>
        cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam q.1) - Real.log B.lam1)) - B.alpha q.1) * pExp ^ k) dom :=
      hCoef.mul continuousOn_const
    exact hCoefP.mul
      ((by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp (pExp * q.2)).continuousOn)
  have hFc : ContinuousOn
      (fun q : ℝ × ℝ =>
        PU.epsU q.2 * PU.thPhi B ρ q.1 q.2 *
          ((cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam q.1) - Real.log B.lam1)) - B.alpha q.1))
            * pExp ^ k * Real.exp (pExp * q.2)) ^ 2) dom :=
    (hEc.mul (continuousOn_shell_thPhi hρ hF hpos)).mul (hDerC.pow 2)
  have hpc := SA.D1.continuousOn_paramIntegral h28 hFc
  have hcont : ContinuousOn
      (fun t => ∫ s in Real.log 28..Real.log 56,
        PU.epsU s * PU.thPhi B ρ t s * sDer k (deltaU B t) s ^ 2) (Icc B.τ₁ σ) := by
    refine hpc.congr fun t ht => ?_
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hl := hpos t ht
    have hf : (fun u => deltaU B t (Real.exp u)) = fun u =>
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * Real.exp (pExp * u) :=
      funext (deltaU_exp h1 hl)
    have hd : sDer k (deltaU B t) s =
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * pExp ^ k * Real.exp (pExp * s) := by
      unfold sDer
      rw [hf, iteratedDeriv_const_mul_exp]
    dsimp only
    rw [hd]
  exact (hcont.mono (Icc_subset_Icc hτρ hτ.2)).intervalIntegrable_of_Icc hτ.1

private theorem rampX_bound_aux {U : PU.UData} {B : BSData} {ρ τρ σ yc τ : ℝ} {i0 : ℕ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : yc ≤ ρ / B.lam τρ)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2) ≤ U.C0 k + U.C1 k * T)
    (hC1 : ∀ k < 2, 0 ≤ U.C1 k)
    (hdU0 : NumUHair.T_deltaU 0 ≤ U.P.dU 0)
    (hSC : NumUHair.SweepCert)
    (hi0 : i0 < 2817) (hyc : NumUHair.uGrid.getD i0 0 = yc)
    (h_E_anti : ∀ i, i + 1 < 2817 → NumUHair.SWlist_E.getD (i + 1) 0 ≤ NumUHair.SWlist_E.getD i 0)
    (h_E_nn : ∀ i, 0 ≤ NumUHair.SWlist_E.getD i 0)
    (h_E_tail : (2.983111e-13 : ℝ) ≤ NumUHair.SWlist_E.getD 2816 0)
    (h_E_sum : ((∑ i ∈ Finset.Ico i0 2817,
        NumUHair.SWlist_E.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (2.983111e-13 : ℝ) / 4) / PU.cminU ≤ U.c.SigE)
    (h_X_anti : ∀ i, i + 1 < 2817 → NumUHair.SWlist_X.getD (i + 1) 0 ≤ NumUHair.SWlist_X.getD i 0)
    (h_X_nn : ∀ i, 0 ≤ NumUHair.SWlist_X.getD i 0)
    (h_X_tail : (4.760586e-12 : ℝ) ≤ NumUHair.SWlist_X.getD 2816 0)
    (h_X_sum : ((∑ i ∈ Finset.Ico i0 2817,
        NumUHair.SWlist_X.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (4.760586e-12 : ℝ) / 4) / PU.cminU ≤ U.c.SigX)
    (h_SX : NumUHair.SWlist_X.getD i0 0 ≤ U.c.SX)
    {κ : ℕ} (hκ : κ < 2) (hcR : ContinuousOn (PU.dRamp B ρ (κ + 2)) (Icc τρ σ))
    (hτ : τ ∈ Icc τρ σ) :
    (∫ t in τρ..τ, PU.dRamp B ρ (κ + 2) t) ≤
      U.Dk κ + U.J * pExp ^ (2 * (κ + 2)) * U.P.dU 0
        + 2 * √(U.Dk κ * (U.J * pExp ^ (2 * (κ + 2)) * U.P.dU 0)) := by
  have hyc56 : 56 ≤ yc := by rw [← hyc]; exact uGrid_ge_56 i0 (by omega)
  have hyc_pos : 0 < yc := lt_of_lt_of_le (by norm_num) hyc56
  have h28 : Real.log 28 ≤ Real.log 56 := ConvGeom.log28_le_log56
  have h14 : Real.log 14 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
  have h56 : Real.log 56 ≤ Real.log 700 := Real.log_le_log (by norm_num) (by norm_num)
  have h350 : Real.log 56 ≤ Real.log 350 := Real.log_le_log (by norm_num) (by norm_num)
  have hTE0 : (0 : ℝ) ≤ 2.983111e-13 := by norm_num
  have hTX0 : (0 : ℝ) ≤ 4.760586e-12 := by norm_num
  have hp0 : (0 : ℝ) ≤ pExp := by norm_num [pExp]
  have heps0 : (0 : ℝ) ≤ PU.eps28 := by norm_num [PU.eps28]
  have hT_dU0_nn : 0 ≤ NumUHair.T_deltaU 0 := by
    unfold NumUHair.T_deltaU
    exact mul_nonneg (sq_nonneg _) (Real.log_pos (by norm_num)).le
  set k := κ + 2
  set MX := fun t => sweepM NumUHair.SWlist_X 4.760586e-12 yc τρ t i0
  set ME := fun t => sweepM NumUHair.SWlist_E 2.983111e-13 yc τρ t i0
  have hMX_anti : Antitone MX := sweepM_antitone h_X_anti h_X_tail hTX0
  have hMX0 : ∀ t, 0 ≤ MX t := sweepM_nonneg h_X_anti h_X_tail hTX0
  have hME_anti : Antitone ME := sweepM_antitone h_E_anti h_E_tail hTE0
  have hME0 : ∀ t, 0 ≤ ME t := sweepM_nonneg h_E_anti h_E_tail hTE0
  set x : ℝ → ℝ := fun t => ∫ s in Real.log 28..Real.log 56,
    PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2
  set y : ℝ → ℝ := fun t => ∫ s in Real.log 28..Real.log 56,
    PU.epsU s * PU.thPhi B ρ t s * sDer k (deltaU B t) s ^ 2
  set xA : ℝ → ℝ := fun t => ∫ s in Real.log 28..Real.log 350,
    Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2
  have hx_int : IntervalIntegrable x volume τρ τ :=
    xA_piece_integrable k hτ hτρ hρ hF hpos hab hαm hsm
  have hy_int : IntervalIntegrable y volume τρ τ :=
    deltaU_piece_integrable k hτ hτρ hρ hF hpos hαm
  have hd_int : IntervalIntegrable (PU.dRamp B ρ k) volume τρ τ :=
    (hcR.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hx0 : ∀ t ∈ Icc τρ τ, 0 ≤ x t := fun t _ => by
    refine intervalIntegral.integral_nonneg h28 fun s _ => ?_
    have hW : 0 ≤ PU.epsU s * PU.thPhi B ρ t s := by
      unfold PU.epsU PU.thPhi
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (WU_pos _).le (WJ.DU_pos' s).le) (WJ.phiU_pos' s).le)
    exact mul_nonneg hW (sq_nonneg _)
  have hy0 : ∀ t ∈ Icc τρ τ, 0 ≤ y t := fun t _ => by
    refine intervalIntegral.integral_nonneg h28 fun s _ => ?_
    have hW : 0 ≤ PU.epsU s * PU.thPhi B ρ t s := by
      unfold PU.epsU PU.thPhi
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (WU_pos _).le (WJ.DU_pos' s).le) (WJ.phiU_pos' s).le)
    exact mul_nonneg hW (sq_nonneg _)
  have hxy : ∀ t ∈ Icc τρ τ, PU.dRamp B ρ k t ≤ x t + y t + 2 * √(x t * y t) := fun t ht =>
    ConvGeom.dRamp_split_le hF hpos hab hαm hsm ⟨hτρ.trans ht.1, ht.2.trans hτ.2⟩ k
  have hx_pw : ∀ t ∈ Icc τρ τ, x t ≤ MX t * xA t := by
    intro t ht
    have htσ : t ∈ Icc τρ σ := ⟨ht.1, ht.2.trans hτ.2⟩
    have htB : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans htσ.1, htσ.2⟩
    have hYt_pos : 0 < ρ / B.lam t := div_pos hρ (hpos t htB)
    have hli : IntervalIntegrable (fun s => PU.epsU s * PU.thPhi B ρ t s * sDer k (B.vA t) s ^ 2)
        volume (Real.log 28) (Real.log 56) := by
      have hc : Continuous (fun s => PU.epsU s * PU.thPhi B ρ t s) := by
        unfold PU.epsU PU.thPhi
        have hW := (WJ.contDiff_WU_sub (Real.log (ρ / B.lam t))).continuous
        exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(4 * s))).mul
          ((hW.mul WJ.contDiff_DU.continuous).mul WJ.contDiff_phiU.continuous)
      exact ConvGeom.vA_shell_integrable hF hpos hab hαm hsm htB k hc h28 h14 h56
    have hc_epsw : Continuous (fun s => PU.epsU s * (28 / Real.exp s)) := by
      unfold PU.epsU; exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(4 * s))).mul
        (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne')
    have hri56 : IntervalIntegrable (fun s => MX t * (PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2))
        volume (Real.log 28) (Real.log 56) :=
      (ConvGeom.vA_shell_integrable hF hpos hab hαm hsm htB k hc_epsw h28 h14 h56).const_mul (MX t)
    have hmono : x t ≤ ∫ s in Real.log 28..Real.log 56,
        MX t * (PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2) := by
      refine intervalIntegral.integral_mono_on h28 hli hri56 fun s hs => ?_
      have heq := thPhi_mul_epsU_eq_fX (rfl : ρ / B.lam t = ρ / B.lam t) hYt_pos (s := s)
      rw [heq]
      have hsw := sweepM_pw_le hi0 hyc hSC.SW_X hSC.ST_X (fun _ hy => fX_nonneg hy)
        h_X_anti h_X_tail hTX0 hτρ hρ hF hpos hab hyc_le htσ hs
      have hrest : 0 ≤ PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2 := by
        unfold PU.epsU
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (Real.exp_pos _).le))
          (sq_nonneg _)
      calc fX (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))) * (PU.epsU s * (28 / Real.exp s))
            * sDer k (B.vA t) s ^ 2
          = (fX (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))))
              * (PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2) := by ring
        _ ≤ MX t * (PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2) :=
            mul_le_mul_of_nonneg_right hsw hrest
    have hri350 : IntervalIntegrable (fun s => Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2)
        volume (Real.log 28) (Real.log 350) :=
      ConvGeom.vA_shell_integrable hF hpos hab hαm hsm htB k
        (by unfold PU.epsU at hc_epsw; exact hc_epsw) (h28.trans h350) h14
        (Real.log_le_log (by norm_num) (by norm_num))
    have hext : (∫ s in Real.log 28..Real.log 56, PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2) ≤ xA t := by
      refine intervalIntegral.integral_mono_interval le_rfl h28 h350 ?_ hri350
      exact Filter.Eventually.of_forall fun s => by
        simp only [Pi.zero_apply]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (Real.exp_pos _).le))
          (sq_nonneg _)
    calc x t ≤ MX t * ∫ s in Real.log 28..Real.log 56,
          PU.epsU s * (28 / Real.exp s) * sDer k (B.vA t) s ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]; exact hmono
      _ ≤ MX t * xA t := mul_le_mul_of_nonneg_left hext (hMX0 t)
  have hxA_int : IntegrableOn xA (Ioc τρ τ) volume :=
    ConvGeom.xA_integrableOn hτρ hτ.2 hF hpos hab hαm hsm k
  have hxA_nn : ∀ t ∈ Ioc τρ τ, 0 ≤ xA t := fun t _ =>
    intervalIntegral.integral_nonneg (h28.trans h350) fun s _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (by norm_num) (Real.exp_pos _).le))
        (sq_nonneg _)
  have hMX_xA_int : IntervalIntegrable (fun t => MX t * xA t) volume τρ τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1]
    have hmeas : AEStronglyMeasurable (fun t => MX t * xA t) (volume.restrict (Ioc τρ τ)) :=
      hMX_anti.measurable.aestronglyMeasurable.mul hxA_int.aestronglyMeasurable
    have hdom : ∀ᵐ t ∂(volume.restrict (Ioc τρ τ)), ‖MX t * xA t‖ ≤ ‖MX τρ * xA t‖ := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hMX0 t) (hxA_nn t ht)),
        Real.norm_of_nonneg (mul_nonneg (hMX0 τρ) (hxA_nn t ht))]
      exact mul_le_mul_of_nonneg_right (hMX_anti ht.1.le) (hxA_nn t ht)
    exact (hxA_int.const_mul (MX τρ)).mono hmeas hdom
  have hwin : ∀ T ∈ Icc 0 (τ - τρ), (∫ t in τρ..(τρ + T), xA t) ≤ U.C0 κ + U.C1 κ * T := fun T hT =>
    hXA κ hκ τρ T hτρ hT.1 (by linarith [hT.2, hτ.2])
  have hAbel := ConvAbel.abel_antitone hMX_anti hMX0 hτ.1 hxA_nn hxA_int hwin
  have hC0_nn : 0 ≤ U.C0 κ := by
    have h0 := hXA κ hκ τρ 0 hτρ le_rfl (by linarith [hτ.1, hτ.2])
    simpa using h0
  have hMX_left : MX τρ ≤ U.c.SX := by
    dsimp only [MX]
    rw [sweepM_at_left hi0 hyc_pos hyc]
    exact h_SX
  have hMX_int : (∫ t in τρ..τ, MX t) ≤ U.c.SigX :=
    (sweepM_int_le hi0 hyc_pos hyc h_X_nn h_X_anti h_X_tail hTX0 hτ.1).trans h_X_sum
  have hxA_le_Dk : (∫ t in τρ..τ, x t) ≤ U.Dk κ := by
    calc (∫ t in τρ..τ, x t) ≤ ∫ t in τρ..τ, MX t * xA t :=
          intervalIntegral.integral_mono_on hτ.1 hx_int hMX_xA_int hx_pw
      _ ≤ MX τρ * U.C0 κ + U.C1 κ * ∫ t in τρ..τ, MX t := hAbel
      _ ≤ U.c.SX * U.C0 κ + U.C1 κ * U.c.SigX :=
          add_le_add (mul_le_mul_of_nonneg_right hMX_left hC0_nn)
            (mul_le_mul_of_nonneg_left hMX_int (hC1 κ hκ))
      _ = U.Dk κ := rfl
  set cδ := PU.eps28 * (pExp ^ (2 * k) * U.P.dU 0)
  have hcδ0 : 0 ≤ cδ :=
    mul_nonneg heps0 (mul_nonneg (pow_nonneg hp0 _) (hT_dU0_nn.trans hdU0))
  have hy_pw : ∀ t ∈ Icc τρ τ, y t ≤ ME t * cδ := by
    intro t ht
    have htσ : t ∈ Icc τρ σ := ⟨ht.1, ht.2.trans hτ.2⟩
    have htB : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans htσ.1, htσ.2⟩
    have hYt_pos : 0 < ρ / B.lam t := div_pos hρ (hpos t htB)
    have h1 := ConvGeom.lam1_pos_of hpos (htB.1.trans htB.2)
    have hl := hpos t htB
    have hWc : Continuous (fun s => PU.epsU s * PU.thPhi B ρ t s) := by
      unfold PU.epsU PU.thPhi
      have hW := (WJ.contDiff_WU_sub (Real.log (ρ / B.lam t))).continuous
      exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-(4 * s))).mul
        ((hW.mul WJ.contDiff_DU.continuous).mul WJ.contDiff_phiU.continuous)
    have heqd : (fun s => sDer k (deltaU B t) s) = fun s =>
        (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
          * pExp ^ k * Real.exp (pExp * s) := by
      funext s
      have hf : (fun u => deltaU B t (Real.exp u)) = fun u =>
          (cU * (B.alpha B.τ₁ * Real.exp (pExp * (Real.log (B.lam t) - Real.log B.lam1)) - B.alpha t))
            * Real.exp (pExp * u) := funext (deltaU_exp h1 hl)
      unfold sDer; rw [hf, iteratedDeriv_const_mul_exp]
    have hc_d : Continuous (fun s => sDer k (deltaU B t) s) := by rw [heqd]; fun_prop
    have hli : IntervalIntegrable (fun s => PU.epsU s * PU.thPhi B ρ t s * sDer k (deltaU B t) s ^ 2)
        volume (Real.log 28) (Real.log 56) := (hWc.mul (hc_d.pow 2)).intervalIntegrable _ _
    have hc_om : Continuous (fun s => 28 / Real.exp s) :=
      continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne'
    have hri : IntervalIntegrable (fun s => (ME t * PU.eps28) * (28 / Real.exp s * sDer k (deltaU B t) s ^ 2))
        volume (Real.log 28) (Real.log 56) :=
      ((hc_om.mul (hc_d.pow 2)).intervalIntegrable _ _).const_mul _
    have hmono : y t ≤ ∫ s in Real.log 28..Real.log 56,
        (ME t * PU.eps28) * (28 / Real.exp s * sDer k (deltaU B t) s ^ 2) := by
      refine intervalIntegral.integral_mono_on h28 hli hri fun s hs => ?_
      have heq := thPhi_mul_epsU_eq_fE (rfl : ρ / B.lam t = ρ / B.lam t) hYt_pos (s := s)
      rw [heq]
      have hsw := sweepM_pw_le hi0 hyc hSC.SW_E hSC.ST_E (fun _ hy => fE_nonneg hy)
        h_E_anti h_E_tail hTE0 hτρ hρ hF hpos hab hyc_le htσ hs
      have hrest : 0 ≤ 28 / Real.exp s * sDer k (deltaU B t) s ^ 2 :=
        mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)
      calc PU.eps28 * fE (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t)))
            * (28 / Real.exp s) * sDer k (deltaU B t) s ^ 2
          = (fE (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t)))) * PU.eps28
              * (28 / Real.exp s * sDer k (deltaU B t) s ^ 2) := by ring
        _ ≤ (ME t * PU.eps28) * (28 / Real.exp s * sDer k (deltaU B t) s ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsw heps0) hrest
    have hsh := ConvGeom.shell_deltaU_le hF hpos hab hαm htB k
    rw [T_deltaU_mul_pExp] at hsh
    have hdUk : pExp ^ (2 * k) * NumUHair.T_deltaU 0 ≤ pExp ^ (2 * k) * U.P.dU 0 :=
      mul_le_mul_of_nonneg_left hdU0 (pow_nonneg hp0 _)
    have hMEeps : 0 ≤ ME t * PU.eps28 := mul_nonneg (hME0 t) heps0
    calc y t ≤ (ME t * PU.eps28) * ∫ s in Real.log 28..Real.log 56,
          28 / Real.exp s * sDer k (deltaU B t) s ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]; exact hmono
      _ ≤ (ME t * PU.eps28) * (pExp ^ (2 * k) * U.P.dU 0) :=
          mul_le_mul_of_nonneg_left (hsh.trans hdUk) hMEeps
      _ = ME t * cδ := by simp only [cδ]; ring
  have hy_le_B : (∫ t in τρ..τ, y t) ≤ U.J * pExp ^ (2 * k) * U.P.dU 0 := by
    have hME_int_c : IntervalIntegrable (fun t => ME t * cδ) volume τρ τ :=
      (hME_anti.intervalIntegrable).mul_const cδ
    have h1 := intervalIntegral.integral_mono_on hτ.1 hy_int hME_int_c hy_pw
    rw [intervalIntegral.integral_mul_const] at h1
    have hME_int := (sweepM_int_le hi0 hyc_pos hyc h_E_nn h_E_anti h_E_tail hTE0 hτ.1).trans h_E_sum
    have h2 : (∫ t in τρ..τ, ME t) * cδ ≤ U.c.SigE * cδ := mul_le_mul_of_nonneg_right hME_int hcδ0
    have h3 : U.c.SigE * cδ = U.J * pExp ^ (2 * k) * U.P.dU 0 := by
      simp only [cδ, PU.UData.J]; ring
    exact h1.trans (h2.trans_eq h3)
  have hDk_nn : 0 ≤ U.Dk κ := (intervalIntegral.integral_nonneg hτ.1 hx0).trans hxA_le_Dk
  have hJ_nn : 0 ≤ U.J * pExp ^ (2 * k) * U.P.dU 0 := by
    have hd0 : 0 ≤ U.P.dU 0 := hT_dU0_nn.trans hdU0
    have hSigE0 : 0 ≤ U.c.SigE :=
      (intervalIntegral.integral_nonneg hτ.1 fun t _ => hME0 t).trans
        ((sweepM_int_le hi0 hyc_pos hyc h_E_nn h_E_anti h_E_tail hTE0 hτ.1).trans h_E_sum)
    have hJ0 : 0 ≤ U.J := mul_nonneg heps0 hSigE0
    exact mul_nonneg (mul_nonneg hJ0 (pow_nonneg hp0 _)) hd0
  exact ConvGeom.spaceTime_minkowski hτ.1 hDk_nn hJ_nn hd_int hx_int hy_int hx0 hy0 hxy
    hxA_le_Dk hy_le_B

/-- Generic `ConvSpec` theorem for any centre `(U, i0, yc)` matching the five rational sweep sums. -/
theorem convSpec_of_cell {U : PU.UData} {B : BSData} {ρ τρ σ yc : ℝ} {i0 : ℕ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : yc ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ U.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2) ≤ U.C0 k + U.C1 k * T)
    (hC1 : ∀ k < 2, 0 ≤ U.C1 k)
    (hdU : ∀ j < 3, NumUHair.T_deltaU j ≤ U.P.dU j)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hSC : NumUHair.SweepCert)
    (hi0 : i0 < 2817) (hyc : NumUHair.uGrid.getD i0 0 = yc)
    (h_inn_anti : ∀ i, i + 1 < 2817 → NumUHair.SWlist_inn.getD (i + 1) 0 ≤ NumUHair.SWlist_inn.getD i 0)
    (h_inn_nn : ∀ i, 0 ≤ NumUHair.SWlist_inn.getD i 0)
    (h_inn_tail : (5.731717e-12 : ℝ) ≤ NumUHair.SWlist_inn.getD 2816 0)
    (h_inn_sum : ((∑ i ∈ Finset.Ico i0 2817,
        NumUHair.SWlist_inn.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (5.731717e-12 : ℝ) / 4) / PU.cminU ≤ U.c.SigIn)
    (h_E_anti : ∀ i, i + 1 < 2817 → NumUHair.SWlist_E.getD (i + 1) 0 ≤ NumUHair.SWlist_E.getD i 0)
    (h_E_nn : ∀ i, 0 ≤ NumUHair.SWlist_E.getD i 0)
    (h_E_tail : (2.983111e-13 : ℝ) ≤ NumUHair.SWlist_E.getD 2816 0)
    (h_E_sum : ((∑ i ∈ Finset.Ico i0 2817,
        NumUHair.SWlist_E.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (2.983111e-13 : ℝ) / 4) / PU.cminU ≤ U.c.SigE)
    (h_X_anti : ∀ i, i + 1 < 2817 → NumUHair.SWlist_X.getD (i + 1) 0 ≤ NumUHair.SWlist_X.getD i 0)
    (h_X_nn : ∀ i, 0 ≤ NumUHair.SWlist_X.getD i 0)
    (h_X_tail : (4.760586e-12 : ℝ) ≤ NumUHair.SWlist_X.getD 2816 0)
    (h_X_sum : ((∑ i ∈ Finset.Ico i0 2817,
        NumUHair.SWlist_X.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (4.760586e-12 : ℝ) / 4) / PU.cminU ≤ U.c.SigX)
    (h_rs_anti : ∀ i, i + 1 < 2817 → NumUHair.SWlist_rs.getD (i + 1) 0 ≤ NumUHair.SWlist_rs.getD i 0)
    (h_rs_nn : ∀ i, 0 ≤ NumUHair.SWlist_rs.getD i 0)
    (h_rs_tail : (3.302128e-15 : ℝ) ≤ NumUHair.SWlist_rs.getD 2816 0)
    (h_rs_sum : ((∑ i ∈ Finset.Ico i0 2817,
        NumUHair.SWlist_rs.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
          - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (3.302128e-15 : ℝ) / 4) / PU.cminU ≤ U.c.SigRs)
    (h_SX : NumUHair.SWlist_X.getD i0 0 ≤ U.c.SX) :
    PU.ConvSpec U B ρ τρ σ := by
  have hyc56 : 56 ≤ yc := by rw [← hyc]; exact uGrid_ge_56 i0 (by omega)
  have hyc_pos : 0 < yc := lt_of_lt_of_le (by norm_num) hyc56
  have h28 : Real.log 28 ≤ Real.log 56 := ConvGeom.log28_le_log56
  have hEk_nn : B.τ₁ ≤ σ → ∀ j < 3, 0 ≤ U.Ek j := by
    intro hτσ j hj
    have h0 : 0 ≤ ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * PU.zU B j B.τ₁ s ^ 2 :=
      intervalIntegral.integral_nonneg h28 fun s _ =>
        mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)
    exact h0.trans (ConvGeom.shell_v_le_Ek hF hpos hab hαm hsm ⟨le_rfl, hτσ⟩
      (hEh B.τ₁ ⟨le_rfl, hτσ⟩ j hj) (hdU j hj))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- infl
    intro τ hτ j hj
    have hT0 : (0 : ℝ) ≤ 5.731717e-12 := by norm_num
    set M := fun t => sweepM NumUHair.SWlist_inn 5.731717e-12 yc τρ t i0
    have hM_anti : Antitone M := sweepM_antitone h_inn_anti h_inn_tail hT0
    have hM0 : ∀ t, 0 ≤ M t := sweepM_nonneg h_inn_anti h_inn_tail hT0
    have hpw : ∀ t ∈ Icc τρ τ, PU.dInfl B ρ j t ≤ M t * U.Ek j := by
      intro t ht
      have htσ : t ∈ Icc τρ σ := ⟨ht.1, ht.2.trans hτ.2⟩
      have htB : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans htσ.1, htσ.2⟩
      have hYt_pos : 0 < ρ / B.lam t := div_pos hρ (hpos t htB)
      have hphiL : ContinuousOn (fun s => deriv (fun s => etaU (Real.exp s) ^ 2) s * PU.thPhi B ρ t s)
          (Icc (Real.log 28) (Real.log 56)) := by
        have hd : EqOn (fun s => deriv (fun s => etaU (Real.exp s) ^ 2) s * PU.thPhi B ρ t s)
            (fun s => (|2 * uS (tU (Real.exp s)) * uS1 (tU (Real.exp s))| / Real.log 2) * PU.thPhi B ρ t s)
            (Icc (Real.log 28) (Real.log 56)) := fun s hs => by
          dsimp only
          rw [ConvGeom.deriv_etaSq_eq_fInn_factor hs]
        refine ContinuousOn.congr ?_ hd
        have hc1 : Continuous (fun s => |2 * uS (tU (Real.exp s)) * uS1 (tU (Real.exp s))| / Real.log 2) := by
          have htU_cont : Continuous (fun s => tU (Real.exp s)) := by
            have e : (fun s => tU (Real.exp s)) = fun s => (s - Real.log 28) / Real.log 2 :=
              funext ConvGeom.tU_exp
            rw [e]; fun_prop
          have huS_c : Continuous (fun s => uS (tU (Real.exp s))) := by
            unfold uS; exact ((continuous_const.mul (htU_cont.pow 3)).sub (continuous_const.mul (htU_cont.pow 4))).add
              (continuous_const.mul (htU_cont.pow 5))
          have huS1_c : Continuous (fun s => uS1 (tU (Real.exp s))) := by
            unfold uS1; exact ((continuous_const.mul (htU_cont.pow 2)).sub (continuous_const.mul (htU_cont.pow 3))).add
              (continuous_const.mul (htU_cont.pow 4))
          exact (((continuous_const.mul huS_c).mul huS1_c).abs).div_const _
        have hc2 : Continuous (PU.thPhi B ρ t) := by
          unfold PU.thPhi
          exact ((continuous_WU'.comp (continuous_id.sub continuous_const)).mul WJ.contDiff_DU.continuous).mul
            WJ.contDiff_phiU.continuous
        exact (hc1.mul hc2).continuousOn
      have hli := shell_mul_zU_integrable j hF hpos hab hsm htB hphiL
      have hphiR : ContinuousOn (fun s => M t * (28 / Real.exp s)) (Icc (Real.log 28) (Real.log 56)) :=
        (continuous_const.mul (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne')).continuousOn
      have hri := shell_mul_zU_integrable j hF hpos hab hsm htB hphiR
      have hint : PU.dInfl B ρ j t ≤ ∫ s in Real.log 28..Real.log 56, M t * (28 / Real.exp s) * PU.zU B j t s ^ 2 := by
        refine intervalIntegral.integral_mono_on h28 hli hri fun s hs => ?_
        rw [ConvGeom.dInfl_integrand_eq (rfl : ρ / B.lam t = ρ / B.lam t) hYt_pos hs j]
        have hsw := sweepM_pw_le hi0 hyc hSC.SW_inn hSC.ST_inn (fun _ hy => fInn_nonneg hy)
          h_inn_anti h_inn_tail hT0 hτρ hρ hF hpos hab hyc_le htσ hs
        have hrest : 0 ≤ (28 / Real.exp s) * PU.zU B j t s ^ 2 :=
          mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)
        calc fInn (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))) * (28 / Real.exp s) * PU.zU B j t s ^ 2
            = (fInn (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t)))) * ((28 / Real.exp s) * PU.zU B j t s ^ 2) := by ring
          _ ≤ M t * ((28 / Real.exp s) * PU.zU B j t s ^ 2) := mul_le_mul_of_nonneg_right hsw hrest
          _ = M t * (28 / Real.exp s) * PU.zU B j t s ^ 2 := by ring
      have hsh := ConvGeom.shell_v_le_Ek hF hpos hab hαm hsm htB (hEh t htB j hj) (hdU j hj)
      calc PU.dInfl B ρ j t
          ≤ M t * ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * PU.zU B j t s ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            refine hint.trans_eq (intervalIntegral.integral_congr fun s _ => by ring)
        _ ≤ M t * U.Ek j := mul_le_mul_of_nonneg_left hsh (hM0 t)
    have hli_t : IntervalIntegrable (PU.dInfl B ρ j) volume τρ τ :=
      ((hcI j hj).mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
    have hri_t : IntervalIntegrable (fun t => M t * U.Ek j) volume τρ τ :=
      (hM_anti.intervalIntegrable).mul_const (U.Ek j)
    have h1 := intervalIntegral.integral_mono_on hτ.1 hli_t hri_t hpw
    rw [intervalIntegral.integral_mul_const] at h1
    have hMint := (sweepM_int_le hi0 hyc_pos hyc h_inn_nn h_inn_anti h_inn_tail hT0 hτ.1).trans h_inn_sum
    exact h1.trans (mul_le_mul_of_nonneg_right hMint (hEk_nn (hτρ.trans (hτ.1.trans hτ.2)) j hj))
  · -- rampE
    intro τ hτ k hk
    have hT0 : (0 : ℝ) ≤ 2.983111e-13 := by norm_num
    set M := fun t => sweepM NumUHair.SWlist_E 2.983111e-13 yc τρ t i0
    have hM_anti : Antitone M := sweepM_antitone h_E_anti h_E_tail hT0
    have hM0 : ∀ t, 0 ≤ M t := sweepM_nonneg h_E_anti h_E_tail hT0
    have heps0 : 0 ≤ PU.eps28 := by norm_num [PU.eps28]
    have hpw : ∀ t ∈ Icc τρ τ, PU.dRamp B ρ k t ≤ PU.eps28 * M t * U.Ek k := by
      intro t ht
      have htσ : t ∈ Icc τρ σ := ⟨ht.1, ht.2.trans hτ.2⟩
      have htB : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans htσ.1, htσ.2⟩
      have hYt_pos : 0 < ρ / B.lam t := div_pos hρ (hpos t htB)
      have hphiL : ContinuousOn (fun s => PU.epsU s * PU.thPhi B ρ t s)
          (Icc (Real.log 28) (Real.log 56)) := by
        unfold PU.epsU PU.thPhi
        have hc : Continuous (fun s => Real.exp (-(4 * s)) *
            (WU (s - Real.log (ρ / B.lam t)) * DU s * phiU s)) :=
          (by fun_prop : Continuous fun s : ℝ => Real.exp (-(4 * s))).mul
            (((continuous_WU'.comp (continuous_id.sub continuous_const)).mul WJ.contDiff_DU.continuous).mul
              WJ.contDiff_phiU.continuous)
        exact hc.continuousOn
      have hli := shell_mul_zU_integrable k hF hpos hab hsm htB hphiL
      have hphiR : ContinuousOn (fun s => PU.eps28 * M t * (28 / Real.exp s))
          (Icc (Real.log 28) (Real.log 56)) :=
        (continuous_const.mul (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne')).continuousOn
      have hri := shell_mul_zU_integrable k hF hpos hab hsm htB hphiR
      have hint : PU.dRamp B ρ k t ≤ ∫ s in Real.log 28..Real.log 56,
          PU.eps28 * M t * (28 / Real.exp s) * PU.zU B k t s ^ 2 := by
        refine intervalIntegral.integral_mono_on h28 hli hri fun s hs => ?_
        rw [ConvGeom.dRamp_integrand_eq_fE (rfl : ρ / B.lam t = ρ / B.lam t) hYt_pos k]
        have hsw := sweepM_pw_le hi0 hyc hSC.SW_E hSC.ST_E (fun _ hy => fE_nonneg hy)
          h_E_anti h_E_tail hT0 hτρ hρ hF hpos hab hyc_le htσ hs
        have hrest : 0 ≤ (28 / Real.exp s) * PU.zU B k t s ^ 2 :=
          mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)
        calc PU.eps28 * fE (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t)))
              * (28 / Real.exp s) * PU.zU B k t s ^ 2
            = PU.eps28 * (fE (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))))
                * ((28 / Real.exp s) * PU.zU B k t s ^ 2) := by ring
          _ ≤ PU.eps28 * M t * ((28 / Real.exp s) * PU.zU B k t s ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsw heps0) hrest
          _ = PU.eps28 * M t * (28 / Real.exp s) * PU.zU B k t s ^ 2 := by ring
      have hsh := ConvGeom.shell_v_le_Ek hF hpos hab hαm hsm htB (hEh t htB k hk) (hdU k hk)
      calc PU.dRamp B ρ k t
          ≤ (PU.eps28 * M t) * ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * PU.zU B k t s ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            refine hint.trans_eq (intervalIntegral.integral_congr fun s _ => by ring)
        _ ≤ PU.eps28 * M t * U.Ek k := mul_le_mul_of_nonneg_left hsh (mul_nonneg heps0 (hM0 t))
    have hli_t : IntervalIntegrable (PU.dRamp B ρ k) volume τρ τ :=
      ((hcR k (by omega)).mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
    have hri_t : IntervalIntegrable (fun t => PU.eps28 * M t * U.Ek k) volume τρ τ :=
      ((hM_anti.intervalIntegrable).const_mul PU.eps28).mul_const (U.Ek k)
    have h1 := intervalIntegral.integral_mono_on hτ.1 hli_t hri_t hpw
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at h1
    have hMint := (sweepM_int_le hi0 hyc_pos hyc h_E_nn h_E_anti h_E_tail hT0 hτ.1).trans h_E_sum
    calc (∫ t in τρ..τ, PU.dRamp B ρ k t) ≤ PU.eps28 * (∫ t in τρ..τ, M t) * U.Ek k := h1
      _ ≤ PU.eps28 * U.c.SigE * U.Ek k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMint heps0) (hEk_nn (hτρ.trans (hτ.1.trans hτ.2)) k hk)
      _ = U.J * U.Ek k := by rfl
  · -- ramp2X
    intro τ hτ
    exact rampX_bound_aux hF hpos hab hαm hsm hτρ hρ hyc_le hXA hC1 (hdU 0 (by norm_num)) hSC
      hi0 hyc h_E_anti h_E_nn h_E_tail h_E_sum h_X_anti h_X_nn h_X_tail h_X_sum h_SX
      (κ := 0) (by norm_num) (hcR 2 (by norm_num)) hτ
  · -- ramp3X
    intro τ hτ
    exact rampX_bound_aux hF hpos hab hαm hsm hτρ hρ hyc_le hXA hC1 (hdU 0 (by norm_num)) hSC
      hi0 hyc h_E_anti h_E_nn h_E_tail h_E_sum h_X_anti h_X_nn h_X_tail h_X_sum h_SX
      (κ := 1) (by norm_num) (hcR 3 (by norm_num)) hτ
  · -- rs
    intro τ hτ
    have hT0 : (0 : ℝ) ≤ 3.302128e-15 := by norm_num
    set M := fun t => sweepM NumUHair.SWlist_rs 3.302128e-15 yc τρ t i0
    have hM_anti : Antitone M := sweepM_antitone h_rs_anti h_rs_tail hT0
    have hM0 : ∀ t, 0 ≤ M t := sweepM_nonneg h_rs_anti h_rs_tail hT0
    have hpw : ∀ t ∈ Icc τρ τ, PU.dRs B ρ t ≤ M t * U.Ek 2 := by
      intro t ht
      have htσ : t ∈ Icc τρ σ := ⟨ht.1, ht.2.trans hτ.2⟩
      have htB : t ∈ Icc B.τ₁ σ := ⟨hτρ.trans htσ.1, htσ.2⟩
      have hYt_pos : 0 < ρ / B.lam t := div_pos hρ (hpos t htB)
      have hphiL : ContinuousOn (fun s => PU.epsU s * max 0 (PU.GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU)
          * etaU (Real.exp s) ^ 2 * WU (s - Real.log (ρ / B.lam t)) * phiU s)
          (Icc (Real.log 28) (Real.log 56)) := by
        have hd : EqOn
            (fun s => PU.epsU s * max 0 (PU.GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU)
              * etaU (Real.exp s) ^ 2 * WU (s - Real.log (ρ / B.lam t)) * phiU s)
            (fun s => PU.epsU s * max 0 (PU.GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU)
              * uS (tU (Real.exp s)) ^ 2 * WU (s - Real.log (ρ / B.lam t)) * phiU s)
            (Icc (Real.log 28) (Real.log 56)) := fun s hs => by
          dsimp only
          rw [ConvGeom.etaU_exp_eq_uS hs]
        refine ContinuousOn.congr ?_ hd
        have h1 : Continuous (fun s => PU.epsU s) := by
          unfold PU.epsU; fun_prop
        have h2 : Continuous (fun s => max 0 (PU.GhL 2 2 * DU s - (1 - 4 * SA.abar) * gU)) :=
          continuous_const.max ((continuous_const.mul WJ.contDiff_DU.continuous).sub continuous_const)
        have h3 : Continuous (fun s => uS (tU (Real.exp s)) ^ 2) := by
          have htU_cont : Continuous (fun s => tU (Real.exp s)) := by
            have e : (fun s => tU (Real.exp s)) = fun s => (s - Real.log 28) / Real.log 2 :=
              funext ConvGeom.tU_exp
            rw [e]; fun_prop
          unfold uS
          exact (((continuous_const.mul (htU_cont.pow 3)).sub (continuous_const.mul (htU_cont.pow 4))).add
            (continuous_const.mul (htU_cont.pow 5))).pow 2
        have h4 : Continuous (fun s => WU (s - Real.log (ρ / B.lam t))) :=
          continuous_WU'.comp (continuous_id.sub continuous_const)
        exact ((((h1.mul h2).mul h3).mul h4).mul WJ.contDiff_phiU.continuous).continuousOn
      have hli := shell_mul_zU_integrable 2 hF hpos hab hsm htB hphiL
      have hphiR : ContinuousOn (fun s => M t * (28 / Real.exp s)) (Icc (Real.log 28) (Real.log 56)) :=
        (continuous_const.mul (continuous_const.div Real.continuous_exp fun s => (Real.exp_pos s).ne')).continuousOn
      have hri := shell_mul_zU_integrable 2 hF hpos hab hsm htB hphiR
      have hint : PU.dRs B ρ t ≤ ∫ s in Real.log 28..Real.log 56, M t * (28 / Real.exp s) * PU.zU B 2 t s ^ 2 := by
        refine intervalIntegral.integral_mono_on h28 hli hri fun s hs => ?_
        rw [ConvGeom.dRs_integrand_eq (rfl : ρ / B.lam t = ρ / B.lam t) hYt_pos hs]
        have hsw := sweepM_pw_le hi0 hyc hSC.SW_rs hSC.ST_rs (fun _ hy => fRs_nonneg hy)
          h_rs_anti h_rs_tail hT0 hτρ hρ hF hpos hab hyc_le htσ hs
        have hrest : 0 ≤ (28 / Real.exp s) * PU.zU B 2 t s ^ 2 :=
          mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)
        calc fRs 3.4276835e5 (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t))) * (28 / Real.exp s) * PU.zU B 2 t s ^ 2
            = (fRs 3.4276835e5 (Real.exp s) * WU (Real.log (Real.exp s / (ρ / B.lam t)))) * ((28 / Real.exp s) * PU.zU B 2 t s ^ 2) := by ring
          _ ≤ M t * ((28 / Real.exp s) * PU.zU B 2 t s ^ 2) := mul_le_mul_of_nonneg_right hsw hrest
          _ = M t * (28 / Real.exp s) * PU.zU B 2 t s ^ 2 := by ring
      have hsh := ConvGeom.shell_v_le_Ek hF hpos hab hαm hsm htB (hEh t htB 2 (by norm_num)) (hdU 2 (by norm_num))
      calc PU.dRs B ρ t
          ≤ M t * ∫ s in Real.log 28..Real.log 56, 28 / Real.exp s * PU.zU B 2 t s ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            refine hint.trans_eq (intervalIntegral.integral_congr fun s _ => by ring)
        _ ≤ M t * U.Ek 2 := mul_le_mul_of_nonneg_left hsh (hM0 t)
    have hli_t : IntervalIntegrable (PU.dRs B ρ) volume τρ τ :=
      (hcRs.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
    have hri_t : IntervalIntegrable (fun t => M t * U.Ek 2) volume τρ τ :=
      (hM_anti.intervalIntegrable).mul_const (U.Ek 2)
    have h1 := intervalIntegral.integral_mono_on hτ.1 hli_t hri_t hpw
    rw [intervalIntegral.integral_mul_const] at h1
    have hMint := (sweepM_int_le hi0 hyc_pos hyc h_rs_nn h_rs_anti h_rs_tail hT0 hτ.1).trans h_rs_sum
    exact h1.trans (mul_le_mul_of_nonneg_right hMint (hEk_nn (hτρ.trans (hτ.1.trans hτ.2)) 2 (by norm_num)))

end GenericConv

/-! ### Instantiation at all 19 `uLit_*` cells -/

section Cells

private theorem map_cast_getD (l : List ℚ) (i : ℕ) :
    (l.map (fun q : ℚ => (q : ℝ))).getD i 0 = ((l.getD i 0 : ℚ) : ℝ) := by
  by_cases hi : i < l.length
  · simp [List.getD, hi]
  · simp [List.getD, Nat.not_lt.1 hi]

private theorem list_anti_cast {lq : List ℚ} {lr : List ℝ} (hlink : lr = lq.map (fun q : ℚ => (q : ℝ)))
    (hstep : ∀ i : ℕ, i + 1 < 2817 → lq.getD (i + 1) 0 ≤ lq.getD i 0) :
    ∀ i, i + 1 < 2817 → lr.getD (i + 1) 0 ≤ lr.getD i 0 := by
  intro i hi
  rw [hlink, map_cast_getD, map_cast_getD]
  exact Rat.cast_le.2 (hstep i hi)

private theorem mkCell_convSpec {U : PU.UData} {B : BSData} {ρ τρ σ : ℝ}
    {i0 : ℕ} {q_yc q_inn q_E q_X q_rs q_SX : ℚ}
    (hi0 : i0 < 2817)
    (hy : ConvQ.uGridQ.getD i0 0 = q_yc)
    (h_inn_mem : (i0, q_inn) ∈ ConvQ.targets_innQ)
    (h_E_mem : (i0, q_E) ∈ ConvQ.targets_EQ)
    (h_X_mem : (i0, q_X) ∈ ConvQ.targets_XQ)
    (h_rs_mem : (i0, q_rs) ∈ ConvQ.targets_rsQ)
    (h_SX_mem : (i0, q_SX) ∈ ConvQ.targets_SXQ)
    (hSigIn : (q_inn : ℝ) ≤ U.c.SigIn) (hSigE : (q_E : ℝ) ≤ U.c.SigE)
    (hSigX : (q_X : ℝ) ≤ U.c.SigX) (hSigRs : (q_rs : ℝ) ≤ U.c.SigRs)
    (hSX : (q_SX : ℝ) ≤ U.c.SX)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (q_yc : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ U.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2) ≤ U.C0 k + U.C1 k * T)
    (hC1 : ∀ k < 2, 0 ≤ U.C1 k)
    (hdU : ∀ j < 3, NumUHair.T_deltaU j ≤ U.P.dU j)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) :
    PU.ConvSpec U B ρ τρ σ := by
  have hyc : NumUHair.uGrid.getD i0 0 = (q_yc : ℝ) := ConvQ.uGrid_eq_yc i0 q_yc ⟨q_yc, rfl, hy⟩
  have h_inn_sum : ((∑ i ∈ Finset.Ico i0 2817,
      NumUHair.SWlist_inn.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
        - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (5.731717e-12 : ℝ) / 4) / PU.cminU ≤ U.c.SigIn := by
    have h1 := ConvQ.closedSum_inn_le ⟨q_inn, rfl, h_inn_mem⟩
    rw [ConvQ.ST_innQ_cast] at h1
    exact h1.trans hSigIn
  have h_E_sum : ((∑ i ∈ Finset.Ico i0 2817,
      NumUHair.SWlist_E.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
        - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (2.983111e-13 : ℝ) / 4) / PU.cminU ≤ U.c.SigE := by
    have h1 := ConvQ.closedSum_E_le ⟨q_E, rfl, h_E_mem⟩
    rw [ConvQ.ST_EQ_cast] at h1
    exact h1.trans hSigE
  have h_X_sum : ((∑ i ∈ Finset.Ico i0 2817,
      NumUHair.SWlist_X.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
        - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (4.760586e-12 : ℝ) / 4) / PU.cminU ≤ U.c.SigX := by
    have h1 := ConvQ.closedSum_X_le ⟨q_X, rfl, h_X_mem⟩
    rw [ConvQ.ST_XQ_cast] at h1
    exact h1.trans hSigX
  have h_rs_sum : ((∑ i ∈ Finset.Ico i0 2817,
      NumUHair.SWlist_rs.getD i 0 * ((NumUHair.uGrid.getD (i + 1) 0 / NumUHair.uGrid.getD i 0
        - NumUHair.uGrid.getD i 0 / NumUHair.uGrid.getD (i + 1) 0) / 2))
      + (3.302128e-15 : ℝ) / 4) / PU.cminU ≤ U.c.SigRs := by
    have h1 := ConvQ.closedSum_rs_le ⟨q_rs, rfl, h_rs_mem⟩
    rw [ConvQ.ST_rsQ_cast] at h1
    exact h1.trans hSigRs
  have h_SX : NumUHair.SWlist_X.getD i0 0 ≤ U.c.SX :=
    (ConvQ.SX_le ⟨q_SX, rfl, h_SX_mem⟩).trans hSX
  have h_inn_tail : (5.731717e-12 : ℝ) ≤ NumUHair.SWlist_inn.getD 2816 0 := by
    have h1 := ConvQ.SWlist_inn_tail_le; rwa [ConvQ.ST_innQ_cast] at h1
  have h_E_tail : (2.983111e-13 : ℝ) ≤ NumUHair.SWlist_E.getD 2816 0 := by
    have h1 := ConvQ.SWlist_E_tail_le; rwa [ConvQ.ST_EQ_cast] at h1
  have h_X_tail : (4.760586e-12 : ℝ) ≤ NumUHair.SWlist_X.getD 2816 0 := by
    have h1 := ConvQ.SWlist_X_tail_le; rwa [ConvQ.ST_XQ_cast] at h1
  have h_rs_tail : (3.302128e-15 : ℝ) ≤ NumUHair.SWlist_rs.getD 2816 0 := by
    have h1 := ConvQ.SWlist_rs_tail_le; rwa [ConvQ.ST_rsQ_cast] at h1
  exact convSpec_of_cell hF hpos hab hαm hsm hτρ hρ hyc_le hEh hXA hC1 hdU hcI hcR hcRs
    (sweepCert_of_numUHair hN) hi0 hyc
    (list_anti_cast ConvQ.link_inn fun _ hi => ConvQ.SWinnQ_anti_step hi) ConvQ.SWlist_inn_nonneg h_inn_tail h_inn_sum
    (list_anti_cast ConvQ.link_E fun _ hi => ConvQ.SWEQ_anti_step hi) ConvQ.SWlist_E_nonneg h_E_tail h_E_sum
    (list_anti_cast ConvQ.link_X fun _ hi => ConvQ.SWXQ_anti_step hi) ConvQ.SWlist_X_nonneg h_X_tail h_X_sum
    (list_anti_cast ConvQ.link_rs fun _ hi => ConvQ.SWrsQ_anti_step hi) ConvQ.SWlist_rs_nonneg h_rs_tail h_rs_sum
    h_SX

private theorem hairK_C1_nn : ∀ k < 2, 0 ≤ Glue.hairK.C1 k := by
  intro k hk; interval_cases k <;> norm_num [Glue.hairK]

private theorem qLink_hdU (hQ : QLink QHair) : ∀ j < 3, NumUHair.T_deltaU j ≤ PU.puLit.dU j := by
  intro j hj
  interval_cases j
  · exact hQ.deltaU_0
  · exact hQ.deltaU_1
  · exact hQ.deltaU_2

private theorem convSpec_at_uLit {B : BSData} {ρ τρ σ : ℝ} {c : PU.CellData}
    {i0 : ℕ} {q_yc q_inn q_E q_X q_rs q_SX : ℚ}
    (hi0 : i0 < 2817)
    (hy : ConvQ.uGridQ.getD i0 0 = q_yc)
    (h_inn_mem : (i0, q_inn) ∈ ConvQ.targets_innQ)
    (h_E_mem : (i0, q_E) ∈ ConvQ.targets_EQ)
    (h_X_mem : (i0, q_X) ∈ ConvQ.targets_XQ)
    (h_rs_mem : (i0, q_rs) ∈ ConvQ.targets_rsQ)
    (h_SX_mem : (i0, q_SX) ∈ ConvQ.targets_SXQ)
    (hSigIn : (q_inn : ℝ) ≤ c.SigIn) (hSigE : (q_E : ℝ) ≤ c.SigE)
    (hSigX : (q_X : ℝ) ≤ c.SigX) (hSigRs : (q_rs : ℝ) ≤ c.SigRs)
    (hSX : (q_SX : ℝ) ≤ c.SX)
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (q_yc : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec ⟨PU.puLit, Glue.hairK.Eh, Glue.hairK.C0, Glue.hairK.C1, c⟩ B ρ τρ σ :=
  mkCell_convSpec hi0 hy h_inn_mem h_E_mem h_X_mem h_rs_mem h_SX_mem
    hSigIn hSigE hSigX hSigRs hSX hF hpos hab hαm hsm hτρ hρ hyc_le
    hEh hXA hairK_C1_nn (qLink_hdU hQ) hcI hcR hcRs hN

theorem convSpec_late {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (56 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_late B ρ τρ σ :=
  convSpec_at_uLit (i0 := 0) (q_yc := 56) (q_inn := 505641041901714e-14)
    (q_E := 306124104031116e-15) (q_X := 299995480468444e-14) (q_rs := 323285941276741e-17)
    (q_SX := 1524035e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_late]) (by norm_num [PU.cellLit_late]) (by norm_num [PU.cellLit_late])
    (by norm_num [PU.cellLit_late]) (by norm_num [PU.cellLit_late])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c56_60 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (56 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c56_60 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 0) (q_yc := 56) (q_inn := 505641041901714e-14)
    (q_E := 306124104031116e-15) (q_X := 299995480468444e-14) (q_rs := 323285941276741e-17)
    (q_SX := 1524035e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c56_60]) (by norm_num [PU.cellLit_c56_60]) (by norm_num [PU.cellLit_c56_60])
    (by norm_num [PU.cellLit_c56_60]) (by norm_num [PU.cellLit_c56_60])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c60_64 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (60 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c60_64 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 28) (q_yc := 60) (q_inn := 419388203090805e-14)
    (q_E := 238479411033265e-15) (q_X := 259029684064482e-14) (q_rs := 264269209977562e-17)
    (q_SX := 1438035e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c60_64]) (by norm_num [PU.cellLit_c60_64]) (by norm_num [PU.cellLit_c60_64])
    (by norm_num [PU.cellLit_c60_64]) (by norm_num [PU.cellLit_c60_64])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c64_70 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (64 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c64_70 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 55) (q_yc := 64) (q_inn := 34818015468297e-13)
    (q_E := 188209354239531e-15) (q_X := 223100490975193e-14) (q_rs := 21660108590381e-16)
    (q_SX := 1339019e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c64_70]) (by norm_num [PU.cellLit_c64_70]) (by norm_num [PU.cellLit_c64_70])
    (by norm_num [PU.cellLit_c64_70]) (by norm_num [PU.cellLit_c64_70])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c70_76 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (70 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c70_76 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 92) (q_yc := 70) (q_inn := 264437774143808e-14)
    (q_E := 135084850048864e-15) (q_X := 177835283494367e-14) (q_rs := 161866743965067e-17)
    (q_SX := 1178457e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c70_76]) (by norm_num [PU.cellLit_c70_76]) (by norm_num [PU.cellLit_c70_76])
    (by norm_num [PU.cellLit_c70_76]) (by norm_num [PU.cellLit_c70_76])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c76_84 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (76 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c76_84 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 126) (q_yc := 76) (q_inn := 202271793076426e-14)
    (q_E := 995587433599229e-16) (q_X := 141624807912266e-14) (q_rs := 122234220681385e-17)
    (q_SX := 1016888e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c76_84]) (by norm_num [PU.cellLit_c76_84]) (by norm_num [PU.cellLit_c76_84])
    (by norm_num [PU.cellLit_c76_84]) (by norm_num [PU.cellLit_c76_84])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c84_92 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (84 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c84_92 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 167) (q_yc := 84) (q_inn := 143491819358506e-14)
    (q_E := 68832836183692e-15) (q_X := 104824200096659e-14) (q_rs := 856041106959794e-18)
    (q_SX := 8175431e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c84_92]) (by norm_num [PU.cellLit_c84_92]) (by norm_num [PU.cellLit_c84_92])
    (by norm_num [PU.cellLit_c84_92]) (by norm_num [PU.cellLit_c84_92])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c92_100 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (92 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c92_100 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 204) (q_yc := 92) (q_inn := 103621153266288e-14)
    (q_E := 494929906253989e-16) (q_X := 781333675659144e-15) (q_rs := 612537142835433e-18)
    (q_SX := 6475949e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c92_100]) (by norm_num [PU.cellLit_c92_100]) (by norm_num [PU.cellLit_c92_100])
    (by norm_num [PU.cellLit_c92_100]) (by norm_num [PU.cellLit_c92_100])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c100_110 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (100 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c100_110 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 238) (q_yc := 100) (q_inn := 762067984059683e-15)
    (q_E := 368668988032328e-16) (q_X := 58820397790803e-14) (q_rs := 447550197459618e-18)
    (q_SX := 509708e-6)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c100_110]) (by norm_num [PU.cellLit_c100_110]) (by norm_num [PU.cellLit_c100_110])
    (by norm_num [PU.cellLit_c100_110]) (by norm_num [PU.cellLit_c100_110])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c110_120 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (110 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c110_120 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 278) (q_yc := 110) (q_inn := 532040534771159e-15)
    (q_E := 262719799477709e-16) (q_X := 419260444052477e-15) (q_rs := 31070517590374e-17)
    (q_SX := 3778681e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c110_120]) (by norm_num [PU.cellLit_c110_120]) (by norm_num [PU.cellLit_c110_120])
    (by norm_num [PU.cellLit_c110_120]) (by norm_num [PU.cellLit_c110_120])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c120_130 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (120 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c120_130 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 313) (q_yc := 120) (q_inn := 38108578672027e-14)
    (q_E := 190874603876062e-16) (q_X := 304606557811108e-15) (q_rs := 221711900110461e-18)
    (q_SX := 2820072e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c120_130]) (by norm_num [PU.cellLit_c120_130]) (by norm_num [PU.cellLit_c120_130])
    (by norm_num [PU.cellLit_c120_130]) (by norm_num [PU.cellLit_c120_130])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c130_140 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (130 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c130_140 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 346) (q_yc := 130) (q_inn := 279362364684363e-15)
    (q_E := 141313855100712e-16) (q_X := 225515226516178e-15) (q_rs := 162112002574212e-18)
    (q_SX := 2127079e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c130_140]) (by norm_num [PU.cellLit_c130_140]) (by norm_num [PU.cellLit_c130_140])
    (by norm_num [PU.cellLit_c130_140]) (by norm_num [PU.cellLit_c130_140])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c140_150 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (140 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c140_150 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 377) (q_yc := 140) (q_inn := 209086251001763e-15)
    (q_E := 106505228091095e-16) (q_X := 169966009417656e-15) (q_rs := 121113521343469e-18)
    (q_SX := 1624305e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c140_150]) (by norm_num [PU.cellLit_c140_150]) (by norm_num [PU.cellLit_c140_150])
    (by norm_num [PU.cellLit_c140_150]) (by norm_num [PU.cellLit_c140_150])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c150_159 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (150 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c150_159 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 406) (q_yc := 150) (q_inn := 159411894858378e-15)
    (q_E := 816092061788757e-17) (q_X := 13023577227843e-14) (q_rs := 922214958257462e-19)
    (q_SX := 1256375e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c150_159]) (by norm_num [PU.cellLit_c150_159]) (by norm_num [PU.cellLit_c150_159])
    (by norm_num [PU.cellLit_c150_159]) (by norm_num [PU.cellLit_c150_159])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c159_16867_100 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (159 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c159_16867_100 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 430) (q_yc := 159) (q_inn := 126662572669441e-15)
    (q_E := 650601137653079e-17) (q_X := 103825948291925e-15) (q_rs := 732137117076105e-19)
    (q_SX := 1007889e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c159_16867_100]) (by norm_num [PU.cellLit_c159_16867_100])
    (by norm_num [PU.cellLit_c159_16867_100]) (by norm_num [PU.cellLit_c159_16867_100])
    (by norm_num [PU.cellLit_c159_16867_100])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c16867_100_185 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (168.67 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c16867_100_185 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 455) (q_yc := 16867e-2) (q_inn := 100270968720667e-15)
    (q_E := 516436922642985e-17) (q_X := 82415399682775e-15) (q_rs := 579191236888802e-19)
    (q_SX := 8041178e-8)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c16867_100_185]) (by norm_num [PU.cellLit_c16867_100_185])
    (by norm_num [PU.cellLit_c16867_100_185]) (by norm_num [PU.cellLit_c16867_100_185])
    (by norm_num [PU.cellLit_c16867_100_185])
    hF hpos hab hαm hsm hτρ hρ (by push_cast; linarith [hyc_le]) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c185_200 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (185 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c185_200 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 493) (q_yc := 185) (q_inn := 694869984438671e-16)
    (q_E := 35902694313497e-16) (q_X := 572951848667032e-16) (q_rs := 40105294911724e-18)
    (q_SX := 562375e-7)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c185_200]) (by norm_num [PU.cellLit_c185_200]) (by norm_num [PU.cellLit_c185_200])
    (by norm_num [PU.cellLit_c185_200]) (by norm_num [PU.cellLit_c185_200])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c200_220 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (200 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c200_220 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 525) (q_yc := 200) (q_inn := 509602565625427e-16)
    (q_E := 263810620055999e-17) (q_X := 421001228480705e-16) (q_rs := 293981243380384e-19)
    (q_SX := 4147272e-8)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c200_220]) (by norm_num [PU.cellLit_c200_220]) (by norm_num [PU.cellLit_c200_220])
    (by norm_num [PU.cellLit_c200_220]) (by norm_num [PU.cellLit_c200_220])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

theorem convSpec_c220_253 {B : BSData} {ρ τρ σ : ℝ}
    (hF : frame_input B σ) (hpos : lamPos_input B σ) (hab : modAB_input B σ)
    (hαm : alphaMod_input B σ) (hsm : smooth_input B σ)
    (hτρ : B.τ₁ ≤ τρ) (hρ : 0 < ρ) (hyc_le : (220 : ℝ) ≤ ρ / B.lam τρ)
    (hEh : ∀ t ∈ Icc B.τ₁ σ, ∀ j < 3, energyA (B.vA t) j ≤ Glue.hairK.Eh j)
    (hXA : ∀ k < 2, ∀ τa T : ℝ, B.τ₁ ≤ τa → 0 ≤ T → τa + T ≤ σ →
      (∫ t in τa..(τa + T), ∫ s in Real.log 28..Real.log 350,
        Real.exp (-(4 * s)) * (28 / Real.exp s) * sDer (k + 2) (B.vA t) s ^ 2)
        ≤ Glue.hairK.C0 k + Glue.hairK.C1 k * T)
    (hcI : ∀ j < 3, ContinuousOn (PU.dInfl B ρ j) (Icc τρ σ))
    (hcR : ∀ k < 4, ContinuousOn (PU.dRamp B ρ k) (Icc τρ σ))
    (hcRs : ContinuousOn (PU.dRs B ρ) (Icc τρ σ))
    (hN : NumUHair QHair) (hQ : QLink QHair) :
    PU.ConvSpec PU.uLit_c220_253 B ρ τρ σ :=
  convSpec_at_uLit (i0 := 564) (q_yc := 220) (q_inn := 348599682875945e-16)
    (q_E := 180766810684085e-17) (q_X := 288476072678595e-16) (q_rs := 201016745143657e-19)
    (q_SX := 2850726e-8)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [PU.cellLit_c220_253]) (by norm_num [PU.cellLit_c220_253]) (by norm_num [PU.cellLit_c220_253])
    (by norm_num [PU.cellLit_c220_253]) (by norm_num [PU.cellLit_c220_253])
    hF hpos hab hαm hsm hτρ hρ (by simpa using hyc_le) hEh hXA hcI hcR hcRs hN hQ

end Cells

/-! ### Axiom checks -/

/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvU.convSpec_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convSpec_of_cell
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvU.convSpec_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convSpec_late
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvU.convSpec_c150_159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convSpec_c150_159
/-- info: 'CWFlow.Hairclip.Step3.LemmaU.ConvU.convSpec_c220_253' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms convSpec_c220_253

end CWFlow.Hairclip.Step3.LemmaU.ConvU
