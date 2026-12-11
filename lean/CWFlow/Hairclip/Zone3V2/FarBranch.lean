import CWFlow.Hairclip.Zone3V2.FarR2

/-!
# Zone III v2, unit Z5c (far regime), part 6: the regime-R1 `L²` split (pure real analysis)

Unit Z5CP. A far base `x ∈ [−2, 2]` with hand-off ray coordinate `Φ = y_F ± ψ`, `ψ` increasing with rate `≥ 107`
(`113(cos a − ¼ tan a)`, `tan a ≤ AX640`), `|ψ(±2)| ≤ 235.04`, `±ψ(±1) ≥ 110.1`. The lower half (in ray order) is cut
at `Φ = 340` and `Φ = 420` (cut points clamped to the half): pieces of cone member 300 (`113·85.04/107 ≤ 100`),
cone member 380 (`113·80/107 ≤ 85`), far member 490 (`113·109.9/107 ≤ 120`); then own (`[−1, 1]`) and side
(`[1, 2]` resp. `[−2, −1]`).
-/

open Set Real Filter Topology MeasureTheory

noncomputable section

namespace CWFlow.Hairclip.Zone3V2.Cone

open Step3 H6

theorem psi_mono {ψ : ℝ → ℝ} (hψm : ∀ x1 ∈ Icc (-2 : ℝ) 2, ∀ x2 ∈ Icc (-2 : ℝ) 2, x1 ≤ x2 →
    107 * (x2 - x1) ≤ ψ x2 - ψ x1) : MonotoneOn ψ (Icc (-2) 2) := fun x1 h1 x2 h2 h12 => by
  have := hψm x1 h1 x2 h2 h12; linarith

theorem int_same_le {f : ℝ → ℝ} {a P : ℝ} : ∫ x in a..a, f x ≤ P ^ 2 := by
  rw [intervalIntegral.integral_same]; positivity

/-- `s = 1`: `Φ = y_F + ψ`; pieces 300, 380, 490 (left half), own, side `[1, 2]`. -/
theorem branchF_pos {yF P3 P38 P49 Po Ps : ℝ} {f ψ Φ : ℝ → ℝ}
    (hyF : yF ∈ Icc (490 : ℝ) 640) (hf : ContinuousOn f (Icc (-2) 2)) (hψc : ContinuousOn ψ (Icc (-2) 2))
    (hψm : ∀ x1 ∈ Icc (-2 : ℝ) 2, ∀ x2 ∈ Icc (-2 : ℝ) 2, x1 ≤ x2 → 107 * (x2 - x1) ≤ ψ x2 - ψ x1)
    (hψ2 : -235.04 ≤ ψ (-2)) (hψ1 : ψ (-1) ≤ -110.1)
    (hΦ : ∀ x ∈ Icc (-2 : ℝ) 2, Φ x = yF + ψ x)
    (seg3 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 → (a < b → yF ≤ 576 ∧ ∀ x ∈ Icc a b, 254 ≤ Φ x ∧ Φ x ≤ 340) →
      113 * (b - a) ≤ lenF300 → ∫ x in a..b, f x ≤ P3 ^ 2)
    (seg38 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 → (a < b → ∀ x ∈ Icc a b, 340 ≤ Φ x ∧ Φ x ≤ 420) →
      113 * (b - a) ≤ lenF380 → ∫ x in a..b, f x ≤ P38 ^ 2)
    (seg49 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 → (a < b → ∀ x ∈ Icc a b, 420 ≤ Φ x ∧ Φ x ≤ 530) →
      113 * (b - a) ≤ lenFside → ∫ x in a..b, f x ≤ P49 ^ 2)
    (bo : ∫ x in (-1 : ℝ)..1, f x ≤ Po ^ 2) (bs : ∫ x in (1 : ℝ)..2, f x ≤ Ps ^ 2) :
    ∫ x in (-2 : ℝ)..2, f x ≤ P3 ^ 2 + P38 ^ 2 + P49 ^ 2 + Po ^ 2 + Ps ^ 2 := by
  have hm := psi_mono hψm
  have mI : ∀ {a b x : ℝ}, -2 ≤ a → b ≤ 2 → x ∈ Icc a b → x ∈ Icc (-2 : ℝ) 2 :=
    fun ha hb hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have m2 : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have m1 : (-1 : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c1, hc1, hc1a, hc1b⟩ := cut_exists (340 - yF) (by norm_num : (-2 : ℝ) ≤ -1)
    (hψc.mono (Icc_subset_Icc le_rfl (by norm_num)))
  have hc1I : c1 ∈ Icc (-2 : ℝ) 2 := ⟨hc1.1, by linarith [hc1.2]⟩
  obtain ⟨c2, hc2, hc2a, hc2b⟩ := cut_exists (420 - yF) hc1.2
    (hψc.mono (Icc_subset_Icc hc1.1 (by norm_num)))
  have hc2I : c2 ∈ Icc (-2 : ℝ) 2 := ⟨hc1.1.trans hc2.1, by linarith [hc2.2]⟩
  have b1 := seg3 (-2) c1 le_rfl hc1.1 hc1I.2 (fun hlt => by
      have h1 := hc1a hlt
      have h2 := hm m2 hc1I hc1.1
      refine ⟨by linarith, fun x hx => ?_⟩
      have hxI := mI le_rfl hc1I.2 hx
      rw [hΦ x hxI]
      constructor
      · have := hm m2 hxI hx.1; linarith [hyF.1]
      · have := hm hxI hc1I hx.2; linarith) (by
      rcases eq_or_lt_of_le hc1.1 with he | hlt
      · rw [← he]; norm_num [lenF300]
      · have h1 := hc1a hlt
        have h2 := hψm (-2) m2 c1 hc1I hc1.1
        norm_num [lenF300]; nlinarith [hyF.1])
  have b2 := seg38 c1 c2 hc1.1 hc2.1 hc2I.2 (fun hlt x hx => by
      have h1 := hc1b (lt_of_lt_of_le hlt hc2.2)
      have h2 := hc2a hlt
      have hxI := mI hc1.1 hc2I.2 hx
      rw [hΦ x hxI]
      constructor
      · have := hm hc1I hxI hx.1; linarith
      · have := hm hxI hc2I hx.2; linarith) (by
      rcases eq_or_lt_of_le hc2.1 with he | hlt
      · rw [← he]; norm_num [lenF380]
      · have h1 := hc1b (lt_of_lt_of_le hlt hc2.2)
        have h2 := hc2a hlt
        have h3 := hψm c1 hc1I c2 hc2I hc2.1
        norm_num [lenF380]; nlinarith)
  have b3 := seg49 c2 (-1) hc2I.1 hc2.2 (by norm_num) (fun hlt x hx => by
      have h1 := hc2b hlt
      have hxI := mI hc2I.1 (by norm_num) hx
      rw [hΦ x hxI]
      constructor
      · have := hm hc2I hxI hx.1; linarith
      · have := hm hxI m1 hx.2; linarith [hyF.2]) (by
      rcases eq_or_lt_of_le hc2.2 with he | hlt
      · rw [he]; norm_num [lenFside]
      · have h1 := hc2b hlt
        have h3 := hψm c2 hc2I (-1) m1 hc2.2
        norm_num [lenFside]; nlinarith [hyF.2])
  have := l2_split5 (X := 2) hf hc1.1 hc2.1 hc2.2 (by norm_num) (by norm_num) b1 b2 b3 bo bs
  linarith

/-- `s = −1`: `Φ = y_F − ψ`; side `[−2, −1]`, own, pieces 490, 380, 300 (right half). -/
theorem branchF_neg {yF P3 P38 P49 Po Ps : ℝ} {f ψ Φ : ℝ → ℝ}
    (hyF : yF ∈ Icc (490 : ℝ) 640) (hf : ContinuousOn f (Icc (-2) 2)) (hψc : ContinuousOn ψ (Icc (-2) 2))
    (hψm : ∀ x1 ∈ Icc (-2 : ℝ) 2, ∀ x2 ∈ Icc (-2 : ℝ) 2, x1 ≤ x2 → 107 * (x2 - x1) ≤ ψ x2 - ψ x1)
    (hψ2 : ψ 2 ≤ 235.04) (hψ1 : 110.1 ≤ ψ 1)
    (hΦ : ∀ x ∈ Icc (-2 : ℝ) 2, Φ x = yF - ψ x)
    (seg3 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 → (a < b → yF ≤ 576 ∧ ∀ x ∈ Icc a b, 254 ≤ Φ x ∧ Φ x ≤ 340) →
      113 * (b - a) ≤ lenF300 → ∫ x in a..b, f x ≤ P3 ^ 2)
    (seg38 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 → (a < b → ∀ x ∈ Icc a b, 340 ≤ Φ x ∧ Φ x ≤ 420) →
      113 * (b - a) ≤ lenF380 → ∫ x in a..b, f x ≤ P38 ^ 2)
    (seg49 : ∀ a b, -2 ≤ a → a ≤ b → b ≤ 2 → (a < b → ∀ x ∈ Icc a b, 420 ≤ Φ x ∧ Φ x ≤ 530) →
      113 * (b - a) ≤ lenFside → ∫ x in a..b, f x ≤ P49 ^ 2)
    (bo : ∫ x in (-1 : ℝ)..1, f x ≤ Po ^ 2) (bs : ∫ x in (-2 : ℝ)..(-1), f x ≤ Ps ^ 2) :
    ∫ x in (-2 : ℝ)..2, f x ≤ P3 ^ 2 + P38 ^ 2 + P49 ^ 2 + Po ^ 2 + Ps ^ 2 := by
  have hm := psi_mono hψm
  have mI : ∀ {a b x : ℝ}, -2 ≤ a → b ≤ 2 → x ∈ Icc a b → x ∈ Icc (-2 : ℝ) 2 :=
    fun ha hb hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have m2 : (2 : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have m1 : (1 : ℝ) ∈ Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c2, hc2, hc2a, hc2b⟩ := cut_exists (yF - 420) (by norm_num : (1 : ℝ) ≤ 2)
    (hψc.mono (Icc_subset_Icc (by norm_num) le_rfl))
  have hc2I : c2 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hc2.1], hc2.2⟩
  obtain ⟨c1, hc1, hc1a, hc1b⟩ := cut_exists (yF - 340) hc2.2
    (hψc.mono (Icc_subset_Icc hc2I.1 le_rfl))
  have hc1I : c1 ∈ Icc (-2 : ℝ) 2 := ⟨hc2I.1.trans hc1.1, hc1.2⟩
  have b49 := seg49 1 c2 (by norm_num) hc2.1 hc2.2 (fun hlt x hx => by
      have h1 := hc2a hlt
      have hxI := mI (by norm_num) hc2.2 hx
      rw [hΦ x hxI]
      constructor
      · have := hm hxI hc2I hx.2; linarith
      · have := hm m1 hxI hx.1; linarith [hyF.2]) (by
      rcases eq_or_lt_of_le hc2.1 with he | hlt
      · rw [← he]; norm_num [lenFside]
      · have h1 := hc2a hlt
        have h3 := hψm 1 m1 c2 hc2I hc2.1
        norm_num [lenFside]; nlinarith [hyF.2])
  have b38 := seg38 c2 c1 hc2I.1 hc1.1 hc1.2 (fun hlt x hx => by
      have h1 := hc2b (lt_of_lt_of_le hlt hc1.2)
      have h2 := hc1a hlt
      have hxI := mI hc2I.1 hc1.2 hx
      rw [hΦ x hxI]
      constructor
      · have := hm hxI hc1I hx.2; linarith
      · have := hm hc2I hxI hx.1; linarith) (by
      rcases eq_or_lt_of_le hc1.1 with he | hlt
      · rw [← he]; norm_num [lenF380]
      · have h1 := hc2b (lt_of_lt_of_le hlt hc1.2)
        have h2 := hc1a hlt
        have h3 := hψm c2 hc2I c1 hc1I hc1.1
        norm_num [lenF380]; nlinarith)
  have b3 := seg3 c1 2 hc1I.1 hc1.2 le_rfl (fun hlt => by
      have h1 := hc1b hlt
      have h2 := hm hc1I m2 hc1.2
      refine ⟨by linarith, fun x hx => ?_⟩
      have hxI := mI hc1I.1 le_rfl hx
      rw [hΦ x hxI]
      constructor
      · have := hm hxI m2 hx.2; linarith [hyF.1]
      · have := hm hc1I hxI hx.1; linarith) (by
      rcases eq_or_lt_of_le hc1.2 with he | hlt
      · rw [he]; norm_num [lenF300]
      · have h1 := hc1b hlt
        have h3 := hψm c1 hc1I 2 m2 hc1.2
        norm_num [lenF300]; nlinarith [hyF.1])
  have := l2_split5 (X := 2) hf (by norm_num : (-2 : ℝ) ≤ -1) (by norm_num) hc2.1 hc1.1 hc1.2 bs bo b49 b38 b3
  linarith

end CWFlow.Hairclip.Zone3V2.Cone
