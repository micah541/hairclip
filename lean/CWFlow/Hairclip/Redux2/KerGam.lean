import CWFlow.Hairclip.Redux2.KerChart

/-!
# REDUX2: `Gamma1_Theta`, `G1_Theta_phi`, `kap_Theta_phi` proved

On both charts `0 ≤ P ≤ 1`, `0 ≤ Q`, `0 ≤ R`, `Q + R ≤ 1`, `0 ≤ F ≤ K_b/28`; hence `|4(P−Q) − 4R − F| ≤ 4 + K_b/28`.  The first literal is
`4` (the sup itself), which no interval program can certify.
-/

open Set

noncomputable section

namespace CWFlow.Hairclip.Redux2
open CWFlow.Hairclip.Step3 CWFlow.Hairclip.Step3.LemmaU CWFlow.Hairclip.Step3.LemmaU.NumUHair

structure WtR (P Q R F : ℝ) : Prop where
  p1 : P ≤ 1
  p0 : 0 ≤ P
  q0 : 0 ≤ Q
  r0 : 0 ≤ R
  qr : Q + R ≤ 1
  f0 : 0 ≤ F
  f1 : F ≤ 1 / 28000

theorem EE_pos : 0 < EE := Real.exp_pos _
theorem EE_le : EE ≤ 1 := by unfold EE; rw [Real.exp_le_one_iff]; norm_num
theorem BB_pos : 0 < BB := Real.exp_pos _
theorem BB_le : BB ≤ 1 := by
  unfold BB; rw [Real.exp_le_one_iff]
  have : 0 ≤ ell1 := by unfold ell1; exact Real.log_nonneg (by norm_num)
  linarith

/-- `x / (1 + x)` is increasing. -/
theorem frac_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x / (1 + x) ≤ y / (1 + y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem wt_chart1 {q e : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 16)) (he : e ∈ Icc (0 : ℝ) (1 / 28)) :
    WtR (EE / (EE + q + BB * q ^ 2)) (BB * q ^ 2 / (EE + q + BB * q ^ 2)) (gU * e ^ 4 / (1 + gU * e ^ 4)) (Kb * e) := by
  have hE := EE_pos; have hB := BB_pos; have hB1 := BB_le; obtain ⟨q0, q1⟩ := hq; obtain ⟨e0, e1⟩ := he
  have bq : 0 ≤ BB * q ^ 2 := by positivity
  have hd : 0 < EE + q + BB * q ^ 2 := by linarith
  have ex : gU * e ^ 4 ≤ 1 := by
    have : e ^ 4 ≤ (1 / 28) ^ 4 := pow_le_pow_left₀ e0 e1 4
    unfold gU; nlinarith
  have ex0 : 0 ≤ gU * e ^ 4 := by unfold gU; positivity
  have hR := frac_le ex0 ex
  have hQ : BB * q ^ 2 / (EE + q + BB * q ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]; nlinarith [mul_nonneg q0 (sub_nonneg.2 q1), mul_nonneg (sub_nonneg.2 hB1) (sq_nonneg q)]
  refine ⟨?_, by positivity, by positivity, by positivity, ?_, by unfold Kb; positivity, by unfold Kb; linarith⟩
  · rw [div_le_one hd]; linarith
  · norm_num at hR ⊢; linarith

theorem wt_chart2 {r m : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) (hm : m ∈ Icc (0 : ℝ) 1) :
    WtR (EE * r ^ 8 / (BB + r ^ 4 + EE * r ^ 8)) (BB / (BB + r ^ 4 + EE * r ^ 8))
      (gU * (m * r / 56) ^ 4 / (1 + gU * (m * r / 56) ^ 4)) (Kb * (m * r / 56)) := by
  have hE := EE_pos; have hB := BB_pos; have hB1 := BB_le; obtain ⟨r0, r2⟩ := hr; obtain ⟨m0, m1⟩ := hm
  have er : 0 ≤ EE * r ^ 8 := by positivity
  have r4 : 0 ≤ r ^ 4 := by positivity
  have hd : 0 < BB + r ^ 4 + EE * r ^ 8 := by linarith
  have mr : m * r ≤ r := by nlinarith
  have mr0 : 0 ≤ m * r := mul_nonneg m0 r0
  have ex : gU * (m * r / 56) ^ 4 ≤ r ^ 4 := by
    have h1 : (m * r) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ mr0 mr 4
    have h2 : gU * (m * r / 56) ^ 4 = 361147 / 56 ^ 4 * (m * r) ^ 4 := by unfold gU; ring
    rw [h2]; nlinarith [pow_nonneg mr0 4]
  have ex0 : 0 ≤ gU * (m * r / 56) ^ 4 := by unfold gU; positivity
  have hR := frac_le ex0 ex
  have hQ : BB / (BB + r ^ 4 + EE * r ^ 8) + r ^ 4 / (1 + r ^ 4) ≤ 1 := by
    rw [div_add_div _ _ hd.ne' (by positivity), div_le_one (by positivity)]
    nlinarith [mul_nonneg r4 (sub_nonneg.2 hB1), mul_nonneg er r4]
  refine ⟨?_, by positivity, by positivity, by positivity, by linarith, by unfold Kb; positivity, by unfold Kb; nlinarith⟩
  rw [div_le_one hd]; linarith

theorem wtTab_of_range {V : ℝ → ℝ → ℝ → ℝ → ℝ} {c : ℝ} (h : ∀ P Q R F, WtR P Q R F → V P Q R F ≤ c) : WtTab V c :=
  ⟨fun _ hq _ he => h _ _ _ _ (wt_chart1 hq he), fun _ hr _ hm => h _ _ _ _ (wt_chart2 hr hm)⟩

theorem gamma1_tab : WtTab (fun P Q R _ => |r1 P Q R 0|) 4 :=
  wtTab_of_range fun P Q R F h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    show |r1 P Q R 0| ≤ 4
    unfold r1; rw [abs_le]; constructor <;> linarith

theorem g1_tab : WtTab (fun P Q R F => |rk 1 P Q R F|) 4.0000358e0 :=
  wtTab_of_range fun P Q R F h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    show |r1 P Q R F| ≤ _
    unfold r1; rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem kap_tab : WtTab (fun P Q R F => |r1 P Q R F - 4|) 8.0000358e0 :=
  wtTab_of_range fun P Q R F h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    show |r1 P Q R F - 4| ≤ _
    unfold r1; rw [abs_le]; constructor <;> norm_num at * <;> linarith

theorem WtTab.mono {V : ℝ → ℝ → ℝ → ℝ → ℝ} {c d : ℝ} (h : WtTab V c) (hc : c ≤ d) : WtTab V d :=
  ⟨fun q hq e he => (h.1 q hq e he).trans hc, fun r hr m hm => (h.2 r hr m hm).trans hc⟩

/-- info: 'CWFlow.Hairclip.Redux2.gamma1_tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gamma1_tab
end CWFlow.Hairclip.Redux2
