import CWFlow.Hairclip.P2.ZoneBound
import CWFlow.Hairclip.LemmaO.Smoothstep

/-!
# P2: the cut-off `ζ(x/ℓ)` (unit P2L1): `1` for `x ≤ 1.02 ℓ`, quintic, `0` for `x ≥ 1.9 ℓ`
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.LemmaO

def zP (y : ℝ) : ℝ := 1 - sstep ((y - 51 / 50) / (22 / 25))
def zP1 (y : ℝ) : ℝ := -(sstep1 ((y - 51 / 50) / (22 / 25)) / (22 / 25))
def zP2 (y : ℝ) : ℝ := -(sstep2 ((y - 51 / 50) / (22 / 25)) / (22 / 25) ^ 2)

/-- The cut-off and its first two `x`-derivatives. -/
def cz (l x : ℝ) : ℝ := zP (x / l)
def cz1 (l x : ℝ) : ℝ := zP1 (x / l) / l
def cz2 (l x : ℝ) : ℝ := zP2 (x / l) / l ^ 2

theorem zP_der (y : ℝ) : HasDerivAt zP (zP1 y) y := by
  have i : HasDerivAt (fun y : ℝ => (y - 51 / 50) / (22 / 25)) (1 / (22 / 25)) y := ((hasDerivAt_id y).sub_const _).div_const _
  exact (((hasDerivAt_sstep _).comp y i).const_sub 1).congr_deriv (by unfold zP1; ring)
theorem zP1_der (y : ℝ) : HasDerivAt zP1 (zP2 y) y := by
  have i : HasDerivAt (fun y : ℝ => (y - 51 / 50) / (22 / 25)) (1 / (22 / 25)) y := ((hasDerivAt_id y).sub_const _).div_const _
  exact ((((hasDerivAt_sstep1 _).comp y i).div_const (22 / 25)).neg).congr_deriv (by unfold zP2; ring)
theorem zP_cont : Continuous zP := continuous_iff_continuousAt.2 fun y => (zP_der y).continuousAt
theorem zP1_cont : Continuous zP1 := continuous_iff_continuousAt.2 fun y => (zP1_der y).continuousAt
theorem zP2_cont : Continuous zP2 := by have := continuous_sstep2; unfold zP2; fun_prop

section
variable {l : ℝ}

theorem cz_der (l x : ℝ) : HasDerivAt (cz l) (cz1 l x) x :=
  ((zP_der (x / l)).comp x ((hasDerivAt_id x).div_const l)).congr_deriv (by unfold cz1; ring)
theorem cz1_der (l x : ℝ) : HasDerivAt (cz1 l) (cz2 l x) x :=
  by
    have h : HasDerivAt (fun y => zP1 (y / l)) (zP2 (x / l) * (1 / l)) x :=
      HasDerivAt.comp (h₂ := zP1) (h := fun y => y / l) x (zP1_der (x / l)) ((hasDerivAt_id' x).div_const l)
    exact (h.div_const l).congr_deriv (by unfold cz2; ring)

theorem arg_le (hl : 0 < l) {x : ℝ} (hx : x ≤ 51 / 50 * l) : (x / l - 51 / 50) / (22 / 25) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((div_le_iff₀ hl).2 hx)) (by norm_num)
theorem arg_ge (hl : 0 < l) {x : ℝ} (hx : 19 / 10 * l ≤ x) : 1 ≤ (x / l - 51 / 50) / (22 / 25) := by
  have := (le_div_iff₀ hl).2 hx
  rw [le_div_iff₀ (by norm_num)]; linarith

theorem cz_one (hl : 0 < l) {x : ℝ} (hx : x ≤ 51 / 50 * l) : cz l x = 1 := by
  simp [cz, zP, sstep, clamp01_of_nonpos (arg_le hl hx), sPoly]
theorem cz1_one (hl : 0 < l) {x : ℝ} (hx : x ≤ 51 / 50 * l) : cz1 l x = 0 := by
  simp [cz1, zP1, sstep1, clamp01_of_nonpos (arg_le hl hx), sPoly1]
theorem cz2_one (hl : 0 < l) {x : ℝ} (hx : x ≤ 51 / 50 * l) : cz2 l x = 0 := by
  simp [cz2, zP2, sstep2, clamp01_of_nonpos (arg_le hl hx), sPoly2]
theorem cz_zero (hl : 0 < l) {x : ℝ} (hx : 19 / 10 * l ≤ x) : cz l x = 0 := by
  simp only [cz, zP, sstep, clamp01_of_one_le (arg_ge hl hx), sPoly]; norm_num
theorem cz1_zero (hl : 0 < l) {x : ℝ} (hx : 19 / 10 * l ≤ x) : cz1 l x = 0 := by
  simp only [cz1, zP1, sstep1, clamp01_of_one_le (arg_ge hl hx), sPoly1]; norm_num
theorem cz2_zero (hl : 0 < l) {x : ℝ} (hx : 19 / 10 * l ≤ x) : cz2 l x = 0 := by
  simp only [cz2, zP2, sstep2, clamp01_of_one_le (arg_ge hl hx), sPoly2]; norm_num
theorem cz_nonneg (l x : ℝ) : 0 ≤ cz l x := sub_nonneg.2 (sstep_le_one _)
theorem cz_le_one (l x : ℝ) : cz l x ≤ 1 := by have := sstep_nonneg ((x / l - 51 / 50) / (22 / 25)); unfold cz zP; linarith
theorem cz1_nonpos (hl : 0 < l) (x : ℝ) : cz1 l x ≤ 0 := by
  have := sstep1_nonneg ((x / l - 51 / 50) / (22 / 25))
  unfold cz1 zP1
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hl.le

theorem cz_time {l : ℝ → ℝ} {l' τ : ℝ} (hd : HasDerivAt l l' τ) (h0 : l τ ≠ 0) (x : ℝ) :
    HasDerivAt (fun s => cz (l s) x) (-(x * l' / l τ) * cz1 (l τ) x) τ := by
  have i : HasDerivAt (fun s => x / l s) (-(x * l') / l τ ^ 2) τ := ((hasDerivAt_const τ x).div hd h0).congr_deriv (by ring)
  exact ((zP_der (x / l τ)).comp τ i).congr_deriv (by unfold cz1; field_simp)

variable {S B : Set ℝ} {L : ℝ → ℝ}

theorem cz_joint (hc : ContinuousOn L S) (h0 : ∀ τ ∈ S, 0 < L τ) :
    ContinuousOn (fun q : ℝ × ℝ => cz (L q.1) q.2) (S ×ˢ B) ∧ ContinuousOn (fun q : ℝ × ℝ => cz1 (L q.1) q.2) (S ×ˢ B) ∧
      ContinuousOn (fun q : ℝ × ℝ => cz2 (L q.1) q.2) (S ×ˢ B) := by
  have l1 : ContinuousOn (fun q : ℝ × ℝ => L q.1) (S ×ˢ B) := hc.comp continuousOn_fst fun q hq => hq.1
  have n1 : ∀ q ∈ S ×ˢ B, L q.1 ≠ 0 := fun q hq => (h0 _ hq.1).ne'
  have a : ContinuousOn (fun q : ℝ × ℝ => q.2 / L q.1) (S ×ˢ B) := continuousOn_snd.div l1 n1
  exact ⟨zP_cont.comp_continuousOn a, (zP1_cont.comp_continuousOn a).div l1 n1,
    (zP2_cont.comp_continuousOn a).div (l1.pow 2) fun q hq => pow_ne_zero 2 (n1 q hq)⟩

/-- `ζ(x/l)` is a `Cut` for every positive decreasing weight. -/
theorem cz_cut (hl : 0 < l) {w : ℝ → ℝ} (wc : ContinuousOn w (Icc 0 (19 / 10 * l))) (wp : ∀ x ∈ Icc 0 (19 / 10 * l), 0 < w x)
    (wa : AntitoneOn w (Ici 0)) : Cut (19 / 10 * l) (51 / 50 * l) l w (cz l) (cz1 l) (cz2 l) where
  l0 := hl
  lx := by linarith
  xX := by linarith
  Xl := by linarith
  dz x _ := cz_der l x
  dz1 x _ := cz1_der l x
  cz2 := by have := zP2_cont; unfold cz2; exact (this.comp (continuous_id.div_const l)).continuousOn.div_const _
  zX := cz_zero hl le_rfl
  z1X := cz1_zero hl le_rfl
  neg x _ := mul_nonpos_of_nonneg_of_nonpos (cz_nonneg l x) (cz1_nonpos hl x)
  one x hx := cz_one hl hx.2
  one1 x hx := cz1_one hl hx.2
  one2 x hx := cz2_one hl hx.2
  z0 x _ := cz_nonneg l x
  zle x _ := cz_le_one l x
  wc := wc
  wpos := wp
  wr x hx := wa (show 0 ≤ 2 * l - x by linarith [hx.2]) (show 0 ≤ x by linarith [hx.1]) (by linarith [hx.1])

end

/-- An integrand that vanishes beyond `X`. -/
theorem int_ext {X Xf : ℝ} (h0 : 0 ≤ X) (hX : X ≤ Xf) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Xf)) (hz : ∀ x ∈ Icc X Xf, f x = 0) :
    ∫ x in (0 : ℝ)..Xf, f x = ∫ x in (0 : ℝ)..X, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hf.mono (Icc_subset_Icc_right hX)).intervalIntegrable_of_Icc h0)
    ((hf.mono (Icc_subset_Icc_left h0)).intervalIntegrable_of_Icc hX),
    intervalIntegral.integral_congr (a := X) (b := Xf) (g := fun _ => (0 : ℝ)) (fun x hx => by rw [uIcc_of_le hX] at hx; exact hz x hx)]
  simp

/-- info: 'CWFlow.Hairclip.P2.cz_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cz_cut

end CWFlow.Hairclip.P2
