import CWFlow.Hairclip.P2.BootAt

/-!
# P2W 2: the majorants `ks`, `U` of `P2.SupCert`, `P2.Zone0` as explicit formulas

`Uc`: equality in `c1, c2, c3`.  `ksE`: maximum of `|th (m+1)|` over the moving window plus a constant; continuous by `IsCompact.continuous_sSup`.
`UE`: `Uc`, in the zone the reflected value plus the defect.  Nothing about a free function has to be certified.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W

open CWFlow.Hairclip.P2 CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- The numbers of `c1, c2, c3`. -/
def CUs (J : Maj) (a : ℕ) : ℝ :=
  if a = 1 then J.κ1 * J.A1 ^ 2 + 2 * (J.A1 * J.A2) else if a = 2 then J.κ2 * J.A2 ^ 2 + 2 * (J.A2 * J.A3)
  else if a = 3 then J.κ3 * J.A3 ^ 2 + 2 * (J.A3 * J.A4) else 0
/-- The pointwise majorant from the norms. -/
def Uc (J : Maj) (r : ℝ → ℝ) (a : ℕ) (x : ℝ) : ℝ := √(CUs J a / (wA r x * sg x ^ a * √(sg x)))
/-- The slack constants (`c1.py`, `c4l.py`). -/
def slk (m : ℕ) : ℝ := if m = 0 then 11 / 10000 else if m = 1 then 5 / 2 else 7000
/-- `max |th (m+1)|` over the window `|y - (2l - x)| ≤ 2 W l`, plus slack. -/
def ksE (W : ℝ) (th : ℕ → ℝ → ℝ) (l : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun t => |th (m + 1) (2 * l - x + 2 * (W * l) * t)|) '' Icc (-1) 1) + slk m / l ^ (m + 1)
/-- The majorant of `|u^{(a)}|` on `[0, 1.9 l]`. -/
def UE (J : Maj) (r : ℝ → ℝ) (th : ℕ → ℝ → ℝ) (l : ℝ) (a : ℕ) (x : ℝ) : ℝ :=
  if (a = 1 ∨ a = 2) ∧ 51 / 50 * l ≤ x then
    max (Uc J r a x) (Uc J r a (2 * l - x) + hhOf (wA r l) J.κm (ksE J.W th l) a x * J.Λb)
  else Uc J r a x

/-- **Certificate of the majorants at one time**, without witnesses. -/
structure SupCertN (J : Maj) (r ph : ℝ → ℝ) (th : ℕ → ℝ → ℝ) (l : ℝ) : Prop where
  wt : WtN J.s1 J.s2 J.s3 J.κ1 J.κ2 J.κ3 ph l
  μ : 2 / l * J.A0 ^ 2 + 2 * (J.A0 * J.A1) ≤ wA r l * J.μb ^ 2
  Λ : LamD (wA r l) J.μb J.de ≤ J.Λb
  hκ : ∀ y, |y - l| ≤ J.W * l → J.κm + Uc J r 1 y ≤ |th 1 y|
  slack : ∀ m ≤ 2, ∀ y ∈ Icc (1 / 10 * l - 2 * (J.W * l)) (49 / 50 * l + 2 * (J.W * l)), Uc J r (m + 1) y ≤ slk m / l ^ (m + 1)
  pos : J.de + J.μb < J.κm * (J.W / 2 * l)

section
variable {J : Maj} {r ph : ℝ → ℝ} {th : ℕ → ℝ → ℝ} {l W : ℝ}

theorem CUs_nonneg (hJ : J.OK) (a : ℕ) : 0 ≤ CUs J a := by
  have := hJ.κ1; have := hJ.κ2; have := hJ.κ3; have := hJ.A1; have := hJ.A2; have := hJ.A3; have := hJ.A4
  unfold CUs; split_ifs <;> positivity

theorem Uc_sq (hJ : J.OK) (hw : ∀ x, 0 < wA r x) (a : ℕ) (x : ℝ) : wA r x * sg x ^ a * √(sg x) * Uc J r a x ^ 2 = CUs J a := by
  have hq : 0 < wA r x * sg x ^ a * √(sg x) := mul_pos (mul_pos (hw x) (pow_pos (sg_pos x) _)) (Real.sqrt_pos.2 (sg_pos x))
  unfold Uc
  rw [Real.sq_sqrt (div_nonneg (CUs_nonneg hJ a) hq.le), mul_div_cancel₀ _ hq.ne']

theorem Uc_cont (hw : ∀ x, 0 < wA r x) (rc : Continuous r) (a : ℕ) : Continuous (Uc J r a) := by
  have sc := sg_cont
  have wc : Continuous (wA r) := rc.pow 2
  unfold Uc
  refine (continuous_const.div ((wc.mul (sc.pow a)).mul sc.sqrt) fun x => ?_).sqrt
  exact (mul_pos (mul_pos (hw x) (pow_pos (sg_pos x) _)) (Real.sqrt_pos.2 (sg_pos x))).ne'

theorem Uc_nonneg (a : ℕ) (x : ℝ) : 0 ≤ Uc J r a x := Real.sqrt_nonneg _
theorem Uc_le_UE (a : ℕ) (x : ℝ) : Uc J r a x ≤ UE J r th l a x := by unfold UE; split_ifs; exacts [le_max_left _ _, le_rfl]
theorem UE_core {a : ℕ} {x : ℝ} (hx : x < 51 / 50 * l) : UE J r th l a x = Uc J r a x := if_neg fun h => absurd h.2 (not_le.2 hx)
theorem UE_three (x : ℝ) : UE J r th l 3 x = Uc J r 3 x := if_neg fun h => by omega

theorem ksE_cont {m : ℕ} (h : Continuous (th (m + 1))) : Continuous (ksE W th l m) := by
  unfold ksE
  exact (isCompact_Icc.continuous_sSup (f := fun x t => |th (m + 1) (2 * l - x + 2 * (W * l) * t)|) (by fun_prop)).add continuous_const

theorem le_ksE {m : ℕ} (h : Continuous (th (m + 1))) (hW : 0 < W * l) {x y : ℝ} (hy : |y - (2 * l - x)| ≤ 2 * (W * l)) :
    |th (m + 1) y| + slk m / l ^ (m + 1) ≤ ksE W th l m x := by
  unfold ksE
  refine add_le_add ?_ le_rfl
  have c : Continuous fun t => |th (m + 1) (2 * l - x + 2 * (W * l) * t)| := by fun_prop
  refine le_csSup (isCompact_Icc.image c).bddAbove ⟨(y - (2 * l - x)) / (2 * (W * l)), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    exact ⟨by rw [le_div_iff₀ (by positivity)]; linarith, by rw [div_le_iff₀ (by positivity)]; linarith⟩
  · show |th (m + 1) (2 * l - x + 2 * (W * l) * ((y - (2 * l - x)) / (2 * (W * l))))| = |th (m + 1) y|
    rw [mul_div_cancel₀ _ (by positivity)]; congr 2; ring

theorem hh_cont {wl κm : ℝ} {ks : ℕ → ℝ → ℝ} {m : ℕ} (h : Continuous (ks m)) : Continuous (hhOf wl κm ks m) := by unfold hhOf; fun_prop

/-- **`P2.SupCert` from the witness-free certificate.** -/
theorem supCert_of (hJ : J.OK) (hl : 0 < l) (hw : ∀ x, 0 < wA r x) (hth : ∀ j ≤ 5, Continuous (th j)) (H : SupCertN J r ph th l) :
    SupCert J r ph th l (ksE J.W th l) (UE J r th l) := by
  have W0 := hJ.W0
  have hWl : 0 < J.W * l := mul_pos W0 hl
  have W1 : J.W * l ≤ 1 / 100 * l := mul_le_mul_of_nonneg_right hJ.W1 hl.le
  have big : ∀ a x, CUs J a ≤ wA r x * sg x ^ a * √(sg x) * UE J r th l a x ^ 2 := fun a x => by
    rw [← Uc_sq hJ hw a x]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Uc_nonneg a x) (Uc_le_UE a x) 2) ?_
    exact mul_nonneg (mul_nonneg (hw x).le (pow_nonneg (sg_pos x).le _)) (Real.sqrt_nonneg _)
  have zone : ∀ a, a = 1 ∨ a = 2 → ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l),
      UE J r th l a (2 * l - x) + hhOf (wA r l) J.κm (ksE J.W th l) a x * J.Λb ≤ UE J r th l a x := fun a ha x hx => by
    rw [UE_core (by linarith [hx.1] : 2 * l - x < 51 / 50 * l)]
    unfold UE
    rw [if_pos ⟨ha, hx.1⟩]
    exact le_max_right _ _
  exact
    { wt := H.wt
      U0 := fun a x => (Uc_nonneg a x).trans (Uc_le_UE a x)
      c1 := fun x _ => big 1 x
      c2 := fun x _ => big 2 x
      c3 := fun x _ => big 3 x
      μ := H.μ
      Λ := H.Λ
      z1 := zone 1 (Or.inl rfl)
      z2 := zone 2 (Or.inr rfl)
      hκ := fun y hy => by
        have ha := abs_le.1 hy
        rw [UE_core (by linarith : y < 51 / 50 * l)]
        exact H.hκ y hy
      hks := fun m hm x hx y hy => by
        have ha := abs_le.1 hy
        rw [UE_core (by linarith [hx.1] : y < 51 / 50 * l)]
        exact (add_le_add le_rfl (H.slack m hm y ⟨by linarith [hx.2], by linarith [hx.1]⟩)).trans (le_ksE (hth (m + 1) (by omega)) hWl hy)
      pos := H.pos }

/-- Every continuous expression in `y` and `U 2 y` is integrable. -/
theorem UE_ii (hl : 0 < l) (hw : ∀ x, 0 < wA r x) (rc : Continuous r) (hth : ∀ j ≤ 5, Continuous (th j)) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun y => φ (y, UE J r th l 2 y)) volume 0 (19 / 10 * l) := by
  have uc := Uc_cont (J := J) hw rc 2
  have hh := hh_cont (wl := wA r l) (κm := J.κm) (ksE_cont (W := J.W) (l := l) (hth (2 + 1) (by norm_num)))
  have c0 : 0 ≤ 51 / 50 * l := by positivity
  have c1 : 51 / 50 * l ≤ 19 / 10 * l := by linarith
  refine IntervalIntegrable.trans (b := 51 / 50 * l) ?_ ?_
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le c0]
    have g : Continuous fun y => φ (y, Uc J r 2 y) := by fun_prop
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le c0).1 (g.intervalIntegrable 0 (51 / 50 * l))).congr_fun (fun y hy => ?_) measurableSet_Ioo
    show φ (y, Uc J r 2 y) = φ (y, UE J r th l 2 y)
    rw [UE_core hy.2]
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le c1]
    have g : Continuous fun y => φ (y, max (Uc J r 2 y) (Uc J r 2 (2 * l - y) + hhOf (wA r l) J.κm (ksE J.W th l) 2 y * J.Λb)) := by fun_prop
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le c1).1 (g.intervalIntegrable _ _)).congr_fun (fun y hy => ?_) measurableSet_Ioo
    show φ (y, max _ _) = φ (y, UE J r th l 2 y)
    unfold UE
    rw [if_pos ⟨Or.inr rfl, hy.1.le⟩]

end

/-- info: 'CWFlow.Hairclip.P2W.supCert_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms supCert_of
/-- info: 'CWFlow.Hairclip.P2W.UE_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms UE_ii

end CWFlow.Hairclip.P2W
