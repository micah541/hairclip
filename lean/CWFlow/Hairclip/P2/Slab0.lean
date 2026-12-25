import CWFlow.Hairclip.P2.Fixed0
import CWFlow.Hairclip.P2.Cutoff
import CWFlow.Hairclip.P2.TimeDer

/-!
# P2: base and flow on one slab, and the closed level-0 inequality on it (unit P2L1)

`BaseSlab` is `BaseReg` of `P2NEW/CERTS_v3.md` §0 on one slab, in the time `τ`; the base is taken on a fixed interval `[0, X]`,
`1.9 ℓ̃(τ) ≤ X ≤ 2 ℓ̃(τ)`, i.e. it is continued by reflection a little beyond `1.9 ℓ̃`.  `FlowSlab` is what is used of the flow.
`slab_level0`: `N₀²` and `B²` are continuous, `N₀²` is differentiable inside and `(N₀²)′ ≤ -a N₀² - β B² + 2Φ` at every time at which the a priori
sizes hold.
-/

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2

open CWFlow.Hairclip.K6 CWFlow.Hairclip.Toolkit

/-- **The base on one slab `[a, b]`.** `th τ j x = ∂ₓʲ θ̃`, `thT τ j x = ∂ₓʲ ∂_τ θ̃`. -/
structure BaseSlab (a b X : ℝ) (th thT : ℝ → ℕ → ℝ → ℝ) (l lT c lam lamT the theT : ℝ → ℝ) : Prop where
  jet : ∀ τ ∈ Icc a b, Jet 5 X (th τ)
  jet6 : ∀ τ ∈ Icc a b, ∀ x ∈ Ioo 0 X, HasDerivWithinAt (th τ 5) (th τ 6 x) (Ioi x) x
  meas6 : ∀ τ ∈ Icc a b, AEStronglyMeasurable (th τ 6) (volume.restrict (Icc 0 X))
  bdd6 : ∀ τ ∈ Icc a b, ∃ M, ∀ x ∈ Icc 0 X, |th τ 6 x| ≤ M
  jetT : ∀ τ ∈ Icc a b, Jet 4 X (thT τ)
  cont : ∀ j ≤ 5, ContinuousOn (fun q : ℝ × ℝ => th q.1 j q.2) (Icc a b ×ˢ Icc 0 X)
  contT : ∀ j ≤ 4, ContinuousOn (fun q : ℝ × ℝ => thT q.1 j q.2) (Icc a b ×ˢ Icc 0 X)
  der : ∀ j ≤ 4, ∀ τ ∈ Ioo a b, ∀ x ∈ Icc 0 X, HasDerivAt (fun s => th s j x) (thT τ j x) τ
  lc : ContinuousOn l (Icc a b)
  lTc : ContinuousOn lT (Icc a b)
  ld : ∀ τ ∈ Ioo a b, HasDerivAt l (lT τ) τ
  cc : ContinuousOn c (Icc a b)
  lamc : ContinuousOn lam (Icc a b)
  lamd : ∀ τ ∈ Ioo a b, HasDerivAt lam (lamT τ) τ
  thec : ContinuousOn the (Icc a b)
  thed : ∀ τ ∈ Ioo a b, HasDerivAt the (theT τ) τ
  par0 : ∀ τ ∈ Icc a b, th τ 0 0 = 0
  par2 : ∀ τ ∈ Icc a b, th τ 2 0 = 0
  par4 : ∀ τ ∈ Icc a b, th τ 4 0 = 0
  parT0 : ∀ τ ∈ Icc a b, thT τ 0 0 = 0
  parT2 : ∀ τ ∈ Icc a b, thT τ 2 0 = 0
  lpos : ∀ τ ∈ Icc a b, 0 < l τ
  lampos : ∀ τ ∈ Icc a b, 0 < lam τ
  lX : ∀ τ ∈ Icc a b, 19 / 10 * l τ ≤ X
  Xl : ∀ τ ∈ Icc a b, X ≤ 2 * l τ
  refl : ∀ τ ∈ Icc a b, ∀ x ∈ Icc (2 * l τ - X) X, th τ 0 (2 * l τ - x) = 2 * the τ - th τ 0 x

/-- **The flow on one slab.** `θ τ j x = ∂ₓʲ θ`, `θT τ j x = ∂ₓʲ ∂_τ θ`; rate `cf = -(ln λ)_τ`, half length `lf`, half turning `E`. -/
structure FlowSlab (a b : ℝ) (θ θT : ℝ → ℕ → ℝ → ℝ) (cf lf : ℝ → ℝ) (E : ℝ) : Prop where
  jet : ∀ τ ∈ Icc a b, JetR 6 (θ τ)
  jetT : ∀ τ ∈ Icc a b, JetR 4 (θT τ)
  eqT : ∀ τ ∈ Icc a b, ∀ x, θT τ 0 x = angRHS (θ τ) (cf τ) x
  cont : ∀ j ≤ 6, ContinuousOn (fun q : ℝ × ℝ => θ q.1 j q.2) (Icc a b ×ˢ univ)
  contT : ∀ j ≤ 4, ContinuousOn (fun q : ℝ × ℝ => θT q.1 j q.2) (Icc a b ×ˢ univ)
  der : ∀ j ≤ 4, ∀ τ ∈ Ioo a b, ∀ x, HasDerivAt (fun s => θ s j x) (θT τ j x) τ
  lc : ContinuousOn lf (Icc a b)
  par0 : ∀ τ ∈ Icc a b, θ τ 0 0 = 0
  par2 : ∀ τ ∈ Icc a b, θ τ 2 0 = 0
  par4 : ∀ τ ∈ Icc a b, θ τ 4 0 = 0
  parT0 : ∀ τ ∈ Icc a b, θT τ 0 0 = 0
  parT2 : ∀ τ ∈ Icc a b, θT τ 2 0 = 0
  refl : ∀ τ ∈ Icc a b, ∀ x, θ τ 0 (2 * lf τ - x) = 2 * E - θ τ 0 x

/-- The weight: `w = r²`, `φ = w′/w`, `φ₁ = φ′`; positive and decreasing. -/
structure WgtOK (r ph ph1 : ℝ → ℝ) : Prop where
  log : ∀ X, LogWgt X r ph ph1
  pos : ∀ x, 0 < r x
  anti : AntitoneOn (wA r) (Ici 0)
  even : ph 0 = 0
  meas1 : ∀ X, AEStronglyMeasurable ph1 (volume.restrict (Icc 0 X))
  bdd1 : ∀ X, ∃ M, ∀ x ∈ Icc 0 X, |ph1 x| ≤ M

/-- `k = θ̃′`, `u = θ - θ̃`, the residual `ρ`. -/
def kOf (th : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := fun j => th (j + 1)
def uOf (θ th : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := fun j x => θ j x - th j x
def rhoOf (th thT : ℕ → ℝ → ℝ) (c x : ℝ) : ℝ := thT 0 x - angRHS th c x
/-- `z u` with derivatives, `z = ζ(x/l)`. -/
def vOf (l : ℝ) (u : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ := zjet (cz l) (cz1 l) (cz2 l) u
/-- `N₀²`, `B²` (and `N₁²` for `m = 1`). -/
def EN (r : ℝ → ℝ) (m : ℕ) (l : ℝ) (u : ℕ → ℝ → ℝ) : ℝ := wl2 (wA r) 0 (19 / 10 * l) (vOf l u m) ^ 2

theorem Jet.sub' {n m : ℕ} {X Y : ℝ} {f g : ℕ → ℝ → ℝ} (hf : JetR m f) (hg : Jet n Y g) (hn : n ≤ m) (hX : X ≤ Y) : Jet n X (uOf f g) :=
  have hs : Icc 0 X ⊆ Icc 0 Y := Icc_subset_Icc_right hX
  ⟨fun j hj x hx => (hf.der j (by omega) x).sub (hg.der j hj x (hs hx)), ((hf.cont hn).continuousOn).sub (hg.top.mono hs)⟩

theorem Jet.kOf {X Y : ℝ} {th : ℕ → ℝ → ℝ} (h : Jet 5 Y th) (hX : X ≤ Y) {n : ℕ} (hn : n ≤ 4) : Jet n X (kOf th) :=
  have hs : Icc 0 X ⊆ Icc 0 Y := Icc_subset_Icc_right hX
  ⟨fun j hj x hx => h.der (j + 1) (by omega) x (hs hx), (h.cont (j := n + 1) (by omega)).mono hs⟩

/-! ### Zone data from the reflection -/

/-- Sizes of the flow in the zone and at the far tip. -/
structure Far0 (θ : ℕ → ℝ → ℝ) (l lf κm : ℝ) (ks : ℕ → ℝ → ℝ) : Prop where
  κ0 : 0 < κm
  hκ : ∀ y, |y - l| ≤ |lf - l| → κm ≤ |θ 1 y|
  hks : ∀ m ≤ 2, ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), ∀ y, |y - (2 * l - x)| ≤ 2 * |lf - l| → |θ (m + 1) y| ≤ ks m x

/-- The profile of the defect; the factor `1000` separates `|θ_e - θ̃_e|` (tiny) from `|u(ℓ̃)|`. -/
def hhOf (wl κm : ℝ) (ks : ℕ → ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ := (2 * ks m x / κm + if m = 0 then 2 / 1000 else 0) / √wl
def LamD (wl μ de : ℝ) : ℝ := √wl * (μ + 1000 * de)

/-- Numbers for `Λ²`. -/
structure LamNum (C : C0) (l wl de t p : ℝ) : Prop where
  t0 : 0 < t
  p0 : 0 < p
  L0 : (1 + t) * (2 / l + 1 / p) ≤ C.L0
  L1 : (1 + t) * p ≤ C.L1
  δ : (1 + 1 / t) * (wl * (1000 * de) ^ 2) ≤ C.δ

theorem zone_data {X l lf E Eb κm : ℝ} {θ th : ℕ → ℝ → ℝ} {ks : ℕ → ℝ → ℝ} {r : ℝ → ℝ} (hl : 0 < l) (hX : 19 / 10 * l ≤ X) (hX2 : X ≤ 2 * l)
    (hθ : JetR 6 θ) (hb : Jet 5 X th) (rf : ∀ x, θ 0 (2 * lf - x) = 2 * E - θ 0 x)
    (rb : ∀ x ∈ Icc (2 * l - X) X, th 0 (2 * l - x) = 2 * Eb - th 0 x) (hF : Far0 θ l lf κm ks) (hr : 0 < r l) :
    ∀ m ≤ 2, ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l),
      |uOf θ th m x| ≤ |uOf θ th m (2 * l - x)| + hhOf (wA r l) κm ks m x * LamD (wA r l) |uOf θ th 0 l| |E - Eb| := by
  have hwl : 0 < wA r l := by unfold wA; positivity
  have sq : 0 < √(wA r l) := Real.sqrt_pos.2 hwl
  have hb0 : th 0 l = Eb := by have := rb l ⟨by linarith, by linarith⟩; rw [show 2 * l - l = l by ring] at this; linarith
  have tp : κm * |lf - l| ≤ |E - Eb| + |θ 0 l - th 0 l| := by
    rw [hb0]; exact tip_pos (g := fun _ _ => Eb) hθ rf rfl (by norm_num) hF.hκ
  have κ0 := hF.κ0
  set d := |lf - l|
  have d0 : 0 ≤ d := abs_nonneg _
  set S := |uOf θ th 0 l| + 1000 * |E - Eb| with hS
  have de0 : 0 ≤ |E - Eb| := abs_nonneg _
  have hd : d ≤ S / κm := by rw [le_div_iff₀ κ0, hS]; unfold uOf; linarith
  have μ0 : 0 ≤ |uOf θ th 0 l| := abs_nonneg _
  have eh : ∀ m x, hhOf (wA r l) κm ks m x * LamD (wA r l) |uOf θ th 0 l| |E - Eb| = (2 * ks m x / κm + if m = 0 then 2 / 1000 else 0) * S := fun m x => by
    unfold hhOf LamD; rw [← hS]; field_simp
  intro m hm x hx
  have hx' : x ∈ Icc (2 * l - X) X := ⟨by linarith [hx.1], hx.2.trans hX⟩
  have ks0 : 0 ≤ ks m x := (abs_nonneg _).trans (hF.hks m hm x hx (2 * l - x) (by simp))
  have h3 : 2 * ks m x * d ≤ 2 * ks m x / κm * S := by
    have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * ks m x)
    refine this.trans (le_of_eq (by ring))
  rw [eh]
  have h6 : 2 * |E - Eb| ≤ 2 / 1000 * S := by rw [hS]; linarith
  clear_value S
  rcases m with _ | m
  · have := zone_diff0 (g := th) (lb := l) (Eb := Eb) hθ rf (by norm_num) x (rb x hx') (fun y hy => hF.hks 0 hm x hx y hy)
    rw [if_pos rfl, add_mul]
    change |θ 0 x - th 0 x| ≤ |θ 0 (2 * l - x) - th 0 (2 * l - x)| + (2 * ks 0 x / κm * S + 2 / 1000 * S)
    linarith
  · have h2 := refl_der_on (n := 5) (by linarith) hX2 hb rb m (by omega) x hx'
    have := zone_diff (g := th) (lb := l) hθ rf (m := m) (by omega) x h2 (fun y hy => hF.hks (m + 1) hm x hx y hy)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, add_zero]
    unfold uOf at *
    linarith

theorem lam_data {C : C0} {X l de t p : ℝ} {r ph ph1 : ℝ → ℝ} {u : ℕ → ℝ → ℝ} (hW : WgtOK r ph ph1) (hl : 0 < l) (hX : 19 / 10 * l ≤ X)
    (hu : Jet 2 X u) (hL : LamNum C l (wA r l) de t p) :
    LamD (wA r l) |u 0 l| de ^ 2 ≤ C.L0 * EN r 0 l u + C.L1 * EN r 1 l u + C.δ := by
  have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log X).rc.pow 2
  have wp : ∀ x, 0 < wA r x := fun x => by have := hW.pos x; unfold wA; positivity
  have s1 : Icc 0 (19 / 10 * l) ⊆ Icc 0 X := Icc_subset_Icc_right hX
  have hz := cz_cut hl (wc.mono s1) (fun x _ => wp x) hW.anti
  have hu' : Jet 2 (19 / 10 * l) u := ⟨fun j hj x hx => hu.der j hj x (s1 hx), hu.top.mono s1⟩
  have hv := zjet_jet hz.dz hz.dz1 hz.cz2 hu'
  have s2 : Icc 0 l ⊆ Icc 0 (51 / 50 * l) := Icc_subset_Icc_right (by linarith)
  have s3 : Icc 0 l ⊆ Icc 0 (19 / 10 * l) := Icc_subset_Icc_right (by linarith)
  have ev := end_value hl (wc.mono (s3.trans s1)) (fun x _ => (wp x).le)
    (fun x hx => hW.anti (show (0 : ℝ) ≤ x by linarith [hx.1]) hl.le hx.2) (fun x hx => hu'.der 0 (by norm_num) x (s3 hx))
    ((hu'.cont (j := 1) (by norm_num)).mono s3)
  have nl : ∀ m ≤ 1, wl2 (wA r) 0 l (u m) ≤ wl2 (wA r) 0 (19 / 10 * l) (vOf l u m) := fun m hm => by
    have hc := hv.cont (j := m) (by omega)
    have um := hu'.cont (j := m) (by omega)
    have e : ∀ x ∈ Icc 0 (51 / 50 * l), vOf l u m x = u m x := fun x hx => by
      interval_cases m
      · simp [vOf, zjet, cz_one hl hx.2]
      · simp [vOf, zjet, cz_one hl hx.2, cz1_one hl hx.2]
    refine wl2_le_of_sq_le (wl2_nonneg _ _ _ _) (le_trans ?_ (in_le hz hc e))
    refine intervalIntegral.integral_mono_interval le_rfl hl.le (by linarith) ?_
      (((wc.mono (hz.sub1.trans s1)).mul ((um.mono hz.sub1).pow 2)).intervalIntegrable_of_Icc hz.x10)
    exact Eventually.of_forall fun x => mul_nonneg (wp x).le (sq_nonneg _)
  obtain ⟨t0, p0, h0, h1, h2⟩ := hL
  have a0 := nl 0 (by norm_num)
  have a1 := nl 1 le_rfl
  unfold EN
  set N := wl2 (wA r) 0 (19 / 10 * l) (vOf l u 0)
  set N1 := wl2 (wA r) 0 (19 / 10 * l) (vOf l u 1)
  have n0 : 0 ≤ wl2 (wA r) 0 l (u 0) := wl2_nonneg _ _ _ _
  have n1 : 0 ≤ wl2 (wA r) 0 l (u 1) := wl2_nonneg _ _ _ _
  have N0 : 0 ≤ N := n0.trans a0
  have b0 := pow_le_pow_left₀ n0 a0 2
  have b1 := mul_le_mul a0 a1 n1 N0
  have b2 : 2 * (N * N1) ≤ 1 / p * N ^ 2 + p * N1 ^ 2 := by
    have : 0 ≤ (N - p * N1) ^ 2 / p := by positivity
    have e : (N - p * N1) ^ 2 / p = 1 / p * N ^ 2 + p * N1 ^ 2 - 2 * (N * N1) := by field_simp; ring
    linarith
  have b3 := mul_le_mul_of_nonneg_left b0 (by positivity : 0 ≤ 2 / l)
  have ev2 : wA r l * u 0 l ^ 2 ≤ (2 / l + 1 / p) * N ^ 2 + p * N1 ^ 2 := by linarith
  have e1 : LamD (wA r l) |u 0 l| de ^ 2 ≤ (1 + t) * (wA r l * u 0 l ^ 2) + (1 + 1 / t) * (wA r l * (1000 * de) ^ 2) := by
    unfold LamD
    rw [mul_pow, Real.sq_sqrt (wp l).le]
    generalize 1000 * de = d
    have : 0 ≤ (t * |u 0 l| - d) ^ 2 / t := by positivity
    have e : (t * |u 0 l| - d) ^ 2 / t = t * |u 0 l| ^ 2 + 1 / t * d ^ 2 - 2 * (|u 0 l| * d) := by field_simp; ring
    have h3 : (|u 0 l| + d) ^ 2 ≤ (1 + t) * u 0 l ^ 2 + (1 + 1 / t) * d ^ 2 := by rw [← sq_abs (u 0 l)]; nlinarith
    have := mul_le_mul_of_nonneg_left h3 (wp l).le
    linarith
  have t1 : 0 ≤ 1 + t := by linarith
  have c1 := mul_le_mul_of_nonneg_left ev2 t1
  have c2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg N)
  have c3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg N1)
  linarith

/-! ### The slab -/

section
variable {a b X : ℝ} {th thT θ θT : ℝ → ℕ → ℝ → ℝ} {l lT c lam lamT the theT cf lf : ℝ → ℝ} {E : ℝ} {r ph ph1 : ℝ → ℝ}

/-- Everything needed at one time at level 0: certificates of the base (coercivity, zone, residual, sign of the moving cut-off) and the
a priori sizes of `u`. -/
structure At0 (C : C0) (r ph ph1 : ℝ → ℝ) (θ th thT : ℕ → ℝ → ℝ) (l lT c lf the E t p κm : ℝ) (ks : ℕ → ℝ → ℝ) (tR : ℝ → ℝ)
    (M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  ric : RicCert (19 / 10 * l) r ph ph1 (kOf th) c C.r0 C.K tR M dM
  th0 : ∀ x ∈ Icc 0 (19 / 10 * l), C.th0 ≤ tR x
  zone : Zone0 C (19 / 10 * l) (51 / 50 * l) l r ph ph1 (cz l) (cz1 l) (cz2 l) (kOf th) (hhOf (wA r l) κm ks)
  far : Far0 θ l lf κm ks
  lam : LamNum C l (wA r l) |E - the| t p
  small : Small0 C (19 / 10 * l) r (cz l) (cz1 l) (cz2 l) (kOf th) (uOf θ th)
  s1 : wl2 (wA r) 0 (19 / 10 * l) (fun x => ∫ y in (0 : ℝ)..x, rhoOf th thT c y) ≤ C.s1
  s2 : wl2 (wA r) 0 (19 / 10 * l) (fun x => ph x * ∫ y in (0 : ℝ)..x, rhoOf th thT c y) ≤ C.s2
  hD : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), Qf (kOf th) x + x * (lT - c * l + Qf (kOf th) l) / l ≤ x * Qf (kOf th) l / l

theorem angRHS_cont {X c : ℝ} {f : ℕ → ℝ → ℝ} (hX : 0 ≤ X) (h : Jet 4 X f) : ContinuousOn (angRHS f c) (Icc 0 X) := by
  have f1 := h.cont (j := 1) (by norm_num)
  have f2 := h.cont (j := 2) (by norm_num)
  have f4 := h.cont (j := 4) le_rfl
  have q := prim_cont hX (f2.pow 2)
  unfold angRHS
  exact ((f4.neg.sub ((continuousOn_const.mul continuousOn_id).mul f1)).sub ((f1.pow 2).mul f2)).add (f1.mul q)

/-- The feedback `g`. -/
def gOf (r : ℝ → ℝ) (l : ℝ) (k u : ℕ → ℝ → ℝ) : ℝ := gf (fun x => wA r x * cz l x ^ 2) k u (19 / 10 * l)

theorem EN_ext (hW : WgtOK r ph ph1) {l X : ℝ} (hl : 0 < l) (hX : 19 / 10 * l ≤ X) {u : ℕ → ℝ → ℝ} (hu : Jet 2 X u) {m : ℕ} (hm : m ≤ 2) :
    EN r m l u = ∫ x in (0 : ℝ)..X, wA r x * vOf l u m x ^ 2 := by
  have X0 : 0 ≤ 19 / 10 * l := by positivity
  have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log X).rc.pow 2
  have hv := zjet_jet (X := X) (fun x _ => cz_der l x) (fun x _ => cz1_der l x)
    ((zP2_cont.comp (continuous_id.div_const l)).continuousOn.div_const (l ^ 2)) hu
  have vc : ContinuousOn (vOf l u m) (Icc 0 X) := hv.cont hm
  unfold EN
  have wn : ∀ x ∈ Icc 0 (19 / 10 * l), 0 ≤ wA r x := fun x _ => sq_nonneg _
  rw [wl2_sq X0 wn, int_ext (f := fun x => wA r x * vOf l u m x ^ 2) X0 hX (wc.mul (vc.pow 2))]
  intro x hx
  have h0 := cz_zero hl hx.1
  have h1 := cz1_zero hl hx.1
  have h2 := cz2_zero hl hx.1
  have : vOf l u m x = 0 := by interval_cases m <;> simp [vOf, zjet, h0, h1, h2]
  simp [this]

/-- **Level 0 on a slab.** -/
theorem slab_level0 (hW : WgtOK r ph ph1) (hB : BaseSlab a b X th thT l lT c lam lamT the theT) (hF : FlowSlab a b θ θT cf lf E) {K' : ℝ}
    (hc : ∀ τ ∈ Icc a b, cf τ = c τ + K' * gOf r (l τ) (kOf (th τ)) (uOf (θ τ) (th τ))) :
    ContinuousOn (fun τ => EN r 0 (l τ) (uOf (θ τ) (th τ))) (Icc a b) ∧ ContinuousOn (fun τ => EN r 2 (l τ) (uOf (θ τ) (th τ))) (Icc a b) ∧
      ∃ Y' : ℝ → ℝ, ∀ τ ∈ Ioo a b, HasDerivAt (fun τ => EN r 0 (l τ) (uOf (θ τ) (th τ))) (Y' τ) τ ∧
        ∀ (C : C0) (α β Φ y0 y1 q1 t p κm : ℝ) (ks : ℕ → ℝ → ℝ) (tR : ℝ → ℝ) (M dM : ℝ → Matrix (Fin 4) (Fin 4) ℝ), C.Pos → C.K' = K' →
          Arith0 C α β Φ y0 y1 q1 → At0 C r ph ph1 (θ τ) (th τ) (thT τ) (l τ) (lT τ) (c τ) (lf τ) (the τ) E t p κm ks tR M dM →
          Y' τ ≤ -α * EN r 0 (l τ) (uOf (θ τ) (th τ)) - β * EN r 2 (l τ) (uOf (θ τ) (th τ)) + 2 * Φ := by
  rcases lt_or_ge b a with hab | hab
  · rw [Icc_eq_empty (not_le.2 hab), Ioo_eq_empty (not_lt.2 hab.le)]
    exact ⟨continuousOn_empty _, continuousOn_empty _, fun _ => 0, fun τ hτ => hτ.elim⟩
  have X0 : 0 ≤ X := (mul_nonneg (by norm_num) (hB.lpos a ⟨le_rfl, hab⟩).le).trans (hB.lX a ⟨le_rfl, hab⟩)
  have wc : ContinuousOn (wA r) (Icc 0 X) := (hW.log X).rc.pow 2
  have wp : ∀ x, 0 < wA r x := fun x => by have := hW.pos x; unfold wA; positivity
  have sU : Icc a b ×ˢ Icc 0 X ⊆ Icc a b ×ˢ (univ : Set ℝ) := prod_mono le_rfl (subset_univ _)
  have uc : ∀ j ≤ 5, ContinuousOn (fun q : ℝ × ℝ => uOf (θ q.1) (th q.1) j q.2) (Icc a b ×ˢ Icc 0 X) := fun j hj =>
    ((hF.cont j (by omega)).mono sU).sub (hB.cont j hj)
  have uTc : ContinuousOn (fun q : ℝ × ℝ => θT q.1 0 q.2 - thT q.1 0 q.2) (Icc a b ×ˢ Icc 0 X) :=
    ((hF.contT 0 (by norm_num)).mono sU).sub (hB.contT 0 (by norm_num))
  obtain ⟨z0, z1, z2⟩ := cz_joint (B := Icc 0 X) hB.lc hB.lpos
  have ju : ∀ τ ∈ Icc a b, Jet 5 X (uOf (θ τ) (th τ)) := fun τ hτ => Jet.sub' (hF.jet τ hτ) (hB.jet τ hτ) (by norm_num) le_rfl
  have l1 : ContinuousOn (fun q : ℝ × ℝ => l q.1) (Icc a b ×ˢ Icc 0 X) := hB.lc.comp continuousOn_fst fun q hq => hq.1
  have l2 : ContinuousOn (fun q : ℝ × ℝ => lT q.1) (Icc a b ×ˢ Icc 0 X) := hB.lTc.comp continuousOn_fst fun q hq => hq.1
  have l0 : ∀ q ∈ Icc a b ×ˢ Icc 0 X, l q.1 ≠ 0 := fun q hq => (hB.lpos _ hq.1).ne'
  obtain ⟨ce1, ce2⟩ := cut_energy (a := a) (b := b) X0 (w := wA r) (Z := fun τ x => cz (l τ) x ^ 2)
    (Zτ := fun τ x => -(2 * cz (l τ) x * cz1 (l τ) x) * (x * lT τ / l τ)) (u := fun τ => uOf (θ τ) (th τ) 0)
    (uτ := fun τ x => θT τ 0 x - thT τ 0 x) wc (z0.pow 2)
    ((((continuousOn_const.mul z0).mul z1).neg).mul ((continuousOn_snd.mul l2).div l1 l0)) (uc 0 (by norm_num)) uTc
    (fun τ hτ x _ => ((cz_time (hB.ld τ hτ) (hB.lpos τ (Ioo_subset_Icc_self hτ)).ne' x).pow 2).congr_deriv (by push_cast; ring))
    (fun τ hτ x hx => (hF.der 0 (by norm_num) τ hτ x).sub (hB.der 0 (by norm_num) τ hτ x hx))
  have e0 : ∀ τ ∈ Icc a b, EN r 0 (l τ) (uOf (θ τ) (th τ)) = ∫ x in (0 : ℝ)..X, wA r x * cz (l τ) x ^ 2 * uOf (θ τ) (th τ) 0 x ^ 2 := fun τ hτ => by
    rw [EN_ext hW (hB.lpos τ hτ) (hB.lX τ hτ) ((ju τ hτ).two (by norm_num)) (by norm_num)]
    exact intervalIntegral.integral_congr fun x _ => by simp only [vOf, zjet]; ring
  have e2 : ∀ τ ∈ Icc a b, EN r 2 (l τ) (uOf (θ τ) (th τ)) = ∫ x in (0 : ℝ)..X, wA r x * vOf (l τ) (uOf (θ τ) (th τ)) 2 x ^ 2 := fun τ hτ =>
    EN_ext hW (hB.lpos τ hτ) (hB.lX τ hτ) ((ju τ hτ).two (by norm_num)) le_rfl
  have wj : ContinuousOn (fun q : ℝ × ℝ => wA r q.2) (Icc a b ×ˢ Icc 0 X) := wc.comp continuousOn_snd fun q hq => hq.2
  refine ⟨ce1.congr e0, ContinuousOn.congr (param_cont (F := fun τ x => wA r x * vOf (l τ) (uOf (θ τ) (th τ)) 2 x ^ 2) X0 (wj.mul
    ((((z2.mul (uc 0 (by norm_num))).add ((continuousOn_const.mul z1).mul (uc 1 (by norm_num)))).add (z0.mul (uc 2 (by norm_num)))).pow 2))) e2,
    fun τ => ∫ x in (0 : ℝ)..X, (wA r x * (-(2 * cz (l τ) x * cz1 (l τ) x) * (x * lT τ / l τ)) * uOf (θ τ) (th τ) 0 x ^ 2
      + 2 * (wA r x * cz (l τ) x ^ 2 * uOf (θ τ) (th τ) 0 x * (θT τ 0 x - thT τ 0 x))), fun τ hτ => ⟨?_, ?_⟩⟩
  · refine (ce2 τ hτ).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs using e0 s (Ioo_subset_Icc_self hs)
  · intro C α β Φ y0 y1 q1 t p κm ks tR M dM hP hK hA h0
    have hτ' := Ioo_subset_Icc_self hτ
    have hl := hB.lpos τ hτ'
    have hX := hB.lX τ hτ'
    have hs : Icc 0 (19 / 10 * l τ) ⊆ Icc 0 X := Icc_subset_Icc_right hX
    have Y0 : 0 ≤ 19 / 10 * l τ := by positivity
    have hz := cz_cut hl (wc.mono hs) (fun x _ => wp x) hW.anti
    have ju' := Jet.sub' (X := 19 / 10 * l τ) (hF.jet τ hτ') (hB.jet τ hτ') (by norm_num) hX
    have jk := (hB.jet τ hτ').kOf hX (n := 3) (by norm_num)
    have jb4 : Jet 4 (19 / 10 * l τ) (th τ) := ⟨fun j hj x hx => (hB.jet τ hτ').der j (by omega) x (hs hx),
      ((hB.jet τ hτ').cont (j := 4) (by norm_num)).mono hs⟩
    have ρc : ContinuousOn (rhoOf (th τ) (thT τ) (c τ)) (Icc 0 (19 / 10 * l τ)) :=
      (((hB.jetT τ hτ').cont (j := 0) (by norm_num)).mono hs).sub (angRHS_cont Y0 jb4)
    have hE : ∀ x ∈ Icc 0 (19 / 10 * l τ), (θT τ 0 x - thT τ 0 x) = Lop (kOf (th τ)) (uOf (θ τ) (th τ)) (c τ) x
        - C.K' * gf (fun x => wA r x * cz (l τ) x ^ 2) (kOf (th τ)) (uOf (θ τ) (th τ)) (19 / 10 * l τ) * x
          * (kOf (th τ) 0 x + uOf (θ τ) (th τ) 1 x) + Nop (kOf (th τ)) (uOf (θ τ) (th τ)) x - rhoOf (th τ) (thT τ) (c τ) x := fun x hx => by
      have := errEq (X := 19 / 10 * l τ) (θ := θ τ) (θb := th τ) (c := cf τ) (cb := c τ) (θτ := θT τ 0 x) (θbτ := thT τ 0 x)
        (ρ := rhoOf (th τ) (thT τ) (c τ) x) (((hF.jet τ hτ').mono (by norm_num)).jet _) jb4 ((hF.par0 τ hτ').trans (hB.par0 τ hτ').symm)
        (hB.par2 τ hτ') hx (hF.eqT τ hτ' x) rfl
      rw [hc τ hτ', add_sub_cancel_left, ← hK] at this
      exact this
    have hcl := level0_closed hP hA hz (hW.log _) jk ⟨fun j hj => ju'.der j (by omega), ju'.cont (by norm_num)⟩
      (l' := lT τ) (c := c τ) (Λ := LamD (wA r (l τ)) |uOf (θ τ) (th τ) 0 (l τ)| |E - the τ|)
      (by simp [uOf, hF.par0 τ hτ', hB.par0 τ hτ']) (by simp [uOf, hF.par2 τ hτ', hB.par2 τ hτ'])
      (fun x hx hne => h0.hD x ⟨le_of_not_ge fun h => hne (by rw [cz1_one hl h, mul_zero]), hx.2⟩)
      h0.ric h0.th0 ρc h0.s1 h0.s2 hE h0.zone h0.small (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (zone_data hl hX (hB.Xl τ hτ') (hF.jet τ hτ') (hB.jet τ hτ') (hF.refl τ hτ') (hB.refl τ hτ') h0.far (hW.pos _))
      (lam_data hW hl hX ((ju τ hτ').two (by norm_num)) h0.lam)
    have hf : ContinuousOn (fun x => wA r x * (-(2 * cz (l τ) x * cz1 (l τ) x) * (x * lT τ / l τ)) * uOf (θ τ) (th τ) 0 x ^ 2) (Icc 0 X) :=
      ((slice (F := fun τ x => wA r x * (-(2 * cz (l τ) x * cz1 (l τ) x) * (x * lT τ / l τ)) * uOf (θ τ) (th τ) 0 x ^ 2) ((wj.mul ((((continuousOn_const (c := (2 : ℝ))).mul z0).mul z1).neg.mul ((continuousOn_snd.mul l2).div l1 l0))).mul
        ((uc 0 (by norm_num)).pow 2)) hτ' : _))
    have hg : ContinuousOn (fun x => wA r x * cz (l τ) x ^ 2 * uOf (θ τ) (th τ) 0 x * (θT τ 0 x - thT τ 0 x)) (Icc 0 X) :=
      ((slice (F := fun τ x => wA r x * cz (l τ) x ^ 2 * uOf (θ τ) (th τ) 0 x * (θT τ 0 x - thT τ 0 x)) (((wj.mul (z0.pow 2)).mul (uc 0 (by norm_num))).mul uTc) hτ' : _))
    show (∫ x in (0 : ℝ)..X, _) ≤ _
    rw [intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc X0) ((hg.intervalIntegrable_of_Icc X0).const_mul 2),
      intervalIntegral.integral_const_mul, int_ext Y0 hX hf fun x hx => by simp [cz_zero hl hx.1],
      int_ext Y0 hX hg fun x hx => by simp [cz_zero hl hx.1]]
    unfold EN vOf
    linarith

end

/-- info: 'CWFlow.Hairclip.P2.slab_level0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slab_level0

end CWFlow.Hairclip.P2
