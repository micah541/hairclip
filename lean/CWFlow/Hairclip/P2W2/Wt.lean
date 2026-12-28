import CWFlow.Hairclip.P2W2.Cells
import CWFlow.Hairclip.P2.Slab4

/-!
# P2W2 3: the clauses which contain only the weight and the cut-off

`WtCert`: a finite number of functions of `x ∈ [0, 16)`, of `(e, ρ)` with `e = 1/x²`, `ρ = x/l` (compact set), and of `ρ ∈ [1.02, 1.9]`; no `l`, no slab.
These are the variables of `c1w.py`, `w4.py`.  For every `l ≥ 444`: `WtN`, `Wt4`, the zone coefficients, `Cx`, `q`, `d1`, `κ`.
-/

open Set Real
open scoped Topology

noncomputable section

namespace CWFlow.Hairclip.P2W2

open CWFlow.Hairclip P2K P2W
open CWFlow.Hairclip.P2 hiding sg_cont

/-- `ph sg + a x/32`. -/
def FI (a x : ℝ) : ℝ := phW x * sg x + a * (x / 32)
/-- `((ph sg + a x/32) z + b sg z′)/x` for `x ≥ 16`. -/
def FO (a b e ρ : ℝ) : ℝ := (a / 32 - 5 / 2 * (1 / 64 + e)) * zP ρ + b * (1 / 64 + e) * (ρ * zP1 ρ)
/-- `om2p / x²` for `x ≥ 16`. -/
def GO (e ρ : ℝ) : ℝ :=
  35 / 4 * (1 / 64 + e) ^ 2 * zP ρ ^ 2 - 5 * (1 / 64 + e) * zP ρ * (1 / 8 * zP ρ + 8 * (1 / 64 + e) * (ρ * zP1 ρ)) + (12 / 1024 + (1 / 64 + e) / 8) * zP ρ ^ 2
    + 2 * (1 / 64 + e) * zP ρ * (ρ * zP1 ρ) + 56 * (1 / 64 + e) ^ 2 * (ρ * zP1 ρ) ^ 2 + 8 * (1 / 64 + e) ^ 2 * zP ρ * (ρ ^ 2 * zP2 ρ)
/-- The variables outside: `ζ = 1` (represented by `ρ = 1`), or the zone. -/
def OutP (e ρ : ℝ) : Prop := (ρ = 1 ∧ 0 ≤ e ∧ e ≤ 1 / 256) ∨ (0 ≤ e ∧ e ≤ 1 / (51 / 50 * 444) ^ 2 ∧ 51 / 50 ≤ ρ ∧ ρ ≤ 19 / 10)

/-- **Weight and cut-off**: suprema of explicit functions on compact sets. -/
structure WtCert : Prop where
  i1 : ∀ x ∈ Ico (0 : ℝ) 16, FI 1 x ^ 2 ≤ 1.61 ^ 2 * sg x
  i2 : ∀ x ∈ Ico (0 : ℝ) 16, FI 2 x ^ 2 ≤ 2.29 ^ 2 * sg x
  i3 : ∀ x ∈ Ico (0 : ℝ) 16, FI 3 x ^ 2 ≤ 5.4 ^ 2 * sg x
  k1 : ∀ x ∈ Ico (0 : ℝ) 16, -FI (3 / 2) x ≤ 195 / 100 * √(sg x)
  k2 : ∀ x ∈ Ico (0 : ℝ) 16, -FI (5 / 2) x ≤ 263 / 100 * √(sg x)
  k3 : ∀ x ∈ Ico (0 : ℝ) 16, -FI (7 / 2) x ≤ 292 / 100 * √(sg x)
  p1 : ∀ x ∈ Ico (0 : ℝ) 16, |FI 4 x| ≤ 29 / 10 * √(sg x)
  p2 : ∀ x ∈ Ico (0 : ℝ) 16, |(ph1W x + phW x ^ 2) * sg x ^ 2 + 8 * phW x * sg x * (x / 32) + (12 * (x / 32) ^ 2 + sg x / 8)| ≤ 73 / 10 * sg x
  c3 : ∀ x ∈ Ico (0 : ℝ) 16, |FI 1 x| ≤ 94 / 100 * √(sg x)
  c4 : ∀ x ∈ Ico (0 : ℝ) 16, |FI 2 x| ≤ 3 / 2 * √(sg x)
  c5 : ∀ x ∈ Ico (0 : ℝ) 16, |FI 3 x| ≤ 22 / 10 * √(sg x)
  Cx : ∀ x ∈ Ico (0 : ℝ) 16, |1 + x * phW x| ≤ 69 / 10
  oi1 : ∀ e ρ, OutP e ρ → FO 1 4 e ρ ^ 2 ≤ 1.61 ^ 2 * (1 / 64 + e)
  oi2 : ∀ e ρ, OutP e ρ → FO 2 6 e ρ ^ 2 ≤ 2.29 ^ 2 * (1 / 64 + e)
  oi3 : ∀ e ρ, OutP e ρ → FO 3 7 e ρ ^ 2 ≤ 5.4 ^ 2 * ((1 / 64 + e) * zP ρ)
  ok1 : ∀ e ρ, OutP e ρ → -FO (3 / 2) 5 e ρ ≤ 195 / 100 * √(1 / 64 + e)
  ok2 : ∀ e ρ, OutP e ρ → -FO (5 / 2) 7 e ρ ≤ 263 / 100 * √(1 / 64 + e)
  ok3 : ∀ e ρ, OutP e ρ → -FO (7 / 2) 8 e ρ ≤ 292 / 100 * √(1 / 64 + e)
  op1 : ∀ e ρ, OutP e ρ → |FO 4 8 e ρ| ≤ 29 / 10 * √(1 / 64 + e)
  op2 : ∀ e ρ, OutP e ρ → |GO e ρ| ≤ 73 / 10 * (1 / 64 + e)
  oc3 : ∀ e ρ, OutP e ρ → |FO 1 2 e ρ| ≤ 94 / 100 * √(1 / 64 + e)
  oc4 : ∀ e ρ, OutP e ρ → |FO 2 4 e ρ| ≤ 3 / 2 * √(1 / 64 + e)
  oc5 : ∀ e ρ, OutP e ρ → |FO 3 6 e ρ| ≤ 22 / 10 * √(1 / 64 + e)
  zCx : ∀ ρ ∈ Icc (51 / 50 : ℝ) (19 / 10), |-(3 / 2) * zP ρ ^ 2 + 2 * zP ρ * (ρ * zP1 ρ)| ≤ 69 / 10
  za1 : ∀ ρ ∈ Icc (51 / 50 : ℝ) (19 / 10), |4 * zP1 ρ * (zP1 ρ - 5 / 2 / ρ * zP ρ)| ≤ 268 / 10
  za3 : ∀ ρ ∈ Icc (51 / 50 : ℝ) (19 / 10), |4 * zP1 ρ * zP2 ρ - 5 / ρ * (zP ρ * zP2 ρ + 2 * zP1 ρ ^ 2) + 35 / 2 / ρ ^ 2 * (zP ρ * zP1 ρ)| ≤ 66
  za4 : ∀ ρ ∈ Icc (51 / 50 : ℝ) (19 / 10), |zP2 ρ ^ 2 + 35 / 4 / ρ ^ 2 * (zP ρ * zP2 ρ) - 5 / ρ * zP1 ρ * zP2 ρ| ≤ 1200

section
variable {l x : ℝ}

theorem ph1W_ge (h : 16 ≤ x) : ph1W x = 5 / 2 / x ^ 2 := if_neg (not_lt.2 h)
theorem in_z (hl : 444 ≤ l) (hx : x < 16) : cz l x = 1 ∧ cz1 l x = 0 ∧ cz2 l x = 0 := by
  have h0 : 0 < l := by linarith
  have h1 : x ≤ 51 / 50 * l := by linarith
  exact ⟨cz_one h0 h1, cz1_one h0 h1, cz2_one h0 h1⟩
theorem zone_vars (hl : 444 ≤ l) (hx : x ∈ Icc (51 / 50 * l) (19 / 10 * l)) : ∃ ρ ∈ Icc (51 / 50 : ℝ) (19 / 10), x = ρ * l ∧ cz l x = zP ρ ∧ cz1 l x = zP1 ρ / l ∧ cz2 l x = zP2 ρ / l ^ 2 := by
  have h0 : 0 < l := by linarith
  exact ⟨x / l, ⟨(le_div_iff₀ h0).2 hx.1, (div_le_iff₀ h0).2 hx.2⟩, (div_mul_cancel₀ _ h0.ne').symm, rfl, rfl, rfl⟩

/-- The variables `(e, ρ)`. -/
theorem out_vars (hl : 444 ≤ l) (h1 : 16 ≤ x) (h2 : x ≤ 19 / 10 * l) : ∃ e ρ, OutP e ρ ∧ sg x = x ^ 2 * (1 / 64 + e) ∧ 0 < 1 / 64 + e ∧ phW x = -(5 / 2 / x) ∧ ph1W x = 5 / 2 / x ^ 2 ∧
    cz l x = zP ρ ∧ cz1 l x = ρ * zP1 ρ / x ∧ cz2 l x = ρ ^ 2 * zP2 ρ / x ^ 2 := by
  have h0 : 0 < l := by linarith
  have x0 : 0 < x := by linarith
  have s : sg x = x ^ 2 * (1 / 64 + 1 / x ^ 2) := by unfold sg; field_simp; ring
  have ep : 0 ≤ 1 / x ^ 2 := by positivity
  rcases le_total x (51 / 50 * l) with h | h
  · refine ⟨1 / x ^ 2, 1, Or.inl ⟨rfl, ep, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩, s, by positivity, phW_ge h1, ph1W_ge h1, ?_, ?_, ?_⟩
    · have := cz_one (l := 1) (x := 1) one_pos (by norm_num); unfold cz at this; rw [div_one] at this; rw [cz_one h0 h, this]
    · have := cz1_one (l := 1) (x := 1) one_pos (by norm_num); unfold cz1 at this; rw [div_one, div_one] at this; rw [cz1_one h0 h, this]; simp
    · have := cz2_one (l := 1) (x := 1) one_pos (by norm_num); unfold cz2 at this; rw [div_one, one_pow, div_one] at this; rw [cz2_one h0 h, this]; simp
  · obtain ⟨ρ, hρ, e, a, b, c⟩ := zone_vars hl ⟨h, h2⟩
    have ρ0 : 0 < ρ := by linarith [hρ.1]
    have hb : 51 / 50 * 444 ≤ x := by linarith
    refine ⟨1 / x ^ 2, ρ, Or.inr ⟨ep, one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 2), hρ.1, hρ.2⟩, s, by positivity, phW_ge h1, ph1W_ge h1, a, ?_, ?_⟩
    · rw [b, e]; field_simp
    · rw [c, e]; field_simp

theorem sq_out {e : ℝ} (hx : 0 < x) (h : sg x = x ^ 2 * (1 / 64 + e)) : √(sg x) = x * √(1 / 64 + e) := by
  rw [h, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

/-- One combination, inside and outside. -/
theorem comb (hl : 444 ≤ l) (hx : x ∈ Icc 0 (19 / 10 * l)) (a b : ℝ) :
    (x < 16 ∧ cz l x = 1 ∧ (phW x * sg x + a * (x / 32)) * cz l x + b * sg x * cz1 l x = FI a x) ∨
      ∃ e ρ, OutP e ρ ∧ 0 < x ∧ sg x = x ^ 2 * (1 / 64 + e) ∧ √(sg x) = x * √(1 / 64 + e) ∧ cz l x = zP ρ ∧
        (phW x * sg x + a * (x / 32)) * cz l x + b * sg x * cz1 l x = x * FO a b e ρ := by
  rcases lt_or_ge x 16 with h | h
  · obtain ⟨z, z1, -⟩ := in_z hl h
    exact Or.inl ⟨h, z, by rw [z, z1]; unfold FI; ring⟩
  · obtain ⟨e, ρ, ho, s, -, p, -, z, z1, -⟩ := out_vars hl h hx.2
    have x0 : 0 < x := by linarith
    refine Or.inr ⟨e, ρ, ho, x0, s, sq_out x0 s, z, ?_⟩
    rw [p, z, z1, s]; unfold FO; field_simp; ring

theorem comb_sq (hl : 444 ≤ l) {a b S : ℝ} (h1 : ∀ x ∈ Ico (0 : ℝ) 16, FI a x ^ 2 ≤ S ^ 2 * sg x) (h2 : ∀ e ρ, OutP e ρ → FO a b e ρ ^ 2 ≤ S ^ 2 * (1 / 64 + e))
    (hx : x ∈ Icc 0 (19 / 10 * l)) : ((phW x * sg x + a * (x / 32)) * cz l x + b * sg x * cz1 l x) ^ 2 ≤ S ^ 2 * sg x := by
  rcases comb hl hx a b with ⟨h, -, e⟩ | ⟨e, ρ, ho, x0, s, -, -, E⟩
  · rw [e]; exact h1 x ⟨hx.1, h⟩
  · rw [E, s, mul_pow]; have := mul_le_mul_of_nonneg_left (h2 e ρ ho) (sq_nonneg x); linarith
theorem comb_abs (hl : 444 ≤ l) {a b S : ℝ} (h1 : ∀ x ∈ Ico (0 : ℝ) 16, |FI a x| ≤ S * √(sg x)) (h2 : ∀ e ρ, OutP e ρ → |FO a b e ρ| ≤ S * √(1 / 64 + e))
    (hx : x ∈ Icc 0 (19 / 10 * l)) : |(phW x * sg x + a * (x / 32)) * cz l x + b * sg x * cz1 l x| ≤ S * √(sg x) := by
  rcases comb hl hx a b with ⟨h, -, e⟩ | ⟨e, ρ, ho, x0, -, s, -, E⟩
  · rw [e]; exact h1 x ⟨hx.1, h⟩
  · rw [E, s, abs_mul, abs_of_pos x0]; have := mul_le_mul_of_nonneg_left (h2 e ρ ho) x0.le; linarith
theorem comb_neg (hl : 444 ≤ l) {a b S : ℝ} (h1 : ∀ x ∈ Ico (0 : ℝ) 16, -FI a x ≤ S * √(sg x)) (h2 : ∀ e ρ, OutP e ρ → -FO a b e ρ ≤ S * √(1 / 64 + e))
    (hx : x ∈ Icc 0 (19 / 10 * l)) : -((phW x * sg x + a * (x / 32)) * cz l x + b * sg x * cz1 l x) ≤ S * √(sg x) := by
  rcases comb hl hx a b with ⟨h, -, e⟩ | ⟨e, ρ, ho, x0, -, s, -, E⟩
  · rw [e]; exact h1 x ⟨hx.1, h⟩
  · rw [E, s]; have := mul_le_mul_of_nonneg_left (h2 e ρ ho) x0.le; linarith

theorem WtCert.wtN (H : WtCert) (hl : 444 ≤ l) : WtN 1.61 2.29 5.4 (195 / 100) (263 / 100) (292 / 100) phW l where
  s1 _ hx := comb_sq hl H.i1 H.oi1 hx
  s2 _ hx := comb_sq hl H.i2 H.oi2 hx
  s3 x hx := by
    rcases comb hl hx 3 7 with ⟨h, z, e⟩ | ⟨e, ρ, ho, x0, s, -, z, E⟩
    · rw [e, z, mul_one]; exact H.i3 x ⟨hx.1, h⟩
    · rw [E, s, z, mul_pow]; have := mul_le_mul_of_nonneg_left (H.oi3 e ρ ho) (sq_nonneg x); linarith
  κ1 _ hx := comb_neg hl H.k1 H.ok1 hx
  κ2 _ hx := comb_neg hl H.k2 H.ok2 hx
  κ3 _ hx := comb_neg hl H.k3 H.ok3 hx

theorem WtCert.wt4 (H : WtCert) (hl : 444 ≤ l) {C : C4} (e1 : C.p1 = 29 / 10) (e2 : C.p2 = 73 / 10) (e3 : C.s3 = 94 / 100) (e4 : C.s4 = 3 / 2) (e5 : C.s5 = 22 / 10) :
    Wt4 C phW ph1W l where
  p1 _ hx := by rw [e1]; exact comb_abs hl H.p1 H.op1 hx
  p2 x hx := by
    rw [e2]
    rcases lt_or_ge x 16 with h | h
    · obtain ⟨z, z1, z2⟩ := in_z hl h
      have := H.p2 x ⟨hx.1, h⟩
      unfold om2p; rw [z, z1, z2]
      convert this using 2; ring
    · obtain ⟨e, ρ, ho, s, -, p, p1, z, z1, z2⟩ := out_vars hl h hx.2
      have x0 : 0 < x := by linarith
      have E : om2p phW ph1W l x = x ^ 2 * GO e ρ := by
        unfold om2p GO; rw [p, p1, z, z1, z2, s]; field_simp; ring
      rw [E, s, abs_mul, abs_of_nonneg (sq_nonneg x)]
      have := mul_le_mul_of_nonneg_left (H.op2 e ρ ho) (sq_nonneg x); linarith
  s3 _ hx := by rw [e3]; exact comb_abs hl H.c3 H.oc3 hx
  s4 _ hx := by rw [e4]; exact comb_abs hl H.c4 H.oc4 hx
  s5 _ hx := by rw [e5]; exact comb_abs hl H.c5 H.oc5 hx

theorem WtCert.cx (H : WtCert) (hl : 444 ≤ l) (hx : x ∈ Icc 0 (19 / 10 * l)) : |(1 + x * phW x) * cz l x ^ 2 + 2 * x * cz l x * cz1 l x| ≤ 69 / 10 := by
  rcases lt_or_ge x 16 with h | h
  · obtain ⟨z, z1, -⟩ := in_z hl h
    rw [z, z1]; have := H.Cx x ⟨hx.1, h⟩; convert this using 2; ring
  · have x0 : 0 < x := by linarith
    have p : x * phW x = -(5 / 2) := by rw [phW_ge h]; field_simp
    rcases le_total x (51 / 50 * l) with h' | h'
    · rw [cz_one (by linarith) h', cz1_one (by linarith) h', p]; norm_num [abs_le]
    · obtain ⟨ρ, hρ, e, a, b, -⟩ := zone_vars hl ⟨h', hx.2⟩
      have l0 : l ≠ 0 := by linarith
      have := H.zCx ρ hρ
      rw [p, a, b]
      convert this using 2
      rw [e]; field_simp; ring

theorem zP1_abs (ρ : ℝ) : |zP1 ρ| ≤ 216 / 100 := by
  have h0 := LemmaO.sstep1_nonneg ((ρ - 51 / 50) / (22 / 25))
  have h1 := LemmaO.sstep1_le ((ρ - 51 / 50) / (22 / 25))
  unfold LemmaO.S1 at h1
  unfold zP1
  rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num)]
  linarith

theorem d1_le {l0 d : ℝ} (h0 : 0 < l0) (hl : l0 ≤ l) (hd : 216 / 100 ≤ d * l0) : |cz1 l x| ≤ d := by
  have lp : 0 < l := h0.trans_le hl
  have d0 : 0 ≤ d := by by_contra hn; push Not at hn; nlinarith [mul_neg_of_neg_of_pos hn h0]
  unfold cz1
  rw [abs_div, abs_of_pos lp, div_le_iff₀ lp]
  exact (zP1_abs _).trans (hd.trans (mul_le_mul_of_nonneg_left hl d0))

theorem phW_abs (hx : 0 ≤ x) : |phW x| ≤ 7 / 10 := by
  rw [abs_of_nonpos (phW_nonpos hx)]
  rcases le_total x 16 with h | h
  · rw [phW_lt h, neg_neg]
    unfold Hw hg
    simp only [max_def]
    split_ifs <;> linarith
  · rw [phW_ge h, neg_neg, div_div, div_le_iff₀ (by positivity)]; linarith

theorem q_le (hx : 0 ≤ x) {d : ℝ} (hd : |cz1 l x| ≤ d) : |phW x * cz l x + 2 * cz1 l x| ≤ 7 / 10 + 2 * d := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (cz_nonneg l x)]
    exact (mul_le_mul (phW_abs hx) (cz_le_one l x) (cz_nonneg l x) (by norm_num)).trans (by norm_num)
  · rw [abs_mul, abs_two]; linarith

theorem kap_le (hx : 0 < x) : (ph1W x + phW x ^ 2) / 2 ≤ 27 / 100 := by
  rcases lt_or_ge x 16 with h | h
  · rw [phW_lt h.le, ph1W, if_pos h]
    have sq : ∀ {y M : ℝ}, 0 ≤ y → y ≤ M → y ^ 2 ≤ M ^ 2 := fun h0 h1 => pow_le_pow_left₀ h0 h1 2
    have H0 := Hw_nonneg hx.le h.le
    rw [neg_sq]
    rcases lt_or_ge x 2 with h2 | h2
    · have e1 : Hw1 x = 9 / 40 := by unfold Hw1 hg1; rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num
      have e : Hw x ≤ 9 / 20 := by unfold Hw hg; rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
    rcases lt_or_ge x 4 with h4 | h4
    · have e1 : Hw1 x = 1 / 40 := by unfold Hw1 hg1; rw [if_pos h2, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num
      have e : Hw x ≤ 1 / 2 := by unfold Hw hg; rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
    rcases lt_or_ge x 6 with h6 | h6
    · have e1 : Hw1 x = 1 / 10 := by unfold Hw1 hg1; rw [if_pos h2, if_pos h4, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num
      have e : Hw x ≤ 7 / 10 := by unfold Hw hg; rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
    rcases lt_or_ge x 8 with h8 | h8
    · have e1 : Hw1 x = -(1 / 20) := by unfold Hw1 hg1; rw [if_pos h2, if_pos h4, if_pos h6, if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; norm_num
      have e : Hw x ≤ 7 / 10 := by unfold Hw hg; rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
    rcases lt_or_ge x 10 with h10 | h10
    · have e1 : Hw1 x = 1 / 40 := by unfold Hw1 hg1; rw [if_pos h2, if_pos h4, if_pos h6, if_pos h8, if_neg (by linarith), if_neg (by linarith)]; norm_num
      have e : Hw x ≤ 13 / 20 := by unfold Hw hg; rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
    rcases lt_or_ge x 13 with h13 | h13
    · have e1 : Hw1 x = -(1 / 60) := by unfold Hw1 hg1; rw [if_pos h2, if_pos h4, if_pos h6, if_pos h8, if_pos h10, if_neg (by linarith)]; norm_num
      have e : Hw x ≤ 13 / 20 := by unfold Hw hg; rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
    · have e1 : Hw1 x = -(71 / 480) := by unfold Hw1 hg1; rw [if_pos h2, if_pos h4, if_pos h6, if_pos h8, if_pos h10, if_pos h13]; norm_num
      have e : Hw x ≤ 3 / 5 := by unfold Hw hg; rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      have := sq H0 e; rw [e1]; linarith
  · rw [ph1W_ge h, phW_ge h]
    have x0 : 0 < x := by linarith
    have e : (5 / 2 / x ^ 2 + (-(5 / 2 / x)) ^ 2) / 2 = 35 / 8 / x ^ 2 := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]; nlinarith

/-- The zone coefficients; `Ak` = the part with `k`. -/
theorem WtCert.com (H : WtCert) {l0 A1 A3 A4 Ak : ℝ} (h0 : 444 ≤ l0) (hl : l0 ≤ l) (h1 : 268 / 10 ≤ A1 * l0 ^ 2) (h3 : 66 ≤ A3 * l0 ^ 3) (h4 : 1200 ≤ (A4 - Ak) * l0 ^ 4)
    {k : ℕ → ℝ → ℝ} (hk : ∀ x ∈ Icc (51 / 50 * l) (19 / 10 * l), |k 0 x ^ 2 * cz1 l x ^ 2 + cz l x * cz1 l x * (phW x * k 0 x ^ 2 + 2 * k 0 x * k 1 x)| ≤ Ak) :
    ComCoef (19 / 10 * l) (51 / 50 * l) phW ph1W (cz l) (cz1 l) (cz2 l) k A1 A3 A4 := by
  have l0p : 0 < l0 := by linarith
  have lp : 0 < l := by linarith
  have key : ∀ {n : ℕ} {A c y : ℝ}, 0 ≤ c → c ≤ A * l0 ^ n → |y| ≤ c → |y / l ^ n| ≤ A := fun {n A c y} c0 hA hy => by
    have pn : 0 < l0 ^ n := pow_pos l0p n
    have A0 : 0 ≤ A := by by_contra hn; push Not at hn; nlinarith [mul_neg_of_neg_of_pos hn pn]
    rw [abs_div, abs_of_pos (pow_pos lp n), div_le_iff₀ (pow_pos lp n)]
    exact hy.trans (hA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0p.le hl n) A0))
  have ph : ∀ {x ρ : ℝ}, x ∈ Icc (51 / 50 * l) (19 / 10 * l) → x = ρ * l → phW x = -(5 / 2 / (ρ * l)) ∧ ph1W x = 5 / 2 / (ρ * l) ^ 2 := fun {x ρ} hx e => by
    have : 16 ≤ x := by linarith [hx.1]
    exact ⟨by rw [phW_ge this, e], by rw [ph1W_ge this, e]⟩
  refine { a1 := fun x hx => ?_, a3 := fun x hx => ?_, a4 := fun x hx => ?_ }
  · obtain ⟨ρ, hρ, e, z, z1, z2⟩ := zone_vars (h0.trans hl) hx
    have ρ0 : 0 < ρ := by linarith [hρ.1]
    rw [(ph hx e).1, z, z1]
    have := key (n := 2) (by norm_num) h1 (H.za1 ρ hρ)
    convert this using 2; field_simp; ring
  · obtain ⟨ρ, hρ, e, z, z1, z2⟩ := zone_vars (h0.trans hl) hx
    have ρ0 : 0 < ρ := by linarith [hρ.1]
    rw [(ph hx e).1, (ph hx e).2, z, z1, z2]
    have := key (n := 3) (by norm_num) h3 (H.za3 ρ hρ)
    convert this using 2; field_simp; ring
  · have hk' := hk x hx
    obtain ⟨ρ, hρ, e, z, z1, z2⟩ := zone_vars (h0.trans hl) hx
    have ρ0 : 0 < ρ := by linarith [hρ.1]
    have h5 := key (n := 4) (by norm_num) h4 (H.za4 ρ hρ)
    have e5 : (zP2 ρ ^ 2 + 35 / 4 / ρ ^ 2 * (zP ρ * zP2 ρ) - 5 / ρ * zP1 ρ * zP2 ρ) / l ^ 4 = cz2 l x ^ 2 + (ph1W x + phW x ^ 2) * (cz l x * cz2 l x) + 2 * phW x * cz1 l x * cz2 l x := by
      rw [(ph hx e).1, (ph hx e).2, z, z1, z2]; field_simp; ring
    rw [e5] at h5
    have h6 := (abs_sub _ _).trans (add_le_add h5 hk')
    rw [sub_add_cancel] at h6
    refine le_trans (le_of_eq ?_) h6
    congr 1; ring
end

/-- info: 'CWFlow.Hairclip.P2W2.WtCert.wtN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WtCert.wtN
/-- info: 'CWFlow.Hairclip.P2W2.WtCert.wt4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WtCert.wt4
/-- info: 'CWFlow.Hairclip.P2W2.WtCert.com' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms WtCert.com

end CWFlow.Hairclip.P2W2
