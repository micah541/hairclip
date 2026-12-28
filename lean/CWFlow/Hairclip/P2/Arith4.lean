import CWFlow.Hairclip.P2.Ratio

/-!
# P2, level 4: constants and the final arithmetic (unit P2L1, KC7)
-/

open Real

noncomputable section

namespace CWFlow.Hairclip.P2

/-- The numbers of level 4. -/
structure C4 where
  /-- `|ω′|, |ω″|`, and the three logarithmic derivatives of the chain -/
  p1 : ℝ
  p2 : ℝ
  s3 : ℝ
  s4 : ℝ
  s5 : ℝ
  /-- coefficients of `u′, u″, u‴, u⁗` in the source and `t⁵ |A″|` -/
  g1 : ℝ
  g2 : ℝ
  g3 : ℝ
  g4 : ℝ
  a2 : ℝ
  /-- `‖(θ″+k′)/w‖_w`, `‖t⁴k″‖_w`, `‖t⁴(x th₅ + 4 th₄)‖_w`, `‖t⁴ρ″‖_w` -/
  qJ : ℝ
  kk2 : ℝ
  gx : ℝ
  R2 : ℝ
  /-- damping `≤ -m + n σ⁻²` -/
  m : ℝ
  n : ℝ
  /-- `max(‖u′‖², ‖u″‖²) ≤ kF (N₀² + B²) + δF` -/
  kF : ℝ
  δF : ℝ
  /-- parameters of the ratio lemma and of Young's inequality -/
  r3 : ℝ
  r4 : ℝ
  r5 : ℝ
  η1 : ℝ
  η2 : ℝ
  η3 : ℝ
  η4 : ℝ

namespace C4
variable (C : C4)
def e5 : ℝ := 1 / C.r5
def f5 : ℝ := (C.r5 + C.s3 + C.s4 + C.s5) * (C.r5 + C.s4 + C.s5) * (C.r5 + C.s5)
def e4 : ℝ := C.e5 / C.r4
def f4 : ℝ := C.f5 / C.r4 + (C.r4 + C.s3 + C.s4) * (C.r4 + C.s4)
def e3 : ℝ := C.e4 / C.r3
def f3 : ℝ := C.f4 / C.r3 + (C.r3 + C.s3)
def uD : ℝ := 1 + 2 * C.p1 * C.e5 + C.p2 * C.e4
def uF : ℝ := 2 * C.p1 * C.f5 + C.p2 * C.f4
def hD : ℝ := C.g4 * C.e4 + C.g3 * C.e3
def hF : ℝ := C.g4 * C.f4 + C.g3 * C.f3 + (C.g2 + C.kk2 * C.qJ) + C.g1
def cDD : ℝ := C.p2 * C.e5 ^ 2 + C.p2 * C.e4 + C.uD * C.hD + 3 * C.a2 * (C.e4 * C.e3) + C.n * C.e4 ^ 2
def cDF : ℝ := 2 * C.p2 * C.e5 * C.f5 + C.p2 * C.f4 + C.uD * C.hF + C.uF * C.hD + 2 * C.a2 * (C.e5 + C.p1 * C.e4)
  + 3 * C.a2 * (C.e4 * C.f3 + C.f4 * C.e3) + 2 * C.n * C.e4 * C.f4
def cFF : ℝ := C.p2 * C.f5 ^ 2 + C.uF * C.hF + 2 * C.a2 * (C.f5 + C.p1 * C.f4) + 3 * C.a2 * (C.f4 * C.f3) + C.n * C.f4 ^ 2
def Kf : ℝ := C.cDF ^ 2 / (4 * C.η1) + C.cFF + C.η3 * C.uF ^ 2
def Ks : ℝ := C.uD ^ 2 / (4 * C.η2) + 1 / (4 * C.η3)
end C4

structure C4.Pos (C : C4) : Prop where
  p1 : 0 ≤ C.p1
  p2 : 0 ≤ C.p2
  s3 : 0 ≤ C.s3
  s4 : 0 ≤ C.s4
  s5 : 0 ≤ C.s5
  g1 : 0 ≤ C.g1
  g2 : 0 ≤ C.g2
  g3 : 0 ≤ C.g3
  g4 : 0 ≤ C.g4
  a2 : 0 ≤ C.a2
  qJ : 0 ≤ C.qJ
  kk2 : 0 ≤ C.kk2
  gx : 0 ≤ C.gx
  R2 : 0 ≤ C.R2
  n : 0 ≤ C.n
  r3 : 0 < C.r3
  r4 : 0 < C.r4
  r5 : 0 < C.r5
  η1 : 0 < C.η1
  η2 : 0 < C.η2
  η3 : 0 < C.η3
  η4 : 0 < C.η4

/-- The closed inequalities of level 4 (`g₀` is `K′ gk`: `|K′ g| ≤ g₀ N₀`). -/
structure Arith4 (C : C4) (g0 α Cc Φ : ℝ) : Prop where
  hD : C.cDD + C.η1 + C.η2 ≤ 1
  hm : α / 2 + C.η4 / 2 ≤ C.m
  hC : C.Kf * C.kF + (g0 * C.gx) ^ 2 / (2 * C.η4) ≤ Cc / 2
  hB : C.Kf * C.kF ≤ Cc / 2
  hΦ : C.Kf * C.δF + 2 * C.Ks * C.R2 ^ 2 ≤ Φ

theorem C4.nn {C : C4} (hC : C.Pos) : 0 ≤ C.e5 ∧ 0 ≤ C.f5 ∧ 0 ≤ C.e4 ∧ 0 ≤ C.f4 ∧ 0 ≤ C.e3 ∧ 0 ≤ C.f3 := by
  obtain ⟨p1, p2, s3, s4, s5, g1, g2, g3, g4, a2, qJ, kk2, gx, R2, n, r3, r4, r5, η1, η2, η3, _⟩ := hC
  have e5p : 0 ≤ C.e5 := by unfold C4.e5; positivity
  have f5p : 0 ≤ C.f5 := by unfold C4.f5; positivity
  have e4p : 0 ≤ C.e4 := by unfold C4.e4; positivity
  have f4p : 0 ≤ C.f4 := by unfold C4.f4; positivity
  have e3p : 0 ≤ C.e3 := by unfold C4.e3; positivity
  have f3p : 0 ≤ C.f3 := by unfold C4.f3; positivity
  exact ⟨e5p, f5p, e4p, f4p, e3p, f3p⟩

theorem C4.nn2 {C : C4} (hC : C.Pos) : 0 ≤ C.uD ∧ 0 ≤ C.uF ∧ 0 ≤ C.hD ∧ 0 ≤ C.hF := by
  obtain ⟨e5p, f5p, e4p, f4p, e3p, f3p⟩ := C4.nn hC
  obtain ⟨p1, p2, s3, s4, s5, g1, g2, g3, g4, a2, qJ, kk2, gx, R2, n, r3, r4, r5, η1, η2, η3, _⟩ := hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold C4.uD; positivity
  · unfold C4.uF; positivity
  · unfold C4.hD; positivity
  · unfold C4.hF; positivity

theorem chain4 {C : C4} (hC : C.Pos) {D M2 M3 M4 M5 F : ℝ}
    (D0 : 0 ≤ D) (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (h5 : 0 ≤ M5) (l2 : M2 ≤ F)
    (i3 : M3 ^ 2 ≤ M2 * M4 + C.s3 * M2 * M3) (i4 : M4 ^ 2 ≤ M3 * M5 + C.s4 * M3 * M4) (i5 : M5 ^ 2 ≤ M4 * D + C.s5 * M4 * M5) :
    M5 ≤ C.e5 * D + C.f5 * F ∧ M4 ≤ C.e4 * D + C.f4 * F ∧ M3 ≤ C.e3 * D + C.f3 * F := by
  obtain ⟨e5p, f5p, e4p, f4p, e3p, f3p⟩ := C4.nn hC
  have s3 := hC.s3
  have s4 := hC.s4
  have s5 := hC.s5
  have r3 := hC.r3
  have r4 := hC.r4
  have r5 := hC.r5
  have b5 : M5 ≤ C.e5 * D + C.f5 * F := by
    have a := ratio5 h2 h3 h4 h5 D0 s3 s4 s5 r5 i3 i4 i5
    have b := mul_le_mul_of_nonneg_left l2 f5p
    have e : D / C.r5 = C.e5 * D := by unfold C4.e5; ring
    have e' : (C.r5 + C.s3 + C.s4 + C.s5) * (C.r5 + C.s4 + C.s5) * (C.r5 + C.s5) = C.f5 := rfl
    rw [e, e'] at a; linarith
  have b4 : M4 ≤ C.e4 * D + C.f4 * F := by
    have a := ratio4 h2 h3 h4 h5 s3 s4 r4 i3 i4
    have b := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ (C.r4 + C.s3 + C.s4) * (C.r4 + C.s4))
    have c := div_le_div_of_nonneg_right b5 r4.le
    have e : (C.e5 * D + C.f5 * F) / C.r4 + (C.r4 + C.s3 + C.s4) * (C.r4 + C.s4) * F = C.e4 * D + C.f4 * F := by unfold C4.e4 C4.f4; ring
    linarith
  refine ⟨b5, b4, ?_⟩
  have a := ratio3 h2 h3 h4 s3 r3 i3
  have b := mul_le_mul_of_nonneg_left l2 (by positivity : 0 ≤ C.r3 + C.s3)
  have c := div_le_div_of_nonneg_right b4 r3.le
  have e : (C.e4 * D + C.f4 * F) / C.r3 + (C.r3 + C.s3) * F = C.e3 * D + C.f3 * F := by unfold C4.e3 C4.f3; ring
  linarith

/-- The dissipation inequality with the chain inserted. -/
theorem tot4 {C : C4} (hC : C.Pos) {D M2 M3 M4 M5 F F1 S E hh T : ℝ}
    (D0 : 0 ≤ D) (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (h5 : 0 ≤ M5) (F0 : 0 ≤ F) (S0 : 0 ≤ S) (l1 : F1 ≤ F) (l2 : M2 ≤ F)
    (b : M5 ≤ C.e5 * D + C.f5 * F ∧ M4 ≤ C.e4 * D + C.f4 * F ∧ M3 ≤ C.e3 * D + C.f3 * F)
    (eh : hh = C.g4 * M4 + C.g3 * M3 + (C.g2 + C.kk2 * C.qJ) * M2 + C.g1 * F1 + S)
    (hE : E ≤ -D ^ 2 + C.p2 * M5 ^ 2 + C.p2 * (M4 * D) + (D + 2 * C.p1 * M5 + C.p2 * M4) * hh + 2 * C.a2 * (M5 * M2 + C.p1 * (M4 * M2))
      + 3 * C.a2 * (M4 * M3) - T + C.n * M4 ^ 2) :
    E ≤ -D ^ 2 + C.cDD * D ^ 2 + C.cDF * (D * F) + C.cFF * F ^ 2 + C.uD * (D * S) + C.uF * (F * S) - T := by
  obtain ⟨b5, b4, b3⟩ := b
  obtain ⟨e5p, f5p, e4p, f4p, e3p, f3p⟩ := C4.nn hC
  obtain ⟨uDp, uFp, hDp, hFp⟩ := C4.nn2 hC
  have p1 := hC.p1
  have p2 := hC.p2
  have a2 := hC.a2
  have n := hC.n
  have G2 : 0 ≤ C.g2 + C.kk2 * C.qJ := add_nonneg hC.g2 (mul_nonneg hC.kk2 hC.qJ)
  have T5 : 0 ≤ C.e5 * D + C.f5 * F := by positivity
  have T4 : 0 ≤ C.e4 * D + C.f4 * F := by positivity
  have q1 : hh ≤ C.hD * D + C.hF * F + S := by
    have a := mul_le_mul_of_nonneg_left b4 hC.g4
    have b := mul_le_mul_of_nonneg_left b3 hC.g3
    have c := mul_le_mul_of_nonneg_left l2 G2
    have d := mul_le_mul_of_nonneg_left l1 hC.g1
    rw [eh]; unfold C4.hD C4.hF; linarith
  have q2 : D + 2 * C.p1 * M5 + C.p2 * M4 ≤ C.uD * D + C.uF * F := by
    have a := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ 2 * C.p1)
    have b := mul_le_mul_of_nonneg_left b4 p2
    unfold C4.uD C4.uF; linarith
  have q3 : (D + 2 * C.p1 * M5 + C.p2 * M4) * hh ≤ (C.uD * D + C.uF * F) * (C.hD * D + C.hF * F + S) :=
    (mul_le_mul_of_nonneg_left q1 (by positivity)).trans (mul_le_mul_of_nonneg_right q2 (by positivity))
  have q4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 b5 2) p2
  have q5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b4 D0) p2
  have q6 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul b5 l2 h2 T5) (mul_le_mul_of_nonneg_left (mul_le_mul b4 l2 h2 T4) p1))
    (by positivity : 0 ≤ 2 * C.a2)
  have q7 := mul_le_mul_of_nonneg_left (mul_le_mul b4 b3 h3 T4) (by positivity : 0 ≤ 3 * C.a2)
  have q8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 b4 2) n
  have e : C.cDD * D ^ 2 + C.cDF * (D * F) + C.cFF * F ^ 2 + C.uD * (D * S) + C.uF * (F * S) =
      C.p2 * (C.e5 * D + C.f5 * F) ^ 2 + C.p2 * ((C.e4 * D + C.f4 * F) * D) + (C.uD * D + C.uF * F) * (C.hD * D + C.hF * F + S)
        + 2 * C.a2 * ((C.e5 * D + C.f5 * F) * F + C.p1 * ((C.e4 * D + C.f4 * F) * F))
        + 3 * C.a2 * ((C.e4 * D + C.f4 * F) * (C.e3 * D + C.f3 * F)) + C.n * (C.e4 * D + C.f4 * F) ^ 2 := by
    unfold C4.cDD C4.cDF C4.cFF; ring
  linarith

/-- `c a b ≤ η a² + c²/(4η) b²`. -/
theorem young4 {η : ℝ} (h : 0 < η) (c a b : ℝ) : c * (a * b) ≤ η * a ^ 2 + c ^ 2 / (4 * η) * b ^ 2 := by
  have h1 : 0 ≤ (2 * η * a - c * b) ^ 2 / (4 * η) := by positivity
  have e : (2 * η * a - c * b) ^ 2 / (4 * η) = η * a ^ 2 + c ^ 2 / (4 * η) * b ^ 2 - c * (a * b) := by field_simp; ring
  linarith

/-- **The arithmetic of level 4.** `D, M5, M4, M3` the chain, `F ≥ ‖u′‖, ‖u″‖`, `N = N₀`. -/
theorem arith4 {C : C4} (hC : C.Pos) {g0 α Cc Φ : ℝ} (h : Arith4 C g0 α Cc Φ) {D M2 M3 M4 M5 F F1 N B N4 GG E hh : ℝ}
    (D0 : 0 ≤ D) (h2 : 0 ≤ M2) (h3 : 0 ≤ M3) (h4 : 0 ≤ M4) (h5 : 0 ≤ M5) (F0 : 0 ≤ F) (l1 : F1 ≤ F) (l2 : M2 ≤ F)
    (i3 : M3 ^ 2 ≤ M2 * M4 + C.s3 * M2 * M3) (i4 : M4 ^ 2 ≤ M3 * M5 + C.s4 * M3 * M4) (i5 : M5 ^ 2 ≤ M4 * D + C.s5 * M4 * M5)
    (hF : F ^ 2 ≤ C.kF * (N ^ 2 + B ^ 2) + C.δF) (GG0 : 0 ≤ GG) (N0 : 0 ≤ N) (N40 : 0 ≤ N4) (hG : GG ≤ g0 * N)
    (eh : hh = C.g4 * M4 + C.g3 * M3 + (C.g2 + C.kk2 * C.qJ) * M2 + C.g1 * F1 + C.R2)
    (hE : E ≤ -D ^ 2 + C.p2 * M5 ^ 2 + C.p2 * (M4 * D) + (D + 2 * C.p1 * M5 + C.p2 * M4) * hh + 2 * C.a2 * (M5 * M2 + C.p1 * (M4 * M2))
      + 3 * C.a2 * (M4 * M3) - C.m * N4 ^ 2 + C.n * M4 ^ 2 + GG * C.gx * N4) :
    E ≤ -(α / 2) * N4 ^ 2 + Cc / 2 * (N ^ 2 + B ^ 2) + Φ := by
  have tot := tot4 (E := E - GG * C.gx * N4) (S := C.R2) (T := C.m * N4 ^ 2) hC D0 h2 h3 h4 h5 F0 hC.R2 l1 l2
    (chain4 hC D0 h2 h3 h4 h5 l2 i3 i4 i5) eh (by linarith)
  have y1 := young4 hC.η1 C.cDF D F
  have y2 := young4 hC.η2 C.uD D C.R2
  have η3 := hC.η3
  have y3 : C.uF * (F * C.R2) ≤ C.η3 * C.uF ^ 2 * F ^ 2 + 1 / (4 * C.η3) * C.R2 ^ 2 := by
    have := young4 hC.η3 1 (C.uF * F) C.R2
    linarith
  have y4 : (g0 * C.gx) * (N4 * N) ≤ C.η4 / 2 * N4 ^ 2 + (g0 * C.gx) ^ 2 / (2 * C.η4) * N ^ 2 := by
    have h1 := young4 (half_pos hC.η4) (g0 * C.gx) N4 N
    have e4 : (g0 * C.gx) ^ 2 / (4 * (C.η4 / 2)) = (g0 * C.gx) ^ 2 / (2 * C.η4) := by ring
    rwa [e4] at h1
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG hC.gx) N40
  obtain ⟨uDp, uFp, hDp, hFp⟩ := C4.nn2 hC
  obtain ⟨e5p, f5p, e4p, f4p, e3p, f3p⟩ := C4.nn hC
  have hKs : 0 ≤ C.Ks := by have := hC.η2; unfold C4.Ks; positivity
  have hKf : 0 ≤ C.Kf := by
    have := hC.η1
    have := hC.p1
    have := hC.p2
    have := hC.a2
    have := hC.n
    have : 0 ≤ C.cFF := by unfold C4.cFF; positivity
    unfold C4.Kf; positivity
  have S2 : C.Ks * C.R2 ^ 2 ≤ 2 * C.Ks * C.R2 ^ 2 := by
    have := mul_nonneg hKs (sq_nonneg C.R2); linarith
  have z1 := mul_le_mul_of_nonneg_left hF hKf
  have z3 := mul_le_mul_of_nonneg_right h.hD (sq_nonneg D)
  have z4 := mul_le_mul_of_nonneg_right h.hm (sq_nonneg N4)
  have z5 := mul_le_mul_of_nonneg_right h.hC (sq_nonneg N)
  have z6 := mul_le_mul_of_nonneg_right h.hB (sq_nonneg B)
  have aΦ := h.hΦ
  have e1 : C.Kf * F ^ 2 = C.cDF ^ 2 / (4 * C.η1) * F ^ 2 + C.cFF * F ^ 2 + C.η3 * C.uF ^ 2 * F ^ 2 := by unfold C4.Kf; ring
  have e2 : C.Ks * C.R2 ^ 2 = C.uD ^ 2 / (4 * C.η2) * C.R2 ^ 2 + 1 / (4 * C.η3) * C.R2 ^ 2 := by unfold C4.Ks; ring
  have e3 : g0 * N * C.gx * N4 = (g0 * C.gx) * (N4 * N) := by ring
  linarith

/-- info: 'CWFlow.Hairclip.P2.arith4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arith4

end CWFlow.Hairclip.P2
